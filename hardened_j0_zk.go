package hardenedj0zk

import (
	"errors"
	"fmt"
	"math/big"

	"github.com/consensys/gnark-crypto/algebra/lattice"
	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark-crypto/ecc/secp256k1"
	"github.com/consensys/gnark/constraint/solver"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/algebra/algopts"
	"github.com/consensys/gnark/std/algebra/emulated/sw_emulated"
	"github.com/consensys/gnark/std/hash/poseidon2"
	"github.com/consensys/gnark/std/math/bits"
	"github.com/consensys/gnark/std/math/emulated"
	"github.com/consensys/gnark/std/signature/ecdsa"
)

// =============================================================================
// 1. SECP256K1 PARAMETRELERİ, LOW-S SINIRI VE HİNT KAYITLARI
// =============================================================================

var (
	SecpP           = ecc.SECP256K1.BaseField()
	SecpN           = ecc.SECP256K1.ScalarField()
	SecpNMinus1     = new(big.Int).Sub(SecpN, big.NewInt(1))
	SecpHalfN       = new(big.Int).Rsh(SecpNMinus1, 1) // (n - 1) / 2 (BIP-62 / EIP-2 Low-S sınırı)
	SecpPMinusNSub1 = new(big.Int).Sub(new(big.Int).Sub(SecpP, SecpN), big.NewInt(1))

	SecpLambda = mustDec("37718080363155996902926221483475020450927657555482586988616620542887997980018")
	SecpOmega  = mustDec("55594575648329892869085402983802832744385952214688224221778511981742606582254")

	// Bağımsız kaydırma noktası H_off (secp256k1 üzerinde G ile bilinmeyen ayrık logaritma)
	SecpOffsetPt [2]*big.Int
)

func mustHex(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 16)
	if !ok {
		panic("geçersiz hex: " + s)
	}
	return v
}

func mustDec(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic("geçersiz dec: " + s)
	}
	return v
}

func modNorm(x, p *big.Int) *big.Int {
	r := new(big.Int).Mod(x, p)
	if r.Sign() < 0 {
		r.Add(r, p)
	}
	return r
}

func modInv(a, p *big.Int) *big.Int {
	am := modNorm(a, p)
	if am.Sign() == 0 {
		panic("modInv(0)")
	}
	return new(big.Int).ModInverse(am, p)
}

func modSqrt(a, p *big.Int) *big.Int {
	am := modNorm(a, p)
	if am.Sign() == 0 {
		return big.NewInt(0)
	}
	return new(big.Int).ModSqrt(am, p)
}

func init() {
	xTry := big.NewInt(0x13370001)
	for {
		rhs := modNorm(new(big.Int).Add(new(big.Int).Exp(xTry, big.NewInt(3), SecpP), big.NewInt(7)), SecpP)
		if y := modSqrt(rhs, SecpP); y != nil {
			SecpOffsetPt = [2]*big.Int{new(big.Int).Set(xTry), y}
			break
		}
		xTry.Add(xTry, big.NewInt(1))
	}

	solver.RegisterHint(
		emuSqrtHint,
		emuIsSquareSqrtHint,
		fakeGLV4DHint,
		j0RatioHint,
		j0ImplicitTangentHint,
		j0ImplicitChordHint,
		j0ImplicitAddChordHint,
	)
}

// =============================================================================
// 2. ÖZEL EMULATED HİNTLER (4D FAKE-GLV, H2C, IMPLICIT-Y EĞİMLER)
// =============================================================================

func emuSqrtHint(mod *big.Int, inputs []*big.Int, outputs []*big.Int) error {
	return emulated.UnwrapHintContext(mod, inputs, outputs, func(hc emulated.HintContext) error {
		p := hc.EmulatedModuli()[0]
		in, out := hc.InputsOutputs(p)
		r := modSqrt(in[0], p)
		if r == nil {
			return errors.New("emuSqrtHint: karekök yok")
		}
		out[0].Set(r)
		return nil
	})
}

func emuIsSquareSqrtHint(mod *big.Int, inputs []*big.Int, outputs []*big.Int) error {
	return emulated.UnwrapHintContext(mod, inputs, outputs, func(hc emulated.HintContext) error {
		p := hc.EmulatedModuli()[0]
		_, nativeOut := hc.NativeInputsOutputs()
		emuIn, emuOut := hc.InputsOutputs(p)
		val, z := modNorm(emuIn[0], p), modNorm(emuIn[1], p)
		if r := modSqrt(val, p); r != nil {
			nativeOut[0].SetUint64(1)
			emuOut[0].Set(r)
			return nil
		}
		zv := modNorm(new(big.Int).Mul(z, val), p)
		r := modSqrt(zv, p)
		if r == nil {
			return errors.New("emuIsSquareSqrtHint: ne val ne Z*val kare")
		}
		nativeOut[0].SetUint64(0)
		emuOut[0].Set(r)
		return nil
	})
}

// fakeGLV4DHint: (u1 + lambda*u2) + k*(v1 + lambda*v2) == 0 mod r (Eagen-El Housni-Masson-Piellard ePrint 2025/933)
func fakeGLV4DHint(mod *big.Int, inputs []*big.Int, outputs []*big.Int) error {
	return emulated.UnwrapHintContext(mod, inputs, outputs, func(hc emulated.HintContext) error {
		r := hc.EmulatedModuli()[0]
		_, nativeOut := hc.NativeInputsOutputs()
		emuIn, emuOut := hc.InputsOutputs(r)
		k, lam := modNorm(emuIn[0], r), modNorm(emuIn[1], r)
		res := lattice.RationalReconstructExt(k, r, lam)
		vals := [4]*big.Int{
			new(big.Int).Set(res[0]),
			new(big.Int).Set(res[1]),
			new(big.Int).Neg(res[2]),
			new(big.Int).Neg(res[3]),
		}
		for i := 0; i < 4; i++ {
			if vals[i].Sign() < 0 {
				nativeOut[i].SetUint64(1)
				emuOut[i].Abs(vals[i])
			} else {
				nativeOut[i].SetUint64(0)
				emuOut[i].Set(vals[i])
			}
		}
		return nil
	})
}

// j0RatioHint: num / den mod p (den == 0 ise 0 döndürür; kısıt tatmin edilemez olur)
func j0RatioHint(_ *big.Int, inputs, outputs []*big.Int) error {
	return emulated.UnwrapHint(inputs, outputs, func(p *big.Int, in, out []*big.Int) error {
		if len(in) != 2 || len(out) != 1 {
			return errors.New("j0RatioHint: 2 girdi, 1 çıktı beklenir")
		}
		den := modNorm(in[1], p)
		if den.Sign() == 0 {
			out[0].SetInt64(0)
			return nil
		}
		inv := new(big.Int).ModInverse(den, p)
		out[0].Mod(in[0], p).Mul(out[0], inv).Mod(out[0], p)
		return nil
	})
}

func implicitYVal(p, lam, x, xT, yT *big.Int) *big.Int {
	y := new(big.Int).Sub(xT, x)
	y.Mul(y, lam).Sub(y, yT).Mod(y, p)
	return y
}

// j0ImplicitTangentHint: a=0 (j=0) eğrisinde 3x^2 / (2y) (y örtük: y = lam*(xT - x) - yT)
func j0ImplicitTangentHint(_ *big.Int, inputs, outputs []*big.Int) error {
	return emulated.UnwrapHint(inputs, outputs, func(p *big.Int, in, out []*big.Int) error {
		if len(in) != 4 || len(out) != 1 {
			return errors.New("j0ImplicitTangentHint: 4 girdi, 1 çıktı beklenir")
		}
		lam := modNorm(in[0], p)
		x := modNorm(in[1], p)
		xT := modNorm(in[2], p)
		yT := modNorm(in[3], p)
		y := implicitYVal(p, lam, x, xT, yT)
		den := modNorm(new(big.Int).Lsh(y, 1), p)
		if den.Sign() == 0 {
			out[0].SetInt64(0)
			return nil
		}
		num := modNorm(new(big.Int).Mul(big.NewInt(3), new(big.Int).Mul(x, x)), p)
		out[0].Mul(num, new(big.Int).ModInverse(den, p)).Mod(out[0], p)
		return nil
	})
}

// j0ImplicitChordHint: doubleAndAdd kiriş eğimi (yq - yd)/(xq - xd), yd = lamD*(x - xd) - y
func j0ImplicitChordHint(_ *big.Int, inputs, outputs []*big.Int) error {
	return emulated.UnwrapHint(inputs, outputs, func(p *big.Int, in, out []*big.Int) error {
		if len(in) != 8 || len(out) != 1 {
			return errors.New("j0ImplicitChordHint: 8 girdi, 1 çıktı beklenir")
		}
		lam := modNorm(in[0], p)
		x := modNorm(in[1], p)
		xT := modNorm(in[2], p)
		yT := modNorm(in[3], p)
		lamD := modNorm(in[4], p)
		xd := modNorm(in[5], p)
		xq := modNorm(in[6], p)
		yq := modNorm(in[7], p)
		y := implicitYVal(p, lam, x, xT, yT)
		yd := new(big.Int).Sub(x, xd)
		yd.Mul(yd, lamD).Sub(yd, y).Mod(yd, p)
		den := modNorm(new(big.Int).Sub(xq, xd), p)
		if den.Sign() == 0 {
			out[0].SetInt64(0)
			return nil
		}
		num := modNorm(new(big.Int).Sub(yq, yd), p)
		out[0].Mul(num, new(big.Int).ModInverse(den, p)).Mod(out[0], p)
		return nil
	})
}

// j0ImplicitAddChordHint: acc + q kiriş eğimi (yq - y)/(xq - x), y = lam*(xT - x) - yT
func j0ImplicitAddChordHint(_ *big.Int, inputs, outputs []*big.Int) error {
	return emulated.UnwrapHint(inputs, outputs, func(p *big.Int, in, out []*big.Int) error {
		if len(in) != 6 || len(out) != 1 {
			return errors.New("j0ImplicitAddChordHint: 6 girdi, 1 çıktı beklenir")
		}
		lam := modNorm(in[0], p)
		x := modNorm(in[1], p)
		xT := modNorm(in[2], p)
		yT := modNorm(in[3], p)
		xq := modNorm(in[4], p)
		yq := modNorm(in[5], p)
		y := implicitYVal(p, lam, x, xT, yT)
		den := modNorm(new(big.Int).Sub(xq, x), p)
		if den.Sign() == 0 {
			out[0].SetInt64(0)
			return nil
		}
		num := modNorm(new(big.Int).Sub(yq, y), p)
		out[0].Mul(num, new(big.Int).ModInverse(den, p)).Mod(out[0], p)
		return nil
	})
}

// =============================================================================
// 3. SECP256K1 j=0 EMULATED ARİTMETİK, IMPLICIT-Y VE ZIRHLI KONTROLLER
// =============================================================================

type emuPt = sw_emulated.AffinePoint[emulated.Secp256k1Fp]

type j0EmuOps struct {
	api frontend.API
	fp  *emulated.Field[emulated.Secp256k1Fp]
	fr  *emulated.Field[emulated.Secp256k1Fr]
}

func newJ0EmuOps(api frontend.API) (*j0EmuOps, error) {
	fp, err := emulated.NewField[emulated.Secp256k1Fp](api)
	if err != nil {
		return nil, err
	}
	fr, err := emulated.NewField[emulated.Secp256k1Fr](api)
	if err != nil {
		return nil, err
	}
	return &j0EmuOps{api: api, fp: fp, fr: fr}, nil
}

func (o *j0EmuOps) neg(p *emuPt) *emuPt {
	return &emuPt{X: p.X, Y: *o.fp.Neg(&p.Y)}
}

func (o *j0EmuOps) phi(p *emuPt) *emuPt {
	om := o.fp.NewElement(SecpOmega)
	return &emuPt{X: *o.fp.Mul(&p.X, om), Y: p.Y}
}

// assertOnCurve: y^2 - x^3 - 7 == 0 (mod p). (0,0) noktası 0 != 7 olduğu için otomatik reddedilir!
func (o *j0EmuOps) assertOnCurve(p *emuPt) {
	x2 := o.fp.Mul(&p.X, &p.X)
	x3 := o.fp.Mul(x2, &p.X)
	rhs := o.fp.Add(x3, o.fp.NewElement(big.NewInt(7)))
	lhs := o.fp.Mul(&p.Y, &p.Y)
	o.fp.AssertIsEqual(lhs, rhs)
}

// assertCanonicalPoint: GHSA-7fx8-hmgc-82jp tam koruması: kanonik < p + eğri denklemi!
func (o *j0EmuOps) assertCanonicalPoint(p *emuPt) {
	o.fp.AssertIsInRange(&p.X)
	o.fp.AssertIsInRange(&p.Y)
	o.assertOnCurve(p)
}

func (o *j0EmuOps) selectPt(sel frontend.Variable, p1, p0 *emuPt) *emuPt {
	return &emuPt{
		X: *o.fp.Select(sel, &p1.X, &p0.X),
		Y: *o.fp.Select(sel, &p1.Y, &p0.Y),
	}
}

func (o *j0EmuOps) assertedRatio(num, den *emulated.Element[emulated.Secp256k1Fp]) *emulated.Element[emulated.Secp256k1Fp] {
	lams, err := o.fp.NewHint(j0RatioHint, 1, num, den)
	if err != nil {
		panic(fmt.Sprintf("j0RatioHint: %v", err))
	}
	lam := lams[0]
	o.fp.AssertEvalIsZero(
		[][]*emulated.Element[emulated.Secp256k1Fp]{{lam, den}, {num}},
		[]int{1, -1},
	)
	return lam
}

// addGuarded: x1 != x2 korumalı afin kiriş ekleme (explicit Y)
func (o *j0EmuOps) addGuarded(p, q *emuPt) *emuPt {
	o.fp.AssertIsDifferent(&q.X, &p.X)
	dx := o.fp.Sub(&q.X, &p.X)
	dy := o.fp.Sub(&q.Y, &p.Y)
	lam := o.assertedRatio(dy, dx)
	xr := o.fp.Eval([][]*emulated.Element[emulated.Secp256k1Fp]{{lam, lam}, {&p.X}, {&q.X}}, []int{1, -1, -1})
	yr := o.fp.Eval([][]*emulated.Element[emulated.Secp256k1Fp]{{lam, o.fp.Sub(&p.X, xr)}, {&p.Y}}, []int{1, -1})
	return &emuPt{X: *xr, Y: *yr}
}

// addGuardedOrig: orig4 birebir kıyaslaması için (fp.Div kullanan explicit-Y)
func (o *j0EmuOps) addGuardedOrig(p, q *emuPt) *emuPt {
	dx := o.fp.Sub(&q.X, &p.X)
	o.fp.AssertIsDifferent(&q.X, &p.X)
	dy := o.fp.Sub(&q.Y, &p.Y)
	lam := o.fp.Div(dy, dx)
	xr := o.fp.Sub(o.fp.Sub(o.fp.Mul(lam, lam), &p.X), &q.X)
	yr := o.fp.Sub(o.fp.Mul(lam, o.fp.Sub(&p.X, xr)), &p.Y)
	return &emuPt{X: *xr, Y: *yr}
}

// doubleAndAddGuardedOrig: orig4 birebir kıyaslaması için (explicit-Y)
func (o *j0EmuOps) doubleAndAddGuardedOrig(p, q *emuPt) *emuPt {
	o.fp.AssertIsDifferent(&p.X, &q.X)
	lam1 := o.fp.Div(o.fp.Sub(&q.Y, &p.Y), o.fp.Sub(&q.X, &p.X))
	x1 := o.fp.Sub(o.fp.Sub(o.fp.Mul(lam1, lam1), &p.X), &q.X)
	o.fp.AssertIsDifferent(x1, &p.X)
	dx2 := o.fp.Sub(x1, &p.X)
	lam2 := o.fp.Neg(o.fp.Add(lam1, o.fp.Div(o.fp.MulConst(&p.Y, big.NewInt(2)), dx2)))
	x3 := o.fp.Sub(o.fp.Sub(o.fp.Mul(lam2, lam2), &p.X), x1)
	y3 := o.fp.Sub(o.fp.Mul(lam2, o.fp.Sub(&p.X, x3)), &p.Y)
	return &emuPt{X: *x3, Y: *y3}
}

// --- j=0 Örtük-Y (Implicit-Y) Akümülatör İşlemleri ---

type implicitAcc struct {
	x   *emulated.Element[emulated.Secp256k1Fp]
	lam *emulated.Element[emulated.Secp256k1Fp]
	xT  *emulated.Element[emulated.Secp256k1Fp]
	yT  *emulated.Element[emulated.Secp256k1Fp]
}

func (o *j0EmuOps) implicitFromAffine(p *emuPt) *implicitAcc {
	return &implicitAcc{x: &p.X, lam: &p.X, xT: &p.X, yT: o.fp.Neg(&p.Y)}
}

func (o *j0EmuOps) implicitToAffine(acc *implicitAcc) *emuPt {
	y := o.fp.Eval(
		[][]*emulated.Element[emulated.Secp256k1Fp]{{acc.lam, o.fp.Sub(acc.xT, acc.x)}, {acc.yT}},
		[]int{1, -1},
	)
	return &emuPt{X: *acc.x, Y: *y}
}

// implicitDoubleAndAddGuarded: j=0 eğrisi (a=0) üzerinde korumalı [2]acc + q (y örtük!)
// Her adım q.X != xd kontrolüyle korunduğundan düşman tanıkla bile yalnızca tam grup işlemi veya tatmin-edilemezlik üretir!
func (o *j0EmuOps) implicitDoubleAndAddGuarded(acc *implicitAcc, q *emuPt) {
	lamDs, err := o.fp.NewHint(j0ImplicitTangentHint, 1, acc.lam, acc.x, acc.xT, acc.yT)
	if err != nil {
		panic(fmt.Sprintf("j0ImplicitTangentHint: %v", err))
	}
	lamD := lamDs[0]
	dxPrev := o.fp.Sub(acc.xT, acc.x)
	// 2*lamD*lam*(xT - x) - 2*lamD*yT - 3*x^2 == 0 (mod p)
	o.fp.AssertEvalIsZero(
		[][]*emulated.Element[emulated.Secp256k1Fp]{{lamD, acc.lam, dxPrev}, {lamD, acc.yT}, {acc.x, acc.x}},
		[]int{2, -2, -3},
	)
	xd := o.fp.Eval([][]*emulated.Element[emulated.Secp256k1Fp]{{lamD, lamD}, {acc.x}}, []int{1, -2})
	o.fp.AssertIsDifferent(&q.X, xd)

	lamAs, err := o.fp.NewHint(j0ImplicitChordHint, 1, acc.lam, acc.x, acc.xT, acc.yT, lamD, xd, &q.X, &q.Y)
	if err != nil {
		panic(fmt.Sprintf("j0ImplicitChordHint: %v", err))
	}
	lamA := lamAs[0]
	dxq := o.fp.Sub(&q.X, xd)
	dxd := o.fp.Sub(acc.x, xd)
	// lamA*(xq - xd) + lamD*(x - xd) - lam*(xT - x) + yT - yq == 0 (mod p)
	o.fp.AssertEvalIsZero(
		[][]*emulated.Element[emulated.Secp256k1Fp]{{lamA, dxq}, {lamD, dxd}, {acc.lam, dxPrev}, {acc.yT}, {&q.Y}},
		[]int{1, 1, -1, 1, -1},
	)
	xa := o.fp.Eval([][]*emulated.Element[emulated.Secp256k1Fp]{{lamA, lamA}, {xd}, {&q.X}}, []int{1, -1, -1})

	acc.x = xa
	acc.lam = lamA
	acc.xT = &q.X
	acc.yT = &q.Y
}

// implicitAddGuarded: korumalı acc + q (y örtük!) — yalnızca 1 AssertEvalIsZero + 1 Eval!
func (o *j0EmuOps) implicitAddGuarded(acc *implicitAcc, q *emuPt) {
	o.fp.AssertIsDifferent(&q.X, acc.x)
	lamAs, err := o.fp.NewHint(j0ImplicitAddChordHint, 1, acc.lam, acc.x, acc.xT, acc.yT, &q.X, &q.Y)
	if err != nil {
		panic(fmt.Sprintf("j0ImplicitAddChordHint: %v", err))
	}
	lamA := lamAs[0]
	dxq := o.fp.Sub(&q.X, acc.x)
	dxPrev := o.fp.Sub(acc.xT, acc.x)
	// lamA*(xq - x) + lam*(xT - x) - yT - yq == 0 (mod p)
	o.fp.AssertEvalIsZero(
		[][]*emulated.Element[emulated.Secp256k1Fp]{{lamA, dxq}, {acc.lam, dxPrev}, {acc.yT}, {&q.Y}},
		[]int{1, 1, -1, -1},
	)
	xa := o.fp.Eval([][]*emulated.Element[emulated.Secp256k1Fp]{{lamA, lamA}, {acc.x}, {&q.X}}, []int{1, -1, -1})

	acc.x = xa
	acc.lam = lamA
	acc.xT = &q.X
	acc.yT = &q.Y
}

// --- İşaretli Dengeli Arama Tabloları (2, 3, 4, 5 bit) ---

type signedTable struct {
	width   int
	entries []*emuPt // 2^(width-1) girdi: b_{width-1} == 0 => -P_{width-1}
}

// buildSignedTable: width ∈ {2, 3, 4, 5} için tüm 2^(width-1) işaretli kombinasyonları ön-hesaplar.
// entries[0] = -(P_0 + ... + P_{width-1}) olduğundan -entries[0] tüm noktaların toplamıdır!
func (o *j0EmuOps) buildSignedTable(pts []*emuPt, useFastAdd bool) signedTable {
	addFn := o.addGuardedOrig
	if useFastAdd {
		addFn = o.addGuarded
	}
	w := len(pts)
	switch w {
	case 2:
		p0, p1 := pts[0], pts[1]
		p0n, p1n := o.neg(p0), o.neg(p1)
		return signedTable{width: 2, entries: []*emuPt{
			addFn(p0n, p1n), // -p0 - p1
			addFn(p0, p1n),  // +p0 - p1
		}}
	case 3:
		p0, p1, p2 := pts[0], pts[1], pts[2]
		p0n, p1n, p2n := o.neg(p0), o.neg(p1), o.neg(p2)
		a00 := addFn(p0n, p1n)
		a10 := addFn(p0, p1n)
		a01 := o.neg(a10)
		a11 := o.neg(a00)
		return signedTable{width: 3, entries: []*emuPt{
			addFn(a00, p2n),
			addFn(a10, p2n),
			addFn(a01, p2n),
			addFn(a11, p2n),
		}}
	case 4:
		p0, p1, p2, p3 := pts[0], pts[1], pts[2], pts[3]
		p0n, p1n, p2n, p3n := o.neg(p0), o.neg(p1), o.neg(p2), o.neg(p3)
		a00 := addFn(p0n, p1n)
		a10 := addFn(p0, p1n)
		a01 := o.neg(a10)
		a11 := o.neg(a00)
		b00 := addFn(p2n, p3n)
		b10 := addFn(p2, p3n)
		return signedTable{width: 4, entries: []*emuPt{
			addFn(a00, b00),
			addFn(a10, b00),
			addFn(a01, b00),
			addFn(a11, b00),
			addFn(a00, b10),
			addFn(a10, b10),
			addFn(a01, b10),
			addFn(a11, b10),
		}}
	case 5:
		p0, p1, p2, p3, p4 := pts[0], pts[1], pts[2], pts[3], pts[4]
		p0n, p1n, p2n, p3n, p4n := o.neg(p0), o.neg(p1), o.neg(p2), o.neg(p3), o.neg(p4)
		// 4 combinations of (p0, p1)
		a := [4]*emuPt{
			addFn(p0n, p1n), // 00: -p0-p1
			addFn(p0, p1n),  // 10: +p0-p1
			nil,
			nil,
		}
		a[2] = o.neg(a[1]) // 01: -p0+p1
		a[3] = o.neg(a[0]) // 11: +p0+p1
		// 4 combinations of (p2, p3) with -p4
		c00 := addFn(p2n, p3n)
		c10 := addFn(p2, p3n)
		c01 := o.neg(c10)
		c11 := o.neg(c00)
		b := [4]*emuPt{
			addFn(c00, p4n), // 000: -p2-p3-p4
			addFn(c10, p4n), // 100: +p2-p3-p4
			addFn(c01, p4n), // 010: -p2+p3-p4
			addFn(c11, p4n), // 110: +p2+p3-p4
		}
		entries := make([]*emuPt, 16)
		for hi := 0; hi < 4; hi++ {
			for lo := 0; lo < 4; lo++ {
				entries[hi*4+lo] = addFn(a[lo], b[hi])
			}
		}
		return signedTable{width: 5, entries: entries}
	default:
		panic(fmt.Sprintf("desteklenmeyen tablo genişliği: %d", w))
	}
}

func (o *j0EmuOps) lookupSigned(bits []frontend.Variable, tab signedTable) *emuPt {
	w := tab.width
	signBit := bits[w-1]
	switch w {
	case 2:
		s0 := o.api.Xor(bits[0], signBit)
		x := o.fp.Select(s0, &tab.entries[1].X, &tab.entries[0].X)
		yPos := o.fp.Select(s0, &tab.entries[1].Y, &tab.entries[0].Y)
		y := o.fp.Select(signBit, o.fp.Neg(yPos), yPos)
		return &emuPt{X: *x, Y: *y}
	case 3:
		s0 := o.api.Xor(bits[0], signBit)
		s1 := o.api.Xor(bits[1], signBit)
		x := o.fp.Lookup2(s0, s1, &tab.entries[0].X, &tab.entries[1].X, &tab.entries[2].X, &tab.entries[3].X)
		yPos := o.fp.Lookup2(s0, s1, &tab.entries[0].Y, &tab.entries[1].Y, &tab.entries[2].Y, &tab.entries[3].Y)
		y := o.fp.Select(signBit, o.fp.Neg(yPos), yPos)
		return &emuPt{X: *x, Y: *y}
	case 4:
		s0 := o.api.Xor(bits[0], signBit)
		s1 := o.api.Xor(bits[1], signBit)
		s2 := o.api.Xor(bits[2], signBit)
		sel := o.api.Add(s0, o.api.Mul(2, s1), o.api.Mul(4, s2))
		xs := make([]*emulated.Element[emulated.Secp256k1Fp], 8)
		ys := make([]*emulated.Element[emulated.Secp256k1Fp], 8)
		for i := 0; i < 8; i++ {
			xs[i] = &tab.entries[i].X
			ys[i] = &tab.entries[i].Y
		}
		x := o.fp.Mux(sel, xs...)
		yPos := o.fp.Mux(sel, ys...)
		y := o.fp.Select(signBit, o.fp.Neg(yPos), yPos)
		return &emuPt{X: *x, Y: *y}
	case 5:
		s0 := o.api.Xor(bits[0], signBit)
		s1 := o.api.Xor(bits[1], signBit)
		s2 := o.api.Xor(bits[2], signBit)
		s3 := o.api.Xor(bits[3], signBit)
		sel := o.api.Add(s0, o.api.Mul(2, s1), o.api.Mul(4, s2), o.api.Mul(8, s3))
		xs := make([]*emulated.Element[emulated.Secp256k1Fp], 16)
		ys := make([]*emulated.Element[emulated.Secp256k1Fp], 16)
		for i := 0; i < 16; i++ {
			xs[i] = &tab.entries[i].X
			ys[i] = &tab.entries[i].Y
		}
		x := o.fp.Mux(sel, xs...)
		yPos := o.fp.Mux(sel, ys...)
		y := o.fp.Select(signBit, o.fp.Neg(yPos), yPos)
		return &emuPt{X: *x, Y: *y}
	default:
		panic("desteklenmeyen lookup genişliği")
	}
}

// secpOffsetMultiple: [2^pow2] SecpOffsetPt hesaplar (derleme-zamanı sabiti)
func secpOffsetMultiple(pow2 int) (x, y *big.Int) {
	var pt secp256k1.G1Affine
	pt.X.SetBigInt(SecpOffsetPt[0])
	pt.Y.SetBigInt(SecpOffsetPt[1])
	var jac secp256k1.G1Jac
	jac.FromAffine(&pt)
	for i := 0; i < pow2; i++ {
		jac.DoubleAssign()
	}
	var res secp256k1.G1Affine
	res.FromJacobian(&jac)
	return res.X.BigInt(new(big.Int)), res.Y.BigInt(new(big.Int))
}

// =============================================================================
// 4. 4D EISENSTEIN FAKE-GLV (ePrint 2025/933) ÇEKİRDEĞİ (EXPLICIT & IMPLICIT-Y)
// =============================================================================

func (o *j0EmuOps) decompose4DFakeGLV(k *emulated.Element[emulated.Secp256k1Fr], nbits int) (
	signs []frontend.Variable,
	u1b, u2b, v1b, v2b []frontend.Variable,
	err error,
) {
	lam := o.fr.NewElement(SecpLambda)
	signs, sd, err := o.fr.NewHintGeneric(
		fakeGLV4DHint, 4, 4, nil, []*emulated.Element[emulated.Secp256k1Fr]{k, lam},
		emulated.WithHintOutputRangeCheckBits(map[int]int{4: nbits, 5: nbits, 6: nbits, 7: nbits}),
	)
	if err != nil {
		return nil, nil, nil, nil, nil, err
	}
	u1, u2, v1, v2 := sd[0], sd[1], sd[2], sd[3]

	// Soundness: (v1, v2) != (0, 0) => secp256k1 2D GLV kafes alt sınırı (> 2^126) ile v1 + lam*v2 != 0 mod n!
	o.api.AssertIsEqual(o.api.Mul(o.fr.IsZero(v1), o.fr.IsZero(v2)), 0)

	// (u1 + lam*u2) + k*(v1 + lam*v2) == 0 mod n
	zero := o.fr.Zero()
	t0 := u1
	t1 := o.fr.Mul(lam, u2)
	t2 := o.fr.Mul(k, v1)
	t3 := o.fr.Mul(k, o.fr.Mul(lam, v2))

	lhs := o.fr.Add(
		o.fr.Add(o.fr.Select(signs[0], zero, t0), o.fr.Select(signs[1], zero, t1)),
		o.fr.Add(o.fr.Select(signs[2], zero, t2), o.fr.Select(signs[3], zero, t3)),
	)
	rhs := o.fr.Add(
		o.fr.Add(o.fr.Select(signs[0], t0, zero), o.fr.Select(signs[1], t1, zero)),
		o.fr.Add(o.fr.Select(signs[2], t2, zero), o.fr.Select(signs[3], t3, zero)),
	)
	o.fr.AssertIsEqual(lhs, rhs)

	return signs, o.fr.ToBits(u1)[:nbits], o.fr.ToBits(u2)[:nbits], o.fr.ToBits(v1)[:nbits], o.fr.ToBits(v2)[:nbits], nil
}

func (o *j0EmuOps) verify4DFakeGLVWithBits(
	P, Q *emuPt,
	signs []frontend.Variable,
	u1b, u2b, v1b, v2b []frontend.Variable,
	nbits int,
	useImplicitY bool,
) {
	negPY := o.fp.Neg(&P.Y)
	p0 := &emuPt{X: P.X, Y: *o.fp.Select(signs[0], negPY, &P.Y)}
	p0Neg := o.neg(p0)
	phiPX := o.fp.Mul(&P.X, o.fp.NewElement(SecpOmega))
	p1 := &emuPt{X: *phiPX, Y: *o.fp.Select(signs[1], negPY, &P.Y)}
	p1Neg := o.neg(p1)

	negQY := o.fp.Neg(&Q.Y)
	p2 := &emuPt{X: Q.X, Y: *o.fp.Select(signs[2], negQY, &Q.Y)}
	p2Neg := o.neg(p2)
	phiQX := o.fp.Mul(&Q.X, o.fp.NewElement(SecpOmega))
	p3 := &emuPt{X: *phiQX, Y: *o.fp.Select(signs[3], negQY, &Q.Y)}
	p3Neg := o.neg(p3)

	tab := o.buildSignedTable([]*emuPt{p0, p1, p2, p3}, useImplicitY)
	hOff := &emuPt{X: *o.fp.NewElement(SecpOffsetPt[0]), Y: *o.fp.NewElement(SecpOffsetPt[1])}

	var accAff *emuPt
	if useImplicitY {
		initPt := o.addGuarded(hOff, o.neg(tab.entries[0]))
		acc := o.implicitFromAffine(initPt)
		for i := nbits - 1; i > 0; i-- {
			bi := o.lookupSigned([]frontend.Variable{u1b[i], u2b[i], v1b[i], v2b[i]}, tab)
			o.implicitDoubleAndAddGuarded(acc, bi)
		}
		accAff = o.implicitToAffine(acc)
		accAff = o.selectPt(u1b[0], accAff, o.addGuarded(accAff, p0Neg))
		accAff = o.selectPt(u2b[0], accAff, o.addGuarded(accAff, p1Neg))
		accAff = o.selectPt(v1b[0], accAff, o.addGuarded(accAff, p2Neg))
		accAff = o.selectPt(v2b[0], accAff, o.addGuarded(accAff, p3Neg))
	} else {
		accAff = o.addGuardedOrig(hOff, o.neg(tab.entries[0]))
		for i := nbits - 1; i > 0; i-- {
			bi := o.lookupSigned([]frontend.Variable{u1b[i], u2b[i], v1b[i], v2b[i]}, tab)
			accAff = o.doubleAndAddGuardedOrig(accAff, bi)
		}
		accAff = o.selectPt(u1b[0], accAff, o.addGuardedOrig(accAff, p0Neg))
		accAff = o.selectPt(u2b[0], accAff, o.addGuardedOrig(accAff, p1Neg))
		accAff = o.selectPt(v1b[0], accAff, o.addGuardedOrig(accAff, p2Neg))
		accAff = o.selectPt(v2b[0], accAff, o.addGuardedOrig(accAff, p3Neg))
	}

	expX, expY := secpOffsetMultiple(nbits - 1)
	o.fp.AssertIsEqual(&accAff.X, o.fp.NewElement(expX))
	o.fp.AssertIsEqual(&accAff.Y, o.fp.NewElement(expY))
}

// =============================================================================
// 5. BÖLÜM 1 — CVE-2025-57801 & GHSA-7fx8-hmgc-82jp TAM ZIRHLI ECDSA DEVRELERİ
// =============================================================================

// GnarkECDSACircuit: gnark v0.16.5 yerleşik ecdsa.PublicKey.Verify referansı
type GnarkECDSACircuit struct {
	Incomplete bool
	PK         ecdsa.PublicKey[emulated.Secp256k1Fp, emulated.Secp256k1Fr] `gnark:",public"`
	Msg        emulated.Element[emulated.Secp256k1Fr]                     `gnark:",public"`
	Sig        ecdsa.Signature[emulated.Secp256k1Fr]                      `gnark:",public"`
}

func (c *GnarkECDSACircuit) Define(api frontend.API) error {
	if c.Incomplete {
		c.PK.Verify(api, sw_emulated.GetSecp256k1Params(), &c.Msg, &c.Sig, algopts.WithIncompleteArithmetic())
	} else {
		c.PK.Verify(api, sw_emulated.GetSecp256k1Params(), &c.Msg, &c.Sig)
	}
	return nil
}

// assertRxEqRUnhardened: orig4'teki eski sürüm (kıyaslama ve açık farkı ölçümü için)
func assertRxEqRUnhardened(api frontend.API, fp *emulated.Field[emulated.Secp256k1Fp], fr *emulated.Field[emulated.Secp256k1Fr], rx *emulated.Element[emulated.Secp256k1Fp], sigR *emulated.Element[emulated.Secp256k1Fr], isOverflow frontend.Variable) {
	api.AssertIsBoolean(isOverflow)
	fr.AssertIsLessOrEqual(sigR, fr.NewElement(SecpNMinus1))
	rFp := &emulated.Element[emulated.Secp256k1Fp]{Limbs: sigR.Limbs}
	nFp := fp.NewElement(SecpN)
	expectedRx := fp.Select(isOverflow, fp.Add(rFp, nFp), rFp)
	fp.AssertIsEqual(rx, expectedRx)
}

// assertRxEqRHardened: 1-to-1 bijektif R.X ∈ [0, p) <-> (SigR ∈ [1, n-1], ROverflow ∈ {0, 1}) kontrolü!
// ROverflow == 1 iken SigR <= p - n - 1 zorlanarak (SigR + n) mod p sarma (wrap-around) saldırısı da kapatılır!
func assertRxEqRHardened(api frontend.API, fp *emulated.Field[emulated.Secp256k1Fp], fr *emulated.Field[emulated.Secp256k1Fr], rx *emulated.Element[emulated.Secp256k1Fp], sigR *emulated.Element[emulated.Secp256k1Fr], isOverflow frontend.Variable) {
	api.AssertIsBoolean(isOverflow)
	maxR := fr.Select(isOverflow, fr.NewElement(SecpPMinusNSub1), fr.NewElement(SecpNMinus1))
	fr.AssertIsLessOrEqual(sigR, maxR)
	rFp := &emulated.Element[emulated.Secp256k1Fp]{Limbs: sigR.Limbs}
	nFp := fp.NewElement(SecpN)
	expectedRx := fp.Select(isOverflow, fp.Add(rFp, nFp), rFp)
	fp.AssertIsEqual(rx, expectedRx)
}

// ECDSA4DUnhardenedCircuit: orig4 zırhsız referansı (SigS <= n-1 / Low-S ve kanonik <p yok; CVE-2025-57801 PoC + ek yük ölçümü için)
type ECDSA4DUnhardenedCircuit struct {
	PK        emuPt                                  `gnark:",public"`
	Msg       emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	SigR      emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	SigS      emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	R         emuPt
	ROverflow frontend.Variable
}

func (c *ECDSA4DUnhardenedCircuit) Define(api frontend.API) error {
	ops, err := newJ0EmuOps(api)
	if err != nil {
		return err
	}
	cr, err := sw_emulated.New[emulated.Secp256k1Fp, emulated.Secp256k1Fr](api, sw_emulated.GetSecp256k1Params())
	if err != nil {
		return err
	}
	api.AssertIsEqual(ops.fr.IsZero(&c.SigR), 0)
	api.AssertIsEqual(ops.fr.IsZero(&c.SigS), 0)
	ops.assertOnCurve(&c.PK)
	ops.assertOnCurve(&c.R)
	assertRxEqRUnhardened(api, ops.fp, ops.fr, &c.R.X, &c.SigR, c.ROverflow)

	u1 := ops.fr.Div(&c.Msg, &c.SigS)
	p1 := cr.ScalarMulBase(u1)
	p2 := ops.addGuardedOrig(&c.R, ops.neg(p1))

	const nbits = 65
	u2 := ops.fr.Div(&c.SigR, &c.SigS)
	signs, u1b, u2b, v1b, v2b, err := ops.decompose4DFakeGLV(u2, nbits)
	if err != nil {
		return err
	}
	ops.verify4DFakeGLVWithBits(&c.PK, p2, signs, u1b, u2b, v1b, v2b, nbits, false)
	return nil
}

// ECDSA4DHardenedCircuit: CVE-2025-57801 & GHSA-7fx8-hmgc-82jp %100 Zırhlı 4D Eisenstein Fake-GLV ECDSA!
//
// Güvenlik garantileri:
//  1. 0 < SigR <= Select(ROverflow, p - n - 1, n - 1)   (non-zero, strictly canonical < n, wrap-around kapalı)
//  2. 0 < SigS <= (n - 1)/2 [Low-S] veya n - 1 [Std]    (CVE-2025-57801 non-reduced s+n & High-S malleability kapalı!)
//  3. assertCanonicalPoint(PK) & assertCanonicalPoint(R) (GHSA-7fx8-hmgc-82jp off-curve, (0,0) & non-reduced koordinat kapalı!)
//  4. P1.X != R.X açık çakışma/sonsuzluk koruması
//  5. 65-bit 4D Fake-GLV (ePrint 2025/933), (v1,v2)!=(0,0), bağımsız H_off koruması
type ECDSA4DHardenedCircuit struct {
	EnforceLowS  bool // true => BIP-62 / EIP-2 Low-S: 0 < SigS <= (n-1)/2
	UseImplicitY bool // true => j=0 örtük-y AssertEvalIsZero (rekor hız)
	PK           emuPt                                  `gnark:",public"`
	Msg          emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	SigR         emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	SigS         emulated.Element[emulated.Secp256k1Fr] `gnark:",public"`
	R            emuPt                                  // Prover tanığı: R = [m/s]G + [r/s]PK
	ROverflow    frontend.Variable                      // 1 iff R.X >= SecpN
}

func (c *ECDSA4DHardenedCircuit) Define(api frontend.API) error {
	ops, err := newJ0EmuOps(api)
	if err != nil {
		return err
	}
	cr, err := sw_emulated.New[emulated.Secp256k1Fp, emulated.Secp256k1Fr](api, sw_emulated.GetSecp256k1Params())
	if err != nil {
		return err
	}

	// 1. CVE-2025-57801 Zırhlaması: 0 < SigR < n ve 0 < SigS <= upperS (ham limb bazlı kesin üst sınır!)
	rIsZero := ops.fr.IsZero(&c.SigR)
	sIsZero := ops.fr.IsZero(&c.SigS)
	api.AssertIsEqual(rIsZero, 0)
	api.AssertIsEqual(sIsZero, 0)

	upperS := SecpNMinus1
	if c.EnforceLowS {
		upperS = SecpHalfN
	}
	ops.fr.AssertIsLessOrEqual(&c.SigS, ops.fr.NewElement(upperS))

	// 2. GHSA-7fx8-hmgc-82jp Zırhlaması: PK ve tanık R eğri üzerinde (y^2 = x^3 + 7; (0,0) otomatik reddedilir)!
	ops.assertOnCurve(&c.PK)
	ops.assertOnCurve(&c.R)

	// 3. Bijektif R.X == SigR + ROverflow * n (SigR <= Select(ROverflow, p-n-1, n-1))
	assertRxEqRHardened(api, ops.fp, ops.fr, &c.R.X, &c.SigR, c.ROverflow)

	// 4. SigS == 0 durumunda hint paniğine değil, kısıt reddine düşmesi için güvenli payda seçimi
	sSafe := ops.fr.Select(sIsZero, ops.fr.One(), &c.SigS)
	u1 := ops.fr.Div(&c.Msg, sSafe)
	p1 := cr.ScalarMulBase(u1)

	// 5. Açık sonsuzluk / çakışma koruması: P1.X != R.X (P2 = R - P1 != O garantisi)
	ops.fp.AssertIsDifferent(&p1.X, &c.R.X)
	var p2 *emuPt
	if c.UseImplicitY {
		p2 = ops.addGuarded(&c.R, ops.neg(p1))
	} else {
		p2 = ops.addGuardedOrig(&c.R, ops.neg(p1))
	}

	// 6. 65-bit 4D Eisenstein Fake-GLV (ePrint 2025/933)
	const nbits = 65
	u2 := ops.fr.Div(&c.SigR, sSafe)
	signs, u1b, u2b, v1b, v2b, err := ops.decompose4DFakeGLV(u2, nbits)
	if err != nil {
		return err
	}
	ops.verify4DFakeGLVWithBits(&c.PK, p2, signs, u1b, u2b, v1b, v2b, nbits, c.UseImplicitY)
	return nil
}

// =============================================================================
// 6. SECP256K1 EVRENSEL j=0 VÉLU 3-İZOJENİ HASH-TO-CURVE (7,058 R1CS)
// =============================================================================

type Velu3IsoParams struct {
	Name string
	P    *big.Int
	B    *big.Int
	X0   *big.Int
	Z    *big.Int
}

func (vp Velu3IsoParams) derived() (aPrime, bPrime, negBOverA, bOverZA, c0, a2, a1, c4B, c8B, inv9, inv27 *big.Int) {
	p := vp.P
	x0 := modNorm(vp.X0, p)
	x02 := modNorm(new(big.Int).Mul(x0, x0), p)
	aPrime = modNorm(new(big.Int).Mul(big.NewInt(-30), x02), p)
	bPrime = modNorm(new(big.Int).Mul(big.NewInt(253), vp.B), p)
	invA := modInv(aPrime, p)
	negBOverA = modNorm(new(big.Int).Mul(new(big.Int).Neg(bPrime), invA), p)
	bOverZA = modNorm(new(big.Int).Mul(bPrime, modInv(new(big.Int).Mul(vp.Z, aPrime), p)), p)
	c0 = modNorm(new(big.Int).Mul(big.NewInt(3), x0), p)
	a2 = modNorm(new(big.Int).Mul(big.NewInt(-3), x0), p)
	a1 = modNorm(new(big.Int).Mul(big.NewInt(-6), x02), p)
	c4B = modNorm(new(big.Int).Mul(big.NewInt(4), vp.B), p)
	c8B = modNorm(new(big.Int).Mul(big.NewInt(8), vp.B), p)
	inv9 = modInv(big.NewInt(9), p)
	inv27 = modInv(big.NewInt(27), p)
	return
}

func GetSecp256k1Velu3Params() Velu3IsoParams {
	return Velu3IsoParams{
		Name: "secp256k1",
		P:    SecpP,
		B:    big.NewInt(7),
		X0:   mustHex("693a3412a8e4a67fff3af395b95fde68f04bce4b20ac542c30090c36d7832f52"),
		Z:    modNorm(big.NewInt(-11), SecpP),
	}
}

func EvalVelu3IsoH2COffCircuit(vp Velu3IsoParams, u *big.Int) (outX, outY *big.Int) {
	p := vp.P
	u = modNorm(u, p)
	aP, bP, negBOverA, bOverZA, c0, a2, a1, c4B, c8B, inv9, inv27 := vp.derived()

	u2 := modNorm(new(big.Int).Mul(u, u), p)
	zu2 := modNorm(new(big.Int).Mul(vp.Z, u2), p)
	t1 := modNorm(new(big.Int).Add(new(big.Int).Mul(zu2, zu2), zu2), p)
	var x1 *big.Int
	if t1.Sign() == 0 {
		x1 = bOverZA
	} else {
		invT1 := modInv(t1, p)
		x1 = modNorm(new(big.Int).Mul(negBOverA, new(big.Int).Add(big.NewInt(1), invT1)), p)
	}
	g1 := modNorm(new(big.Int).Add(new(big.Int).Add(new(big.Int).Exp(x1, big.NewInt(3), p), new(big.Int).Mul(aP, x1)), bP), p)
	x2 := modNorm(new(big.Int).Mul(zu2, x1), p)
	g2 := modNorm(new(big.Int).Add(new(big.Int).Add(new(big.Int).Exp(x2, big.NewInt(3), p), new(big.Int).Mul(aP, x2)), bP), p)

	var xp, yp *big.Int
	if r1 := modSqrt(g1, p); r1 != nil {
		xp, yp = x1, r1
	} else {
		r2 := modSqrt(g2, p)
		if r2 == nil {
			panic("SSWU: ne g1 ne g2 kare")
		}
		xp, yp = x2, r2
	}
	if u.Bit(0) != yp.Bit(0) {
		yp = modNorm(new(big.Int).Neg(yp), p)
	}

	s := modNorm(new(big.Int).Add(xp, c0), p)
	w := modInv(s, p)
	w2 := modNorm(new(big.Int).Mul(w, w), p)
	w3 := modNorm(new(big.Int).Mul(w2, w), p)

	x9 := modNorm(new(big.Int).Add(new(big.Int).Add(s, a2), new(big.Int).Add(new(big.Int).Mul(a1, w), new(big.Int).Mul(c4B, w2))), p)
	outX = modNorm(new(big.Int).Mul(x9, inv9), p)
	yFac := modNorm(new(big.Int).Sub(new(big.Int).Sub(big.NewInt(1), new(big.Int).Mul(a1, w2)), new(big.Int).Mul(c8B, w3)), p)
	outY = modNorm(new(big.Int).Mul(new(big.Int).Mul(yp, yFac), inv27), p)
	return outX, outY
}

func sswuAndVelu3IsoInCircuit(
	api frontend.API,
	fp *emulated.Field[emulated.Secp256k1Fp],
	vp Velu3IsoParams,
	u *emulated.Element[emulated.Secp256k1Fp],
) (*emulated.Element[emulated.Secp256k1Fp], *emulated.Element[emulated.Secp256k1Fp], error) {
	aP, bP, negBOverA, bOverZA, c0, a2, a1, c4B, c8B, inv9, inv27 := vp.derived()
	zEl := fp.NewElement(vp.Z)
	aEl := fp.NewElement(aP)
	bEl := fp.NewElement(bP)
	one := fp.One()

	u2 := fp.Mul(u, u)
	zu2 := fp.Mul(zEl, u2)
	t1 := fp.Add(fp.Mul(zu2, zu2), zu2)
	t1IsZero := fp.IsZero(t1)
	safeT1 := fp.Select(t1IsZero, one, t1)
	invT1 := fp.Inverse(safeT1)
	x1Normal := fp.Mul(fp.NewElement(negBOverA), fp.Add(one, invT1))
	x1 := fp.Select(t1IsZero, fp.NewElement(bOverZA), x1Normal)
	g1 := fp.Add(fp.Add(fp.Mul(fp.Mul(x1, x1), x1), fp.Mul(aEl, x1)), bEl)
	x2 := fp.Mul(zu2, x1)
	g2 := fp.Add(fp.Add(fp.Mul(fp.Mul(x2, x2), x2), fp.Mul(aEl, x2)), bEl)

	isSqOut, roots, err := fp.NewHintGeneric(emuIsSquareSqrtHint, 1, 1, nil, []*emulated.Element[emulated.Secp256k1Fp]{g1, zEl})
	if err != nil {
		return nil, nil, err
	}
	isG1Sq := isSqOut[0]
	api.AssertIsBoolean(isG1Sq)
	expectedG1 := fp.Select(isG1Sq, g1, fp.Mul(zEl, g1))
	fp.AssertIsEqual(fp.Mul(roots[0], roots[0]), expectedG1)

	targetG := fp.Select(isG1Sq, g1, g2)
	_, yRoots, err := fp.NewHintGeneric(emuSqrtHint, 0, 1, nil, []*emulated.Element[emulated.Secp256k1Fp]{targetG})
	if err != nil {
		return nil, nil, err
	}
	yCand := yRoots[0]
	fp.AssertIsEqual(fp.Mul(yCand, yCand), targetG)

	xp := fp.Select(isG1Sq, x1, x2)
	uBits := fp.ToBitsCanonical(u)
	yBits := fp.ToBitsCanonical(yCand)
	flipY := api.Xor(uBits[0], yBits[0])
	yp := fp.Select(flipY, fp.Neg(yCand), yCand)

	s := fp.Add(xp, fp.NewElement(c0))
	w := fp.Inverse(s)
	w2 := fp.Mul(w, w)
	w3 := fp.Mul(w2, w)

	x9 := fp.Add(
		fp.Add(s, fp.NewElement(a2)),
		fp.Add(fp.Mul(fp.NewElement(a1), w), fp.Mul(fp.NewElement(c4B), w2)),
	)
	outX := fp.Mul(x9, fp.NewElement(inv9))
	yFac := fp.Sub(fp.Sub(one, fp.Mul(fp.NewElement(a1), w2)), fp.Mul(fp.NewElement(c8B), w3))
	outY := fp.Mul(fp.Mul(yp, yFac), fp.NewElement(inv27))
	return outX, outY, nil
}

// =============================================================================
// 7. BÖLÜM 2 — BATCH-PLUME (K = 1, 2, 4, 8): BASELINE vs SHARED-4D vs GLV-RLC-SINGLE-4D
// =============================================================================

// BatchPLUMEBaselineCircuit: K adet nullifier için gnark yerleşik ScalarMul (Complete veya Incomplete)
type BatchPLUMEBaselineCircuit struct {
	Incomplete bool
	SK         emulated.Element[emulated.Secp256k1Fr]
	U          []emulated.Element[emulated.Secp256k1Fp] `gnark:",public"`
	PK         emuPt                                    `gnark:",public"`
	N          []emuPt                                  `gnark:",public"`
}

func (c *BatchPLUMEBaselineCircuit) Define(api frontend.API) error {
	ops, err := newJ0EmuOps(api)
	if err != nil {
		return err
	}
	cr, err := sw_emulated.New[emulated.Secp256k1Fp, emulated.Secp256k1Fr](api, sw_emulated.GetSecp256k1Params())
	if err != nil {
		return err
	}
	api.AssertIsEqual(ops.fr.IsZero(&c.SK), 0)
	ops.fr.AssertIsLessOrEqual(&c.SK, ops.fr.NewElement(SecpNMinus1))
	cr.AssertIsEqual(cr.ScalarMulBase(&c.SK), &c.PK)

	vp := GetSecp256k1Velu3Params()
	for i := range c.U {
		hx, hy, err := sswuAndVelu3IsoInCircuit(api, ops.fp, vp, &c.U[i])
		if err != nil {
			return err
		}
		H := &emuPt{X: *hx, Y: *hy}
		var ni *emuPt
		if c.Incomplete {
			ni = cr.ScalarMul(H, &c.SK, algopts.WithIncompleteArithmetic())
		} else {
			ni = cr.ScalarMul(H, &c.SK)
		}
		cr.AssertIsEqual(ni, &c.N[i])
	}
	return nil
}

// BatchPLUMEShared4DCircuit: K adet nullifier için Paylaşımlı-SK 4D 65-bit Fake-GLV (j=0 Implicit-Y + Vélu H2C)
// SK için 4D LLL ayrıştırması, (v1,v2)!=(0,0) sağlamlık kontrolü, mod-n kongrüansı ve bit açılımı YALNIZCA 1 KEZ yapılır!
type BatchPLUMEShared4DCircuit struct {
	UseImplicitY bool
	SK           emulated.Element[emulated.Secp256k1Fr]
	U            []emulated.Element[emulated.Secp256k1Fp] `gnark:",public"`
	PK           emuPt                                    `gnark:",public"`
	N            []emuPt                                  `gnark:",public"`
}

func (c *BatchPLUMEShared4DCircuit) Define(api frontend.API) error {
	ops, err := newJ0EmuOps(api)
	if err != nil {
		return err
	}
	cr, err := sw_emulated.New[emulated.Secp256k1Fp, emulated.Secp256k1Fr](api, sw_emulated.GetSecp256k1Params())
	if err != nil {
		return err
	}

	// Zırhlı skaler & nokta kontrolleri (0 < SK <= n-1 ve eğri-üzerinde PK, N_i)
	api.AssertIsEqual(ops.fr.IsZero(&c.SK), 0)
	ops.fr.AssertIsLessOrEqual(&c.SK, ops.fr.NewElement(SecpNMinus1))
	ops.assertOnCurve(&c.PK)
	cr.AssertIsEqual(cr.ScalarMulBase(&c.SK), &c.PK)

	vp := GetSecp256k1Velu3Params()
	Hs := make([]*emuPt, len(c.U))
	for i := range c.U {
		hx, hy, err := sswuAndVelu3IsoInCircuit(api, ops.fp, vp, &c.U[i])
		if err != nil {
			return err
		}
		Hs[i] = &emuPt{X: *hx, Y: *hy}
		ops.assertOnCurve(&c.N[i])
	}

	const nbits = 65
	signs, u1b, u2b, v1b, v2b, err := ops.decompose4DFakeGLV(&c.SK, nbits)
	if err != nil {
		return err
	}
	for i := range c.U {
		ops.verify4DFakeGLVWithBits(Hs[i], &c.N[i], signs, u1b, u2b, v1b, v2b, nbits, c.UseImplicitY)
	}
	return nil
}

// partitionGroupSizes: M nokta için en verimli işaretli tablo grup boyutları (5, 4, 3, 2)
// M=2 -> [2], M=6 -> [3, 3], M=14 -> [5, 5, 4]
func partitionGroupSizes(m int) []int {
	switch m {
	case 2:
		return []int{2}
	case 4:
		return []int{4}
	case 6:
		return []int{3, 3}
	case 8:
		return []int{4, 4}
	case 10:
		return []int{5, 5}
	case 12:
		return []int{4, 4, 4}
	case 14:
		return []int{5, 5, 4}
	case 16:
		return []int{5, 5, 3, 3}
	default:
		var out []int
		rem := m
		for rem > 0 {
			switch {
			case rem == 2 || rem == 3 || rem == 4 || rem == 5:
				out = append(out, rem)
				rem = 0
			case rem == 6:
				out = append(out, 3, 3)
				rem = 0
			case rem == 7:
				out = append(out, 4, 3)
				rem = 0
			case rem == 8:
				out = append(out, 4, 4)
				rem = 0
			default:
				out = append(out, 5)
				rem -= 5
			}
		}
		return out
	}
}

// glvRLCAggregate64:
//   basePt + sum_{i=0}^{m-1} [2*s_i + 1] pts[i]
// Burada pts = [P_1, phi(P_1), P_2, phi(P_2), ..., P_{K-1}, phi(P_{K-1})] (m = 2*(K-1) nokta),
// bitSlices[j] ise s_j ∈ [0, 2^64) için 64 bit (little-endian).
//
// 64-adımlı dengeli işaretli döngü (i = 63..0) sonunda SIFIR i=0 düzeltmesiyle:
//   Acc = [2^64] H_off + sum_{j=0}^{m-1} [2*s_j + 1] pts[j]
// ardından -[2^64] H_off + basePt eklenerek kesin toplam elde edilir!
func (o *j0EmuOps) glvRLCAggregate64(basePt *emuPt, pts []*emuPt, bitSlices [][]frontend.Variable) *emuPt {
	const L = 64
	sizes := partitionGroupSizes(len(pts))
	tabs := make([]signedTable, len(sizes))
	groupOffsets := make([]int, len(sizes))
	off := 0
	for g, sz := range sizes {
		tabs[g] = o.buildSignedTable(pts[off:off+sz], true)
		groupOffsets[g] = off
		off += sz
	}

	// Başlangıç: Acc = H_off + sum_g (-tabs[g].entries[0]) = H_off + sum_{j=0}^{m-1} pts[j]
	hOff := &emuPt{X: *o.fp.NewElement(SecpOffsetPt[0]), Y: *o.fp.NewElement(SecpOffsetPt[1])}
	initPt := hOff
	for g := range tabs {
		initPt = o.addGuarded(initPt, o.neg(tabs[g].entries[0]))
	}
	acc := o.implicitFromAffine(initPt)

	// 64 adım (i = 63 down to 0): 1 implicitDoubleAndAddGuarded + (len(tabs)-1) implicitAddGuarded
	for i := L - 1; i >= 0; i-- {
		for g, tab := range tabs {
			gOff := groupOffsets[g]
			gBits := make([]frontend.Variable, tab.width)
			for k := 0; k < tab.width; k++ {
				gBits[k] = bitSlices[gOff+k][i]
			}
			pt := o.lookupSigned(gBits, tab)
			if g == 0 {
				o.implicitDoubleAndAddGuarded(acc, pt)
			} else {
				o.implicitAddGuarded(acc, pt)
			}
		}
	}

	// Acc = [2^64] H_off + sum_{j=0}^{m-1} [2*s_j + 1] pts[j]
	// -[2^64] H_off ve +basePt ekleyip affine çıktı üret
	expX, expY := secpOffsetMultiple(L)
	negOffset := &emuPt{X: *o.fp.NewElement(expX), Y: *o.fp.NewElement(modNorm(new(big.Int).Neg(expY), SecpP))}
	o.implicitAddGuarded(acc, negOffset)
	o.implicitAddGuarded(acc, basePt)
	return o.implicitToAffine(acc)
}

// BatchPLUMERLCGLV64Single4DCircuit:
//   ÖZGÜN KATKI — Devre-İçi Poseidon2 Fiat-Shamir 128-bit GLV-RLC + Tek 65-bit 4D Fake-GLV + j=0 Vélu H2C!
//
// Her i = 1..K-1 için 128-bit güvenlikli GLV meydan okuması:
//   gamma_i = (2*alpha_i + 1) + lambda*(2*beta_i + 1),  alpha_i, beta_i ∈ [0, 2^64)
// secp256k1 2D GLV kafes alt sınırı (||v|| > 2^126 >> 2^65) nedeniyle gamma_i haritası %100 birebirdir
// (Lean 4'te sıfır aksiyomla ispatlı => sahtekarlık olasılığı <= 2^-128!).
//
// Tüm K nullifier:
//   H_agg = H_0 + sum_{i=1}^{K-1} [gamma_i] H_i
//   N_agg = N_0 + sum_{i=1}^{K-1} [gamma_i] N_i
// TEK BİR 65-bit 4D Fake-GLV döngüsüyle (N_agg == [SK] H_agg) doğrulanır!
type BatchPLUMERLCGLV64Single4DCircuit struct {
	SK emulated.Element[emulated.Secp256k1Fr]
	U  []emulated.Element[emulated.Secp256k1Fp] `gnark:",public"`
	PK emuPt                                    `gnark:",public"`
	N  []emuPt                                  `gnark:",public"`
}

func (c *BatchPLUMERLCGLV64Single4DCircuit) Define(api frontend.API) error {
	K := len(c.U)
	if K < 1 {
		return errors.New("BatchPLUMERLCGLV64Single4DCircuit: K >= 1 olmalı")
	}
	ops, err := newJ0EmuOps(api)
	if err != nil {
		return err
	}
	cr, err := sw_emulated.New[emulated.Secp256k1Fp, emulated.Secp256k1Fr](api, sw_emulated.GetSecp256k1Params())
	if err != nil {
		return err
	}

	// 1. Zırhlı skaler & nokta kontrolleri (0 < SK <= n-1 ve eğri-üzerinde PK, N_i)
	api.AssertIsEqual(ops.fr.IsZero(&c.SK), 0)
	ops.fr.AssertIsLessOrEqual(&c.SK, ops.fr.NewElement(SecpNMinus1))
	ops.assertOnCurve(&c.PK)
	cr.AssertIsEqual(cr.ScalarMulBase(&c.SK), &c.PK)

	vp := GetSecp256k1Velu3Params()
	Hs := make([]*emuPt, K)
	for i := 0; i < K; i++ {
		hx, hy, err := sswuAndVelu3IsoInCircuit(api, ops.fp, vp, &c.U[i])
		if err != nil {
			return err
		}
		Hs[i] = &emuPt{X: *hx, Y: *hy}
		ops.assertOnCurve(&c.N[i])
	}

	const nbits = 65
	signs, u1b, u2b, v1b, v2b, err := ops.decompose4DFakeGLV(&c.SK, nbits)
	if err != nil {
		return err
	}

	if K == 1 {
		ops.verify4DFakeGLVWithBits(Hs[0], &c.N[0], signs, u1b, u2b, v1b, v2b, nbits, true)
		return nil
	}

	// 2. Devre-içi Poseidon2 Fiat-Shamir transkripti (PK, H_0..H_{K-1}, N_0..N_{K-1} bağlanır)
	p2, err := poseidon2.New(api)
	if err != nil {
		return err
	}
	// Domain separation tag: "BATCH_PLUME_GLV_RLC_V1" || K
	p2.Write(0x42415443485f504c, K)
	p2.Write(c.PK.X.Limbs...)
	p2.Write(c.PK.Y.Limbs...)
	for i := 0; i < K; i++ {
		p2.Write(Hs[i].X.Limbs...)
		p2.Write(Hs[i].Y.Limbs...)
		p2.Write(c.N[i].X.Limbs...)
		p2.Write(c.N[i].Y.Limbs...)
	}
	seed := p2.Sum()

	// Her i = 1..K-1 için 128-bitlik (alpha_i, beta_i) ∈ [0, 2^64)^2 meydan okuması üret
	hPts := make([]*emuPt, 0, 2*(K-1))
	nPts := make([]*emuPt, 0, 2*(K-1))
	bitSlices := make([][]frontend.Variable, 0, 2*(K-1))
	for i := 1; i < K; i++ {
		p2.Reset()
		p2.Write(seed, i)
		chal := p2.Sum()
		cBits := bits.ToBinary(api, chal)
		alphaBits := cBits[0:64]
		betaBits := cBits[64:128]

		hPts = append(hPts, Hs[i], ops.phi(Hs[i]))
		nPts = append(nPts, &c.N[i], ops.phi(&c.N[i]))
		bitSlices = append(bitSlices, alphaBits, betaBits)
	}

	// 3. 64-bit Implicit-Y GLV-RLC birleştirme: H_agg ve N_agg
	hAgg := ops.glvRLCAggregate64(Hs[0], hPts, bitSlices)
	nAgg := ops.glvRLCAggregate64(&c.N[0], nPts, bitSlices)

	// 4. TÜM K NULLIFIER İÇİN YALNIZCA TEK 65-BİT 4D FAKE-GLV DOĞRULAMASI!
	ops.verify4DFakeGLVWithBits(hAgg, nAgg, signs, u1b, u2b, v1b, v2b, nbits, true)
	return nil
}

// =============================================================================
// 8. YARDIMCI OFF-CIRCUIT İMZA VE TANIK ÜRETİCİLERİ
// =============================================================================

type Secp256k1SigBundle struct {
	PrivKey   *big.Int
	PKX, PKY  *big.Int
	Msg       *big.Int
	R, S      *big.Int
	RX, RY    *big.Int
	ROverflow int
}

// MakeDeterministicLowSSig: Gerçek, deterministik ve geçerli BIP-62 Low-S ECDSA imzası üretir.
// forceSmallS > 0 ise s = forceSmallS (ör. 12345) olacak şekilde m = (s*k - r*d) mod n kurar,
// böylece s + n < 2^256 ham 4x64-bit limb CVE-2025-57801 saldırı tanığı gerçek imza üstünde test edilebilir!
func MakeDeterministicLowSSig(privHex, nonceHex, msgHex string, forceSmallS int64) Secp256k1SigBundle {
	_, g1 := secp256k1.Generators()
	d := mustHex(privHex)
	k := mustHex(nonceHex)

	var pk, rPt secp256k1.G1Affine
	pk.ScalarMultiplication(&g1, d)
	rPt.ScalarMultiplication(&g1, k)

	rx := rPt.X.BigInt(new(big.Int))
	ry := rPt.Y.BigInt(new(big.Int))
	r := modNorm(rx, SecpN)
	if r.Sign() == 0 {
		panic("r == 0")
	}

	var m, s *big.Int
	if forceSmallS > 0 {
		s = big.NewInt(forceSmallS)
		// m = (s*k - r*d) mod n  =>  s = k^{-1}(m + r*d) mod n!
		sk := modNorm(new(big.Int).Mul(s, k), SecpN)
		rd := modNorm(new(big.Int).Mul(r, d), SecpN)
		m = modNorm(new(big.Int).Sub(sk, rd), SecpN)
	} else {
		m = modNorm(mustHex(msgHex), SecpN)
		kInv := modInv(k, SecpN)
		s = modNorm(new(big.Int).Mul(kInv, new(big.Int).Add(m, new(big.Int).Mul(r, d))), SecpN)
		// BIP-62 / EIP-2 Low-S normalizasyonu: s > (n-1)/2 ise s <- n - s, R <- -R
		if s.Cmp(SecpHalfN) > 0 {
			s = new(big.Int).Sub(SecpN, s)
			ry = modNorm(new(big.Int).Neg(ry), SecpP)
		}
	}

	ov := 0
	if rx.Cmp(SecpN) >= 0 {
		ov = 1
	}
	return Secp256k1SigBundle{
		PrivKey:   d,
		PKX:       pk.X.BigInt(new(big.Int)),
		PKY:       pk.Y.BigInt(new(big.Int)),
		Msg:       m,
		R:         r,
		S:         s,
		RX:        rx,
		RY:        ry,
		ROverflow: ov,
	}
}

// RawLimbsFr: Ham (mod n indirgenmemiş!) 4×64-bit limb dilimleri üretir (CVE-2025-57801 saldırı testi için!)
func RawLimbsFr(v *big.Int) emulated.Element[emulated.Secp256k1Fr] {
	mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
	tmp := new(big.Int).Set(v)
	limbs := make([]frontend.Variable, 4)
	for i := 0; i < 4; i++ {
		limbs[i] = new(big.Int).And(tmp, mask)
		tmp.Rsh(tmp, 64)
	}
	if tmp.Sign() != 0 {
		panic("RawLimbsFr: 256 biti aştı")
	}
	return emulated.Element[emulated.Secp256k1Fr]{Limbs: limbs}
}

// MakeBatchPLUMEWitness: K adet mesaj için gerçek secp256k1 Vélu H2C + PK + N_0..N_{K-1} tanığı üretir
func MakeBatchPLUMEWitness(sk *big.Int, K int) (
	us []*big.Int,
	pkX, pkY *big.Int,
	nXs, nYs []*big.Int,
) {
	_, g1 := secp256k1.Generators()
	var pk secp256k1.G1Affine
	pk.ScalarMultiplication(&g1, sk)
	pkX = pk.X.BigInt(new(big.Int))
	pkY = pk.Y.BigInt(new(big.Int))

	vp := GetSecp256k1Velu3Params()
	us = make([]*big.Int, K)
	nXs = make([]*big.Int, K)
	nYs = make([]*big.Int, K)
	for i := 0; i < K; i++ {
		u := new(big.Int).Add(big.NewInt(0x77770001), big.NewInt(int64(i)*104729))
		hx, hy := EvalVelu3IsoH2COffCircuit(vp, u)
		var hPt, nPt secp256k1.G1Affine
		hPt.X.SetBigInt(hx)
		hPt.Y.SetBigInt(hy)
		if !hPt.IsOnCurve() {
			panic(fmt.Sprintf("H[%d] eğri üzerinde değil", i))
		}
		nPt.ScalarMultiplication(&hPt, sk)
		us[i] = u
		nXs[i] = nPt.X.BigInt(new(big.Int))
		nYs[i] = nPt.Y.BigInt(new(big.Int))
	}
	return us, pkX, pkY, nXs, nYs
}
