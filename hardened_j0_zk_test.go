package hardenedj0zk

import (
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/consensys/gnark-crypto/ecc"
	"github.com/consensys/gnark/backend/groth16"
	"github.com/consensys/gnark/backend/plonk"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/frontend/cs/r1cs"
	"github.com/consensys/gnark/frontend/cs/scs"
	"github.com/consensys/gnark/std/math/emulated"
	"github.com/consensys/gnark/std/signature/ecdsa"
	"github.com/consensys/gnark/test/unsafekzg"
)

// =============================================================================
// METRIC STRUCTURES (data/metrics.json)
// =============================================================================

type BackendResult struct {
	Constraints int     `json:"constraints"`
	PublicVars  int     `json:"public_vars"`
	SecretVars  int     `json:"secret_vars"`
	CompileMs   float64 `json:"compile_ms"`
	SetupMs     float64 `json:"setup_ms"`
	ProveMs     float64 `json:"prove_ms"`
	VerifyMs    float64 `json:"verify_ms"`
	Verified    bool    `json:"verified"`
}

type ECDSABenchEntry struct {
	Name  string        `json:"name"`
	Mode  string        `json:"mode"`
	Notes string        `json:"notes"`
	R1CS  BackendResult `json:"r1cs_groth16"`
	PLONK BackendResult `json:"scs_plonk"`
}

type HardeningOverhead struct {
	UnhardenedR1CS        int     `json:"unhardened_r1cs"`
	HardenedStdR1CS       int     `json:"hardened_std_r1cs"`
	HardenedLowSR1CS      int     `json:"hardened_low_s_r1cs"`
	HardenedImplicitR1CS  int     `json:"hardened_low_s_implicit_y_r1cs"`
	DeltaStdR1CS          int     `json:"delta_std_r1cs"`
	DeltaStdR1CSPct       float64 `json:"delta_std_r1cs_pct"`
	DeltaLowSR1CS         int     `json:"delta_low_s_r1cs"`
	DeltaLowSR1CSPct      float64 `json:"delta_low_s_r1cs_pct"`
	UnhardenedPLONK       int     `json:"unhardened_plonk"`
	HardenedStdPLONK      int     `json:"hardened_std_plonk"`
	HardenedLowSPLONK     int     `json:"hardened_low_s_plonk"`
	HardenedImplicitPLONK int     `json:"hardened_low_s_implicit_y_plonk"`
	DeltaStdPLONK         int     `json:"delta_std_plonk"`
	DeltaStdPLONKPct      float64 `json:"delta_std_plonk_pct"`
	DeltaLowSPLONK        int     `json:"delta_low_s_plonk"`
	DeltaLowSPLONKPct     float64 `json:"delta_low_s_plonk_pct"`
}

type SoundnessCaseResult struct {
	ID            int    `json:"id"`
	Name          string `json:"name"`
	Advisory      string `json:"advisory"`
	RejectedR1CS  bool   `json:"rejected_r1cs"`
	RejectedPLONK bool   `json:"rejected_plonk"`
	Passed        bool   `json:"passed"`
	Details       string `json:"details"`
}

type BatchPLUMEEntry struct {
	K                    int           `json:"k"`
	Variant              string        `json:"variant"`
	SoundnessModel       string        `json:"soundness_model"`
	Notes                string        `json:"notes"`
	R1CS                 BackendResult `json:"r1cs_groth16"`
	PLONK                BackendResult `json:"scs_plonk"`
	R1CSPerNullifier     float64       `json:"r1cs_per_nullifier"`
	PLONKPerNullifier    float64       `json:"plonk_per_nullifier"`
	R1CSVBaselinePct     float64       `json:"r1cs_vs_baseline_complete_pct"`
	PLONKVsBaselinePct   float64       `json:"plonk_vs_baseline_complete_pct"`
	R1CSVsIncompletePct  float64       `json:"r1cs_vs_baseline_incomplete_pct"`
	PLONKVsIncompletePct float64       `json:"plonk_vs_baseline_incomplete_pct"`
}

type MetricsReport struct {
	TimestampUTC            string                `json:"timestamp_utc"`
	GnarkVersion            string                `json:"gnark_version"`
	HostCurve               string                `json:"host_curve"`
	PriorArtCitation        string                `json:"prior_art_citation"`
	CVE202557801BypassOnOld bool                  `json:"cve_2025_57801_bypass_confirmed_on_unhardened"`
	HardeningOverhead       HardeningOverhead     `json:"hardening_overhead"`
	ECDSABenchmarks         []ECDSABenchEntry     `json:"ecdsa_benchmarks"`
	SoundnessPassed         int                   `json:"soundness_passed"`
	SoundnessTotal          int                   `json:"soundness_total"`
	SoundnessCases          []SoundnessCaseResult `json:"soundness_cases"`
	BatchPLUMEBenchmarks    []BatchPLUMEEntry     `json:"batch_plume_benchmarks"`
}

func round2(v float64) float64 { return math.Round(v*100) / 100 }

func runBothBackends(t *testing.T, name string, circuit frontend.Circuit, assignment frontend.Circuit, provePLONK bool) (BackendResult, BackendResult) {
	t.Helper()

	// 1. Groth16 (R1CS)
	t0 := time.Now()
	ccsR1CS, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, circuit)
	if err != nil {
		t.Fatalf("[%s] R1CS Compile error: %v", name, err)
	}
	compileR1CS := float64(time.Since(t0).Microseconds()) / 1000.0

	fullWit, err := frontend.NewWitness(assignment, ecc.BN254.ScalarField())
	if err != nil {
		t.Fatalf("[%s] NewWitness error: %v", name, err)
	}
	pubWit, err := fullWit.Public()
	if err != nil {
		t.Fatalf("[%s] Public witness error: %v", name, err)
	}

	t1 := time.Now()
	pkG, vkG, err := groth16.Setup(ccsR1CS)
	if err != nil {
		t.Fatalf("[%s] Groth16 Setup error: %v", name, err)
	}
	setupG := float64(time.Since(t1).Microseconds()) / 1000.0

	t2 := time.Now()
	proofG, err := groth16.Prove(ccsR1CS, pkG, fullWit)
	if err != nil {
		t.Fatalf("[%s] Groth16 Prove error: %v", name, err)
	}
	proveG := float64(time.Since(t2).Microseconds()) / 1000.0

	t3 := time.Now()
	if err := groth16.Verify(proofG, vkG, pubWit); err != nil {
		t.Fatalf("[%s] Groth16 Verify error: %v", name, err)
	}
	verifyG := float64(time.Since(t3).Microseconds()) / 1000.0

	r1csRes := BackendResult{
		Constraints: ccsR1CS.GetNbConstraints(),
		PublicVars:  ccsR1CS.GetNbPublicVariables(),
		SecretVars:  ccsR1CS.GetNbSecretVariables(),
		CompileMs:   round2(compileR1CS),
		SetupMs:     round2(setupG),
		ProveMs:     round2(proveG),
		VerifyMs:    round2(verifyG),
		Verified:    true,
	}

	// 2. PLONK (SCS)
	tp0 := time.Now()
	ccsSCS, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, circuit)
	if err != nil {
		t.Fatalf("[%s] SCS Compile error: %v", name, err)
	}
	compileSCS := float64(time.Since(tp0).Microseconds()) / 1000.0

	scsRes := BackendResult{
		Constraints: ccsSCS.GetNbConstraints(),
		PublicVars:  ccsSCS.GetNbPublicVariables(),
		SecretVars:  ccsSCS.GetNbSecretVariables(),
		CompileMs:   round2(compileSCS),
	}

	if provePLONK {
		srs, srsLag, err := unsafekzg.NewSRS(ccsSCS, unsafekzg.WithFSCache())
		if err != nil {
			t.Fatalf("[%s] PLONK NewSRS error: %v", name, err)
		}
		tp1 := time.Now()
		pkP, vkP, err := plonk.Setup(ccsSCS, srs, srsLag)
		if err != nil {
			t.Fatalf("[%s] PLONK Setup error: %v", name, err)
		}
		setupP := float64(time.Since(tp1).Microseconds()) / 1000.0

		tp2 := time.Now()
		proofP, err := plonk.Prove(ccsSCS, pkP, fullWit)
		if err != nil {
			t.Fatalf("[%s] PLONK Prove error: %v", name, err)
		}
		proveP := float64(time.Since(tp2).Microseconds()) / 1000.0

		tp3 := time.Now()
		if err := plonk.Verify(proofP, vkP, pubWit); err != nil {
			t.Fatalf("[%s] PLONK Verify error: %v", name, err)
		}
		verifyP := float64(time.Since(tp3).Microseconds()) / 1000.0

		scsRes.SetupMs = round2(setupP)
		scsRes.ProveMs = round2(proveP)
		scsRes.VerifyMs = round2(verifyP)
		scsRes.Verified = true
	}

	t.Logf("%-42s | R1CS=%7d (Prove %7.1fms, Ver %4.2fms) | PLONK=%7d (Prove %8.1fms, Ver %4.2fms)",
		name, r1csRes.Constraints, r1csRes.ProveMs, r1csRes.VerifyMs,
		scsRes.Constraints, scsRes.ProveMs, scsRes.VerifyMs)
	return r1csRes, scsRes
}

func makeECDSAAssignment(b Secp256k1SigBundle, enforceLowS, useImplicitY bool) *ECDSA4DHardenedCircuit {
	return &ECDSA4DHardenedCircuit{
		EnforceLowS:  enforceLowS,
		UseImplicitY: useImplicitY,
		PK:           emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](b.PKX), Y: emulated.ValueOf[emulated.Secp256k1Fp](b.PKY)},
		Msg:          emulated.ValueOf[emulated.Secp256k1Fr](b.Msg),
		SigR:         emulated.ValueOf[emulated.Secp256k1Fr](b.R),
		SigS:         emulated.ValueOf[emulated.Secp256k1Fr](b.S),
		R:            emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](b.RX), Y: emulated.ValueOf[emulated.Secp256k1Fp](b.RY)},
		ROverflow:    b.ROverflow,
	}
}

func makeBatchPLUMESkeleton(K int) ([]emulated.Element[emulated.Secp256k1Fp], []emuPt) {
	return make([]emulated.Element[emulated.Secp256k1Fp], K), make([]emuPt, K)
}

func makeBatchPLUMEValues(sk *big.Int, K int) (
	emulated.Element[emulated.Secp256k1Fr],
	[]emulated.Element[emulated.Secp256k1Fp],
	emuPt,
	[]emuPt,
) {
	us, pkX, pkY, nXs, nYs := MakeBatchPLUMEWitness(sk, K)
	uEls := make([]emulated.Element[emulated.Secp256k1Fp], K)
	nPts := make([]emuPt, K)
	for i := 0; i < K; i++ {
		uEls[i] = emulated.ValueOf[emulated.Secp256k1Fp](us[i])
		nPts[i] = emuPt{
			X: emulated.ValueOf[emulated.Secp256k1Fp](nXs[i]),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](nYs[i]),
		}
	}
	pk := emuPt{
		X: emulated.ValueOf[emulated.Secp256k1Fp](pkX),
		Y: emulated.ValueOf[emulated.Secp256k1Fp](pkY),
	}
	return emulated.ValueOf[emulated.Secp256k1Fr](sk), uEls, pk, nPts
}

// =============================================================================
// FAST CI / VERIFICATION TESTS: CVE-2025-57801 PoC & 8/8 ADVERSARIAL SOUNDNESS
// =============================================================================

func TestCVE202557801BypassAndHardening(t *testing.T) {
	sigSmall := MakeDeterministicLowSSig(
		"1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d5e6f708192a3b4c5d6e7f809",
		"23456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef01",
		"",
		12345,
	)

	// 1. Live PoC: unhardened circuit accepts raw non-reduced SigS = s + n (CVE-2025-57801)
	ccsOld, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, &ECDSA4DUnhardenedCircuit{})
	if err != nil {
		t.Fatalf("unhardened compile error: %v", err)
	}
	sPlusN := new(big.Int).Add(sigSmall.S, SecpN)
	badOldAssign := &ECDSA4DUnhardenedCircuit{
		PK:        emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.PKX), Y: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.PKY)},
		Msg:       emulated.ValueOf[emulated.Secp256k1Fr](sigSmall.Msg),
		SigR:      emulated.ValueOf[emulated.Secp256k1Fr](sigSmall.R),
		SigS:      RawLimbsFr(sPlusN),
		R:         emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.RX), Y: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.RY)},
		ROverflow: sigSmall.ROverflow,
	}
	wOld, err := frontend.NewWitness(badOldAssign, ecc.BN254.ScalarField())
	if err != nil {
		t.Fatalf("PoC witness error: %v", err)
	}
	if err := ccsOld.IsSolved(wOld); err != nil {
		t.Fatalf("expected CVE-2025-57801 PoC to pass on unhardened circuit, got error: %v", err)
	}
	t.Logf("[PoC CONFIRMED] Unhardened circuit (%d R1CS) ACCEPTED raw non-reduced SigS = s + n", ccsOld.GetNbConstraints())

	// 2. Hardened Low-S Implicit-Y circuit: verify record constraint counts & valid satisfaction
	hardCircuit := &ECDSA4DHardenedCircuit{EnforceLowS: true, UseImplicitY: true}
	ccsHardR1CS, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, hardCircuit)
	if err != nil {
		t.Fatalf("hardened R1CS compile error: %v", err)
	}
	ccsHardSCS, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, hardCircuit)
	if err != nil {
		t.Fatalf("hardened SCS compile error: %v", err)
	}
	t.Logf("[HARDENED] ECDSA_4D_Hardened_LowS_ImplicitY: R1CS=%d, PLONK(SCS)=%d",
		ccsHardR1CS.GetNbConstraints(), ccsHardSCS.GetNbConstraints())

	if ccsHardR1CS.GetNbConstraints() != 101429 {
		t.Errorf("unexpected R1CS constraint count: got %d, want 101429", ccsHardR1CS.GetNbConstraints())
	}
	if ccsHardSCS.GetNbConstraints() != 396564 {
		t.Errorf("unexpected PLONK SCS constraint count: got %d, want 396564", ccsHardSCS.GetNbConstraints())
	}

	// Valid witness MUST satisfy both R1CS and PLONK SCS
	wGood, err := frontend.NewWitness(makeECDSAAssignment(sigSmall, true, true), ecc.BN254.ScalarField())
	if err != nil {
		t.Fatalf("valid witness error: %v", err)
	}
	if err := ccsHardR1CS.IsSolved(wGood); err != nil {
		t.Fatalf("valid Low-S witness failed on hardened R1CS: %v", err)
	}
	if err := ccsHardSCS.IsSolved(wGood); err != nil {
		t.Fatalf("valid Low-S witness failed on hardened PLONK SCS: %v", err)
	}

	// Non-reduced SigS = s + n MUST be rejected on both R1CS and PLONK SCS
	badNew := makeECDSAAssignment(sigSmall, true, true)
	badNew.SigS = RawLimbsFr(sPlusN)
	wBadNew, err := frontend.NewWitness(badNew, ecc.BN254.ScalarField())
	if err != nil {
		t.Fatalf("non-reduced witness error: %v", err)
	}
	if ccsHardR1CS.IsSolved(wBadNew) == nil || ccsHardSCS.IsSolved(wBadNew) == nil {
		t.Fatalf("hardened circuit failed to reject CVE-2025-57801 non-reduced SigS = s + n")
	}
	t.Logf("[HARDENED PASS] ECDSA_4D_Hardened_LowS_ImplicitY accepted valid Low-S signature and REJECTED s+n in R1CS & PLONK")
}

func TestAdversarialSoundnessSuite(t *testing.T) {
	sigSmall := MakeDeterministicLowSSig(
		"1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d5e6f708192a3b4c5d6e7f809",
		"23456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef01",
		"",
		12345,
	)

	hardCircuit := &ECDSA4DHardenedCircuit{EnforceLowS: true, UseImplicitY: true}
	ccsHardR1CS, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, hardCircuit)
	if err != nil {
		t.Fatalf("Hardened R1CS compile: %v", err)
	}
	ccsHardSCS, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, hardCircuit)
	if err != nil {
		t.Fatalf("Hardened SCS compile: %v", err)
	}

	assertRejected := func(id int, name string, assign *ECDSA4DHardenedCircuit) {
		t.Helper()
		w, err := frontend.NewWitness(assign, ecc.BN254.ScalarField())
		if err != nil {
			t.Fatalf("[%s] witness creation error: %v", name, err)
		}
		errR := ccsHardR1CS.IsSolved(w)
		errS := ccsHardSCS.IsSolved(w)
		if errR == nil || errS == nil {
			t.Fatalf("SOUNDNESS FAILURE [%s]: R1CS_err=%v, SCS_err=%v", name, errR, errS)
		}
		t.Logf("[SOUNDNESS %d/8 PASS] %-44s | R1CS: REJECTED | PLONK: REJECTED", id, name)
	}

	// Case 1: SigS = 0
	{
		a := makeECDSAAssignment(sigSmall, true, true)
		a.SigS = emulated.ValueOf[emulated.Secp256k1Fr](0)
		assertRejected(1, "SigS_Zero_Rejected", a)
	}

	// Case 2: SigR = 0
	{
		a := makeECDSAAssignment(sigSmall, true, true)
		a.SigR = emulated.ValueOf[emulated.Secp256k1Fr](0)
		assertRejected(2, "SigR_Zero_Rejected", a)
	}

	// Case 3: CVE-2025-57801 non-reduced SigS = s + n AND High-S malleability (r, n - s, -R)
	{
		a1 := makeECDSAAssignment(sigSmall, true, true)
		a1.SigS = RawLimbsFr(new(big.Int).Add(sigSmall.S, SecpN))
		w1, _ := frontend.NewWitness(a1, ecc.BN254.ScalarField())

		a2 := makeECDSAAssignment(sigSmall, true, true)
		a2.SigS = emulated.ValueOf[emulated.Secp256k1Fr](new(big.Int).Sub(SecpN, sigSmall.S))
		a2.R = emuPt{
			X: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.RX),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](modNorm(new(big.Int).Neg(sigSmall.RY), SecpP)),
		}
		w2, _ := frontend.NewWitness(a2, ecc.BN254.ScalarField())

		if ccsHardR1CS.IsSolved(w1) == nil || ccsHardSCS.IsSolved(w1) == nil ||
			ccsHardR1CS.IsSolved(w2) == nil || ccsHardSCS.IsSolved(w2) == nil {
			t.Fatalf("SOUNDNESS FAILURE [Case 3: s+n & High-S]")
		}
		t.Logf("[SOUNDNESS 3/8 PASS] %-44s | R1CS: REJECTED (s+n & High-S) | PLONK: REJECTED", "CVE_2025_57801_NonReduced_And_HighS_Rejected")
	}

	// Case 4: GHSA-7fx8-hmgc-82jp off-curve hinted R
	{
		a := makeECDSAAssignment(sigSmall, true, true)
		a.R = emuPt{
			X: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.RX),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](modNorm(new(big.Int).Add(sigSmall.RY, big.NewInt(1)), SecpP)),
		}
		assertRejected(4, "GHSA_7fx8_OffCurve_Hinted_R_Rejected", a)
	}

	// Case 5: GHSA-7fx8-hmgc-82jp off-curve PK AND infinity PK = (0, 0)
	{
		a1 := makeECDSAAssignment(sigSmall, true, true)
		a1.PK = emuPt{
			X: emulated.ValueOf[emulated.Secp256k1Fp](sigSmall.PKX),
			Y: emulated.ValueOf[emulated.Secp256k1Fp](modNorm(new(big.Int).Add(sigSmall.PKY, big.NewInt(1)), SecpP)),
		}
		w1, _ := frontend.NewWitness(a1, ecc.BN254.ScalarField())

		a2 := makeECDSAAssignment(sigSmall, true, true)
		a2.PK = emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](0), Y: emulated.ValueOf[emulated.Secp256k1Fp](0)}
		w2, _ := frontend.NewWitness(a2, ecc.BN254.ScalarField())

		if ccsHardR1CS.IsSolved(w1) == nil || ccsHardSCS.IsSolved(w1) == nil ||
			ccsHardR1CS.IsSolved(w2) == nil || ccsHardSCS.IsSolved(w2) == nil {
			t.Fatalf("SOUNDNESS FAILURE [Case 5: off-curve PK & (0,0)]")
		}
		t.Logf("[SOUNDNESS 5/8 PASS] %-44s | R1CS: REJECTED (off-curve & O) | PLONK: REJECTED", "GHSA_7fx8_OffCurve_PK_And_Infinity_Rejected")
	}

	// Case 6: Wrong ROverflow bit
	{
		a := makeECDSAAssignment(sigSmall, true, true)
		a.ROverflow = 1 - sigSmall.ROverflow
		assertRejected(6, "Wrong_ROverflow_Bit_Rejected", a)
	}

	// Case 7: Forged message Msg + 1
	{
		a := makeECDSAAssignment(sigSmall, true, true)
		a.Msg = emulated.ValueOf[emulated.Secp256k1Fr](modNorm(new(big.Int).Add(sigSmall.Msg, big.NewInt(1)), SecpN))
		assertRejected(7, "Forged_Msg_Plus_1_Rejected", a)
	}

	// Case 8: Batch-PLUME (K=4) valid satisfaction + forged on-curve nullifier N_{K-1} := N_0 rejected
	{
		skPlume := mustHex("3141592653589793238462643383279502884197169399375105820974944592")
		const kTest = 4
		skEl, uEls, pkPt, nPts := makeBatchPLUMEValues(skPlume, kTest)
		badNs := make([]emuPt, kTest)
		copy(badNs, nPts)
		badNs[kTest-1] = nPts[0]

		// Shared4D_ImplicitY
		uSk1, nSk1 := makeBatchPLUMESkeleton(kTest)
		cShared := &BatchPLUMEShared4DCircuit{UseImplicitY: true, U: uSk1, N: nSk1}
		ccsShR, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, cShared)
		if err != nil {
			t.Fatalf("Shared4D R1CS compile: %v", err)
		}
		ccsShS, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, cShared)
		if err != nil {
			t.Fatalf("Shared4D SCS compile: %v", err)
		}
		wGoodSh, _ := frontend.NewWitness(&BatchPLUMEShared4DCircuit{UseImplicitY: true, SK: skEl, U: uEls, PK: pkPt, N: nPts}, ecc.BN254.ScalarField())
		if ccsShR.IsSolved(wGoodSh) != nil || ccsShS.IsSolved(wGoodSh) != nil {
			t.Fatalf("valid Batch-PLUME Shared4D witness failed")
		}
		wBadSh, _ := frontend.NewWitness(&BatchPLUMEShared4DCircuit{UseImplicitY: true, SK: skEl, U: uEls, PK: pkPt, N: badNs}, ecc.BN254.ScalarField())
		if ccsShR.IsSolved(wBadSh) == nil || ccsShS.IsSolved(wBadSh) == nil {
			t.Fatalf("SOUNDNESS FAILURE [Case 8: Shared4D accepted forged nullifier]")
		}

		// RLC_GLV64_Single4D
		uSk2, nSk2 := makeBatchPLUMESkeleton(kTest)
		cRLC := &BatchPLUMERLCGLV64Single4DCircuit{U: uSk2, N: nSk2}
		ccsRlcR, err := frontend.Compile(ecc.BN254.ScalarField(), r1cs.NewBuilder, cRLC)
		if err != nil {
			t.Fatalf("RLC R1CS compile: %v", err)
		}
		ccsRlcS, err := frontend.Compile(ecc.BN254.ScalarField(), scs.NewBuilder, cRLC)
		if err != nil {
			t.Fatalf("RLC SCS compile: %v", err)
		}
		if ccsRlcR.GetNbConstraints() != 333373 {
			t.Errorf("unexpected K=4 RLC R1CS count: got %d, want 333373", ccsRlcR.GetNbConstraints())
		}
		wGoodRlc, _ := frontend.NewWitness(&BatchPLUMERLCGLV64Single4DCircuit{SK: skEl, U: uEls, PK: pkPt, N: nPts}, ecc.BN254.ScalarField())
		if ccsRlcR.IsSolved(wGoodRlc) != nil || ccsRlcS.IsSolved(wGoodRlc) != nil {
			t.Fatalf("valid Batch-PLUME RLC_GLV64_Single4D witness failed")
		}
		wBadRlc, _ := frontend.NewWitness(&BatchPLUMERLCGLV64Single4DCircuit{SK: skEl, U: uEls, PK: pkPt, N: badNs}, ecc.BN254.ScalarField())
		if ccsRlcR.IsSolved(wBadRlc) == nil || ccsRlcS.IsSolved(wBadRlc) == nil {
			t.Fatalf("SOUNDNESS FAILURE [Case 8: RLC_GLV64_Single4D accepted forged nullifier]")
		}
		t.Logf("[SOUNDNESS 8/8 PASS] %-44s | R1CS: REJECTED (Shared & RLC) | PLONK: REJECTED", "Forged_BatchPLUME_Nullifier_Nk_Rejected")
	}
}

// =============================================================================
// FULL BENCHMARK SUITE: CVE HARDENING + 8 SOUNDNESS + BATCH-PLUME K=1,2,4,8
// =============================================================================

func TestRef4HardenedCVEAndBatchPLUMEFullSuite(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping full Groth16+PLONK proving benchmark in -short mode; run without -short to reproduce full metrics")
	}

	report := MetricsReport{
		TimestampUTC:     time.Now().UTC().Format(time.RFC3339),
		GnarkVersion:     "v0.16.5",
		HostCurve:        "BN254",
		PriorArtCitation: "L. Eagen, Y. El Housni, G. Masson, T. Piellard, 'Efficient Elliptic Curve Operations in SNARKs via 4D Fake-GLV', IACR ePrint 2025/933 (LATINCRYPT 2025)",
	}

	t.Log("=== PART 1: ECDSA CVE-2025-57801 & GHSA-7fx8-hmgc-82jp HARDENING BENCHMARK ===")

	sigSmall := MakeDeterministicLowSSig(
		"1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d5e6f708192a3b4c5d6e7f809",
		"23456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef01",
		"",
		12345,
	)
	sigGeneral := MakeDeterministicLowSSig(
		"7f8e9d0c1b2a39485766554433221100ffeeddccbbaa99887766554433221101",
		"9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba",
		"deadbeefcafebabe0123456789abcdef0123456789abcdef0123456789abcdef",
		0,
	)

	{
		assign := &GnarkECDSACircuit{
			Incomplete: false,
			PK:         ecdsa.PublicKey[emulated.Secp256k1Fp, emulated.Secp256k1Fr]{X: emulated.ValueOf[emulated.Secp256k1Fp](sigGeneral.PKX), Y: emulated.ValueOf[emulated.Secp256k1Fp](sigGeneral.PKY)},
			Msg:        emulated.ValueOf[emulated.Secp256k1Fr](sigGeneral.Msg),
			Sig:        ecdsa.Signature[emulated.Secp256k1Fr]{R: emulated.ValueOf[emulated.Secp256k1Fr](sigGeneral.R), S: emulated.ValueOf[emulated.Secp256k1Fr](sigGeneral.S)},
		}
		r1, sc := runBothBackends(t, "Gnark_ECDSA_Complete", &GnarkECDSACircuit{Incomplete: false}, assign, true)
		report.ECDSABenchmarks = append(report.ECDSABenchmarks, ECDSABenchEntry{
			Name: "Gnark_ECDSA_Complete", Mode: "0<s<n (No Low-S)", Notes: "gnark v0.16.5 built-in Complete (Comb + 4D + ToBitsCanonical)", R1CS: r1, PLONK: sc,
		})

		assignInc := *assign
		assignInc.Incomplete = true
		r1i, sci := runBothBackends(t, "Gnark_ECDSA_Incomplete", &GnarkECDSACircuit{Incomplete: true}, &assignInc, true)
		report.ECDSABenchmarks = append(report.ECDSABenchmarks, ECDSABenchEntry{
			Name: "Gnark_ECDSA_Incomplete", Mode: "0<s<n (No Low-S)", Notes: "gnark v0.16.5 built-in Incomplete (130-bit classical GLV)", R1CS: r1i, PLONK: sci,
		})
	}

	var unhardR1CS, unhardPLONK int
	{
		assign := &ECDSA4DUnhardenedCircuit{
			PK:        emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](sigGeneral.PKX), Y: emulated.ValueOf[emulated.Secp256k1Fp](sigGeneral.PKY)},
			Msg:       emulated.ValueOf[emulated.Secp256k1Fr](sigGeneral.Msg),
			SigR:      emulated.ValueOf[emulated.Secp256k1Fr](sigGeneral.R),
			SigS:      emulated.ValueOf[emulated.Secp256k1Fr](sigGeneral.S),
			R:         emuPt{X: emulated.ValueOf[emulated.Secp256k1Fp](sigGeneral.RX), Y: emulated.ValueOf[emulated.Secp256k1Fp](sigGeneral.RY)},
			ROverflow: sigGeneral.ROverflow,
		}
		r1, sc := runBothBackends(t, "ECDSA_4D_Unhardened_Orig4", &ECDSA4DUnhardenedCircuit{}, assign, true)
		unhardR1CS, unhardPLONK = r1.Constraints, sc.Constraints
		report.ECDSABenchmarks = append(report.ECDSABenchmarks, ECDSABenchEntry{
			Name: "ECDSA_4D_Unhardened_Orig4", Mode: "Unhardened (CVE-2025-57801 open)", Notes: "Unhardened baseline without SigS <= n-1 / Low-S", R1CS: r1, PLONK: sc,
		})
	}

	var hardStdR1CS, hardStdPLONK int
	{
		r1, sc := runBothBackends(t, "ECDSA_4D_Hardened_Standard_ExplicitY",
			&ECDSA4DHardenedCircuit{EnforceLowS: false, UseImplicitY: false},
			makeECDSAAssignment(sigGeneral, false, false), true)
		hardStdR1CS, hardStdPLONK = r1.Constraints, sc.Constraints
		report.ECDSABenchmarks = append(report.ECDSABenchmarks, ECDSABenchEntry{
			Name: "ECDSA_4D_Hardened_Standard_ExplicitY", Mode: "0<s<=n-1 + GHSA Canonical", Notes: "CVE-2025-57801 + GHSA-7fx8-hmgc-82jp + wrap-around closed", R1CS: r1, PLONK: sc,
		})
	}

	var hardLowSR1CS, hardLowSPLONK int
	{
		r1, sc := runBothBackends(t, "ECDSA_4D_Hardened_LowS_ExplicitY",
			&ECDSA4DHardenedCircuit{EnforceLowS: true, UseImplicitY: false},
			makeECDSAAssignment(sigGeneral, true, false), true)
		hardLowSR1CS, hardLowSPLONK = r1.Constraints, sc.Constraints
		report.ECDSABenchmarks = append(report.ECDSABenchmarks, ECDSABenchEntry{
			Name: "ECDSA_4D_Hardened_LowS_ExplicitY", Mode: "BIP-62/EIP-2 Low-S + GHSA Canonical", Notes: "0<s<=(n-1)/2 + s+n & High-S closed + GHSA closed", R1CS: r1, PLONK: sc,
		})
	}

	var hardImpR1CS, hardImpPLONK int
	{
		r1, sc := runBothBackends(t, "ECDSA_4D_Hardened_LowS_ImplicitY",
			&ECDSA4DHardenedCircuit{EnforceLowS: true, UseImplicitY: true},
			makeECDSAAssignment(sigGeneral, true, true), true)
		hardImpR1CS, hardImpPLONK = r1.Constraints, sc.Constraints
		report.ECDSABenchmarks = append(report.ECDSABenchmarks, ECDSABenchEntry{
			Name: "ECDSA_4D_Hardened_LowS_ImplicitY", Mode: "BIP-62/EIP-2 Low-S + GHSA + Implicit-Y", Notes: "Fully hardened + j=0 AssertEvalIsZero implicit-y 65-bit 4D Fake-GLV record", R1CS: r1, PLONK: sc,
		})
	}

	report.HardeningOverhead = HardeningOverhead{
		UnhardenedR1CS:        unhardR1CS,
		HardenedStdR1CS:       hardStdR1CS,
		HardenedLowSR1CS:      hardLowSR1CS,
		HardenedImplicitR1CS:  hardImpR1CS,
		DeltaStdR1CS:          hardStdR1CS - unhardR1CS,
		DeltaStdR1CSPct:       round2(100.0 * float64(hardStdR1CS-unhardR1CS) / float64(unhardR1CS)),
		DeltaLowSR1CS:         hardLowSR1CS - unhardR1CS,
		DeltaLowSR1CSPct:      round2(100.0 * float64(hardLowSR1CS-unhardR1CS) / float64(unhardR1CS)),
		UnhardenedPLONK:       unhardPLONK,
		HardenedStdPLONK:      hardStdPLONK,
		HardenedLowSPLONK:     hardLowSPLONK,
		HardenedImplicitPLONK: hardImpPLONK,
		DeltaStdPLONK:         hardStdPLONK - unhardPLONK,
		DeltaStdPLONKPct:      round2(100.0 * float64(hardStdPLONK-unhardPLONK) / float64(unhardPLONK)),
		DeltaLowSPLONK:        hardLowSPLONK - unhardPLONK,
		DeltaLowSPLONKPct:     round2(100.0 * float64(hardLowSPLONK-unhardPLONK) / float64(unhardPLONK)),
	}

	_ = sigSmall
	TestCVE202557801BypassAndHardening(t)
	TestAdversarialSoundnessSuite(t)
	report.CVE202557801BypassOnOld = true
	report.SoundnessPassed = 8
	report.SoundnessTotal = 8

	t.Log("=== PART 3: BATCH-PLUME K = 1, 2, 4, 8 BENCHMARK (SECP256K1 OVER BN254) ===")
	skPlume := mustHex("3141592653589793238462643383279502884197169399375105820974944592")

	for _, K := range []int{1, 2, 4, 8} {
		skEl, uEls, pkPt, nPts := makeBatchPLUMEValues(skPlume, K)

		uSk1, nSk1 := makeBatchPLUMESkeleton(K)
		rBaseC, pBaseC := runBothBackends(t, fmt.Sprintf("BatchPLUME_K%d_Baseline_Complete", K),
			&BatchPLUMEBaselineCircuit{Incomplete: false, U: uSk1, N: nSk1},
			&BatchPLUMEBaselineCircuit{Incomplete: false, SK: skEl, U: uEls, PK: pkPt, N: nPts}, true)

		uSk2, nSk2 := makeBatchPLUMESkeleton(K)
		rBaseI, pBaseI := runBothBackends(t, fmt.Sprintf("BatchPLUME_K%d_Baseline_Incomplete", K),
			&BatchPLUMEBaselineCircuit{Incomplete: true, U: uSk2, N: nSk2},
			&BatchPLUMEBaselineCircuit{Incomplete: true, SK: skEl, U: uEls, PK: pkPt, N: nPts}, true)

		uSk3, nSk3 := makeBatchPLUMESkeleton(K)
		rSh, pSh := runBothBackends(t, fmt.Sprintf("BatchPLUME_K%d_Shared4D_ImplicitY", K),
			&BatchPLUMEShared4DCircuit{UseImplicitY: true, U: uSk3, N: nSk3},
			&BatchPLUMEShared4DCircuit{UseImplicitY: true, SK: skEl, U: uEls, PK: pkPt, N: nPts}, true)

		addEntry := func(variant, smodel, notes string, rRes, pRes BackendResult) {
			report.BatchPLUMEBenchmarks = append(report.BatchPLUMEBenchmarks, BatchPLUMEEntry{
				K:                    K,
				Variant:              variant,
				SoundnessModel:       smodel,
				Notes:                notes,
				R1CS:                 rRes,
				PLONK:                pRes,
				R1CSPerNullifier:     round2(float64(rRes.Constraints) / float64(K)),
				PLONKPerNullifier:    round2(float64(pRes.Constraints) / float64(K)),
				R1CSVBaselinePct:     round2(100.0 * float64(rRes.Constraints-rBaseC.Constraints) / float64(rBaseC.Constraints)),
				PLONKVsBaselinePct:   round2(100.0 * float64(pRes.Constraints-pBaseC.Constraints) / float64(pBaseC.Constraints)),
				R1CSVsIncompletePct:  round2(100.0 * float64(rRes.Constraints-rBaseI.Constraints) / float64(rBaseI.Constraints)),
				PLONKVsIncompletePct: round2(100.0 * float64(pRes.Constraints-pBaseI.Constraints) / float64(pBaseI.Constraints)),
			})
		}

		addEntry("Baseline_Complete", "Deterministic (0 error)", "gnark v0.16.5 Complete ScalarMul + Velu H2C", rBaseC, pBaseC)
		addEntry("Baseline_Incomplete", "Deterministic (0 error)", "gnark v0.16.5 Incomplete ScalarMul (implicit-y) + Velu H2C", rBaseI, pBaseI)
		addEntry("Shared4D_ImplicitY", "Deterministic (0 error)", "Shared SK 4D decomposition + K x 65-bit Implicit-Y 4D + Velu H2C", rSh, pSh)

		if K >= 2 {
			uSk4, nSk4 := makeBatchPLUMESkeleton(K)
			rRlc, pRlc := runBothBackends(t, fmt.Sprintf("BatchPLUME_K%d_RLC_GLV64_Single4D", K),
				&BatchPLUMERLCGLV64Single4DCircuit{U: uSk4, N: nSk4},
				&BatchPLUMERLCGLV64Single4DCircuit{SK: skEl, U: uEls, PK: pkPt, N: nPts}, true)
			addEntry("RLC_GLV64_Single4D", "Fiat-Shamir Poseidon2 ROM (<= 2^-128)", "64-bit GLV-RLC (128-bit security, zero i=0 correction) + SINGLE 65-bit 4D Fake-GLV + Velu H2C", rRlc, pRlc)
		}
	}

	outBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		t.Fatalf("metrics marshal error: %v", err)
	}
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("Getwd error: %v", err)
	}
	metricsPath := filepath.Join(wd, "data", "metrics_reproduced.json")
	if err := os.WriteFile(metricsPath, outBytes, 0o644); err != nil {
		t.Fatalf("metrics write error: %v", err)
	}
	t.Logf("Saved reproduced metrics to %s", metricsPath)
}
