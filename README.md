# CVE-Hardened `secp256k1` ECDSA & Poseidon2 GLV-RLC `Batch-PLUME` Circuits on `BN254` in `gnark`

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![gnark](https://img.shields.io/badge/gnark-v0.16.5-teal.svg)](https://github.com/Consensys/gnark)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0%20(0%20sorry%2C%200%20custom%20axioms)-purple.svg)](lean4/)
[![Soundness](https://img.shields.io/badge/Adversarial%20Soundness-8%2F8%20R1CS%20%26%20PLONK-brightgreen.svg)](hardened_j0_zk_test.go)

Complete, self-contained research artifact accompanying the paper:
> **"CVE-Hardened `secp256k1` ECDSA and Poseidon2 GLV-RLC Batch-PLUME Circuits on `BN254` in `gnark` with Universal Five-Curve $j=0$ Hash-to-Curve"** ([`paper/paper.pdf`](paper/paper.pdf) | [`paper/paper.tex`](paper/paper.tex))

---

## Key Highlights (Measured in `gnark v0.16.5` over `BN254`)

1. **`CVE-2025-57801` & `GHSA-7fx8-hmgc-82jp` Full Hardening + `101k` R1CS / `397k` PLONK Record**
   - Live PoC exploit confirmed on an unhardened 4D Fake-GLV circuit (`ECDSA_4D_Unhardened_Orig4`): raw 4×64-bit non-reduced `SigS = s + n` satisfies R1CS (`IsSolved == nil`).
   - Full 5-layer hardening (`0 < s <= (n-1)/2` BIP-62/EIP-2 Low-S, bijective anti-wrap-around `R.x = r + b*n` with `b=1 => r <= p-n-1`, on-curve `PK` and `R` automatically blocking `(0,0)`, safe zero-division guard `sSafe`, and explicit `P1.x != R.x`) adds only **`+0.78%` PLONK (`< 1%`)** / `+1.59%` R1CS on Explicit-Y circuits.
   - Combined with $j=0$ implicit-$y$ `AssertEvalIsZero`, **`ECDSA_4D_Hardened_LowS_ImplicitY`** achieves **`101,429` R1CS** (`-44.74%` vs. `gnark` Complete, `-33.88%` vs. `gnark` Incomplete, `-15.02%` vs. unhardened) and **`396,564` PLONK** (**`3.44×` faster PLONK proving**: `5.07 s` vs. `17.45 s`), passing **`8/8`** adversarial negative soundness attacks in both R1CS and PLONK.

2. **Original Construction — Poseidon2 128-Bit Odd-Weight GLV-RLC `Batch-PLUME` (`K = 1, 2, 4, 8`)**
   - Derives in-circuit Poseidon2 Fiat–Shamir odd-weight GLV challenges $\gamma_i = (2\alpha_i + 1) + \lambda(2\beta_i + 1)$ ($\alpha_i, \beta_i \in [0, 2^{64})$) with **$2^{128}$ injectivity formally proved in Lean 4** ($\le 2^{-128}$ soundness error in the Poseidon2 ROM).
   - Evaluates both random linear combinations via a **zero-$i{=}0$-correction 64-step balanced signed loop** using our new `implicitAddGuarded` and signed table partitioning (`[5, 5, 4]` for $K=8$), collapsing all $K$ nullifier checks into a **single** 65-bit 4D Fake-GLV check + `7,058`-R1CS Vélu 3-isogeny Hash-to-Curve.
   - **`K = 2` champion (`Shared4D_ImplicitY`, deterministic):** `184,582` R1CS / `705,511` PLONK.
   - **`K = 4` crossover (`RLC_GLV64_Single4D`):** `333,373` R1CS / `1,178,162` PLONK (`-4.03%` R1CS / `-5.56%` PLONK vs. `gnark` Incomplete).
   - **`K = 8` record champion (`RLC_GLV64_Single4D`):** **`498,611` R1CS** (`62,326`/nullifier, **`-57.53%`** vs. Complete, **`-19.90%`** vs. Incomplete, **`2.74×`** Groth16 speedup) and **`1,663,094` PLONK** (stays inside the **$2^{21}$ FFT domain** while all baselines spill into $2^{22}$, **`-59.58%`** vs. Complete, **`-25.43%`** vs. Incomplete, **`2.16×`** PLONK speedup: `19.04 s` vs. `41.08 s`).

3. **Universal Five-Curve $j=0$ Arithmetic & Hash-to-Curve (`secp256k1`, `BN254`, `BLS12-381`, `Pallas`, `Vesta`)**
   - Proves the exact $y$-only doubling identity $y(2P) = (y^4 + 18By^2 - 27B^2)/(8y^3)$ and refutes $(y^4 - 18By^2 - 27B^2)/(8y(y^2 - B))$ by counterexample on `BN254` at $P=(1,2)$.
   - Emulated `secp256k1 Fp` 5-formula benchmark shows direct $j=0$ affine tripling `[3]P` saves **`-14.8%`/bit** (`1,013.3` vs. `1,189.0` R1CS/bit).
   - Kernel-shifted Vélu 3-isogeny H2C (`secp256k1`: `7,058` R1CS, `Pallas`/`Vesta`: `7,107` R1CS) + cubic-residue obstruction classification (`BN254` SVDW: `6,406` R1CS, `BLS12-381` 11-iso: `21,231` R1CS) with **`10/10`** Groth16 + PLONK verified proofs.

4. **Pure `Lean 4.36.0` Machine-Checked Formal Proofs (`lean4/`)**
   - Zero Mathlib, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms (`AuditAxioms.lean`).
   - **24 public theorems** in `lean4/HardenedJ0BatchPlume.lean` (including exact 256-bit `secp256k1` 2D GLV lattice injectivity and real 254-bit/381-bit `Nat.pow` cubic-residue obstruction certificates for `BN254` and `BLS12-381`), alongside 25 theorems in the companion universal $j=0$ algebraic suite (**49 theorems total**).

---

## Explicit Attribution

- **4D Eisenstein Fake-GLV scalar multiplication (`RationalReconstructExt`):** L. Eagen, Y. El Housni, G. Masson, T. Piellard, *"Efficient Elliptic Curve Operations in SNARKs via 4D Fake-GLV"*, LATINCRYPT 2025 / IACR ePrint `2025/933`.
- **PLUME deterministic ECDSA nullifiers:** A. Gupta, K. Gurkan, R. Liu, C.-C. Tsai, Y. Li et al., *"PLUME: Verifiably Deterministic Signatures on ECDSA"*, IACR ePrint `2022/1255` (`plume-sig`).
- **Hash-to-Curve specification:** IETF **RFC 9380** (Faz-Hernandez, Scott, Sullivan, Wahby, Wood, 2023).
- **Security disclosures addressed:** **`CVE-2025-57801`** (non-reduced scalar limbs `s + n` & High-S malleability) and **`GHSA-7fx8-hmgc-82jp`** (Certora; off-curve / point-at-infinity witness injection in emulated curve circuits).

---

## Benchmark Summary (`data/metrics.json`)

### ECDSA on `BN254` (`gnark v0.16.5`)

| Circuit | Mode | R1CS | Groth16 Prove | PLONK (SCS) | PLONK Prove | vs. Complete (R1CS / PLONK) |
|---|---|---:|---:|---:|---:|---|
| `Gnark_ECDSA_Complete` | `0 < s < n` (No Low-S) | 183,544 | 1,500.5 ms | 687,273 | 17,451.9 ms | Baseline |
| `Gnark_ECDSA_Incomplete` | `0 < s < n` (No Low-S) | 153,408 | 1,334.4 ms | 566,166 | 17,619.7 ms | `-16.4% / -17.6%` |
| `ECDSA_4D_Unhardened_Orig4` | Unhardened (`CVE-2025-57801` open) | 119,360 | 1,084.7 ms | 468,871 | 10,140.3 ms | `-35.0% / -31.8%` |
| `ECDSA_4D_Hardened_Standard_ExplicitY` | `0 < s <= n-1` + GHSA | 121,257 | 1,010.3 ms | 472,526 | 8,726.2 ms | `+1.59% / +0.78%` vs. Unhardened |
| `ECDSA_4D_Hardened_LowS_ExplicitY` | Low-S + GHSA | 121,256 | 529.1 ms | 472,524 | 5,030.9 ms | `+1.59% / +0.78%` vs. Unhardened |
| **`ECDSA_4D_Hardened_LowS_ImplicitY`** | **Low-S + GHSA + Implicit-Y** | **101,429** | **469.2 ms** | **396,564** | **5,071.5 ms** | **`-44.74% / -42.30%` (`3.44×` PLONK)** |

### `Batch-PLUME` (`K = 1, 2, 4, 8`) on `BN254`

| `K` | Variant | R1CS | R1CS / `K` | Groth16 Prove | PLONK (SCS) | PLONK / `K` | PLONK Prove | vs. Complete (R1CS / PLONK) | vs. Incomplete (R1CS / PLONK) |
|---:|---|---:|---:|---:|---:|---:|---:|---|---|
| 1 | `Baseline_Complete` | 185,544 | 185,544 | 838.3 ms | 695,372 | 695,372 | 10.40 s | Baseline | `+78.9% / +71.7%` |
| 1 | `Baseline_Incomplete` | 103,708 | 103,708 | 839.6 ms | 405,072 | 405,072 | 8.96 s | `-44.11% / -41.75%` | Baseline |
| 2 | `Shared4D_ImplicitY` (`K=2` Winner) | **184,582** | **92,291** | 1,516.4 ms | **705,511** | **352,756** | 17.39 s | `-47.05% / -42.52%` | `-0.19% / -0.28%` |
| 4 | `RLC_GLV64_Single4D` (`K=4` Crossover) | **333,373** | **83,343** | 2,668.3 ms | **1,178,162** | **294,541** | 33.12 s | `-46.76% / -46.20%` | `-4.03% / -5.56%` |
| 8 | `Baseline_Complete` | 1,174,022 | 146,753 | 5,162.5 ms | 4,114,674 | 514,334 | 41.08 s | Baseline (`2^22` FFT) | `+88.6% / +84.5%` |
| 8 | `Baseline_Incomplete` | 622,494 | 77,812 | 2,896.6 ms | 2,230,163 | 278,770 | 38.82 s | `-46.98% / -45.80%` | Baseline (`2^22` FFT) |
| 8 | **`RLC_GLV64_Single4D` (`K=8` Champ)** | **498,611** | **62,326** | **1,886.3 ms** | **1,663,094** | **207,887** | **19.04 s** | **`-57.53% / -59.58%` (`2.74×` G16 / `2.16×` PLONK)** | **`-19.90% / -25.43%` (`2^21` FFT!)** |

---

## Repository Layout

```text
.
├── hardened_j0_zk.go          # Hardened ECDSA, implicit-y j=0 ops, Velu 3-iso H2C, Shared4D & RLC Batch-PLUME
├── hardened_j0_zk_test.go     # Fast CVE PoC + 8/8 Adversarial Soundness tests + full Groth16/PLONK benchmark suite
├── go.mod / go.sum            # Go 1.27.4 + gnark v0.16.5 dependencies
├── lean4/
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lakefile.toml          # Pure Lean 4 build configuration (no Mathlib)
│   ├── CubicCertData.lean     # Binary modular exponentiation traces for 254-bit BN254 & 381-bit BLS12-381
│   ├── HardenedJ0BatchPlume.lean # 24 public theorems (CVE Low-S, R.x bijection, 2^128 GLV-RLC injectivity, cubic obstruction)
│   └── AuditAxioms.lean       # Automated #print axioms audit (0 sorry, 0 custom axioms)
├── paper/
│   ├── paper.tex              # Camera-ready LaTeX manuscript
│   ├── references.bib         # BibTeX bibliography
│   └── paper.pdf              # Compiled 9-page PDF (0 errors, 0 ??)
├── data/
│   └── metrics.json           # Complete machine-readable benchmark & soundness dataset
├── .github/workflows/ci.yml   # GitHub Actions CI (Go soundness, Lean 4 build, Tectonic PDF build)
├── Makefile                   # One-command reproduction targets
└── LICENSE                    # MIT License
```

---

## Quick Reproduction

```bash
# 1. Fast CVE-2025-57801 PoC & 8/8 Adversarial Soundness Suite (~6s, offline-capable)
GOPROXY=off go test -run "TestAdversarialSoundness|TestCVE" -v ./...

# 2. Pure Lean 4.36.0 kernel verification & axiom audit (24 public theorems)
cd lean4 && lake build

# 3. Compile academic paper PDF
cd paper && tectonic paper.tex

# 4. (Optional) Full Groth16 + PLONK benchmark suite for ECDSA & Batch-PLUME K=1,2,4,8 (~20-25 min)
GOPROXY=off go test -v -timeout 30m -run TestRef4HardenedCVEAndBatchPLUMEFullSuite ./...
```

---

## Citation

```bibtex
@misc{subas2026hardenedj0plume,
  title  = {{CVE}-Hardened \texttt{secp256k1} {ECDSA} and {Poseidon2} {GLV-RLC} {Batch-PLUME} Circuits on \texttt{BN254} in \texttt{gnark} with Universal Five-Curve $j=0$ Hash-to-Curve},
  author = {Enes Subas},
  year   = {2026},
  howpublished = {\url{https://github.com/enessubass/hardened-j0-gnark-batch-plume}},
  note   = {gnark v0.16.5 + pure Lean 4.36.0 artifact (49 audited public / 63 total theorems)}
}
```
