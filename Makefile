GO ?= /opt/homebrew/bin/go
LAKE ?= /opt/homebrew/bin/lake
TECTONIC ?= /opt/homebrew/bin/tectonic

.PHONY: all test test-soundness bench lean paper clean

all: test-soundness lean paper

## Fast CVE-2025-57801 PoC + 8/8 Adversarial Soundness suite (R1CS + PLONK SCS)
test-soundness:
	GOPROXY=off $(GO) test -run "TestAdversarialSoundness|TestCVE" -v ./...

## Short test mode (skips long Groth16+PLONK proving benchmarks)
test:
	GOPROXY=off $(GO) test -short -v ./...

## Full Groth16 + PLONK benchmark suite (ECDSA + Batch-PLUME K=1,2,4,8; ~20-25 min)
bench:
	GOPROXY=off $(GO) test -v -timeout 30m -run TestRef4HardenedCVEAndBatchPLUMEFullSuite ./...

## Pure Lean 4.36.0 kernel verification & axiom audit (24 public theorems, 0 sorry, 0 custom axioms)
lean:
	cd lean4 && $(LAKE) build

## Compile LaTeX manuscript to paper/paper.pdf
paper:
	cd paper && $(TECTONIC) paper.tex

clean:
	rm -rf paper/*.aux paper/*.bbl paper/*.blg paper/*.log paper/*.out
