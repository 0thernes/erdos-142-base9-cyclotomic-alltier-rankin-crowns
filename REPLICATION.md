# Replication Guide

## Prerequisites
- `elan` with Lean `4.36.0` (automatically selected via `lean-toolchain`)
- Python `3.10+` (standard library only; no `pip` packages required)
- `tectonic` (optional, to rebuild `paper/main.pdf` from `paper/main.tex`)

## Full Local Verification
```bash
lake build Base9CyclotomicRankin Challenge Solution VerifyAxioms
lake env leanchecker --fresh Base9CyclotomicRankin
lake env leanchecker --fresh Solution
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py
python3 scripts/verify_all_tier_rankin.py
sha256sum --strict -c CHECKSUMS.sha256
```

## Rebuilding the Monograph
```bash
tectonic -X compile paper/main.tex
```
