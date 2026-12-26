# Claims and Verification Boundaries

This document separates machine-checked Lean 4.36.0 theorems, exact computational certificates, paper-level analytic proofs, and open problems.

## 1. Machine-Checked in Lean 4.36.0 (`Base9CyclotomicRankin`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]`)
- General 3rd divided-difference identity and 4-point quadratic non-alternation theorems (`quad_third_divided_diff_zero`, `quad_no_four_point_alt_pmpm`, `quad_no_four_point_alt_mpmp`).
- Exact mod-108 jump recurrence (`base9_mod108_jump_recurrence`) and exhaustive 1,458-case Base-9 Period-Six Exclusion (`base9_all_729_triples_excluded`), plus exact measure `211/351 > 139/234` (`+5/702`).
- Unconditional polynomial $\ell^1$-submultiplicativity (`polyL1_mul_le`, `polyL1_pow_le`), exact dot-product bounds (`polyDot_bounds`), and strict integer annihilation (`multiple_in_strict_unit_interval_zero`).
- Exact sum-of-squares identity `27 - 256 t^3(1 - t) = (4t - 3)^2 (16t^2 + 8t + 3)` and certified `log2Hi(3)/2 < 0.792482`.
- Exact Sudler `G_33` certificate (`polySum = 0`, `polyPosSum = 3286`, `polyL1 = 6572`, `log2Hi(6572)/33 < 0.38431`).
- Complete pure-kernel verification of all 73 curated Repeated-Root Cyclotomic-Delta milestones (`D ∈ {8, 16, 32, 64, 128, 256}`), confirming `polySum = 0`, exact `polyPosSum = L`, exact `exactKLift = K`, and `deg P + 1 ≤ K`.
- Unconditional uniform all-`k ≥ 62` stage dominance (`uniform_stage_dominance_all_k_ge_62`), 21 flagship 6-decimal `log2Hi`/`log2Lo` interval crowns (`flagship_21_records_certified`), standalone shared-`ρ_16` comparison, and adversarial negative controls.

## 2. Independent Zero-Float Python Oracle (`scripts/verify_all_tier_rankin.py`)
- AST-audited zero-float, zero-`ast.Div` (`/`) verification of all 963/963 strict rational interval inequalities (`k = 62..1024`), cross-parsed 73 milestones, 1,458 Base-9 triples, 10 message-tagged adversarial negative controls, and a live Lean 4 kernel `sorry`-tamper test.

## 3. Manuscript-Level Analytic Proofs (`paper/main.tex`)
- Repeated-Root Confluent-Vandermonde Cyclotomic-Delta Lifting (Bézout decomposition `M_0 = F(1)^{D+1}`, frequency-1 sum-of-squares positivity `C_1(t) ≥ 0`, Vandermonde inversion, Lagrange interpolation, boundary trimming, and composition transfer via Rankin/Lewis).
- Asymptotic Rankin-O'Bryant constant collapse (`limsup C_k / (n · 2^{(n-1)/2}) ≤ log_2(6572)/33 < 0.38431`).
- Imported baseline stage densities from Lewis (`periodic-lifts`, `tier-six-lifts`, `period-six-lifts`) and Donahue (`CampaignV67` for `ρ_16 = 9781/49207500`).

## 4. Not Claimed / Open
- Erdős Problem #142 remains open.
- The exponent power `1 / ⌈log_2 k⌉` on `log_2 N` is unchanged.
- No human peer review or external journal acceptance is claimed.
