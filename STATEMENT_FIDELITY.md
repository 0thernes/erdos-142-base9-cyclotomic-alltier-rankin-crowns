# Statement Fidelity Audit

This file maps every public theorem in `Challenge.lean` and `Solution.lean` to its corresponding claim in `paper/main.tex`:

| Paper Claim | Lean Declaration | Exact Scope |
|---|---|---|
| Lemma 2.1 (General 4-point quadratic non-alternation) | `Base9PeriodSix.quad_no_four_point_alt_pmpm`, `quad_no_four_point_alt_mpmp` | Exact over `Int` (all `t1 < t2 < t3 < t4`; extends to `ℚ`/`ℝ` by clearing denominators / continuity). |
| Theorem 1.1 (Base-9 mod-108 jump + 1,458 triples + `211/351`) | `Base9PeriodSix.base9_mod108_jump_recurrence`, `base9_all_729_triples_excluded`, `base9_measure_211_over_351_strictly_beats_lewis` | Exact finite verification for all `9^3 × 2` initial triples and exact rational width `211/351 > 139/234`. |
| Theorem 1.2 (Polynomial `ℓ¹`-submultiplicativity & annihilation) | `CyclotomicDeltaLifts.polyL1_mul_le`, `polyL1_pow_le`, `polyDot_bounds`, `multiple_in_strict_unit_interval_zero` | Exact universal theorems for all `A, B, P, Q : List Int` and `r : Nat`. |
| Theorem 1.3(1) (`Φ_2^{⌊D/3⌋}` AM-GM `< 0.792482`) | `CyclotomicDeltaLifts.phi2_cube_sos_identity`, `phi2_cube_bound_rational`, `amgm_asymptotic_constant_below_0792482` | Exact SOS identity + certified `log2Hi 12 (3)/2 < 0.792482`. |
| Theorem 1.3(2) (Sudler `G_33` `< 0.38431`) | `CyclotomicDeltaLifts.sudler_G33_asymptotic_collapse_certificate` | Exact `G_33` construction (`L = 3286`, `‖G_33‖_1 = 6572`) + certified `log2Hi 12 (6572)/33 < 0.38431`. |
| Section 5 (73 curated milestones across `D = 8..256`) | `CyclotomicDeltaLifts.milestones_D8_and_D16_certified` .. `milestones_D256_certified` | Exact `polySum = 0`, `polyPosSum = L`, `exactKLift = K`, `deg + 1 ≤ K` for all 73 polynomials. |
| Theorem 1.4 (Uniform `∀ k ≥ 62` dominance & 21 flagship crowns) | `All963RankinSweep.uniform_stage_dominance_all_k_ge_62`, `flagship_21_records_certified` | Exact universal `∀ k ≥ 62` stage dominance + exact `log2Hi 6`/`log2Lo 6` separation for all 21 milestones; full 963/963 interval sweep independently verified in `scripts/verify_all_tier_rankin.py`. |
