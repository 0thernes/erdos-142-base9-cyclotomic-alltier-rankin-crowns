# Base-9 Period-Six Exclusion, Repeated-Root Confluent-Vandermonde Cyclotomic-$\Delta$ Lifting, and Breaking the Asymptotic Rankin–O'Bryant Constant Barrier

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`, zero `native_decide`, strictly within standard Lean axioms `[propext, Classical.choice, Quot.sound]`)

---

## Core Breakthroughs

1. **Base-9 Period-Six Exclusion (`D = 2`, `62 ≤ k ≤ 67`):**  
   Lifting the exceptional quadratic circle six-cycle to modulus `m = 9` obeys exact mod-108 jump congruences (`b_{6(r+1)} - b_{6r} ≡ -s (mod 3)`, `b_{6(r+3)} - b_{6r} ≡ -3s (mod 9)`), forcing `(b_0, b_6, ..., b_{48}) mod 9` to be a bijection onto `ℤ/9ℤ`. Trimming only **2 of 9** residues (`S = {0, 1}`) forces four alternating real-quadratic samples ruled out unconditionally by the general 3rd divided-difference identity (`quad_no_four_point_alt_pmpm`, `quad_no_four_point_alt_mpmp`) without midpoint symmetry, raising `ρ_2` from `139/234` (`0.594017`) to **`211/351` (`0.601140`, `+5/702`)**!
2. **Repeated-Root Confluent-Vandermonde Cyclotomic-$\Delta$ Lifting (all `D ≥ 1`):**  
   For *any* cyclotomic-power polynomial `F(z) = ∏ Φ_q(z)^{a_q}` (`q ≥ 2`, arbitrary multiplicities `a_q ≥ 1`) and any `k ≥ K_lift(D, F)`, the open interval `[0, 1/L(F(z)(z-1)^{D+1}))` is unconditionally degree-`D` admissible at length `k` via an explicit Bézout denominator `M_0 = F(1)^{D+1}` and frequency-1 squared-amplitude positivity `C_1(t) = ∑_j (P_j(t)^2 + ∑_ξ |Q_{ξ,j}(t)|^2) ≥ 0` on `ℝ` — eliminating repeated-root peeling, Farkas trees, and Howell reductions.
3. **Breaking the 1961 Rankin / 2011 O'Bryant / 2026 Lewis Asymptotic Constant Barrier (`1.000 → < 0.38431`):**
   - Single-factor `Φ_2^{⌊D/3⌋}` via exact SOS identity `27 - 256 t^3(1 - t) = (4t - 3)^2(16t^2 + 8t + 3)`: `limsup C_k / (n · 2^{(n-1)/2}) ≤ (log_2 3)/2 < 0.792482` (`>20.75%` reduction).
   - Sudler product `G_{33}(z) = ∏_{m=1}^{33} (z^m - 1)` (`L(G_{33}) = 3286`, `‖G_{33}‖_1 = 6572`) via unconditional polynomial `ℓ¹`-submultiplicativity (`polyL1_mul_le`, `polyL1_pow_le`):  
     `limsup_{k → ∞} C_k / (n · 2^{(n-1)/2}) ≤ log_2(6572) / 33 < 0.38431 < 1` (**`>61.56%` reduction!**).
4. **All-`k ≥ 62` & `963/963` Strict Dominance Over `ZachL111/period-six-lifts` (`dfe780e9`):**  
   Combining Base-9 exclusion with 73 kernel-certified Repeated-Root Cyclotomic-$\Delta$ milestones across `D ∈ {8, 16, 32, 64, 128, 256}` strictly dominates `ZachL111/period-six-lifts` for **every integer `k ≥ 62`** (`uniform_stage_dominance_all_k_ge_62`), verified across all `963/963` lengths `k = 62..1024`:

| `k` | `n` | Our `C_k` upper | Lewis `period-six-lifts` lower | Strict gap | Reduction |
|---:|---:|---:|---:|---:|---:|
| 62 | 6 | **14.757336** | 14.814413 | `-0.057077` | `0.39%` |
| 64 | 6 | **14.315650** | 14.371019 | `-0.055369` | `0.39%` |
| 65 | 7 | **29.500981** | 29.598756 | `-0.097775` | `0.33%` |
| 108 | 7 | **25.410845** | 26.922624 | `-1.511779` | `5.62%` |
| 128 | 7 | **24.120770** | 25.555798 | `-1.435028` | `5.62%` |
| 256 | 8 | **38.459935** | 43.431116 | `-4.971181` | `11.45%` |
| 512 | 9 | **59.566447** | 71.791489 | `-12.225042` | `17.03%` |
| 1024 | 10 | **90.277853** | 116.676852 | `-26.398999` | `22.63%` |

---

## Verification & Axiom Disclosure

- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms** across all 28 audited declarations in `VerifyAxioms.lean` (`audit_artifacts/verify_axioms_output.txt`), strictly within standard Lean axioms `[propext, Classical.choice, Quot.sound]` (with core arithmetic/enclosure/flagship theorems depending only on `[]` or `[propext, Quot.sound]`), verified independently by `lake env leanchecker --fresh Solution`.
- **Independent AST zero-float oracle (`scripts/verify_all_tier_rankin.py`):** zero floats, zero `/` (`ast.Div`), full `963/963` exact rational sweep, 10 message-tagged negative controls, and live Lean kernel `sorry`-tamper rejection test.
- **Honest scope:** See [CLAIMS.md](CLAIMS.md), [LIMITATIONS.md](LIMITATIONS.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), and [paper/main.pdf](paper/main.pdf). Erdős Problem #142 remains open, and the exponent `1 / ⌈log_2 k⌉` is unchanged.
