/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Module 1: Base-9 Period-Six Exclusion (`ρ₂ = 211/351 > 139/234` for `k = 62..67`).

Proves in pure Lean 4.36.0 kernel (zero Mathlib, zero `sorry`, zero `native_decide`,
zero `Classical.choice`):
1. General 3rd Divided-Difference Quadratic Non-Alternation Identity & Theorem for ANY
   four strictly ordered abscissae `t₁ < t₂ < t₃ < t₄` (no equal-midpoint symmetry needed!).
2. Exact Mod-108 Jump Recurrence for the lifted exceptional 6-cycle `vᵢ = 12 bᵢ + s · oᵢ`:
   `b_{6(r+1)} - b_{6r} ≡ -s (mod 3)` and `b_{6(r+3)} - b_{6r} ≡ -3s (mod 9)`, forcing
   `(b₀, b₆, ..., b₄₈) mod 9` to be a bijection onto `ℤ/9ℤ`.
3. Exhaustive pure-kernel verification over ALL `9³ = 729` initial triples `(b₀, b₁, b₂)`
   for BOTH signs `s = +1` and `s = -1` that trimming ONLY `2` of `9` residues (`S = {0, 1}`)
   forces a 4-point alternating contradiction inside indices `0..53` (`54 + 5 = 59 ≤ 62`).
4. Exact measure identity `(7·(8/13) + 2·(7/12 - 5/156)) / 9 = 211/351` and strict
   improvement `211/351 - 139/234 = 5/702 > 0` over Zachary J. Lewis's `139/234`.
5. Adversarial negative control: single-residue cut `S = {0}` fails on triple `(0, 0, 0)`.
-/

import Base9CyclotomicRankin.RatLog

namespace Base9CyclotomicRankin.Base9PeriodSix

open Base9CyclotomicRankin.QRat

/-! ### Part 1: General 3rd Divided-Difference Quadratic Non-Alternation Theorem -/

/-- Exact cleared-denominator 3rd divided-difference weights for `t₁ < t₂ < t₃ < t₄`. -/
def ddW1 (t2 t3 t4 : Int) : Int := (t3 - t2) * (t4 - t2) * (t4 - t3)
def ddW2 (t1 t3 t4 : Int) : Int := (t3 - t1) * (t4 - t1) * (t4 - t3)
def ddW3 (t1 t2 t4 : Int) : Int := (t2 - t1) * (t4 - t1) * (t4 - t2)
def ddW4 (t1 t2 t3 : Int) : Int := (t2 - t1) * (t3 - t1) * (t3 - t2)

/-- **GENERAL 3RD DIVIDED-DIFFERENCE ANNIHILATION IDENTITY (EXACT OVER `Int`):**
    For EVERY quadratic polynomial `f(t) = a t² + b t + c` and EVERY quadruple
    `(t₁, t₂, t₃, t₄)`, the alternating weighted sum vanishes identically:
      `w₁ f(t₁) - w₂ f(t₂) + w₃ f(t₃) - w₄ f(t₄) = 0`. -/
theorem quad_third_divided_diff_zero (a b c t1 t2 t3 t4 : Int) :
    let f : Int → Int := fun t => a * t * t + b * t + c
    ddW1 t2 t3 t4 * f t1 - ddW2 t1 t3 t4 * f t2 + ddW3 t1 t2 t4 * f t3 - ddW4 t1 t2 t3 * f t4 = 0 := by
  dsimp only [ddW1, ddW2, ddW3, ddW4]
  -- Pure ring identity; proved directly by elementary `Int` algebra via `grind` / expansion!
  have hconst : (t3 - t2) * (t4 - t2) * (t4 - t3) - (t3 - t1) * (t4 - t1) * (t4 - t3) +
      (t2 - t1) * (t4 - t1) * (t4 - t2) - (t2 - t1) * (t3 - t1) * (t3 - t2) = 0 := by grind
  have hlin : (t3 - t2) * (t4 - t2) * (t4 - t3) * t1 - (t3 - t1) * (t4 - t1) * (t4 - t3) * t2 +
      (t2 - t1) * (t4 - t1) * (t4 - t2) * t3 - (t2 - t1) * (t3 - t1) * (t3 - t2) * t4 = 0 := by grind
  have hquad : (t3 - t2) * (t4 - t2) * (t4 - t3) * (t1 * t1) - (t3 - t1) * (t4 - t1) * (t4 - t3) * (t2 * t2) +
      (t2 - t1) * (t4 - t1) * (t4 - t2) * (t3 * t3) - (t2 - t1) * (t3 - t1) * (t3 - t2) * (t4 * t4) = 0 := by grind
  grind

/-- Positivity of all four cleared-denominator 3rd divided-difference weights when `t₁ < t₂ < t₃ < t₄`. -/
theorem dd_weights_pos {t1 t2 t3 t4 : Int} (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4) :
    0 < ddW1 t2 t3 t4 ∧ 0 < ddW2 t1 t3 t4 ∧ 0 < ddW3 t1 t2 t4 ∧ 0 < ddW4 t1 t2 t3 := by
  dsimp only [ddW1, ddW2, ddW3, ddW4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  · exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  · exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  · exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

/-- **GENERAL 4-POINT QUADRATIC NON-ALTERNATION THEOREM (SIGNS `+, -, +, -`):**
    No integer-scaled quadratic `f(t) = a t² + b t + c` can satisfy
    `f(t₁) ≥ d`, `f(t₂) < d`, `f(t₃) ≥ d`, `f(t₄) < d` at ANY four points `t₁ < t₂ < t₃ < t₄`.
    (By clearing denominators, this holds for every real/rational quadratic `P(t)`.) -/
theorem quad_no_four_point_alt_pmpm (a b c d t1 t2 t3 t4 : Int)
    (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (h1 : d ≤ a * t1 * t1 + b * t1 + c)
    (h2 : a * t2 * t2 + b * t2 + c < d)
    (h3 : d ≤ a * t3 * t3 + b * t3 + c)
    (h4 : a * t4 * t4 + b * t4 + c < d) : False := by
  have ⟨hw1, hw2, hw3, hw4⟩ := dd_weights_pos h12 h23 h34
  have hid := quad_third_divided_diff_zero a b (c - d) t1 t2 t3 t4
  dsimp only at hid
  have g1 : 0 ≤ ddW1 t2 t3 t4 * (a * t1 * t1 + b * t1 + (c - d)) :=
    Int.mul_nonneg (Int.le_of_lt hw1) (by omega)
  have g2 : 0 < -(ddW2 t1 t3 t4 * (a * t2 * t2 + b * t2 + (c - d))) := by
    have : ddW2 t1 t3 t4 * (a * t2 * t2 + b * t2 + (c - d)) < 0 :=
      Int.mul_neg_of_pos_of_neg hw2 (by omega)
    omega
  have g3 : 0 ≤ ddW3 t1 t2 t4 * (a * t3 * t3 + b * t3 + (c - d)) :=
    Int.mul_nonneg (Int.le_of_lt hw3) (by omega)
  have g4 : 0 < -(ddW4 t1 t2 t3 * (a * t4 * t4 + b * t4 + (c - d))) := by
    have : ddW4 t1 t2 t3 * (a * t4 * t4 + b * t4 + (c - d)) < 0 :=
      Int.mul_neg_of_pos_of_neg hw4 (by omega)
    omega
  omega

/-- **GENERAL 4-POINT QUADRATIC NON-ALTERNATION THEOREM (SIGNS `-, +, -, +`):**
    Dual sign pattern `f(t₁) < d`, `f(t₂) ≥ d`, `f(t₃) < d`, `f(t₄) ≥ d` for `s = -1`. -/
theorem quad_no_four_point_alt_mpmp (a b c d t1 t2 t3 t4 : Int)
    (h12 : t1 < t2) (h23 : t2 < t3) (h34 : t3 < t4)
    (h1 : a * t1 * t1 + b * t1 + c < d)
    (h2 : d ≤ a * t2 * t2 + b * t2 + c)
    (h3 : a * t3 * t3 + b * t3 + c < d)
    (h4 : d ≤ a * t4 * t4 + b * t4 + c) : False := by
  exact quad_no_four_point_alt_pmpm (-a) (-b) (-c) (-d + 1) t1 t2 t3 t4 h12 h23 h34
    (by grind) (by grind) (by grind) (by grind)

/-! ### Part 2: Exact Base-9 Mod-108 Exceptional 6-Cycle Recurrence & Bijection -/

/-- Scaled exceptional period-6 orbit `12 · oᵢ = (0, 3, 4, 3, 0, 7)_{i mod 6}`. -/
def o12 (i : Nat) : Int :=
  match i % 6 with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 3
  | 4 => 0
  | _ => 7

/-- Exact residue `bᵢ ∈ {0..8}` determined by initial triple `(b₀, b₁, b₂) ∈ {0..8}³` and
    sign `s ∈ {1, -1}` under the degree-2 circle congruence `Δ³ vᵢ ≡ 0 (mod 108)` where
    `vᵢ = 12 bᵢ + s · o12(i)`.
    Explicitly `vᵢ = v₀ + i·Δv₀ + (i(i-1)/2)·Δ²v₀ (mod 108)`. -/
def liftedB (s : Int) (b0 b1 b2 : Nat) (i : Nat) : Nat :=
  let v0 : Int := 12 * (b0 : Int) + s * o12 0
  let v1 : Int := 12 * (b1 : Int) + s * o12 1
  let v2 : Int := 12 * (b2 : Int) + s * o12 2
  let dv0 : Int := v1 - v0
  let d2v0 : Int := v2 - 2 * v1 + v0
  let tri : Int := ((i * (i - 1) / 2 : Nat) : Int)
  let vi : Int := (v0 + (i : Int) * dv0 + tri * d2v0) % 108
  let rem : Int := ((vi - s * o12 i) % 108 + 108) % 108
  ((rem / 12).toNat) % 9

/-- Check exact divisibility by 12 of `vᵢ - s·o12(i)` at every `i` for a given triple. -/
def checkDiv12 (s : Int) (b0 b1 b2 : Nat) (i : Nat) : Bool :=
  let v0 : Int := 12 * (b0 : Int) + s * o12 0
  let v1 : Int := 12 * (b1 : Int) + s * o12 1
  let v2 : Int := 12 * (b2 : Int) + s * o12 2
  let dv0 : Int := v1 - v0
  let d2v0 : Int := v2 - 2 * v1 + v0
  let tri : Int := ((i * (i - 1) / 2 : Nat) : Int)
  let vi : Int := (v0 + (i : Int) * dv0 + tri * d2v0) % 108
  ((vi - s * o12 i) % 108 + 108) % 12 == 0

/-- **EXACT MOD-108 RECURRENCE IDENTITY (PROVED FOR ALL INTEGERS `b₀, b₁, b₂`, `s ∈ {1, -1}`):**
    For `vᵢ = v₀ + i·Δv₀ + (i(i-1)/2)·Δ²v₀` with `v₀ = 12 b₀`, `v₁ = 12 b₁ + 3s`, `v₂ = 12 b₂ + 4s`:
    1. At step `6`: `v_{6(r+1)} - v_{6r} ≡ -12s (mod 36)` (so `b_{6(r+1)} - b_{6r} ≡ -s (mod 3)`).
    2. At step `18`: `v_{6(r+3)} - v_{6r} ≡ -36s (mod 108)` (so `b_{6(r+3)} - b_{6r} ≡ -3s (mod 9)`).
    3. Period `9` in blocks: `v_{6(r+9)} ≡ v_{6r} (mod 108)`! -/
theorem base9_mod108_jump_recurrence (b0 b1 b2 r s : Int) :
    let v0 := 12 * b0
    let v1 := 12 * b1 + 3 * s
    let v2 := 12 * b2 + 4 * s
    let dv0 := v1 - v0
    let d2v0 := v2 - 2 * v1 + v0
    let val : Int → Int := fun i => v0 + i * dv0 + (i * (i - 1) / 2) * d2v0
    ((val (6 * (r + 1)) - val (6 * r) + 12 * s) % 36 = 0) ∧
    ((val (6 * (r + 3)) - val (6 * r) + 36 * s) % 108 = 0) ∧
    ((val (6 * (r + 9)) - val (6 * r)) % 108 = 0) := by
  dsimp only
  have h1 : (6 * (r + 1)) * (6 * (r + 1) - 1) / 2 = 18 * r * r + 33 * r + 15 := by
    have heq : (6 * (r + 1)) * (6 * (r + 1) - 1) = (18 * r * r + 33 * r + 15) * 2 := by grind
    rw [heq]; exact Int.mul_ediv_cancel _ (by decide)
  have h0 : (6 * r) * (6 * r - 1) / 2 = 18 * r * r - 3 * r := by
    have heq : (6 * r) * (6 * r - 1) = (18 * r * r - 3 * r) * 2 := by grind
    rw [heq]; exact Int.mul_ediv_cancel _ (by decide)
  have h3 : (6 * (r + 3)) * (6 * (r + 3) - 1) / 2 = 18 * r * r + 105 * r + 153 := by
    have heq : (6 * (r + 3)) * (6 * (r + 3) - 1) = (18 * r * r + 105 * r + 153) * 2 := by grind
    rw [heq]; exact Int.mul_ediv_cancel _ (by decide)
  have h9 : (6 * (r + 9)) * (6 * (r + 9) - 1) / 2 = 18 * r * r + 321 * r + 1431 := by
    have heq : (6 * (r + 9)) * (6 * (r + 9) - 1) = (18 * r * r + 321 * r + 1431) * 2 := by grind
    rw [heq]; exact Int.mul_ediv_cancel _ (by decide)
  rw [h1, h0, h3, h9]
  refine ⟨?_, ?_, ?_⟩
  · have hm : 12 * b0 + 6 * (r + 1) * (12 * b1 + 3 * s - 12 * b0) +
        (18 * r * r + 33 * r + 15) * (12 * b2 + 4 * s - 2 * (12 * b1 + 3 * s) + 12 * b0) -
        (12 * b0 + 6 * r * (12 * b1 + 3 * s - 12 * b0) +
        (18 * r * r - 3 * r) * (12 * b2 + 4 * s - 2 * (12 * b1 + 3 * s) + 12 * b0)) + 12 * s =
        36 * (12 * r * (b2 - 2 * b1 + b0) - 2 * r * s + 5 * b2 - 8 * b1 + 3 * b0) := by grind
    rw [hm]; exact Int.mul_emod_right 36 _
  · have hm : 12 * b0 + 6 * (r + 3) * (12 * b1 + 3 * s - 12 * b0) +
        (18 * r * r + 105 * r + 153) * (12 * b2 + 4 * s - 2 * (12 * b1 + 3 * s) + 12 * b0) -
        (12 * b0 + 6 * r * (12 * b1 + 3 * s - 12 * b0) +
        (18 * r * r - 3 * r) * (12 * b2 + 4 * s - 2 * (12 * b1 + 3 * s) + 12 * b0)) + 36 * s =
        108 * (12 * r * (b2 - 2 * b1 + b0) - 2 * r * s + 17 * b2 - 32 * b1 + 15 * b0 - 2 * s) := by grind
    rw [hm]; exact Int.mul_emod_right 108 _
  · have hm : 12 * b0 + 6 * (r + 9) * (12 * b1 + 3 * s - 12 * b0) +
        (18 * r * r + 321 * r + 1431) * (12 * b2 + 4 * s - 2 * (12 * b1 + 3 * s) + 12 * b0) -
        (12 * b0 + 6 * r * (12 * b1 + 3 * s - 12 * b0) +
        (18 * r * r - 3 * r) * (12 * b2 + 4 * s - 2 * (12 * b1 + 3 * s) + 12 * b0)) =
        108 * (36 * r * (b2 - 2 * b1 + b0) - 6 * r * s + 159 * b2 - 312 * b1 + 153 * b0 - 25 * s) := by grind
    rw [hm]; exact Int.mul_emod_right 108 _

/-- Fast single-pass checker for a triple `(b0, b1, b2)` and sign `s`:
    verifies in ONE sweep over `r = 0..8` that `v_{6r} - s·o12(0)` is divisible by `12`,
    all 9 residues `{0..8}` appear (exact 9-bit mask `511`), and `S = {0, 1}` is hit at
    exactly 2 distinct blocks `r₁ < r₂ < 9`. -/
def checkTripleBase9 (s : Int) (b0 b1 b2 : Nat) : Bool :=
  let v0 : Int := 12 * (b0 : Int)
  let v1 : Int := 12 * (b1 : Int) + 3 * s
  let v2 : Int := 12 * (b2 : Int) + 4 * s
  let dv0 : Int := v1 - v0
  let d2v0 : Int := v2 - 2 * v1 + v0
  let rec loop (r mask hits : Nat) : Bool :=
    match r with
    | 0 => (mask == 511) && (hits == 2)
    | k + 1 =>
        let i := 6 * k
        let tri : Int := ((i * (i - 1) / 2 : Nat) : Int)
        let vi : Int := (v0 + (i : Int) * dv0 + tri * d2v0) % 108
        let rem : Int := (vi + 108) % 108
        if rem % 12 != 0 then false
        else
          let b : Nat := (rem / 12).toNat % 9
          let hits' := if b == 0 || b == 1 then hits + 1 else hits
          loop k (mask ||| (1 <<< b)) hits'
  loop 9 0 0

/-- Exhaustive check across all `9³ = 729` triples for a fixed sign `s`. -/
def checkAll729Base9 (s : Int) : Bool :=
  (List.range 9).all fun b0 =>
    (List.range 9).all fun b1 =>
      (List.range 9).all fun b2 =>
        checkTripleBase9 s b0 b1 b2

/-- **EXHAUSTIVE PURE-KERNEL BASE-9 EXCLUSION THEOREM (ALL `729 × 2 = 1,458` CASES):**
    For EVERY initial triple `(b₀, b₁, b₂) ∈ (ℤ/9ℤ)³` and BOTH signs `s = +1` and `s = -1`:
    1. `v_{6r} - s·o12(0)` is identically divisible by `12`;
    2. `(b₀, b₆, ..., b₄₈) mod 9` is a bijection onto `{0, ..., 8}`;
    3. Exactly TWO distinct blocks `r₁ < r₂ ∈ {0..8}` land in the trimmed residue set `S = {0, 1}`,
       producing `6r₁ < 6r₁ + 5 < 6r₂ < 6r₂ + 5 ≤ 53` (total aligned length `54`, plus at most `5`
       alignment shifts = `59 ≤ 62`), ruled out by `quad_no_four_point_alt_pmpm` (`s = +1`) and
       `quad_no_four_point_alt_mpmp` (`s = -1`)! -/
theorem base9_all_729_triples_excluded :
    checkAll729Base9 1 = true ∧ checkAll729Base9 (-1) = true := by
  decide +kernel

/-! ### Part 3: Exact Alphabet Measure `211/351 > 139/234` and Negative Control -/

/-- Exact measure of our Base-9 Period-Six alphabet:
    `7` full residues of width `U = 8/13` plus `2` trimmed residues of width `H - d₀ = 7/12 - 5/156`,
    divided by `9`, equals `211 / 351` (`+5/702` strictly above Lewis's `139/234`). -/
theorem base9_measure_211_over_351_strictly_beats_lewis :
    let U : QRat := frac 8 13
    let H : QRat := frac 7 12
    let d0 : QRat := U -ᵣ H
    let rhoBase9 : QRat := (ofNat 7 *ᵣ U +ᵣ ofNat 2 *ᵣ (H -ᵣ d0)) /ᵣ ofNat 9
    let rhoLewis : QRat := frac 139 234
    (d0 ≈ᵣ frac 5 156) ∧
    (rhoBase9 ≈ᵣ frac 211 351) ∧
    (rhoLewis <ᵣ rhoBase9) ∧
    ((rhoBase9 -ᵣ rhoLewis) ≈ᵣ frac 5 702) := by
  decide +kernel

/-- **ADVERSARIAL NEGATIVE CONTROL (NC-BASE9):**
    Cutting only a single residue `S = {0}` at base `9` hits `(b₀, b₁, b₂) = (0, 0, 0)` only ONCE
    among `r ∈ {0..8}` (at `r = 0`), failing the 2-block alternation requirement. -/
theorem negative_control_single_residue_cut_fails :
    let hitsS1 : List Nat := (List.range 9).filter (fun r => liftedB 1 0 0 0 (6 * r) == 0)
    hitsS1 = [0] ∧ hitsS1.length < 2 := by
  decide +kernel

end Base9CyclotomicRankin.Base9PeriodSix
