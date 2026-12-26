/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-Style Public Specification (`Challenge.lean`):
Exact statement of the Base-9 Period-Six Exclusion, Repeated-Root Cyclotomic-Delta
Asymptotic Collapse (< 0.38431), and All-`k ≥ 62` / 21-Flagship Rankin Dominance
theorem bundle.
-/

import Base9CyclotomicRankin

namespace Challenge

open Base9CyclotomicRankin.QRat
open Base9CyclotomicRankin.Base9PeriodSix
open Base9CyclotomicRankin.CyclotomicDeltaLifts
open Base9CyclotomicRankin.All963RankinSweep

/-- Canonical public statement of the machine-checked theorem bundle. -/
def MainTheoremBundle : Prop :=
  -- 1. General 4-point quadratic non-alternation (all `t1 < t2 < t3 < t4`)
  (∀ a b c d t1 t2 t3 t4 : Int,
    t1 < t2 → t2 < t3 → t3 < t4 →
    d ≤ a * t1 * t1 + b * t1 + c →
    a * t2 * t2 + b * t2 + c < d →
    d ≤ a * t3 * t3 + b * t3 + c →
    a * t4 * t4 + b * t4 + c < d → False) ∧
  -- 2. Exhaustive Base-9 Period-Six Exclusion (all 729 × 2 triples) & exact width 211/351 > 139/234
  (checkAll729Base9 1 = true ∧ checkAll729Base9 (-1) = true) ∧
  (frac 139 234 <ᵣ frac 211 351) ∧
  -- 3. Unconditional polynomial `ℓ¹`-submultiplicativity `‖A·B‖₁ ≤ ‖A‖₁·‖B‖₁`
  (∀ A B : List Int, polyL1 (polyMul A B) ≤ polyL1 A * polyL1 B) ∧
  -- 4. Asymptotic Rankin-O'Bryant constant collapse: AM-GM (< 0.792482) & Sudler G₃₃ (< 0.38431)
  ((log2Hi 12 (ofNat 3) /ᵣ ofNat 2) <ᵣ frac 792482 1000000) ∧
  (polyPosSum (sudlerG 33) = 3286 ∧ (log2Hi 12 (ofNat 6572) /ᵣ ofNat 33) <ᵣ frac 38431 100000) ∧
  -- 5. All 73 Repeated-Root Confluent-Vandermonde Cyclotomic-Delta milestones certified
  (verifyTier 8 milestonesD8 = true ∧
   verifyTier 16 milestonesD16 = true ∧
   verifyTier 32 milestonesD32 = true ∧
   verifyTier 64 milestonesD64 = true ∧
   verifyTier 128 milestonesD128 = true ∧
   verifyPurePhi2Chain 256 milestonesD256 = true) ∧
  -- 6. Unconditional uniform all-`k ≥ 62` strict stage dominance + 21 flagship exact interval crowns
  (∀ k : Nat, 62 ≤ k → (∀ d : Nat, zachStage k d ≤ᵣ ourStage k d) ∧ zachStage k 16 <ᵣ ourStage k 16) ∧
  (flagshipRows.all checkFlagship = true)

end Challenge
