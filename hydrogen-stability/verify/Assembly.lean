import HydrogenMatter
import Mathlib

/-!
  Integer accounting for the interval estimates and the link to the exact
  hydrogen statement. The analytic estimates are explicit hypotheses here.
  No Lean proof of the C++ verifier or those estimates is asserted.
-/

open HydrogenMatter MeasureTheory
namespace HydrogenFinite

-- Rows are printed by the verifier. Columns are electron, proton and total
-- caps, then finite ray, infinite ray, electron, averaging and pair prices
-- rounded upwards in units of one millionth of a Hartree.
def trials : List (List ℕ) := [
  [ 2, 2, 4, 532161, 504067, 210292, 6036, 4898 ], -- a2
  [ 2, 3, 5, 285163, 283806, 487709, 6051, 6694 ], -- b2
  [ 3, 3, 6, 580477, 560466, 241688, 7266, 5000 ], -- a3
  [ 3, 12, 14, 332249, 326998, 533954, 7706, 13619 ], -- b3
  [ 4, 4, 8, 613090, 598342, 251531, 4898, 3988 ], -- a4
  [ 4, 6, 10, 367662, 366576, 520111, 6533, 4222 ], -- b4
  [ 5, 5, 10, 612544, 600412, 272647, 9133, 3670 ], -- a5
  [ 5, 7, 12, 404744, 400609, 496408, 9168, 3542 ], -- b5
  [ 6, 6, 12, 608251, 598027, 291046, 12168, 3449 ], -- a6
  [ 6, 10, 14, 433393, 425396, 477786, 12206, 3527 ], -- b6
  [ 7, 7, 14, 601500, 588594, 309948, 14206, 3274 ], -- a7
  [ 10, 6, 14, 643264, 624124, 307135, 20206, 3422 ], -- a8
  [ 12, 4, 14, 679231, 648966, 311135, 36206, 3261 ], -- a9
]

abbrev sector (n p : ℕ) := 2 ≤ n ∧ 1 ≤ p ∧ (p ≥ 2 ∨ n = 2) ∧ n + p ≤ 14

abbrev fits (n p : ℕ) (r : List ℕ) :=
  r.length = 8 ∧ n ≤ r.getD 0 0 ∧ p ≤ r.getD 1 0 ∧ n+p ≤ r.getD 2 0

def cost (n p : ℕ) (r : List ℕ) :=
  (p-1) * r.getD 3 0 + r.getD 4 0 + n * r.getD 5 0 + r.getD 6 0 +
  (n/2) * ((n-1)/2) * r.getD 7 0

set_option maxHeartbeats 0 in
theorem coverage : ∀ n p : Fin 15, sector n p →
    ∃ r ∈ trials, fits n p r ∧ cost n p r ≤ 494000 * (n.val+p.val-1) := by
  decide +kernel

/-- The one-electron square and the one-proton estimate of the paper. -/
def Minority : Prop :=
  ∀ n p : ℕ, 1 ≤ n → 1 ≤ p → 3 ≤ n+p → n+p ≤ 14 → (n = 1 ∨ (p = 1 ∧ 3 ≤ n)) →
    LowerBound n p (-(49/100 * ((n : ℝ)+p-1)))

/-- Equation (8.1) with the outward-rounded costs. Use only prices within
the scaling budget of one half per particle after subtracting one. -/
def RayBounds : Prop :=
  ∀ n p : ℕ, sector n p → ∀ r ∈ trials, fits n p r → cost n p r ≤ 500000 * (n+p-1) →
    LowerBound n p (-((cost n p r : ℝ)/1000000))

theorem one_species {n p : ℕ} (h : n = 0 ∨ p = 0) : LowerBound n p 0 := by
  intro ψ _
  rw [zero_mul]
  apply add_nonneg
  · unfold kinetic
    refine Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg ?_ (by norm_num)) ?_
    · cases i <;> norm_num [invMass, protonMass]
    · refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _
  · unfold coulomb
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    split
    · exact le_rfl
    · refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
      rcases h with rfl | rfl <;> cases i <;> cases j <;>
        first | exact isEmptyElim (by assumption : Fin 0) | norm_num [charge]

theorem weaken {n p : ℕ} {a b : ℝ} (h : LowerBound n p a) (hle : b ≤ a) :
    LowerBound n p b := by
  intro ψ hadm
  have hm : 0 ≤ mass ψ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hle hm).trans (h ψ hadm)

theorem gap : (247 / 500 : ℝ) < 99 / 100 * atomBinding := by
  norm_num [atomBinding, protonMass]

theorem assemble (bulk : PerParticleBound (92101 / 100000))
    (minority : Minority) (rays : RayBounds) : SharpStability := by
  refine ⟨247/500, by norm_num, by norm_num [atomBinding, protonMass], ?_⟩
  intro n p hv ha
  simp only [ne_eq, Prod.mk.injEq] at hv ha
  have hN : (1 : ℝ) ≤ (n : ℝ)+p := by exact_mod_cast (show 1 ≤ n+p by omega)
  by_cases h : n = 0 ∨ p = 0
  · exact weaken (one_species h) (by linarith)
  by_cases hb : 15 ≤ n+p
  · have h15 : (15 : ℝ) ≤ (n : ℝ)+p := by exact_mod_cast hb
    refine weaken (bulk n p) ?_
    unfold atomBinding protonMass
    linarith
  by_cases hm : n = 1 ∨ (p = 1 ∧ 3 ≤ n)
  · exact weaken (minority n p (by omega) (by omega) (by omega) (by omega) hm) (by linarith)
  have hs : sector n p := by unfold sector; omega
  obtain ⟨r, hr, hfit, hcost⟩ := coverage ⟨n, by omega⟩ ⟨p, by omega⟩ hs
  change cost n p r ≤ 494000 * (n+p-1) at hcost
  have he := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at he
  norm_num at he
  exact weaken (rays n p hs r hr hfit (by omega)) (by linarith)

#print axioms gap
#print axioms coverage
#print axioms assemble
end HydrogenFinite
