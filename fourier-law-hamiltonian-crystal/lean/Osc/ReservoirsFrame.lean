import Osc.Reservoirs
import Osc.LDefs

/-!
# The current between reservoirs, in the rotating frame

`leadMap` in `Defs2` lets the phases of a pair in contact turn with the frequency `ω` and exchanges the states of the other pairs without this rotation. The mean current does not depend on
such a convention. Here the statement is proved for the map in which everything is described in the rotating frame, as in the paper.
-/

open MeasureTheory
noncomputable section
namespace Osc
open Osc.Loc
variable (P : Params) {ℓ : ℕ}

/-- the same crystal, but with a frequency for which an atom makes a whole turn per slot -/
def whole : Params := { P with ω := 2 * Real.pi, hω := by positivity }

/-- then the contact rule of `Defs` is the rule in the rotating frame -/
theorem contact_whole (p i q j : ℝ) : contact (whole P) p i q j = meetL P p i q j := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ c : ℕ, shift (whole P) c = ((2 * (c : ℝ) + 1) ^ 2 - P.m c) / (4 * P.N) + 1 := fun c => by
    unfold shift whole; dsimp only; rw [div_self hπ]
  have hd : digit (whole P) p q = digit P p q := rfl
  have hs : ∀ c, share (whole P) c i j = share P c i j := fun c => rfl
  unfold contact meetL
  simp only [e, hd, hs, show (whole P).N = P.N from rfl, show (whole P).b = P.b from rfl]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · dsimp only; rw [Int.fract_eq_fract]; exact ⟨1, by push_cast; ring⟩
  · dsimp only; rw [Int.fract_eq_fract]; exact ⟨1, by push_cast; ring⟩

/-- one slot of the ring with the conductor, everything in the rotating frame: contact rule (contact) of the paper inside, exchange outside -/
def leadMapRot (A L k : ℕ) (z : State ℓ) : State ℓ :=
  let w := fun x : ZMod ℓ => meetL P (z.1 (first k x)) (z.2 (first k x)) (z.1 (second k x)) (z.2 (second k x))
  (fun a => if inside A L (first k (pairOf k a)) ∧ inside A L (second k (pairOf k a)) then (if isFirst k a then (w (pairOf k a)).1.1 else (w (pairOf k a)).2.1) else z.1 (partner k a),
   fun a => if inside A L (first k (pairOf k a)) ∧ inside A L (second k (pairOf k a)) then (if isFirst k a then (w (pairOf k a)).1.2 else (w (pairOf k a)).2.2) else z.2 (partner k a))

def leadRunRot (A L : ℕ) : ℕ → State ℓ → State ℓ
  | 0 => id
  | k + 1 => leadMapRot P A L (k + 1) ∘ leadRunRot A L k

theorem leadMapRot_eq (A L k : ℕ) (z : State ℓ) : leadMapRot P A L k z = leadMap (whole P) A L k z := by
  unfold leadMapRot leadMap slotMap meet
  simp only [contact_whole]

theorem leadRunRot_eq (A L k : ℕ) : (leadRunRot P A L k : State ℓ → State ℓ) = leadRun (whole P) A L k := by
  induction k with
  | zero => rfl
  | succ k ih => funext z; simp only [leadRunRot, leadRun, Function.comp_apply, ih, leadMapRot_eq]

/-- **The reservoir statement for the map of the paper** (rotating frame), for every frequency `ω`. -/
theorem reservoirs_rot : ∀ Tl Tr B : ℝ, 0 ≤ Tl → 0 ≤ Tr → ∀ L : ℕ, 2 ≤ L → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ A : ℕ, k + 2 ≤ A → A + L + k + 2 ≤ 2 * ℓ →
    ∀ ν : Measure (Field ℓ), IsProbabilityMeasure ν → (∀ a, Integrable (fun J : Field ℓ => J a) ν) →
      (∀ a, site a ≤ A → ∫ J, P.ω * J a ∂ν = Tl) → (∀ a, A + L < site a → ∫ J, P.ω * J a ∂ν = Tr) →
      (∀ a, inside A L a → 0 ≤ ∫ J, P.ω * J a ∂ν ∧ ∫ J, P.ω * J a ∂ν ≤ B) →
    ∀ x : ZMod ℓ, inside A L (first k x) → inside A L (second k x) →
      |∫ z, P.ω * ((leadRunRot P A L (k - 1) z).2 (first k x) - (leadRunRot P A L k z).2 (first k x)) ∂((phases ℓ).prod ν)
        - (Tl - Tr) * ((P.N - 1) / ((P.N + 1) * L - 2))| ≤ ε := by
  intro Tl Tr B hTl hTr L hL ε hε
  have hω := P.hω
  set r : ℝ := 2 * Real.pi / P.ω with hr
  have hr0 : 0 < r := by positivity
  have hrω : 2 * Real.pi = r * P.ω := by rw [hr]; field_simp
  obtain ⟨K, hK⟩ := reservoirs (whole P) (r * Tl) (r * Tr) (r * B) (by positivity) (by positivity) L hL (r * ε) (by positivity)
  refine ⟨K, fun k hk ℓ _ A h1 h2 ν hν hi hl hR hc x hx hy => ?_⟩
  have hm : ∀ a, ∫ J : Field ℓ, (whole P).ω * J a ∂ν = r * ∫ J : Field ℓ, P.ω * J a ∂ν := fun a => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun J => ?_)
    change 2 * Real.pi * J a = _
    rw [hrω]; ring
  have h := hK k hk ℓ inferInstance A h1 h2 ν hν hi (fun a ha => by rw [hm, hl a ha]) (fun a ha => by rw [hm, hR a ha])
    (fun a ha => by rw [hm]; exact ⟨mul_nonneg hr0.le (hc a ha).1, mul_le_mul_of_nonneg_left (hc a ha).2 hr0.le⟩) x hx hy
  have e : ∫ z, leadCurrent (whole P) A L k z (first k x) ∂((phases ℓ).prod ν) =
      r * ∫ z, P.ω * ((leadRunRot P A L (k - 1) z).2 (first k x) - (leadRunRot P A L k z).2 (first k x)) ∂((phases ℓ).prod ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [leadCurrent, leadRunRot_eq]
    change 2 * Real.pi * _ = _
    rw [hrω]; ring
  set I := ∫ z, P.ω * ((leadRunRot P A L (k - 1) z).2 (first k x) - (leadRunRot P A L k z).2 (first k x)) ∂((phases ℓ).prod ν)
  rw [e, show ((whole P).N : ℝ) = P.N from rfl,
    show r * I - (r * Tl - r * Tr) * (((P.N : ℝ) - 1) / (((P.N : ℝ) + 1) * L - 2)) = r * (I - (Tl - Tr) * (((P.N : ℝ) - 1) / (((P.N : ℝ) + 1) * L - 2))) by ring,
    abs_mul, abs_of_pos hr0] at h
  exact le_of_mul_le_mul_left h hr0

end Osc
