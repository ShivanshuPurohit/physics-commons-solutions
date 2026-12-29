import Osc.LDefs
import Osc.Moments

/-! First and second moments of the actions in a local Gibbs state of the chain with local clocks. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace Osc.Loc

variable (P : Params) {L : ℕ} [NeZero L]

theorem isProb_actionsL {t : LField L} (ht : ∀ a, 0 < t a) : IsProbabilityMeasure (actionsL P t) := by
  have : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  unfold actionsL; infer_instance

theorem actionsL_pos {t : LField L} (ht : ∀ a, 0 < t a) : ∀ᵐ J ∂(actionsL P t), ∀ a, 0 < J a := by
  have : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  rw [ae_all_iff]
  exact fun a => (measurePreserving_eval (fun a => expMeasure (P.ω / t a)) a).quasiMeasurePreserving.ae (expMeasure_pos _)

/-- mean of an action -/
theorem actionsL_mean {t : LField L} (ht : ∀ a, 0 < t a) (a : ZMod L) :
    Integrable (fun J : LField L => J a) (actionsL P t) ∧ ∫ J, J a ∂(actionsL P t) = t a / P.ω := by
  have hp : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  obtain ⟨h1, h2⟩ := expMeasure_pow (div_pos P.hω (ht a)) 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_div_div] at h1 h2
  have hmp := measurePreserving_eval (fun a => expMeasure (P.ω / t a)) a
  refine ⟨hmp.integrable_comp_of_integrable h1, ?_⟩
  rw [← h2, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rfl

/-- second moments of the actions -/
theorem actionsL_mul {t : LField L} (ht : ∀ a, 0 < t a) (a b : ZMod L) :
    Integrable (fun J : LField L => J a * J b) (actionsL P t) ∧
      ∫ J, J a * J b ∂(actionsL P t) = (if a = b then 2 else 1) * (t a / P.ω) * (t b / P.ω) := by
  have hp : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  by_cases hab : a = b
  · subst hab
    obtain ⟨h1, h2⟩ := expMeasure_pow (div_pos P.hω (ht a)) 2
    have hmp := measurePreserving_eval (fun a => expMeasure (P.ω / t a)) a
    have e : (fun J : LField L => J a * J a) = fun J => (J a) ^ 2 := funext fun J => by ring
    rw [e, if_pos rfl]
    refine ⟨hmp.integrable_comp_of_integrable h1, ?_⟩
    have : ∫ J : LField L, J a ^ 2 ∂(actionsL P t) = ∫ x, x ^ 2 ∂(expMeasure (P.ω / t a)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]; rfl
    rw [this, h2]
    have := P.hω.ne'; have := (ht a).ne'
    simp [Nat.factorial]; field_simp
  · have hind : IndepFun (fun J : LField L => J a) (fun J : LField L => J b) (actionsL P t) :=
      (iIndepFun_pi (μ := fun a => expMeasure (P.ω / t a)) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hab
    obtain ⟨i1, m1⟩ := actionsL_mean P ht a
    obtain ⟨i2, m2⟩ := actionsL_mean P ht b
    refine ⟨hind.integrable_mul i1 i2, ?_⟩
    rw [if_neg hab, one_mul, ← m1, ← m2]
    exact hind.integral_fun_mul_eq_mul_integral i1.aestronglyMeasurable i2.aestronglyMeasurable

/-- At least two atoms, if neighbouring bonds strike at different times. -/
theorem two_le_of_strikes {t : LField L} (ht : Strikes t) : 2 ≤ L := by
  have h0 := NeZero.ne L
  rcases Nat.lt_or_ge L 2 with h | h
  · have h1 : L = 1 := by omega
    subst h1
    exact absurd (congrArg t (Subsingleton.elim (0 : ZMod 1) (0 + 1))) (ht 0).2
  · exact h

omit [NeZero L] in
/-- Two neighbouring sites are different. -/
theorem succ_ne (h2 : 2 ≤ L) (x : ZMod L) : x + 1 ≠ x := by
  have : Fact (1 < L) := ⟨h2⟩
  simp

end Osc.Loc
