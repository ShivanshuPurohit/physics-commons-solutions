import Osc.Basic

/-! First and second moments of the exponential law and of the actions in a local Gibbs state. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace Osc

/-- `∫ x^n` against the exponential law with rate `r` is `n!/r^n`, and the integral converges. -/
theorem expMeasure_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (expMeasure r) ∧ ∫ x, x ^ n ∂(expMeasure r) = n.factorial / r ^ n := by
  have hd : expMeasure r = volume.withDensity fun x => ENNReal.ofReal (exponentialPDFReal r x) := rfl
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (exponentialPDFReal r x) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hpdf : ∀ x, (ENNReal.ofReal (exponentialPDFReal r x)).toReal • x ^ n = (Ici (0 : ℝ)).indicator (fun x => r * (x ^ n * Real.exp (-(r * x)))) x := by
    intro x
    rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x), smul_eq_mul]
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
      simp only [exponentialPDFReal, gammaPDFReal, if_pos hx]
      simp [Real.Gamma_one]; ring
    · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]
      simp only [exponentialPDFReal, gammaPDFReal, if_neg hx, zero_mul]
  have hG : ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(r * x)) = n.factorial / r ^ (n + 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hr
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
    have h2 : (1 / r) ^ ((n : ℝ) + 1) = 1 / r ^ (n + 1) := by
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div, inv_pow, one_div]
    rw [h2] at h
    rw [show (n.factorial : ℝ) / r ^ (n + 1) = 1 / r ^ (n + 1) * n.factorial by ring, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [Real.rpow_natCast]
  have hI : IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(r * x))) (Ioi 0) := by
    by_contra h
    have h0 := integral_undef h
    rw [hG] at h0
    have : (0 : ℝ) < n.factorial / r ^ (n + 1) := by positivity
    linarith
  constructor
  · rw [hd, integrable_withDensity_iff_integrable_smul' hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [hpdf]
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hI.const_mul r
  · rw [hd, integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [hpdf]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul, hG]
    field_simp
    ring

theorem expMeasure_pos (r : ℝ) : ∀ᵐ x ∂(expMeasure r), 0 < x := by
  have hd : expMeasure r = volume.withDensity fun x => ENNReal.ofReal (exponentialPDFReal r x) := rfl
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (exponentialPDFReal r x) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [hd, ae_withDensity_iff hm]
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with x hx h
  by_contra hle
  have hx' : x < 0 := lt_of_le_of_ne (not_lt.mp hle) hx
  exact h (by simp [exponentialPDFReal, gammaPDFReal, not_le.mpr hx'])

variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

theorem isProb_actions {t : Field ℓ} (ht : ∀ a, 0 < t a) : IsProbabilityMeasure (actions P t) := by
  have : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  unfold actions; infer_instance

theorem actions_pos {t : Field ℓ} (ht : ∀ a, 0 < t a) : ∀ᵐ J ∂(actions P t), ∀ a, 0 < J a := by
  have : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  rw [ae_all_iff]
  exact fun a => (measurePreserving_eval (fun a => expMeasure (P.ω / t a)) a).quasiMeasurePreserving.ae (expMeasure_pos _)

/-- mean of an action -/
theorem actions_mean {t : Field ℓ} (ht : ∀ a, 0 < t a) (a : Atom ℓ) :
    Integrable (fun J : Field ℓ => J a) (actions P t) ∧ ∫ J, J a ∂(actions P t) = t a / P.ω := by
  have hp : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  obtain ⟨h1, h2⟩ := expMeasure_pow (div_pos P.hω (ht a)) 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_div_div] at h1 h2
  have hmp := measurePreserving_eval (fun a => expMeasure (P.ω / t a)) a
  refine ⟨hmp.integrable_comp_of_integrable h1, ?_⟩
  rw [← h2, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rfl

/-- second moments of the actions -/
theorem actions_mul {t : Field ℓ} (ht : ∀ a, 0 < t a) (a b : Atom ℓ) :
    Integrable (fun J : Field ℓ => J a * J b) (actions P t) ∧
      ∫ J, J a * J b ∂(actions P t) = (if a = b then 2 else 1) * (t a / P.ω) * (t b / P.ω) := by
  have hp : ∀ a, IsProbabilityMeasure (expMeasure (P.ω / t a)) := fun a => isProbabilityMeasure_expMeasure (div_pos P.hω (ht a))
  by_cases hab : a = b
  · subst hab
    obtain ⟨h1, h2⟩ := expMeasure_pow (div_pos P.hω (ht a)) 2
    have hmp := measurePreserving_eval (fun a => expMeasure (P.ω / t a)) a
    have e : (fun J : Field ℓ => J a * J a) = fun J => (J a) ^ 2 := funext fun J => by ring
    rw [e, if_pos rfl]
    refine ⟨hmp.integrable_comp_of_integrable h1, ?_⟩
    have : ∫ J : Field ℓ, J a ^ 2 ∂(actions P t) = ∫ x, x ^ 2 ∂(expMeasure (P.ω / t a)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]; rfl
    rw [this, h2]
    have := P.hω.ne'; have := (ht a).ne'
    simp [Nat.factorial]; field_simp
  · have hind : IndepFun (fun J : Field ℓ => J a) (fun J : Field ℓ => J b) (actions P t) :=
      (iIndepFun_pi (μ := fun a => expMeasure (P.ω / t a)) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hab
    obtain ⟨i1, m1⟩ := actions_mean P ht a
    obtain ⟨i2, m2⟩ := actions_mean P ht b
    refine ⟨hind.integrable_mul i1 i2, ?_⟩
    rw [if_neg hab, one_mul, ← m1, ← m2]
    exact hind.integral_fun_mul_eq_mul_integral i1.aestronglyMeasurable i2.aestronglyMeasurable

end Osc
