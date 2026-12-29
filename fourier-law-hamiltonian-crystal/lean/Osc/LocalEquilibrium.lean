import Osc.Defs2
import Osc.Visits

/-!
# Local equilibrium

The shadow of the crystal starts as a field of independent exponential variables with mean one, and it is moved by the same digits as the energies. We prove
that it stays such a field, independent of the uniform phases, and that the energy of an atom is the local temperature times its shadow up to a mean square
error `C/ℓ`.

* The shadow. A field that is a function of the actions at time zero and is then moved by the digits of the crystal has the law of the chain with independent
  digits (`map_chain`, from the fresh digits). This chain preserves the law of independent exponential variables of mean one (`avg_expo`), because the Fourier
  transforms of the new energies of a pair, averaged over the digit, form a telescoping sum (`mean_fourier`).
* Mean energies. They move like the probabilities of a random walk. The solution of the heat equation, taken at the shifted places `pos` of the file `Visits`,
  satisfies the same recursion up to `O(ℓ⁻³)` (`meanEnergy_close`).
* The mean square. Fix `k` and an atom `z`, and let `t` be the mean energy of `z` after `k` slots. The field `energy - t * shadow` is moved by the digits too,
  because a slot is linear. At time zero its second moments are products of the means, up to a factor 2 on the diagonal. Such a product structure is lost only
  where two quanta of energy sit on a common pair, by `O(ℓ⁻²)` each time, and up to slot `k` this happens `O(ℓ + k/ℓ)` times (`twoPoint_law_le` in the file
  `Visits`). The mean of the field at `z` after `k` slots is zero, so its mean square there is `O(1/ℓ)` (`square_le`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ}

namespace LocalEquilibriumAux
open VisitsAux

/-! ### The exponential law -/

/-- Fourier transform of the exponential law. -/
theorem fourier_exp {r : ℝ} (hr : 0 < r) (ξ : ℝ) : ∫ x : ℝ, Complex.exp ((ξ * x : ℝ) * Complex.I) ∂(expMeasure r) = r / (r - ξ * Complex.I) := by
  have hd : expMeasure r = volume.withDensity fun x => ENNReal.ofReal (exponentialPDFReal r x) := rfl
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (exponentialPDFReal r x) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have hpdf : ∀ x : ℝ, (ENNReal.ofReal (exponentialPDFReal r x)).toReal • Complex.exp ((ξ * x : ℝ) * Complex.I) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ => (r : ℂ) * Complex.exp ((-r + ξ * Complex.I) * x)) x := by
    intro x
    rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x)]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx)]
      simp only [exponentialPDFReal, gammaPDFReal, if_pos hx, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx)]
      simp only [exponentialPDFReal, gammaPDFReal, if_neg hx, zero_smul]
  have hre : (-r + ξ * Complex.I : ℂ).re < 0 := by simpa using hr
  have hne : (r - ξ * Complex.I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; exact hr.ne' this
  have hne' : (-r + ξ * Complex.I : ℂ) ≠ 0 := fun h => hne (by linear_combination -h)
  rw [hd, integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [hpdf]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

instance isProb_exp_one : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- An exponential variable divided by its mean has the mean one. -/
theorem map_mul_exp {r : ℝ} (hr : 0 < r) : Measure.map (fun x => r * x) (expMeasure r) = expMeasure 1 := by
  have h1 := isProbabilityMeasure_expMeasure hr
  have h2 : IsProbabilityMeasure (Measure.map (fun x => r * x) (expMeasure r)) := Measure.isProbabilityMeasure_map (by fun_prop)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  have e1 := fourier_exp hr (r * ξ)
  have e2 := fourier_exp one_pos ξ
  rw [charFun_map_mul, charFun_apply_real, charFun_apply_real]
  push_cast at e1 e2 ⊢
  rw [e1, e2, mul_assoc, ← mul_one_sub, div_mul_cancel_left₀ hr', one_div]

theorem one_sub_ne (x : ℝ) : (1 - x * Complex.I : ℂ) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this

/-- A telescoping sum. -/
theorem sum_inv_mul (u v : ℂ) (h : ∀ c : ℕ, u + c * v ≠ 0) (n : ℕ) :
    ∑ c ∈ Finset.range n, (u + (c + 1 : ℕ) * v)⁻¹ * (u + c * v)⁻¹ = n * ((u + n * v)⁻¹ * u⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := h 0
    have h1 := h n
    have h2 := h (n + 1)
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    have e : (n : ℂ) * (u + (n + 1 : ℕ) * v) + u = (n + 1 : ℕ) * (u + n * v) := by push_cast; ring
    rw [Finset.sum_range_succ, ih]
    generalize u + (n + 1 : ℕ) * v = w at *
    generalize u + n * v = p at *
    field_simp
    linear_combination e

open StepAux in
/-- **One pair.** The mean over the digit of the Fourier transforms of the new energies is the Fourier transform of the old ones. -/
theorem mean_fourier (ξ η : ℝ) :
    (P.N : ℂ)⁻¹ * ∑ j : Fin P.N, (1 - (ξ * lo P false (j : ℕ) + η * lo P true (j : ℕ) : ℝ) * Complex.I)⁻¹ *
      (1 - (ξ * hi P false (j : ℕ) + η * hi P true (j : ℕ) : ℝ) * Complex.I)⁻¹ = (1 - ξ * Complex.I)⁻¹ * (1 - η * Complex.I)⁻¹ := by
  have hN : (P.N : ℂ) ≠ 0 := by exact_mod_cast P.N_pos.ne'
  have hN' : (P.N : ℝ) ≠ 0 := P.N_pos.ne'
  -- the coefficients form an arithmetic progression from `η` to `ξ`
  have hlo : ∀ j : ℕ, (1 - (ξ * lo P false j + η * lo P true j : ℝ) * Complex.I : ℂ) =
      (1 - η * Complex.I) + (j + 1 : ℕ) * (-(ξ - η) / P.N * Complex.I) := by
    intro j; simp only [lo, Bool.false_eq_true, if_false, if_true]; push_cast; field_simp; ring
  have hhi : ∀ j : ℕ, (1 - (ξ * hi P false j + η * hi P true j : ℝ) * Complex.I : ℂ) =
      (1 - η * Complex.I) + j * (-(ξ - η) / P.N * Complex.I) := by
    intro j; simp only [hi, Bool.false_eq_true, if_false, if_true]; push_cast; field_simp; ring
  simp_rw [hlo, hhi]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((1 - η * Complex.I : ℂ) + (j + 1 : ℕ) * (-(ξ - η) / P.N * Complex.I))⁻¹ *
    ((1 - η * Complex.I) + j * (-(ξ - η) / P.N * Complex.I))⁻¹) P.N, sum_inv_mul _ _ (fun c => by rw [← hhi]; exact one_sub_ne _),
    inv_mul_cancel_left₀ hN]
  congr 2
  field_simp
  ring

/-- Independent exponential variables of mean one for all atoms. -/
abbrev expo (ℓ : ℕ) [NeZero ℓ] : Measure (Field ℓ) := Measure.pi fun _ => expMeasure 1

variable [NeZero ℓ]

/-- In a local Gibbs state the energies in units of the local temperature are independent exponential variables of mean one. -/
theorem map_actions {t : Field ℓ} (ht : ∀ a, 0 < t a) : Measure.map (fun (J : Field ℓ) a => P.ω * J a / t a) (actions P t) = expo ℓ := by
  have h : ∀ a, Measure.map (fun x => P.ω * x / t a) (expMeasure (P.ω / t a)) = expMeasure 1 := fun a => by
    rw [← map_mul_exp (div_pos P.hω (ht a))]; congr 1; funext x; ring
  have : ∀ a, SigmaFinite (Measure.map (fun x => P.ω * x / t a) (expMeasure (P.ω / t a))) := fun a => by rw [h]; infer_instance
  unfold actions
  rw [Measure.pi_map_pi (f := fun a x => P.ω * x / t a) fun a => by fun_prop]
  simp only [h]

/-- Fourier transform of the law `expo`. -/
theorem fourier_expo (ξ : Field ℓ) : ∫ J : Field ℓ, Complex.exp ((∑ a, ξ a * J a : ℝ) * Complex.I) ∂(expo ℓ) = ∏ a, (1 - ξ a * Complex.I)⁻¹ := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Atom ℓ => expMeasure 1) fun a (x : ℝ) => Complex.exp ((ξ a * x : ℝ) * Complex.I)
  have e : ∀ J : Field ℓ, Complex.exp ((∑ a, ξ a * J a : ℝ) * Complex.I) = ∏ a, Complex.exp ((ξ a * J a : ℝ) * Complex.I) := fun J => by
    rw [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
  simp_rw [e]
  rw [h]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [fourier_exp one_pos, Complex.ofReal_one, one_div]

/-- A product over the atoms is a product over the pairs of slot `k`. -/
theorem prod_pairs {M : Type*} [CommMonoid M] (k : ℕ) (f : Atom ℓ → M) : ∏ a, f a = ∏ x : ZMod ℓ, f (first k x) * f (second k x) := by
  rw [← (pairEquiv (ℓ := ℓ) k).prod_comp f, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [pairEquiv, mul_comm]

open StepAux in
/-- **Invariance.** A slot with independent uniform digits does not change the law of independent exponential variables of mean one. -/
theorem avg_expo (k : ℕ) : avg P (slotJ P k) (expo ℓ) = expo ℓ := by
  have hfin : IsFiniteMeasure (avg P (slotJ P k) (expo ℓ)) := DigitsAux.isFiniteMeasure_avg P _ _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  -- the functional `L` has the coefficients `ξ`
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Field ℓ, ∀ J, L J = ∑ a, ξ a * J a :=
    ⟨fun a => L fun b => if a = b then 1 else 0, fun J => (LinearMap.pi_apply_eq_sum_univ L.toLinearMap J).trans (by simp [mul_comm])⟩
  simp only [charFunDual_apply, hξ]
  rw [fourier_expo]
  have hmeas : Measurable fun J : Field ℓ => Complex.exp ((∑ a, ξ a * J a : ℝ) * Complex.I) := by fun_prop
  have hbound : ∀ J : Field ℓ, ‖Complex.exp ((∑ a, ξ a * J a : ℝ) * Complex.I)‖ ≤ 1 := fun J => by rw [Complex.norm_exp_ofReal_mul_I]
  -- for given digits the Fourier transform is a product over the pairs
  have hc : ∀ c : ZMod ℓ → Fin P.N, ∫ J : Field ℓ, Complex.exp ((∑ a, ξ a * J a : ℝ) * Complex.I) ∂(Measure.map (slotJ P k c) (expo ℓ)) =
      ∏ x : ZMod ℓ, (1 - (ξ (first k x) * lo P false (c x : ℕ) + ξ (second k x) * lo P true (c x : ℕ) : ℝ) * Complex.I)⁻¹ *
        (1 - (ξ (first k x) * hi P false (c x : ℕ) + ξ (second k x) * hi P true (c x : ℕ) : ℝ) * Complex.I)⁻¹ := by
    intro c
    rw [integral_map (Osc.measurable_slotJ P k c).aemeasurable hmeas.aestronglyMeasurable]
    let η : Field ℓ := fun a => if isFirst k a then
        ξ (first k (pairOf k a)) * lo P false (c (pairOf k a) : ℕ) + ξ (second k (pairOf k a)) * lo P true (c (pairOf k a) : ℕ)
      else ξ (first k (pairOf k a)) * hi P false (c (pairOf k a) : ℕ) + ξ (second k (pairOf k a)) * hi P true (c (pairOf k a) : ℕ)
    have e : ∀ J : Field ℓ, ∑ a, ξ a * slotJ P k c J a = ∑ a, η a * J a := by
      intro J
      rw [sum_pairs k, sum_pairs k]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : slotJ P k c J (first k x) = _ := slotJ_pair P k c J x false
      have h2 : slotJ P k c J (second k x) = _ := slotJ_pair P k c J x true
      rw [h1, h2]
      simp only [η, isFirst_first, not_isFirst_second, pairOf_first, pairOf_second, if_true, if_false]
      ring
    simp_rw [e]
    rw [fourier_expo, prod_pairs k]
    simp only [η, isFirst_first, not_isFirst_second, pairOf_first, pairOf_second, if_true, if_false]
  unfold avg
  rw [integral_smul_measure, integral_finsetSum_measure fun c _ => ?_]
  · -- the mean over all digits is the product of the means over the digit of each pair
    simp_rw [hc]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : ZMod ℓ => (Finset.univ : Finset (Fin P.N))) (fun x j =>
      (1 - (ξ (first k x) * lo P false (j : ℕ) + ξ (second k x) * lo P true (j : ℕ) : ℝ) * Complex.I)⁻¹ *
        (1 - (ξ (first k x) * hi P false (j : ℕ) + ξ (second k x) * hi P true (j : ℕ) : ℝ) * Complex.I)⁻¹), prod_pairs k]
    refine Eq.trans ?_ (Finset.prod_congr rfl fun x _ => mean_fourier P (ξ (first k x)) (ξ (second k x)))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
    simp [Complex.real_smul]
  · exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)

/-- The law `expo` is preserved by any number of slots. -/
theorem law_expo (k : ℕ) : law P (expo ℓ) k = expo ℓ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [law, ih, avg_expo]

/-! ### Fields that are moved by the digits of the crystal -/

/-- A field that is a function `u` of the actions at time zero and is then moved by the digits of the crystal. -/
def chain (u : Field ℓ → Field ℓ) (z : State ℓ) : ℕ → Field ℓ
  | 0 => u z.2
  | k + 1 => slotJ P (k + 1) (digits P (k + 1) (run P k z).1) (chain u z k)

theorem measurable_chain {u : Field ℓ → Field ℓ} (hu : Measurable u) (k : ℕ) : Measurable fun z : State ℓ => chain P u z k := by
  induction k with
  | zero => exact hu.comp measurable_snd
  | succ k ih =>
    have h : Measurable fun p : (ZMod ℓ → Fin P.N) × Field ℓ => slotJ P (k + 1) p.1 p.2 :=
      measurable_from_prod_countable_right fun c => measurable_slotJ P (k + 1) c
    exact h.comp (((DigitsAux.measurable_digits P (k + 1)).comp (measurable_run P k).fst).prodMk ih)

/-- **Law of a moved field.** After `k` slots the phases are uniform and independent of the field, and the field has the law of the chain with independent
digits. -/
theorem map_chain (ν : Measure (Field ℓ)) [IsFiniteMeasure ν] {u : Field ℓ → Field ℓ} (hu : Measurable u) (k : ℕ) :
    Measure.map (fun z : State ℓ => ((run P k z).1, chain P u z k)) ((phases ℓ).prod ν) = (phases ℓ).prod (law P (Measure.map u ν) k) := by
  have hp := isProb_phases (ℓ := ℓ)
  have hJ : ∀ k, Measurable fun z : State ℓ => ((run P k z).1, ((run P k z).2, chain P u z k)) := fun k =>
    (measurable_run P k).fst.prodMk ((measurable_run P k).snd.prodMk (measurable_chain P hu k))
  -- the joint law `ρ` of the actions and the field
  obtain ⟨ρ, hρ, h1, h2⟩ : ∃ ρ : Measure (Field ℓ × Field ℓ), IsFiniteMeasure ρ ∧
      Measure.map (fun z : State ℓ => ((run P k z).1, ((run P k z).2, chain P u z k))) ((phases ℓ).prod ν) = (phases ℓ).prod ρ ∧
      Measure.map Prod.snd ρ = law P (Measure.map u ν) k := by
    induction k with
    | zero =>
      have hg : Measurable fun J : Field ℓ => (J, u J) := measurable_id.prodMk hu
      refine ⟨Measure.map (fun J => (J, u J)) ν, inferInstance, ?_, ?_⟩
      · have h := Measure.map_prod_map (phases ℓ) ν measurable_id hg
        rw [Measure.map_id] at h
        rw [h]
        rfl
      · rw [Measure.map_map measurable_snd hg]; rfl
    | succ k ih =>
      obtain ⟨ρ, hρ, h1, h2⟩ := ih
      have hG : ∀ c, Measurable fun v : Field ℓ × Field ℓ => (slotJ P (k + 1) c v.1, slotJ P (k + 1) c v.2) := fun c =>
        ((measurable_slotJ P (k + 1) c).comp measurable_fst).prodMk ((measurable_slotJ P (k + 1) c).comp measurable_snd)
      have hκ : Measurable fun v : Field ℓ × Field ℓ => DigitsAux.push P (k + 1) v.1 := (DigitsAux.measurable_push P (k + 1)).comp measurable_fst
      refine ⟨avg P (fun c v => (slotJ P (k + 1) c v.1, slotJ P (k + 1) c v.2)) ρ, DigitsAux.isFiniteMeasure_avg P _ ρ, ?_, ?_⟩
      · -- the digits of the slot are fresh, and they move both fields
        rw [← DigitsAux.map_fresh P (k + 1) ρ _ hκ _ hG, ← h1, Measure.map_map (DigitsAux.measurable_fresh P (k + 1) hκ hG) (hJ k)]
        congr 1
      · rw [law, ← h2]
        unfold avg
        rw [Measure.map_smul, Measure.map_finset_sum' measurable_snd.aemeasurable]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Measure.map_map measurable_snd (hG c), Measure.map_map (measurable_slotJ P (k + 1) c) measurable_snd]
        rfl
  have h3 : (fun z : State ℓ => ((run P k z).1, chain P u z k)) = Prod.map id Prod.snd ∘ fun z => ((run P k z).1, ((run P k z).2, chain P u z k)) := rfl
  rw [h3, ← Measure.map_map (measurable_id.prodMap measurable_snd) (hJ k), h1, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, h2]

omit [NeZero ℓ] in
theorem shadow_eq_chain (T₀ : ℝ → ℝ) (z : State ℓ) (k : ℕ) : shadow P T₀ z k = chain P (fun J a => P.ω * J a / T₀ (place a)) z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shadow, chain, ih]

omit [NeZero ℓ] in
/-- The energies minus `t` times the shadow are also moved by the digits, because a slot is linear. -/
theorem chain_sub (T₀ : ℝ → ℝ) (t : ℝ) (z : State ℓ) (k : ℕ) :
    chain P (fun J a => P.ω * J a - t * (P.ω * J a / T₀ (place a))) z k = fun a => P.ω * (run P k z).2 a - t * shadow P T₀ z k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext a
    rw [chain, ih, shadow, GreenKuboAux.run_succ_snd]
    unfold slotJ share
    split_ifs <;> ring

/-! ### Mean energies -/

/-- The mean value theorem on a symmetric interval. -/
theorem abs_sub_le_of_deriv {g g' : ℝ → ℝ} {r M : ℝ} (h : ∀ u, |u| ≤ r → HasDerivAt g (g' u) u) (hb : ∀ u, |u| ≤ r → |g' u| ≤ M) {u : ℝ}
    (hu : |u| ≤ r) : |g u - g 0| ≤ M * |u| := by
  have hr : 0 ≤ r := (abs_nonneg u).trans hu
  have h1 := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := M) (x := 0) (y := u)
    (fun x hx => (h x (abs_le.mpr hx)).hasDerivWithinAt) (fun x hx => hb x (abs_le.mpr hx)) ⟨by linarith, hr⟩ (abs_le.mp hu)
  simpa using h1

/-- Taylor's formula of second order. -/
theorem taylor_two {f f₁ f₂ f₃ : ℝ → ℝ} {B : ℝ} (h1 : ∀ x, HasDerivAt f (f₁ x) x) (h2 : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h3 : ∀ x, HasDerivAt f₂ (f₃ x) x) (hB : ∀ x, |f₃ x| ≤ B) (y d : ℝ) :
    |f (y + d) - (f y + d * f₁ y + d ^ 2 / 2 * f₂ y)| ≤ B * |d| ^ 3 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have s2 : ∀ u, |u| ≤ |d| → |f₂ (y + u) - f₂ y| ≤ B * |d| := fun u hu => by
    have h := abs_sub_le_of_deriv (g := fun u => f₂ (y + u)) (g' := fun u => f₃ (y + u)) (r := |d|) (M := B)
      (fun u _ => (h3 (y + u)).comp_const_add y u) (fun u _ => hB _) hu
    simp only [add_zero] at h
    exact h.trans (by gcongr)
  have s1 : ∀ u, |u| ≤ |d| → |f₁ (y + u) - (f₁ y + u * f₂ y)| ≤ B * |d| * |d| := fun u hu => by
    have h := abs_sub_le_of_deriv (g := fun u => f₁ (y + u) - (f₁ y + u * f₂ y)) (g' := fun u => f₂ (y + u) - f₂ y) (r := |d|) (M := B * |d|)
      (fun u _ => (((h2 (y + u)).comp_const_add y u).fun_sub (((hasDerivAt_id' u).mul_const (f₂ y)).const_add (f₁ y))).congr_deriv (by simp)) s2 hu
    simp only [add_zero, zero_mul, sub_self, sub_zero] at h
    exact h.trans (by gcongr)
  have h := abs_sub_le_of_deriv (g := fun u => f (y + u) - (f y + u * f₁ y + u ^ 2 / 2 * f₂ y)) (g' := fun u => f₁ (y + u) - (f₁ y + u * f₂ y))
    (r := |d|) (M := B * |d| * |d|) (fun u _ => (((h1 (y + u)).comp_const_add y u).fun_sub ((((hasDerivAt_id' u).mul_const (f₁ y)).const_add (f y)).fun_add
      ((((hasDerivAt_id' u).fun_pow 2).div_const 2).mul_const (f₂ y)))).congr_deriv (by simp)) s1 le_rfl
  simp only [add_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self, sub_zero] at h
  exact h.trans (le_of_eq (by ring))

/-- Mean energies after `k` slots: a quantum of energy moves to the partner with probability `σ`. -/
def meanEnergy (T₀ : ℝ → ℝ) : ℕ → Field ℓ
  | 0 => fun a => T₀ (place a)
  | k + 1 => fun a => (1 - P.σ) * meanEnergy T₀ k a + P.σ * meanEnergy T₀ k (partner (k + 1) a)

theorem periodic_int {D : ℝ} {T : ℝ → ℝ → ℝ} (hT : SmoothSolution D T) (s x : ℝ) (n : ℤ) : T s (x + n) = T s x := by
  have h := (show Function.Periodic (T s) 1 from hT.periodic s).int_mul n x
  rwa [mul_one] at h

/-- **Mean energies.** Up to the time `S (2ℓ)²` the mean energy of an atom differs from the solution of the heat equation by `O(1/ℓ)`, and the mean energies of
two neighbours differ by `O(1/ℓ)`. -/
theorem meanEnergy_close {T : ℝ → ℝ → ℝ} (hT : SmoothSolution P.D T) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 → ∀ a : Atom ℓ,
      |meanEnergy P (T 0) k a - T (k / (2 * ℓ) ^ 2) (place a)| ≤ C / (2 * ℓ) ∧
      ∀ j : ℕ, |meanEnergy P (T 0) k a - meanEnergy P (T 0) k (partner j a)| ≤ C / (2 * ℓ) := by
  obtain ⟨T₁, T₂, T₃, T₄, B, hB⟩ := hT.smooth
  have hD0 : 0 ≤ P.D := P.D_pos.le
  have hD1 := D_le_half P
  have hσ0 := P.σ_pos.le
  have hσ1 : 0 ≤ 1 - P.σ := by linarith [P.σ_lt_one]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl 0).2.2.2.2.2.2.1
  -- the solution is Lipschitz in space
  have lip : ∀ s, 0 ≤ s → ∀ x d : ℝ, |T s (x + d) - T s x| ≤ B * |d| := by
    intro s hs x d
    have h := abs_sub_le_of_deriv (g := fun u => T s (x + u)) (g' := fun u => T₁ s (x + u)) (r := |d|) (M := B)
      (fun u _ => (hB s hs (x + u)).1.comp_const_add x u) (fun u _ => (hB s hs _).2.2.2.2.2.2.2.1) le_rfl
    simpa using h
  -- a step in time
  have time : ∀ s τ y : ℝ, 0 ≤ s → 0 ≤ τ → |T (s + τ) y - (T s y + τ * (P.D * T₂ s y))| ≤ B * τ ^ 2 := by
    intro s τ y hs hτ
    have hsub : Set.Icc s (s + τ) ⊆ Set.Ici 0 := fun r hr => hs.trans hr.1
    have h2 : ∀ r ∈ Set.Icc s (s + τ), |T₂ r y - T₂ s y| ≤ B * τ := by
      intro r hr
      have h := (convex_Icc s (s + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => T₂ r y) (f' := fun r => P.D * T₄ r y) (C := B)
        (x := s) (y := r) (fun r hr => ((hB r (hsub hr) y).2.2.2.2.2.1).mono hsub) (fun r hr => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hD0]
          have := (hB r (hsub hr) y).2.2.2.2.2.2.2.2.2.2
          nlinarith [abs_nonneg (T₄ r y)]) ⟨le_rfl, by linarith⟩ hr
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.1] : 0 ≤ r - s)] at h
      exact h.trans (by gcongr; linarith [hr.2])
    have h := (convex_Icc s (s + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => T r y - (r - s) * (P.D * T₂ s y))
      (f' := fun r => P.D * T₂ r y - P.D * T₂ s y) (C := B * τ) (x := s) (y := s + τ) (fun r hr => by
        have h1 := ((hB r (hsub hr) y).2.2.2.2.1).mono hsub
        have h3 := (((hasDerivAt_id' r).sub_const s).mul_const (P.D * T₂ s y)).hasDerivWithinAt (s := Set.Icc s (s + τ))
        exact (h1.fun_sub h3).congr_deriv (by simp)) (fun r hr => by
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hD0]
          have h3 := h2 r hr
          nlinarith [abs_nonneg (T₂ r y - T₂ s y)]) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show s + τ - s = τ by ring, abs_of_nonneg hτ, sub_self, zero_mul, sub_zero] at h
    calc _ = |T (s + τ) y - τ * (P.D * T₂ s y) - T s y| := by congr 1; ring
      _ ≤ _ := h.trans (le_of_eq (by ring))
  refine ⟨B * (5 + 6 * max S 0), by positivity, fun ℓ _ k hk => ?_⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (2 * (ℓ : ℝ)) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
  have hdiv : ∀ y : ℝ, y / (2 * ℓ) = y * e := fun y => by rw [he]; ring
  have hdiv2 : ∀ y : ℝ, y / (2 * ℓ) ^ 2 = y * e ^ 2 := fun y => by rw [he]; ring
  have hdir : ∀ (j : ℕ) (a : Atom ℓ), |dir j a| = 1 := fun j a => by rcases dir_eq j a with h | h <;> rw [h] <;> norm_num
  -- the solution at the shifted places satisfies the recursion of the mean energies up to `O(ℓ⁻³)`
  have step : ∀ j : ℕ, ∀ a : Atom ℓ, |T ((j + 1 : ℕ) * e ^ 2) (pos P (j + 1) a) -
      ((1 - P.σ) * T (j * e ^ 2) (pos P j a) + P.σ * T (j * e ^ 2) (pos P j (partner (j + 1) a)))| ≤ 3 * B * e ^ 3 := by
    intro j a
    have hs : (0 : ℝ) ≤ j * e ^ 2 := by positivity
    obtain ⟨n, hn⟩ := pos_move P j a
    have hst := pos_stay P j a
    have hu := dir_sq (j + 1) a
    have hu1 := hdir (j + 1) a
    rw [hdiv] at hn hst
    rw [hn, periodic_int hT, hst]
    generalize pos P (j + 1) a = y
    generalize dir (j + 1) a = u at *
    have t0 := time (j * e ^ 2) (e ^ 2) y hs (by positivity)
    rw [show (j : ℝ) * e ^ 2 + e ^ 2 = ((j + 1 : ℕ) : ℝ) * e ^ 2 by push_cast; ring] at t0
    have t1 := taylor_two (fun x => (hB _ hs x).1) (fun x => (hB _ hs x).2.1) (fun x => (hB _ hs x).2.2.1) (fun x => (hB _ hs x).2.2.2.2.2.2.2.2.2.1)
      y (-(2 * P.D * u * e))
    have t2 := taylor_two (fun x => (hB _ hs x).1) (fun x => (hB _ hs x).2.1) (fun x => (hB _ hs x).2.2.1) (fun x => (hB _ hs x).2.2.2.2.2.2.2.2.2.1)
      y (u * e)
    rw [← sub_eq_add_neg] at t1
    have a1 : |-(2 * P.D * u * e)| ≤ e := by
      rw [abs_neg, abs_mul, abs_mul, hu1, abs_of_nonneg (by positivity : 0 ≤ 2 * P.D), abs_of_pos he0]; nlinarith
    have a2 : |u * e| ≤ e := by rw [abs_mul, hu1, abs_of_pos he0, one_mul]
    have b0 : B * (e ^ 2) ^ 2 ≤ B * e ^ 3 := by
      have : (e ^ 2) ^ 2 ≤ e ^ 3 := by nlinarith [pow_pos he0 3]
      gcongr
    have b1 : B * |-(2 * P.D * u * e)| ^ 3 ≤ B * e ^ 3 := by gcongr
    have b2 : B * |u * e| ^ 3 ≤ B * e ^ 3 := by gcongr
    -- the terms of first order cancel, and those of second order give the time derivative
    have main : T (j * e ^ 2) y + e ^ 2 * (P.D * T₂ (j * e ^ 2) y) =
        (1 - P.σ) * (T (j * e ^ 2) y + -(2 * P.D * u * e) * T₁ (j * e ^ 2) y + (-(2 * P.D * u * e)) ^ 2 / 2 * T₂ (j * e ^ 2) y) +
        P.σ * (T (j * e ^ 2) y + u * e * T₁ (j * e ^ 2) y + (u * e) ^ 2 / 2 * T₂ (j * e ^ 2) y) := by
      linear_combination (-(u * e * T₁ (j * e ^ 2) y) - u ^ 2 * e ^ 2 * (1 - 2 * P.D) / 2 * T₂ (j * e ^ 2) y) * σ_eq P -
        P.D * e ^ 2 * T₂ (j * e ^ 2) y * hu
    have c0 := t0.trans b0
    have c1 := mul_le_mul_of_nonneg_left (t1.trans b1) hσ1
    have c2 := mul_le_mul_of_nonneg_left (t2.trans b2) hσ0
    rw [← abs_of_nonneg hσ1, ← abs_mul, abs_of_nonneg hσ1] at c1
    rw [← abs_of_nonneg hσ0, ← abs_mul, abs_of_nonneg hσ0] at c2
    rw [main] at c0
    rw [abs_le] at c0 c1 c2 ⊢
    constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]
  -- a shift by `D` lattice constants
  have shift : ∀ s, 0 ≤ s → ∀ (j : ℕ) (a : Atom ℓ), |T s (pos P j a) - T s (place a)| ≤ B * e := by
    intro s hs j a
    rw [pos, hdiv]
    refine (lip s hs (place a) _).trans ?_
    have : |P.D * dir j a * e| ≤ e := by rw [abs_mul, abs_mul, hdir, abs_of_nonneg hD0, abs_of_pos he0]; nlinarith
    gcongr
  -- induction over the slots
  have ind : ∀ j : ℕ, ∀ a : Atom ℓ, |meanEnergy P (T 0) j a - T (j * e ^ 2) (pos P j a)| ≤ B * e + 3 * B * e ^ 3 * j := by
    intro j
    induction j with
    | zero => intro a; rw [abs_sub_comm]; simpa [meanEnergy] using shift 0 le_rfl 0 a
    | succ j ih =>
      intro a
      have h1 := mul_le_mul_of_nonneg_left (ih a) hσ1
      have h2 := mul_le_mul_of_nonneg_left (ih (partner (j + 1) a)) hσ0
      rw [← abs_of_nonneg hσ1, ← abs_mul, abs_of_nonneg hσ1] at h1
      rw [← abs_of_nonneg hσ0, ← abs_mul, abs_of_nonneg hσ0] at h2
      have h3 := step j a
      have hj : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
      rw [meanEnergy]
      rw [hj] at h3 ⊢
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  -- after at most `S (2ℓ)²` slots the errors add up to `O(1/ℓ)`
  have hS0 : 0 ≤ max S 0 := le_max_right _ _
  have hk0 : (0 : ℝ) ≤ k * e ^ 2 := by positivity
  have hk2 : (k : ℝ) * e ^ 2 ≤ max S 0 := by
    rw [← hdiv2, div_le_iff₀ (by positivity)]
    exact hk.trans (by gcongr; exact le_max_left _ _)
  have close : ∀ a : Atom ℓ, |meanEnergy P (T 0) k a - T (k * e ^ 2) (place a)| ≤ B * (2 + 3 * max S 0) * e := by
    intro a
    have h5 : 3 * B * e ^ 3 * k ≤ 3 * B * max S 0 * e := by
      calc 3 * B * e ^ 3 * k = 3 * B * (k * e ^ 2) * e := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ |meanEnergy P (T 0) k a - T (k * e ^ 2) (pos P k a)| + |T (k * e ^ 2) (pos P k a) - T (k * e ^ 2) (place a)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [ind k a, shift _ hk0 k a]
  intro a
  rw [hdiv2]
  simp only [hdiv]
  refine ⟨(close a).trans (by gcongr <;> linarith), fun j => ?_⟩
  obtain ⟨n, hn⟩ := place_partner j a
  have h1 := close a
  have h2 := close (partner j a)
  have h3 := lip (k * e ^ 2) hk0 (place a) (dir j a * e)
  rw [abs_mul, hdir, one_mul, abs_of_pos he0] at h3
  rw [hn, hdiv, periodic_int hT] at h2
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### The mean square -/

/-- **The energies minus `t` times the shadow**, where `t` is the mean energy of the atom `z` after `k` slots. After `k` slots the mean square of this field at
`z` is `O(1/ℓ)`. -/
theorem square_le {T₀ : ℝ → ℝ} (hpos : ∀ x, 0 < T₀ x) {S C : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ S * (2 * ℓ) ^ 2)
    (hC : ∀ j ≤ k, ∀ a : Atom ℓ, |meanEnergy P T₀ j a - meanEnergy P T₀ j (partner (j + 1) a)| ≤ C / (2 * ℓ)) (z : Atom ℓ) :
    ∫⁻ w, ENNReal.ofReal (w z ^ 2) ∂(law P (Measure.map (fun (J : Field ℓ) a => P.ω * J a - meanEnergy P T₀ k z * (P.ω * J a / T₀ (place a)))
      (actions P fun a => T₀ (place a))) k) ≤ ENNReal.ofReal (C ^ 2 * (1 + 16 * max S 0) / (8 * ℓ)) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hω := P.hω.ne'
  have ht : ∀ a : Atom ℓ, 0 < T₀ (place a) := fun a => hpos _
  have hprob := isProb_actions P ht
  generalize hz : meanEnergy P T₀ k z = t
  -- at time zero the field is a multiple `κ` of the actions, and it has the means `T₀ - t`
  obtain ⟨u, hu⟩ : ∃ u : Field ℓ → Field ℓ, u = fun J a => P.ω * J a - t * (P.ω * J a / T₀ (place a)) := ⟨_, rfl⟩
  have hum : Measurable u := by rw [hu]; exact measurable_pi_lambda _ fun a => by fun_prop
  obtain ⟨κ, hκ⟩ : ∃ κ : Field ℓ, ∀ a, κ a = P.ω - t * (P.ω / T₀ (place a)) := ⟨_, fun a => rfl⟩
  have huκ : ∀ J a, u J a = κ a * J a := fun J a => by rw [hu, hκ]; ring
  have hκt : ∀ a, κ a * (T₀ (place a) / P.ω) = T₀ (place a) - t := fun a => by have := (ht a).ne'; rw [hκ]; field_simp
  rw [← hu]
  generalize hμ : Measure.map u (actions P fun a => T₀ (place a)) = μ
  have hfin : IsFiniteMeasure μ := by rw [← hμ]; infer_instance
  have hfinj := isFiniteMeasure_law P μ
  -- first and second moments at time zero
  have hm0 : ∀ a, ∫ w, w a ∂μ = T₀ (place a) - t := by
    intro a
    rw [← hμ, integral_map hum.aemeasurable (measurable_pi_apply a).aestronglyMeasurable]
    simp_rw [huκ]
    rw [integral_const_mul, (actions_mean P ht a).2, hκt]
  have hF0 : ∀ a b, twoPoint μ a b = (∫ w, w a ∂μ) * ∫ w, w b ∂μ := by
    intro a b
    have hab : Measurable fun w : Field ℓ => w a * w b := by fun_prop
    have e : ∀ J : Field ℓ, u J a * u J b = κ a * κ b * (J a * J b) := fun J => by rw [huκ, huκ]; ring
    rw [hm0, hm0, twoPoint, ← hμ, integral_map hum.aemeasurable hab.aestronglyMeasurable]
    simp_rw [e]
    rw [integral_const_mul, (actions_mul P ht a b).2, ← hκt a, ← hκt b]
    split_ifs <;> ring
  have hL0 : ∀ a, MemLp (fun w : Field ℓ => w a) 2 μ := by
    intro a
    rw [memLp_two_iff_integrable_sq (measurable_pi_apply a).aestronglyMeasurable, ← hμ,
      integrable_map_measure ((measurable_pi_apply a).pow_const 2).aestronglyMeasurable hum.aemeasurable]
    refine ((actions_mul P ht a a).1.const_mul (κ a ^ 2)).congr (Filter.Eventually.of_forall fun J => ?_)
    simp only [Function.comp, huκ]; ring
  -- the means at all times
  have hm : ∀ j a, ∫ w, w a ∂(law P μ j) = meanEnergy P T₀ j a - t := by
    intro j
    induction j with
    | zero => exact hm0
    | succ j ih => intro a; rw [law, (moments_slot P (memLp_law P hL0 j) (j + 1)).2.1, ih, ih, meanEnergy]; ring
  -- the comparison with two quanta of energy; at `z` the mean is zero
  have key := twoPoint_law_le P hL0 hF0 (δ := C ^ 2 / (48 * ℓ ^ 2)) (by positivity) k (fun j hj a => by
    rw [hm, hm, sub_sub_sub_cancel_right, ← sq_abs]
    have h1 : |meanEnergy P T₀ j a - meanEnergy P T₀ j (partner (j + 1) a)| ^ 2 ≤ (C / (2 * ℓ)) ^ 2 := by gcongr; exact hC j hj.le a
    calc _ ≤ 1 / 12 * (C / (2 * ℓ)) ^ 2 := mul_le_mul (by linarith [sep_le_third P]) h1 (sq_nonneg _) (by norm_num)
      _ = _ := by field_simp; ring) z
  simp only [hm, hz, sub_self, twoPoint, if_true] at key
  have h1 : (k : ℝ) / ℓ ≤ 4 * max S 0 * ℓ := by
    rw [div_le_iff₀ hℓ]
    calc (k : ℝ) ≤ S * (2 * ℓ) ^ 2 := hk
      _ ≤ max S 0 * (2 * ℓ) ^ 2 := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have h2 : C ^ 2 / (48 * ℓ ^ 2) * (3 * ℓ + 12 * (k / ℓ)) ≤ C ^ 2 / (48 * ℓ ^ 2) * (3 * ℓ + 12 * (4 * max S 0 * ℓ)) := by gcongr
  have h3 : 2 * (C ^ 2 / (48 * ℓ ^ 2) * (3 * ℓ + 12 * (4 * max S 0 * ℓ))) = C ^ 2 * (1 + 16 * max S 0) / (8 * ℓ) := by field_simp; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_law P hL0 k z).integrable_sq (Filter.Eventually.of_forall fun w => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [sq (_ : ℝ)] at key h2 h3 ⊢
  linarith

end LocalEquilibriumAux

open LocalEquilibriumAux

/-- **Local equilibrium.** Start in the local Gibbs state of a smooth positive temperature profile `T 0`. At every time the phases are independent and
uniform, and they are independent of the shadow, which consists of independent exponential variables with mean one. Up to the time `S (2ℓ)²` the energy of
every atom is the solution `T` of the heat equation at its place, times its shadow, with a mean square error of at most `C/ℓ`. -/
theorem localEquilibrium : LocalEquilibriumStatement P := by
  intro T hT hpos S
  obtain ⟨C, hC0, hC⟩ := meanEnergy_close P hT S
  refine ⟨C ^ 2 * (5 / 4 + 4 * max S 0), fun ℓ _ k hk => ?_⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
  have hℓ : (0 : ℝ) < ℓ := by linarith
  have hS : 0 ≤ max S 0 := le_max_right _ _
  have ht : ∀ a : Atom ℓ, 0 < T 0 (place a) := fun a => hpos _
  have hprob := isProb_actions P ht
  have hph := isProb_phases (ℓ := ℓ)
  have hR := measurable_run P (ℓ := ℓ) k
  -- the law of the phases and the shadow
  have hs : Measurable fun (J : Field ℓ) a => P.ω * J a / T 0 (place a) := measurable_pi_lambda _ fun a => by fun_prop
  have hsh : Measurable fun z : State ℓ => shadow P (T 0) z k := by simp_rw [shadow_eq_chain]; exact measurable_chain P hs k
  have law1 : Measure.map (fun z : State ℓ => ((run P k z).1, shadow P (T 0) z k)) (localGibbs P (T 0)) = (phases ℓ).prod (expo ℓ) := by
    simp_rw [shadow_eq_chain]
    rw [localGibbs, map_chain P _ hs k, map_actions P ht, law_expo]
  refine ⟨law1, fun a => ?_⟩
  have hF : Measurable fun y : State ℓ => ENNReal.ofReal (y.2 a ^ 2) := by fun_prop
  -- the second moment of the shadow is 2
  have shadow2 : ∫⁻ z : State ℓ, ENNReal.ofReal (shadow P (T 0) z k a ^ 2) ∂(localGibbs P (T 0)) = ENNReal.ofReal 2 := by
    have h := lintegral_map (μ := localGibbs P (T 0)) hF (hR.fst.prodMk hsh)
    rw [law1] at h
    obtain ⟨i2, m2⟩ := expMeasure_pow one_pos 2
    rw [← h, lintegral_prod_symm' _ hF]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [(measurePreserving_eval (fun _ : Atom ℓ => expMeasure 1) a).lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (x ^ 2)) (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal i2 (Filter.Eventually.of_forall fun x => sq_nonneg _), m2]
    norm_num
  -- the energies minus the mean energy `t` of the atom `a` times the shadow
  obtain ⟨t, htk⟩ : ∃ t, t = meanEnergy P (T 0) k a := ⟨_, rfl⟩
  have diff2 : ∫⁻ z : State ℓ, ENNReal.ofReal ((P.ω * (run P k z).2 a - t * shadow P (T 0) z k a) ^ 2) ∂(localGibbs P (T 0)) ≤
      ENNReal.ofReal (C ^ 2 * (1 + 16 * max S 0) / (8 * ℓ)) := by
    have hu : Measurable fun (J : Field ℓ) b => P.ω * J b - t * (P.ω * J b / T 0 (place b)) := measurable_pi_lambda _ fun a => by fun_prop
    have h := lintegral_map (μ := localGibbs P (T 0)) hF (hR.fst.prodMk (measurable_chain P hu k))
    have hfin := isFiniteMeasure_law P
      (Measure.map (fun (J : Field ℓ) b => P.ω * J b - t * (P.ω * J b / T 0 (place b))) (actions P fun a => T 0 (place a))) k
    rw [localGibbs, map_chain P _ hu k, lintegral_prod_symm' _ hF] at h
    simp only [chain_sub, lintegral_const, measure_univ, mul_one] at h
    rw [localGibbs, ← h, htk]
    exact square_le P hpos hk (fun j hj b => (hC ℓ inferInstance j ((Nat.cast_le.mpr hj).trans hk) b).2 (j + 1)) a
  -- the mean energy is close to the solution of the heat equation
  have hτ := (hC ℓ inferInstance k hk a).1
  rw [← htk] at hτ
  generalize T (k / (2 * ℓ) ^ 2) (place a) = τ at hτ ⊢
  have hτ2 : (t - τ) ^ 2 ≤ C ^ 2 / (4 * ℓ) := by
    calc (t - τ) ^ 2 = |t - τ| ^ 2 := (sq_abs _).symm
      _ ≤ (C / (2 * ℓ)) ^ 2 := by gcongr
      _ = C ^ 2 / (4 * (ℓ * ℓ)) := by ring
      _ ≤ C ^ 2 / (4 * ℓ) := by gcongr; nlinarith
  have hsa : Measurable fun z : State ℓ => shadow P (T 0) z k a := (measurable_pi_apply a).comp hsh
  have hea : Measurable fun z : State ℓ => (run P k z).2 a := (measurable_pi_apply a).comp hR.snd
  calc ∫⁻ z : State ℓ, ENNReal.ofReal ((P.ω * (run P k z).2 a - τ * shadow P (T 0) z k a) ^ 2) ∂(localGibbs P (T 0))
      ≤ ∫⁻ z : State ℓ, (ENNReal.ofReal 2 * ENNReal.ofReal ((P.ω * (run P k z).2 a - t * shadow P (T 0) z k a) ^ 2) +
          ENNReal.ofReal (2 * (t - τ) ^ 2) * ENNReal.ofReal (shadow P (T 0) z k a ^ 2)) ∂(localGibbs P (T 0)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        generalize P.ω * (run P k z).2 a = x
        generalize shadow P (T 0) z k a = g
        nlinarith [sq_nonneg (x - t * g - (t - τ) * g)]
    _ = ENNReal.ofReal 2 * ∫⁻ z : State ℓ, ENNReal.ofReal ((P.ω * (run P k z).2 a - t * shadow P (T 0) z k a) ^ 2) ∂(localGibbs P (T 0)) +
          ENNReal.ofReal (2 * (t - τ) ^ 2) * ENNReal.ofReal 2 := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), shadow2]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C ^ 2 * (1 + 16 * max S 0) / (8 * ℓ)) + ENNReal.ofReal (2 * (C ^ 2 / (4 * ℓ))) * ENNReal.ofReal 2 := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

end Osc
