import Osc.Digits
import Osc.Step
import Osc.Symbol
import Osc.Moments

/-!
# The heat equation for the crystal of oscillators

`dev P g t J` is the deviation of the energies `P.ω * J a`, tested with `g`, from the profile `t`. It is linear in `g`.

A continuous periodic test function is uniformly close to a trigonometric polynomial (`exists_trig`). The error is bounded by the mean energy of an atom
(`norm_dev_le`), whose second moment stays bounded (`energy_sq_le`), so it is enough to test with a single plane wave.

For a plane wave the sum over the atoms at the time `k` has the mean square distance `O(ℓ)` from the transported initial mean (`variance_le`), and the factor
`1/(2ℓ)` of the profile turns this into `O(1/ℓ)`. The transported initial mean is a Riemann sum times a coefficient that tends to the exponential of the heat
equation (`mean_limit`). Both bounds are uniform for `k ≤ S (2ℓ)²`.

The phases enter only through `lintegral_run`: after `k` slots the actions have the law of the chain with independent uniform digits.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ}

namespace HeatEquationAux

/-! ### Classical solutions and trigonometric polynomials -/

/-- A classical solution is continuous in the space variable at every time `s ≥ 0`. -/
theorem continuous_slice {D : ℝ} {T : ℝ → ℝ → ℝ} (hT : HeatSolution D T) {s : ℝ} (hs : 0 ≤ s) : Continuous (T s) :=
  continuousOn_univ.mp (hT.cont.comp (f := fun x : ℝ => (s, x)) (by fun_prop) fun _ _ => ⟨hs, Set.mem_univ _⟩)

/-- A classical solution is bounded on `[0,S] × ℝ`. -/
theorem exists_bound {D : ℝ} {T : ℝ → ℝ → ℝ} (hT : HeatSolution D T) (S : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ s, 0 ≤ s → s ≤ S → ∀ x, |T s x| ≤ B := by
  have hK : IsCompact (Set.Icc (0 : ℝ) S ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hT.cont.mono (Set.prod_mono (fun s hs => hs.1) (Set.subset_univ _)))
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun s h0 hS x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Function.Periodic.exists_mem_Ico₀ (f := T s) (hT.periodic s) one_pos x
  rw [hxy]
  exact (hC (s, y) ⟨⟨h0, hS⟩, ⟨hy.1, hy.2.le⟩⟩).trans (le_max_left _ _)

/-- The plane wave `exp (2πi j x)` on the circle of length 1. -/
def pw (j : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j * x)

@[fun_prop] theorem continuous_pw (j : ℤ) : Continuous (pw j) := by unfold pw; fun_prop

/-- Uniform approximation of a continuous periodic function by trigonometric polynomials. -/
theorem exists_trig (f : ℝ → ℝ) (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Finset ℤ) (c : ℤ → ℂ), ∀ x : ℝ, ‖(f x : ℂ) - ∑ j ∈ F, c j * pw j x‖ ≤ δ := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hp : Function.Periodic (fun x => (f x : ℂ)) 1 := fun x => by simp only [hper x]
  let Φ : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr (by
    show Continuous (fun x : ℝ => (f x : ℂ)); fun_prop)⟩
  have hmem : Φ ∈ closure ((Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hp1, hp2⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp1
  refine ⟨c.support, c, fun x => ?_⟩
  have h1 := (ContinuousMap.dist_lt_iff hδ).mp hp2 (x : AddCircle (1 : ℝ))
  rw [dist_eq_norm] at h1
  refine le_trans (le_of_eq ?_) h1.le
  congr 1
  congr 1
  simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, fourier_coe_apply,
    Complex.ofReal_one, div_one, pw]

/-! ### The deviation from a profile -/

section dev
variable [NeZero ℓ]

/-- Deviation of the energies `P.ω * J a`, tested with `g`, from the profile `t`. -/
def dev (g : ℝ → ℂ) (t : ℝ → ℝ) (J : Field ℓ) : ℂ :=
  (((2 * (ℓ : ℝ))⁻¹ : ℝ) : ℂ) * ∑ a : Atom ℓ, g (place a) * ((P.ω * J a : ℝ) : ℂ) - ∫ x in (0 : ℝ)..1, (t x : ℂ) * g x

/-- For a real test function this is the difference in the statement of the heat equation. -/
theorem dev_ofReal (f t : ℝ → ℝ) (J : Field ℓ) :
    dev P (fun x => (f x : ℂ)) t J = ((profile P f J - ∫ x in (0 : ℝ)..1, f x * t x : ℝ) : ℂ) := by
  have h : ∫ x in (0 : ℝ)..1, (t x : ℂ) * (f x : ℂ) = ((∫ x in (0 : ℝ)..1, f x * t x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ => by push_cast; ring
  rw [dev, h, profile]
  push_cast
  rfl

/-- The deviation for a small test function is bounded by the mean action of an atom. -/
theorem norm_dev_le {g : ℝ → ℂ} {t : ℝ → ℝ} {δ B : ℝ} (hδ : 0 ≤ δ) (hg : ∀ x, ‖g x‖ ≤ δ) (ht : ∀ x, |t x| ≤ B) (J : Field ℓ) :
    ‖dev P g t J‖ ≤ δ * P.ω * ((2 * (ℓ : ℝ))⁻¹ * ∑ a : Atom ℓ, |J a|) + δ * B := by
  have hω := P.hω
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ => ?_) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hω, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg _) (by positivity)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := δ * B) (f := fun x : ℝ => (t x : ℂ) * g x) fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hg x) (ht x) (abs_nonneg _) hδ
    simpa using h

/-- The deviation is linear in the test function. -/
theorem dev_sub_mul {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h) {t : ℝ → ℝ} (ht : Continuous t) (c : ℂ) (J : Field ℓ) :
    dev P (fun x => g x - c * h x) t J = dev P g t J - c * dev P h t J := by
  have h1 : ∫ x in (0 : ℝ)..1, (t x : ℂ) * (g x - c * h x) = (∫ x in (0 : ℝ)..1, (t x : ℂ) * g x) - c * ∫ x in (0 : ℝ)..1, (t x : ℂ) * h x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h2 : ∑ a : Atom ℓ, (g (place a) - c * h (place a)) * ((P.ω * J a : ℝ) : ℂ) =
      ∑ a : Atom ℓ, g (place a) * ((P.ω * J a : ℝ) : ℂ) - c * ∑ a : Atom ℓ, h (place a) * ((P.ω * J a : ℝ) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [dev, h1, h2]
  ring

/-- Splitting off a trigonometric polynomial. -/
theorem dev_split {g : ℝ → ℂ} (hg : Continuous g) {t : ℝ → ℝ} (ht : Continuous t) (F : Finset ℤ) (c : ℤ → ℂ) (J : Field ℓ) :
    dev P g t J = dev P (fun x => g x - ∑ j ∈ F, c j * pw j x) t J + ∑ j ∈ F, c j * dev P (pw j) t J := by
  induction F using Finset.induction_on generalizing g with
  | empty => simp
  | insert i F hi ih =>
    have h := ih (g := fun x => g x - c i * pw i x) (by fun_prop)
    rw [dev_sub_mul P hg (continuous_pw i) ht, sub_eq_iff_eq_add] at h
    simp only [Finset.sum_insert hi, ← sub_sub]
    rw [h]; ring

/-- For a plane wave the deviation is a function of the tested actions `Q`. -/
theorem dev_pw (j : ℤ) (t : ℝ → ℝ) (J : Field ℓ) :
    dev P (pw j) t J = ((P.ω / (2 * ℓ) : ℝ) : ℂ) * Q (wave j (1, 1)) J - ∫ x in (0 : ℝ)..1, (t x : ℂ) * pw j x := by
  simp only [dev, Q, Finset.mul_sum, wave, ite_self, one_mul, pw]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by push_cast; ring

theorem measurable_dev (g : ℝ → ℂ) (t : ℝ → ℝ) : Measurable (dev P g t : Field ℓ → ℂ) := by unfold dev; fun_prop

theorem measurable_profile (f : ℝ → ℝ) : Measurable (profile P f : Field ℓ → ℝ) := by unfold profile; fun_prop

end dev

/-! ### Fluctuations of a plane wave -/

/-- The mean square deviation of the actions, tested with a plane wave, from the transported initial mean. -/
theorem variance_le [NeZero ℓ] {t : Field ℓ} {B C : ℝ} (ht : ∀ a, 0 < t a ∧ t a ≤ B) (j : ℤ) (k : ℕ) (hC0 : 0 ≤ C)
    (hC : gradSum P k (wave j (1, 1) : Obs ℓ) ≤ ENNReal.ofReal (C * k * ℓ * (Real.pi * j / ℓ) ^ 2)) :
    ∫⁻ J, ‖Q (wave j (1, 1)) J - ∑ a, (wave j (symDown P (Real.pi * j / ℓ) k (1, 1)) : Obs ℓ) a * ((t a / P.ω : ℝ) : ℂ)‖ₑ ^ 2 ∂(law P (actions P t) k) ≤
      ENNReal.ofReal ((B / P.ω) ^ 2 * (2 * ℓ + C * k * ℓ * (Real.pi * j / ℓ) ^ 2)) := by
  have hω := P.hω
  have hν := isProb_actions P fun a => (ht a).1
  obtain ⟨h1, h2⟩ := symDown_norm_le P (Real.pi * j / ℓ) k
  -- the initial fluctuations: `2 ℓ` atoms with a variance of at most `(B/ω)²`
  have h0 : ∑ a, ‖(wave j (symDown P (Real.pi * j / ℓ) k (1, 1)) : Obs ℓ) a‖ ^ 2 * (t a / P.ω) ^ 2 ≤ (B / P.ω) ^ 2 * (2 * ℓ) := by
    have hle : ∀ a ∈ (Finset.univ : Finset (Atom ℓ)),
        ‖(wave j (symDown P (Real.pi * j / ℓ) k (1, 1)) : Obs ℓ) a‖ ^ 2 * (t a / P.ω) ^ 2 ≤ (B / P.ω) ^ 2 := fun a _ => by
      have e1 := pow_le_one₀ (n := 2) (norm_nonneg _) (norm_wave_le j _ h1 h2 a)
      have e2 : (t a / P.ω) ^ 2 ≤ (B / P.ω) ^ 2 := by have := (ht a).1; have := (ht a).2; gcongr
      exact (mul_le_of_le_one_left (sq_nonneg _) e1).trans e2
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring
  calc _ ≤ _ := var_law P (actions_SM P ht) k (wave j (1, 1)) _
    _ ≤ ENNReal.ofReal ((B / P.ω) ^ 2 * (2 * ℓ)) + ENNReal.ofReal ((B / P.ω) ^ 2) * ENNReal.ofReal (C * k * ℓ * (Real.pi * j / ℓ) ^ 2) := by
        rw [down_wave]
        gcongr
        exact (actions_var P (fun a => (ht a).1) _).trans (ENNReal.ofReal_le_ofReal h0)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]

/-! ### The mean of a plane wave -/

/-- Exponent of the symbol and exponent of the heat equation agree. -/
theorem exponent_eq (j : ℤ) (k ℓ : ℕ) (hℓ : (ℓ : ℝ) ≠ 0) :
    P.σ / (2 * (1 - P.σ)) * (Real.pi * j / ℓ) ^ 2 * k = 4 * Real.pi ^ 2 * j ^ 2 * P.D * (k / (2 * ℓ) ^ 2) := by
  rw [← P.D_eq]; field_simp; ring

/-- The bound on the number of slots in units of `ℓ²`, with the positive part of `S`. -/
theorem slots_le {S : ℝ} {k ℓ : ℕ} (hk : (k : ℝ) ≤ S * (2 * ℓ) ^ 2) : (k : ℝ) ≤ 4 * max S 0 * ℓ ^ 2 := by
  have := mul_le_mul_of_nonneg_right (le_max_left S 0) (by positivity : (0 : ℝ) ≤ (2 * ℓ) ^ 2)
  linarith

/-- The coefficients of the transported wave follow the exponential of the heat equation, uniformly for `k ≤ S (2ℓ)²`. -/
theorem coeff_limit (j : ℤ) (S : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ, ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
      ‖(symDown P (Real.pi * j / ℓ) k (1, 1)).1 - Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (k / (2 * ℓ) ^ 2)))‖ ≤ η ∧
      ‖(symDown P (Real.pi * j / ℓ) k (1, 1)).2 - Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (k / (2 * ℓ) ^ 2)))‖ ≤ η := by
  obtain ⟨C, hC0, hC⟩ := symDown_limit P
  obtain ⟨ℓ₁, h₁⟩ := exists_nat_ge |Real.pi * j|
  obtain ⟨ℓ₂, h₂⟩ := exists_nat_ge (C * (|Real.pi * j| + 4 * max S 0 * |Real.pi * j| ^ 3) / η)
  refine ⟨max ℓ₁ ℓ₂, fun ℓ hℓ _ k hk => ?_⟩
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have h1 : (ℓ₁ : ℝ) ≤ ℓ := by exact_mod_cast (le_max_left _ _).trans hℓ
  have h2 : (ℓ₂ : ℝ) ≤ ℓ := by exact_mod_cast (le_max_right _ _).trans hℓ
  have habs : |Real.pi * j / ℓ| = |Real.pi * j| / ℓ := by rw [abs_div, abs_of_pos hp]
  have hε : |Real.pi * j / ℓ| ≤ 1 := by rw [habs, div_le_one hp]; exact h₁.trans h1
  -- the error of `symDown_limit` is `O(1/ℓ)`
  have hb : C * (|Real.pi * j / ℓ| + k * |Real.pi * j / ℓ| ^ 3) ≤ η := by
    have h3 : C * (|Real.pi * j| + 4 * max S 0 * |Real.pi * j| ^ 3) ≤ η * ℓ := by
      have := (div_le_iff₀ hη).mp (h₂.trans h2); linarith
    rw [habs]
    calc C * (|Real.pi * j| / ℓ + k * (|Real.pi * j| / ℓ) ^ 3)
        ≤ C * (|Real.pi * j| / ℓ + 4 * max S 0 * ℓ ^ 2 * (|Real.pi * j| / ℓ) ^ 3) := by gcongr; exact slots_le hk
      _ = C * (|Real.pi * j| + 4 * max S 0 * |Real.pi * j| ^ 3) / ℓ := by field_simp
      _ ≤ η := by rw [div_le_iff₀ hp]; exact h3
  have h := hC (Real.pi * j / ℓ) hε k
  rw [exponent_eq P j k ℓ hp.ne'] at h
  exact ⟨h.1.trans hb, h.2.trans hb⟩

/-- The initial mean, tested with a plane wave, is the mean of two Riemann sums. -/
theorem mean_eq [NeZero ℓ] (j : ℤ) (c : ℂ × ℂ) (t : ℝ → ℝ) :
    ((P.ω / (2 * ℓ) : ℝ) : ℂ) * ∑ a, (wave j c : Obs ℓ) a * ((t (place a) / P.ω : ℝ) : ℂ) =
      (c.1 * ((ℓ : ℂ)⁻¹ * ∑ x : ZMod ℓ, (t (place (x, false)) : ℂ) * pw j (place (x, false))) +
        c.2 * ((ℓ : ℂ)⁻¹ * ∑ x : ZMod ℓ, (t (place (x, true)) : ℂ) * pw j (place (x, true)))) / 2 := by
  have hω : (P.ω : ℂ) ≠ 0 := by exact_mod_cast P.hω.ne'
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  rw [Fintype.sum_prod_type, add_div]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, mul_add]
  rw [add_comm]
  simp only [wave, pw, Bool.false_eq_true, if_true, if_false, Finset.mul_sum, Finset.sum_div]
  congr 1 <;> exact Finset.sum_congr rfl fun x _ => by push_cast; field_simp

/-- A product of two factors that are close to `E` and `I`. -/
theorem norm_mul_sub_mul_le {b E R I : ℂ} {η : ℝ} (hη : 0 < η) (hE : ‖E‖ ≤ 1) (hb : ‖b - E‖ ≤ η / (2 * (‖I‖ + 1))) (hR : ‖R - I‖ ≤ min 1 (η / 2)) :
    ‖b * R - E * I‖ ≤ η := by
  have h1 : ‖R‖ ≤ ‖I‖ + 1 := by linarith [norm_le_norm_add_norm_sub' R I, hR.trans (min_le_left _ _)]
  calc ‖b * R - E * I‖ = ‖(b - E) * R + E * (R - I)‖ := by congr 1; ring
    _ ≤ ‖b - E‖ * ‖R‖ + ‖E‖ * ‖R - I‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ η / (2 * (‖I‖ + 1)) * (‖I‖ + 1) + 1 * (η / 2) := by gcongr; exact hR.trans (min_le_right _ _)
    _ = η := by
        have : ‖I‖ + 1 ≠ 0 := by positivity
        field_simp; ring

/-- The transported initial mean converges to the Fourier coefficient of the solution, uniformly for `k ≤ S (2ℓ)²`. -/
theorem mean_limit {T : ℝ → ℝ → ℝ} (hT : HeatSolution P.D T) (j : ℤ) (S : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ, ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
      ‖((P.ω / (2 * ℓ) : ℝ) : ℂ) * ∑ a, (wave j (symDown P (Real.pi * j / ℓ) k (1, 1)) : Obs ℓ) a * ((T 0 (place a) / P.ω : ℝ) : ℂ)
        - ∫ x in (0 : ℝ)..1, (T (k / (2 * ℓ) ^ 2) x : ℂ) * pw j x‖ ≤ η := by
  have hT0 : Continuous (T 0) := continuous_slice hT le_rfl
  have hf : Continuous fun x : ℝ => (T 0 x : ℂ) * pw j x := by fun_prop
  obtain ⟨I, hI⟩ : ∃ I : ℂ, I = ∫ x in (0 : ℝ)..1, (T 0 x : ℂ) * pw j x := ⟨_, rfl⟩
  obtain ⟨ℓ₁, h₁⟩ := riemann_even _ hf (min 1 (η / 2)) (by positivity)
  obtain ⟨ℓ₂, h₂⟩ := riemann_odd _ hf (min 1 (η / 2)) (by positivity)
  obtain ⟨ℓ₃, h₃⟩ := coeff_limit P j S (show 0 < η / (2 * (‖I‖ + 1)) by positivity)
  refine ⟨max ℓ₁ (max ℓ₂ ℓ₃), fun ℓ hℓ _ k hk => ?_⟩
  have hR1 := h₁ ℓ ((le_max_left _ _).trans hℓ) inferInstance
  have hR2 := h₂ ℓ (((le_max_left _ _).trans (le_max_right _ _)).trans hℓ) inferInstance
  obtain ⟨hb1, hb2⟩ := h₃ ℓ (((le_max_right _ _).trans (le_max_right _ _)).trans hℓ) inferInstance k hk
  -- the Fourier coefficient at the time `k/(2ℓ)²`
  have hcoeff : ∫ x in (0 : ℝ)..1, (T (k / (2 * ℓ) ^ 2) x : ℂ) * pw j x = Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (k / (2 * ℓ) ^ 2))) * I := by
    rw [hI]; exact heat_coeff hT j (k / (2 * ℓ) ^ 2) (by positivity)
  have hE : ‖((Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (k / (2 * ℓ) ^ 2))) : ℝ) : ℂ)‖ ≤ 1 := by
    have := P.D_pos
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [hcoeff, mean_eq]
  rw [← hI] at hR1 hR2
  have e1 := norm_mul_sub_mul_le hη hE hb1 hR1
  have e2 := norm_mul_sub_mul_le hη hE hb2 hR2
  -- the mean of two numbers that are both close to the limit
  generalize ((Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (k / (2 * ℓ) ^ 2))) : ℝ) : ℂ) * I = z at e1 e2 ⊢
  generalize (symDown P (Real.pi * j / ℓ) k (1, 1)).1 * _ = u at e1 ⊢
  generalize (symDown P (Real.pi * j / ℓ) k (1, 1)).2 * _ = v at e2 ⊢
  calc ‖(u + v) / 2 - z‖ = ‖(u - z) + (v - z)‖ / 2 := by
        rw [← Complex.norm_ofNat (n := 2), ← norm_div]; congr 1; ring
    _ ≤ η := by linarith [norm_add_le (u - z) (v - z)]

/-! ### Mean squares -/

theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Splitting a mean square into the fluctuation around `m` and the error of `m`. -/
theorem lintegral_split {α : Type*} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ = 1) (f : α → ℂ) (r m I : ℂ) {V η : ℝ}
    (hV0 : 0 ≤ V) (hV : ∫⁻ w, ‖f w - m‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal V) (hη : ‖r * m - I‖ ≤ η) :
    ∫⁻ w, ‖r * f w - I‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (2 * ‖r‖ ^ 2 * V + 2 * η ^ 2) := by
  have hpt : ∀ w, ‖r * f w - I‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * ‖r‖ ^ 2) * ‖f w - m‖ₑ ^ 2 + ENNReal.ofReal (2 * η ^ 2) := by
    intro w
    rw [enorm_sq_eq, enorm_sq_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖r * f w - I‖ ≤ ‖r‖ * ‖f w - m‖ + η := by
      calc ‖r * f w - I‖ = ‖r * (f w - m) + (r * m - I)‖ := by congr 1; ring
        _ ≤ ‖r‖ * ‖f w - m‖ + η := (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le hη)
    calc ‖r * f w - I‖ ^ 2 ≤ (‖r‖ * ‖f w - m‖ + η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * ((‖r‖ * ‖f w - m‖) ^ 2 + η ^ 2) := add_sq_le
      _ = 2 * ‖r‖ ^ 2 * ‖f w - m‖ ^ 2 + 2 * η ^ 2 := by ring
  calc ∫⁻ w, ‖r * f w - I‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ w, (ENNReal.ofReal (2 * ‖r‖ ^ 2) * ‖f w - m‖ₑ ^ 2 + ENNReal.ofReal (2 * η ^ 2)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * ‖r‖ ^ 2) * ∫⁻ w, ‖f w - m‖ₑ ^ 2 ∂μ + ENNReal.ofReal (2 * η ^ 2) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, hμ, mul_one]
    _ ≤ ENNReal.ofReal (2 * ‖r‖ ^ 2) * ENNReal.ofReal V + ENNReal.ofReal (2 * η ^ 2) := by gcongr
    _ = ENNReal.ofReal (2 * ‖r‖ ^ 2 * V + 2 * η ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Mean square of a function `g` that is bounded by a multiple of `A`, a constant, and a finite sum over the functions `X j`. -/
theorem lintegral_three {α : Type*} [MeasurableSpace α] (μ : Measure α) (hμ : μ Set.univ = 1) (F : Finset ℤ) (g A : α → ℝ) (c : ℤ → ℂ)
    (X : ℤ → α → ℂ) (hX : ∀ j, Measurable (X j)) {δ M V η : ℝ} (hV0 : 0 ≤ V) (hη : 0 ≤ η)
    (hg : ∀ w, |g w| ≤ δ * A w + M + ∑ j ∈ F, ‖c j‖ * ‖X j w‖)
    (hA : ∫⁻ w, ENNReal.ofReal (A w ^ 2) ∂μ ≤ ENNReal.ofReal V) (hXη : ∀ j ∈ F, ∫⁻ w, ‖X j w‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal η) :
    ∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ ≤ ENNReal.ofReal (3 * δ ^ 2 * V + 3 * M ^ 2 + 3 * (∑ j ∈ F, ‖c j‖ ^ 2) * (F.card * η)) := by
  have hc0 : 0 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpt : ∀ w, ENNReal.ofReal (g w ^ 2) ≤ ENNReal.ofReal (3 * δ ^ 2) * ENNReal.ofReal (A w ^ 2) + ENNReal.ofReal (3 * M ^ 2) +
      ENNReal.ofReal (3 * ∑ j ∈ F, ‖c j‖ ^ 2) * ∑ j ∈ F, ‖X j w‖ₑ ^ 2 := by
    intro w
    have hX0 : 0 ≤ ∑ j ∈ F, ‖X j w‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hs : ∑ j ∈ F, ‖X j w‖ₑ ^ 2 = ENNReal.ofReal (∑ j ∈ F, ‖X j w‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun j _ => enorm_sq_eq _
    rw [hs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : g w ^ 2 ≤ (δ * A w + M + ∑ j ∈ F, ‖c j‖ * ‖X j w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg w) 2
    have h2 : (∑ j ∈ F, ‖c j‖ * ‖X j w‖) ^ 2 ≤ (∑ j ∈ F, ‖c j‖ ^ 2) * ∑ j ∈ F, ‖X j w‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq F _ _
    nlinarith [sq_nonneg (δ * A w - ∑ j ∈ F, ‖c j‖ * ‖X j w‖), sq_nonneg (δ * A w - M), sq_nonneg (∑ j ∈ F, ‖c j‖ * ‖X j w‖ - M)]
  have hm : Measurable fun w => ∑ j ∈ F, ‖X j w‖ₑ ^ 2 := Finset.measurable_sum _ fun j _ => (hX j).enorm.pow_const 2
  have hsum : ∫⁻ w, ∑ j ∈ F, ‖X j w‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (F.card * η) := by
    rw [lintegral_finsetSum _ fun j _ => (hX j).enorm.pow_const 2]
    refine (Finset.sum_le_card_nsmul _ _ _ hXη).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ
      ≤ ∫⁻ w, (ENNReal.ofReal (3 * δ ^ 2) * ENNReal.ofReal (A w ^ 2) + ENNReal.ofReal (3 * M ^ 2) +
          ENNReal.ofReal (3 * ∑ j ∈ F, ‖c j‖ ^ 2) * ∑ j ∈ F, ‖X j w‖ₑ ^ 2) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (3 * δ ^ 2) * ∫⁻ w, ENNReal.ofReal (A w ^ 2) ∂μ + ENNReal.ofReal (3 * M ^ 2) +
          ENNReal.ofReal (3 * ∑ j ∈ F, ‖c j‖ ^ 2) * ∫⁻ w, ∑ j ∈ F, ‖X j w‖ₑ ^ 2 ∂μ := by
        rw [lintegral_add_right _ (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, hμ, mul_one]
    _ ≤ ENNReal.ofReal (3 * δ ^ 2) * ENNReal.ofReal V + ENNReal.ofReal (3 * M ^ 2) +
          ENNReal.ofReal (3 * ∑ j ∈ F, ‖c j‖ ^ 2) * ENNReal.ofReal (F.card * η) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### One plane wave -/

/-- The heat equation tested with one plane wave. -/
theorem heat_wave {T : ℝ → ℝ → ℝ} (hT : HeatSolution P.D T) (hpos : ∀ x, 0 < T 0 x) (j : ℤ) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ, ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
      ∫⁻ J : Field ℓ, ‖dev P (pw j) (T (k / (2 * ℓ) ^ 2)) J‖ₑ ^ 2 ∂(law P (actions P fun a => T 0 (place a)) k) ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB0, hB⟩ := exists_bound hT 0
  have hB' : ∀ x, 0 < T 0 x ∧ T 0 x ≤ B := fun x => ⟨hpos x, (le_abs_self _).trans (hB 0 le_rfl le_rfl x)⟩
  obtain ⟨C, hC0, hC⟩ := gradSum_wave_le P
  obtain ⟨ℓ₁, h₁⟩ := mean_limit P hT j S (show 0 < Real.sqrt ε / 2 by positivity)
  obtain ⟨ℓ₂, h₂⟩ := exists_nat_ge (B ^ 2 * (2 + C * (4 * max S 0) * (Real.pi * j) ^ 2) / ε)
  refine ⟨max ℓ₁ ℓ₂, fun ℓ hℓ _ k hk => ?_⟩
  have hω := P.hω
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have h2 : (ℓ₂ : ℝ) ≤ ℓ := by exact_mod_cast (le_max_right _ _).trans hℓ
  have hν : IsProbabilityMeasure (actions P fun a : Atom ℓ => T 0 (place a)) := isProb_actions P fun a => hpos _
  have hvar := variance_le P (ℓ := ℓ) (fun a => hB' (place a)) j k hC0 (hC ℓ inferInstance j k)
  simp only [dev_pw]
  refine (lintegral_split _ ((law_univ P _ k).trans measure_univ) _ _ _ _ (by positivity) hvar
    (h₁ ℓ ((le_max_left _ _).trans hℓ) inferInstance k hk)).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the fluctuations are `O(1/ℓ)`
  have e1 : 2 * ‖((P.ω / (2 * ℓ) : ℝ) : ℂ)‖ ^ 2 * ((B / P.ω) ^ 2 * (2 * ℓ + C * k * ℓ * (Real.pi * j / ℓ) ^ 2)) ≤ ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 2 * (P.ω / (2 * ℓ)) ^ 2 * ((B / P.ω) ^ 2 * (2 * ℓ + C * k * ℓ * (Real.pi * j / ℓ) ^ 2))
        ≤ 2 * (P.ω / (2 * ℓ)) ^ 2 * ((B / P.ω) ^ 2 * (2 * ℓ + C * (4 * max S 0 * ℓ ^ 2) * ℓ * (Real.pi * j / ℓ) ^ 2)) := by
          gcongr; exact slots_le hk
      _ = B ^ 2 * (2 + C * (4 * max S 0) * (Real.pi * j) ^ 2) / (2 * ℓ) := by field_simp
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ hε).mp (h₂.trans h2); linarith
  have e2 : 2 * (Real.sqrt ε / 2) ^ 2 = ε / 2 := by rw [div_pow, Real.sq_sqrt hε.le]; ring
  linarith

end HeatEquationAux

open HeatEquationAux

/-- **Heat equation.** Started in the local Gibbs state with the temperature profile `T 0`, the energy profile of the crystal converges in mean square to the
classical solution `T` of the heat equation with the diffusion constant `P.D`, uniformly for all times up to `S (2ℓ)²` slots. -/
theorem heatEquation : HeatEquationStatement P := by
  intro T hT hpos f hf hper S ε hε
  obtain ⟨B, hB0, hB⟩ := exists_bound hT (max S 0)
  have hB' : ∀ x, 0 < T 0 x ∧ T 0 x ≤ B := fun x => ⟨hpos x, (le_abs_self _).trans (hB 0 le_rfl (le_max_right _ _) x)⟩
  -- accuracy `δ` of the trigonometric polynomial
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 9 * (δ * B) ^ 2 = ε / 2 :=
    ⟨Real.sqrt (ε / 18) / B, by positivity, by rw [div_mul_cancel₀ _ hB0.ne', Real.sq_sqrt (by positivity)]; ring⟩
  obtain ⟨F, c, hF⟩ := exists_trig f hf hper hδ0
  -- accuracy `η` of the single waves
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ 3 * (∑ j ∈ F, ‖c j‖ ^ 2) * (F.card * η) ≤ ε / 2 := by
    have hc0 : 0 ≤ ∑ j ∈ F, ‖c j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hd : 0 < 3 * (∑ j ∈ F, ‖c j‖ ^ 2) * F.card + 1 := by positivity
    refine ⟨ε / 2 / (3 * (∑ j ∈ F, ‖c j‖ ^ 2) * F.card + 1), by positivity, ?_⟩
    rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hd]
    nlinarith
  choose n hn using fun j : ℤ => heat_wave P hT hpos j S hη0
  refine ⟨F.sup n, fun ℓ hℓ _ k hk => ?_⟩
  have hω := P.hω
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hs0 : (0 : ℝ) ≤ (k : ℝ) / (2 * ℓ) ^ 2 := by positivity
  have hs1 : (k : ℝ) / (2 * ℓ) ^ 2 ≤ max S 0 := (div_le_iff₀ (by positivity)).mpr (hk.trans (by gcongr; exact le_max_left _ _))
  have hν : IsProbabilityMeasure (actions P fun a : Atom ℓ => T 0 (place a)) := isProb_actions P fun a => hpos _
  -- the actions after `k` slots have the law of the chain with independent digits
  refine (lintegral_run P (actions P fun a : Atom ℓ => T 0 (place a)) k
    (fun J => ENNReal.ofReal ((profile P f J - ∫ x in (0 : ℝ)..1, f x * T (k / (2 * ℓ) ^ 2) x) ^ 2))
    (((measurable_profile P f).sub_const _).pow_const 2).ennreal_ofReal).le.trans ?_
  -- the deviation for `f` is the deviation for the rest of the approximation plus the deviations for the plane waves
  have hsplit : ∀ J : Field ℓ, |profile P f J - ∫ x in (0 : ℝ)..1, f x * T (k / (2 * ℓ) ^ 2) x| ≤
      δ * P.ω * ((2 * (ℓ : ℝ))⁻¹ * ∑ a : Atom ℓ, |J a|) + δ * B + ∑ j ∈ F, ‖c j‖ * ‖dev P (pw j) (T (k / (2 * ℓ) ^ 2)) J‖ := by
    intro J
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← dev_ofReal, dev_split P (by fun_prop) (continuous_slice hT hs0) F c J]
    refine (norm_add_le _ _).trans (add_le_add (norm_dev_le P hδ0.le hF (hB _ hs0 hs1) J) ?_)
    exact norm_sum_le_of_le _ fun j _ => (norm_mul _ _).le
  refine (lintegral_three _ ((law_univ P _ k).trans measure_univ) F _ _ c (fun j => dev P (pw j) (T (k / (2 * ℓ) ^ 2)))
    (fun j => measurable_dev P _ _) (by positivity) hη0.le hsplit (energy_sq_le (SM_law P (actions_SM P fun a => hB' (place a)) k))
    fun j hj => hn j ℓ ((Finset.le_sup hj).trans hℓ) inferInstance k hk).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : 3 * (δ * P.ω) ^ 2 * (2 * (B / P.ω) ^ 2) + 3 * (δ * B) ^ 2 = 9 * (δ * B) ^ 2 := by field_simp; ring
  linarith

end Osc
