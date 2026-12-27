import Osc.HeatEquation
import Osc.LMoments
import Osc.LDigits
import Osc.LMean
import Osc.LStep

/-!
# The heat equation for the chain in which every bond has its own clock

The proof is that of `HeatEquation`, where all bonds have one clock. `devL P g t J` is the deviation of the energies `P.ω * J x`, tested with `g`, from the
profile `t`.

A continuous periodic test function is uniformly close to a trigonometric polynomial (`exists_trig`). The error is bounded by the mean energy of an atom
(`norm_devL_le`), whose second moment stays bounded (`energyL_sq_le`), so it is enough to test with a single plane wave.

A plane wave that is pulled back through the contacts of a list `l` differs from `E * waveL j` by at most `C / L`, where `E` is the factor with which the heat
equation damps the wave (`waveStatement`). So the transported initial mean is `E` times a Riemann sum, up to `O(1/L)` (`mean_le`), and the sum over the atoms
has the mean square distance `O(L)` from it (`variance_le`). The factor `1/L` of the profile turns this into `O(1/L)`. The constant `C` depends neither on the
strike times nor on the order of the contacts, and so both bounds are uniform.

The phases enter only through `lintegral_runL`: after the contacts of `l` the actions have the law of the chain with independent uniform digits.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc.Loc

namespace LHeatAux

open HeatEquationAux

variable (P : Params) {L : ℕ} [NeZero L]

/-! ### The deviation from a profile -/

/-- Deviation of the energies `P.ω * J x`, tested with `g`, from the profile `t`. -/
def devL (g : ℝ → ℂ) (t : ℝ → ℝ) (J : LField L) : ℂ :=
  (((L : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod L, g (placeL x) * ((P.ω * J x : ℝ) : ℂ) - ∫ x in (0 : ℝ)..1, (t x : ℂ) * g x

/-- For a real test function this is the difference in the statement of the heat equation. -/
theorem devL_ofReal (f t : ℝ → ℝ) (J : LField L) :
    devL P (fun x => (f x : ℂ)) t J = ((profileL P f J - ∫ x in (0 : ℝ)..1, f x * t x : ℝ) : ℂ) := by
  have h : ∫ x in (0 : ℝ)..1, (t x : ℂ) * (f x : ℂ) = ((∫ x in (0 : ℝ)..1, f x * t x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ => by push_cast; ring
  rw [devL, h, profileL]
  push_cast
  rfl

/-- The deviation for a small test function is bounded by the mean action of an atom. -/
theorem norm_devL_le {g : ℝ → ℂ} {t : ℝ → ℝ} {δ B : ℝ} (hδ : 0 ≤ δ) (hg : ∀ x, ‖g x‖ ≤ δ) (ht : ∀ x, |t x| ≤ B) (J : LField L) :
    ‖devL P g t J‖ ≤ δ * P.ω * ((L : ℝ)⁻¹ * ∑ x : ZMod L, |J x|) + δ * B := by
  have hω := P.hω
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun x _ => ?_) (by positivity)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hω, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg _) (by positivity)
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := δ * B) (f := fun x : ℝ => (t x : ℂ) * g x) fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul (hg x) (ht x) (abs_nonneg _) hδ
    simpa using h

/-- The deviation is linear in the test function. -/
theorem devL_sub_mul {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h) {t : ℝ → ℝ} (ht : Continuous t) (c : ℂ) (J : LField L) :
    devL P (fun x => g x - c * h x) t J = devL P g t J - c * devL P h t J := by
  have h1 : ∫ x in (0 : ℝ)..1, (t x : ℂ) * (g x - c * h x) = (∫ x in (0 : ℝ)..1, (t x : ℂ) * g x) - c * ∫ x in (0 : ℝ)..1, (t x : ℂ) * h x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h2 : ∑ x : ZMod L, (g (placeL x) - c * h (placeL x)) * ((P.ω * J x : ℝ) : ℂ) =
      ∑ x : ZMod L, g (placeL x) * ((P.ω * J x : ℝ) : ℂ) - c * ∑ x : ZMod L, h (placeL x) * ((P.ω * J x : ℝ) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [devL, h1, h2]
  ring

/-- Splitting off a trigonometric polynomial. -/
theorem devL_split {g : ℝ → ℂ} (hg : Continuous g) {t : ℝ → ℝ} (ht : Continuous t) (F : Finset ℤ) (c : ℤ → ℂ) (J : LField L) :
    devL P g t J = devL P (fun x => g x - ∑ j ∈ F, c j * pw j x) t J + ∑ j ∈ F, c j * devL P (pw j) t J := by
  induction F using Finset.induction_on generalizing g with
  | empty => simp
  | insert i F hi ih =>
    have h := ih (g := fun x => g x - c i * pw i x) (by fun_prop)
    rw [devL_sub_mul P hg (continuous_pw i) ht, sub_eq_iff_eq_add] at h
    simp only [Finset.sum_insert hi, ← sub_sub]
    rw [h]; ring

omit [NeZero L] in
/-- The plane wave on the atoms has the values of the plane wave on the circle. -/
theorem waveL_eq (j : ℤ) (x : ZMod L) : waveL j x = pw j (placeL x) := rfl

omit [NeZero L] in
theorem norm_waveL (j : ℤ) (x : ZMod L) : ‖waveL j x‖ = 1 := SymbolAux.norm_exp_wave j (placeL x)

/-- For a plane wave the deviation is a function of the tested actions `QL`. -/
theorem devL_pw (j : ℤ) (t : ℝ → ℝ) (J : LField L) :
    devL P (pw j) t J = ((P.ω / L : ℝ) : ℂ) * QL (waveL j) J - ∫ x in (0 : ℝ)..1, (t x : ℂ) * pw j x := by
  simp only [devL, QL, Finset.mul_sum, waveL_eq]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by push_cast; ring

theorem measurable_devL (g : ℝ → ℂ) (t : ℝ → ℝ) : Measurable (devL P g t : LField L → ℂ) := by unfold devL; fun_prop

theorem measurable_profileL (f : ℝ → ℝ) : Measurable (profileL P f : LField L → ℝ) := by unfold profileL; fun_prop

/-! ### Fluctuations of a plane wave -/

/-- The mean square deviation of the actions, tested with `f`, from the transported initial mean. `A` bounds the pulled back test function. -/
theorem variance_le (h2 : 2 ≤ L) {t : LField L} {A B C : ℝ} (hC0 : 0 ≤ C) (ht : ∀ x, 0 < t x ∧ t x ≤ B) (l : List (ZMod L)) (f : ZMod L → ℂ)
    (hA : ∀ x, ‖downL P l f x‖ ≤ A) (hC : gradL P l f ≤ ENNReal.ofReal (C * L)) :
    ∫⁻ J, ‖QL f J - ∑ x, downL P l f x * ((t x / P.ω : ℝ) : ℂ)‖ₑ ^ 2 ∂(lawL P (actionsL P t) l) ≤ ENNReal.ofReal ((B / P.ω) ^ 2 * (A ^ 2 + C) * L) := by
  have hω := P.hω
  -- the initial fluctuations: `L` atoms with a variance of at most `(A B/ω)²`
  have h0 : ∑ x, ‖downL P l f x‖ ^ 2 * (t x / P.ω) ^ 2 ≤ (B / P.ω) ^ 2 * A ^ 2 * L := by
    have hle : ∀ x ∈ (Finset.univ : Finset (ZMod L)), ‖downL P l f x‖ ^ 2 * (t x / P.ω) ^ 2 ≤ A ^ 2 * (B / P.ω) ^ 2 := fun x _ => by
      have := (ht x).1; have := (ht x).2; have := hA x
      gcongr
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans (le_of_eq ?_)
    rw [Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  calc _ ≤ _ := var_lawL P h2 (actionsL_SML P ht) l f _
    _ ≤ ENNReal.ofReal ((B / P.ω) ^ 2 * A ^ 2 * L) + ENNReal.ofReal ((B / P.ω) ^ 2) * ENNReal.ofReal (C * L) := by
        gcongr
        exact (actionsL_var P (fun x => (ht x).1) _).trans (ENNReal.ofReal_le_ofReal h0)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### The mean of a plane wave -/

/-- The initial mean, tested with a function `f` that is close to a multiple of a plane wave. The mean of the plane wave is a Riemann sum. -/
theorem mean_le {t : ℝ → ℝ} {B δ η : ℝ} (hδ : 0 ≤ δ) (ht : ∀ x, |t x| ≤ B) (j : ℤ) {f : ZMod L → ℂ} {E I : ℂ} (hE : ‖E‖ ≤ 1)
    (hf : ∀ x, ‖f x - E * waveL j x‖ ≤ δ) (hR : ‖(L : ℂ)⁻¹ * ∑ x : ZMod L, (t (placeL x) : ℂ) * pw j (placeL x) - I‖ ≤ η) :
    ‖((P.ω / L : ℝ) : ℂ) * ∑ x, f x * ((t (placeL x) / P.ω : ℝ) : ℂ) - E * I‖ ≤ δ * B + η := by
  have hω : (P.ω : ℂ) ≠ 0 := by exact_mod_cast P.hω.ne'
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  -- the error of `f` and the error of the Riemann sum
  have e : ((P.ω / L : ℝ) : ℂ) * ∑ x, f x * ((t (placeL x) / P.ω : ℝ) : ℂ) - E * I =
      (L : ℂ)⁻¹ * ∑ x : ZMod L, (f x - E * waveL j x) * (t (placeL x) : ℂ) + E * ((L : ℂ)⁻¹ * ∑ x : ZMod L, (t (placeL x) : ℂ) * pw j (placeL x) - I) := by
    have h1 : ((P.ω / L : ℝ) : ℂ) * ∑ x, f x * ((t (placeL x) / P.ω : ℝ) : ℂ) = (L : ℂ)⁻¹ * ∑ x : ZMod L, f x * (t (placeL x) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by push_cast; field_simp
    have h2 : ∑ x : ZMod L, (f x - E * waveL j x) * (t (placeL x) : ℂ) =
        ∑ x : ZMod L, f x * (t (placeL x) : ℂ) - E * ∑ x : ZMod L, (t (placeL x) : ℂ) * pw j (placeL x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [waveL_eq]; ring
    rw [h1, h2]; ring
  have h3 : ‖(L : ℂ)⁻¹ * ∑ x : ZMod L, (f x - E * waveL j x) * (t (placeL x) : ℂ)‖ ≤ δ * B := by
    have hs : ‖∑ x : ZMod L, (f x - E * waveL j x) * (t (placeL x) : ℂ)‖ ≤ ∑ _x : ZMod L, δ * B := norm_sum_le_of_le _ fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hf x) (ht _) (abs_nonneg _) hδ
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hL]
    exact hs
  have h4 : ‖E * ((L : ℂ)⁻¹ * ∑ x : ZMod L, (t (placeL x) : ℂ) * pw j (placeL x) - I)‖ ≤ η := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hE).trans hR
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h3 h4)

/-- Riemann sums over the atoms. The place of an atom is that of an even site of the chain with one clock and `2 L` atoms. -/
theorem riemannL (f : ℝ → ℂ) (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ‖(L : ℂ)⁻¹ * ∑ x : ZMod L, f (placeL x) - ∫ x in (0 : ℝ)..1, f x‖ ≤ η := by
  obtain ⟨L₀, h⟩ := riemann_even f hf η hη
  refine ⟨L₀, fun L hL hN => ?_⟩
  simpa only [SymbolAux.place_false, placeL] using h L hL hN

/-! ### One plane wave -/

/-- The heat equation tested with one plane wave. -/
theorem heat_waveL {T : ℝ → ℝ → ℝ} (hT : HeatSolution P.D T) (hpos : ∀ x, 0 < T 0 x) (j : ℤ) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ∀ t : LField L, Strikes t → ∀ (n : ZMod L → ℕ) (l : List (ZMod L)), Reach t n l →
      ∀ s : ℝ, 0 ≤ s → 2 * s ≤ S * L ^ 2 → (∀ x, |(n x : ℝ) - s| ≤ 1) →
      ∫⁻ J : LField L, ‖devL P (pw j) (T (2 * s / L ^ 2)) J‖ₑ ^ 2 ∂(lawL P (actionsL P fun x => T 0 (placeL x)) l) ≤ ENNReal.ofReal ε := by
  have hω := P.hω
  have hD := P.D_pos
  obtain ⟨B, hB0, hB⟩ := exists_bound hT 0
  have hB' : ∀ x, 0 < T 0 x ∧ T 0 x ≤ B := fun x => ⟨hpos x, (le_abs_self _).trans (hB 0 le_rfl le_rfl x)⟩
  have hT0 : Continuous (T 0) := continuous_slice hT le_rfl
  obtain ⟨C, hC0, hC⟩ := waveStatement P j S
  obtain ⟨L₁, h₁⟩ := riemannL (fun x : ℝ => (T 0 x : ℂ) * pw j x) (by fun_prop) (show 0 < Real.sqrt ε / 4 by positivity)
  obtain ⟨L₂, h₂⟩ := exists_nat_ge (C * B / (Real.sqrt ε / 4))
  obtain ⟨L₃, h₃⟩ := exists_nat_ge (2 * B ^ 2 * ((1 + C) ^ 2 + C) / (ε / 2))
  refine ⟨max L₁ (max L₂ L₃), fun L hL _ t ht n l hl s hs hsS hn => ?_⟩
  have hp : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL2 : (L₂ : ℝ) ≤ L := by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : (L₃ : ℝ) ≤ L := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hν : IsProbabilityMeasure (actionsL P fun x : ZMod L => T 0 (placeL x)) := isProb_actionsL P fun x => hpos _
  obtain ⟨hw, hg⟩ := hC L inferInstance t ht n l hl s hs hsS hn
  -- the damping factor of the heat equation
  have hE : ‖((Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (2 * s / L ^ 2))) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hcoeff : ∫ x in (0 : ℝ)..1, (T (2 * s / L ^ 2) x : ℂ) * pw j x =
      Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (2 * s / L ^ 2))) * ∫ x in (0 : ℝ)..1, (T 0 x : ℂ) * pw j x := heat_coeff hT j _ (by positivity)
  -- the pulled back wave is bounded
  have hA : ∀ x, ‖downL P l (waveL j) x‖ ≤ 1 + C := fun x => by
    have h := norm_le_norm_add_norm_sub' (downL P l (waveL j) x) (Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (2 * s / L ^ 2))) * waveL j x)
    rw [norm_mul, norm_waveL, mul_one] at h
    exact h.trans (add_le_add hE ((hw x).trans (div_le_self hC0 hp1)))
  -- the error of the mean
  have hmean := mean_le P (t := T 0) (B := B) (by positivity) (fun x => hB 0 le_rfl le_rfl x) j hE hw (h₁ L ((le_max_left _ _).trans hL) inferInstance)
  rw [← hcoeff] at hmean
  have hη : C / L * B + Real.sqrt ε / 4 ≤ Real.sqrt ε / 2 := by
    have h := (div_le_iff₀ (by positivity)).mp (h₂.trans hL2)
    have : C / L * B ≤ Real.sqrt ε / 4 := by rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith
    linarith
  simp only [devL_pw]
  refine (lintegral_split _ ((lawL_univ P _ l).trans measure_univ) _ _ _ _ (by positivity)
    (variance_le P (two_le_of_strikes ht) hC0 (fun x => hB' (placeL x)) l _ hA hg) (hmean.trans hη)).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the fluctuations are `O(1/L)`
  have e1 : 2 * ‖((P.ω / L : ℝ) : ℂ)‖ ^ 2 * ((B / P.ω) ^ 2 * ((1 + C) ^ 2 + C) * L) ≤ ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 2 * (P.ω / L) ^ 2 * ((B / P.ω) ^ 2 * ((1 + C) ^ 2 + C) * L) = 2 * B ^ 2 * ((1 + C) ^ 2 + C) / L := by field_simp
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hp]
          have := (div_le_iff₀ (by positivity)).mp (h₃.trans hL3); linarith
  have e2 : 2 * (Real.sqrt ε / 2) ^ 2 = ε / 2 := by rw [div_pow, Real.sq_sqrt hε.le]; ring
  linarith

end LHeatAux

open HeatEquationAux LHeatAux

/-- **Heat equation for the chain with local clocks.** Started in the local Gibbs state with the temperature profile `T 0`, the energy profile converges in mean
square to the classical solution `T` of the heat equation with the diffusion constant `P.D`, uniformly in the strike times, in the order of the contacts and for
all times `s` up to `S L² / 2` periods. The time in the solution is `2 s / L²`, because an atom has two contacts in a period. -/
theorem localHeat (P : Params) : LocalHeatStatement P := by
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
  choose N hN using fun j : ℤ => heat_waveL P hT hpos j S hη0
  refine ⟨F.sup N, fun L hL _ t ht n l hl s hs hsS hn => ?_⟩
  have hω := P.hω
  have h2 := two_le_of_strikes ht
  have hp : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hs0 : (0 : ℝ) ≤ 2 * s / L ^ 2 := by positivity
  have hs1 : 2 * s / L ^ 2 ≤ max S 0 := (div_le_iff₀ (by positivity)).mpr (hsS.trans (by gcongr; exact le_max_left _ _))
  have hν : IsProbabilityMeasure (actionsL P fun x : ZMod L => T 0 (placeL x)) := isProb_actionsL P fun x => hpos _
  -- after the contacts the actions have the law of the chain with independent digits
  refine (lintegral_runL P h2 (actionsL P fun x : ZMod L => T 0 (placeL x)) l
    (fun J => ENNReal.ofReal ((profileL P f J - ∫ x in (0 : ℝ)..1, f x * T (2 * s / L ^ 2) x) ^ 2))
    (((measurable_profileL P f).sub_const _).pow_const 2).ennreal_ofReal).le.trans ?_
  -- the deviation for `f` is the deviation for the rest of the approximation plus the deviations for the plane waves
  have hsplit : ∀ J : LField L, |profileL P f J - ∫ x in (0 : ℝ)..1, f x * T (2 * s / L ^ 2) x| ≤
      δ * P.ω * ((L : ℝ)⁻¹ * ∑ x : ZMod L, |J x|) + δ * B + ∑ j ∈ F, ‖c j‖ * ‖devL P (pw j) (T (2 * s / L ^ 2)) J‖ := by
    intro J
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← devL_ofReal, devL_split P (by fun_prop) (continuous_slice hT hs0) F c J]
    refine (norm_add_le _ _).trans (add_le_add (norm_devL_le P hδ0.le hF (hB _ hs0 hs1) J) ?_)
    exact norm_sum_le_of_le _ fun j _ => (norm_mul _ _).le
  refine (lintegral_three _ ((lawL_univ P _ l).trans measure_univ) F _ _ c (fun j => devL P (pw j) (T (2 * s / L ^ 2)))
    (fun j => measurable_devL P _ _) (by positivity) hη0.le hsplit (energyL_sq_le (SML_lawL P h2 (actionsL_SML P fun x => hB' (placeL x)) l))
    fun j hj => hN j L ((Finset.le_sup hj).trans hL) inferInstance t ht n l hl s hs hsS hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : 3 * (δ * P.ω) ^ 2 * (2 * (B / P.ω) ^ 2) + 3 * (δ * B) ^ 2 = 9 * (δ * B) ^ 2 := by field_simp; ring
  linarith

/-- **The mean energy of an atom stays bounded in mean square.** The bound is that of the Gibbs state at the highest initial temperature `B`. It holds after any
contacts, in any order. -/
theorem localEnergy (P : Params) {T₀ : ℝ → ℝ} {B : ℝ} (hT : ∀ x, 0 < T₀ x ∧ T₀ x ≤ B) {L : ℕ} [NeZero L] (h2 : 2 ≤ L) (l : List (ZMod L)) :
    ∫⁻ z : LState L, ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |(runL P l z).2 x|) ^ 2) ∂(localGibbsL P T₀) ≤ ENNReal.ofReal (2 * B ^ 2) := by
  have hω := P.hω
  have hν : IsProbabilityMeasure (actionsL P fun x : ZMod L => T₀ (placeL x)) := isProb_actionsL P fun x => (hT _).1
  have e : ∀ J : LField L, ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |J x|) ^ 2) =
      ENNReal.ofReal (P.ω ^ 2) * ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, |J x|) ^ 2) := fun J => by
    rw [← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum]
    congr 1; ring
  calc _ = ∫⁻ J, ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |J x|) ^ 2) ∂(lawL P (actionsL P fun x => T₀ (placeL x)) l) :=
        lintegral_runL P h2 _ l (fun J => ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |J x|) ^ 2)) (by fun_prop)
    _ = ENNReal.ofReal (P.ω ^ 2) * ∫⁻ J, ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, |J x|) ^ 2) ∂(lawL P (actionsL P fun x => T₀ (placeL x)) l) := by
        simp only [e]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (P.ω ^ 2) * ENNReal.ofReal (2 * (B / P.ω) ^ 2) := by
        gcongr
        exact energyL_sq_le (SML_lawL P h2 (actionsL_SML P fun x => hT (placeL x)) l)
    _ = ENNReal.ofReal (2 * B ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

end Osc.Loc
