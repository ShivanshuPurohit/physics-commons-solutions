import Osc.LMoments
import Osc.Ring

/-!
# Motions of the chain with local clocks, part 1: the pulses, and one contact of one pair

* `exists_LPulses`: there are pulses with the required properties.
* `after_eq`: the quarter turns of the first two pulses and the shift of the phases by the third pulse make the contact rule `meetL`.
* `contact_motion`: a pair that is inside of an arc when its contact begins has a motion for the whole contact, and it ends in the state `after`. The motions of
  the three pulses are glued together. During each pulse the pair energy changes only with the pulse, so that along the whole motion it is a linear combination
  of the three pulses with constant coefficients.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace Osc.Loc

/-! ## Pulses -/

namespace LExistsAux

/-- A smooth function that is positive between `a` and `b` and zero elsewhere. -/
def bump (a b u : ℝ) : ℝ := expNegInvGlue ((u - a) * (b - u))

theorem bump_differentiable (a b : ℝ) : Differentiable ℝ (bump a b) := by
  have h1 : Differentiable ℝ expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)
  have h2 : Differentiable ℝ fun u : ℝ => (u - a) * (b - u) := by fun_prop
  exact h1.comp h2

theorem bump_zero {a b u : ℝ} (hab : a ≤ b) (h : u ≤ a ∨ b ≤ u) : bump a b u = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  rcases h with h | h <;> nlinarith

theorem bump_integral_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : 0 < ∫ u in (0 : ℝ)..1, bump a b u := by
  refine intervalIntegral.integral_pos (by norm_num) (bump_differentiable a b).continuous.continuousOn (fun u _ => expNegInvGlue.nonneg _)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  apply expNegInvGlue.pos_of_pos
  nlinarith

end LExistsAux

open LExistsAux in
/-- **There are three pulses with the required properties.** They are smooth bumps in the three open thirds of `[0,1]`, divided by their integrals. -/
theorem exists_LPulses : Nonempty LPulses := by
  have h1 := bump_integral_pos (a := 0) (b := 1 / 3) le_rfl (by norm_num) (by norm_num)
  have h2 := bump_integral_pos (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  have h3 := bump_integral_pos (a := 2 / 3) (b := 1) (by norm_num) (by norm_num) le_rfl
  have nn : ∀ a b u, 0 ≤ bump a b u := fun a b u => expNegInvGlue.nonneg _
  exact ⟨{
    g₁ := fun u => (∫ s in (0 : ℝ)..1, bump 0 (1 / 3) s)⁻¹ * bump 0 (1 / 3) u
    g₂ := fun u => (∫ s in (0 : ℝ)..1, bump (1 / 3) (2 / 3) s)⁻¹ * bump (1 / 3) (2 / 3) u
    g₃ := fun u => (∫ s in (0 : ℝ)..1, bump (2 / 3) 1 s)⁻¹ * bump (2 / 3) 1 u
    diff₁ := (bump_differentiable _ _).const_mul _
    diff₂ := (bump_differentiable _ _).const_mul _
    diff₃ := (bump_differentiable _ _).const_mul _
    nonneg := fun u => ⟨mul_nonneg (inv_pos.mpr h1).le (nn _ _ _), mul_nonneg (inv_pos.mpr h2).le (nn _ _ _), mul_nonneg (inv_pos.mpr h3).le (nn _ _ _)⟩
    supp₁ := fun u h => by rw [bump_zero (by norm_num) h, mul_zero]
    supp₂ := fun u h => by rw [bump_zero (by norm_num) h, mul_zero]
    supp₃ := fun u h => by rw [bump_zero (by norm_num) h, mul_zero]
    int₁ := by rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h1.ne']
    int₂ := by rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h2.ne']
    int₃ := by rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h3.ne'] }⟩

namespace LExistsAux
open Osc.RingAux

variable (P : Params) (g : LPulses)

/-! ## The energy of a pair -/

/-- A linear combination of the three pulses. -/
def comb (c : ℝ × ℝ × ℝ) (u : ℝ) : ℝ := c.1 * g.g₁ u + c.2.1 * g.g₂ u + c.2.2 * g.g₃ u

/-- The derivative of `comb`. -/
def comb' (c : ℝ × ℝ × ℝ) (u : ℝ) : ℝ := c.1 * deriv g.g₁ u + c.2.1 * deriv g.g₂ u + c.2.2 * deriv g.g₃ u

theorem hasDerivAt_comb (c : ℝ × ℝ × ℝ) (u : ℝ) : HasDerivAt (comb g c) (comb' g c u) u :=
  (((g.diff₁ u).hasDerivAt.const_mul _).add ((g.diff₂ u).hasDerivAt.const_mul _)).add ((g.diff₃ u).hasDerivAt.const_mul _)

/-- A nonnegative function has the derivative zero where it is zero. -/
theorem deriv_zero_of_nonneg {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) {u : ℝ} (h : f u = 0) : deriv f u = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by rw [h]; exact hf v)

/-- Outside of its third a pulse is zero and has the derivative zero. -/
theorem pulse_off (u : ℝ) : ((u ≤ 0 ∨ 1 / 3 ≤ u) → g.g₁ u = 0 ∧ deriv g.g₁ u = 0) ∧ ((u ≤ 1 / 3 ∨ 2 / 3 ≤ u) → g.g₂ u = 0 ∧ deriv g.g₂ u = 0) ∧
    ((u ≤ 2 / 3 ∨ 1 ≤ u) → g.g₃ u = 0 ∧ deriv g.g₃ u = 0) :=
  ⟨fun h => ⟨g.supp₁ u h, deriv_zero_of_nonneg (fun v => (g.nonneg v).1) (g.supp₁ u h)⟩,
    fun h => ⟨g.supp₂ u h, deriv_zero_of_nonneg (fun v => (g.nonneg v).2.1) (g.supp₂ u h)⟩,
    fun h => ⟨g.supp₃ u h, deriv_zero_of_nonneg (fun v => (g.nonneg v).2.2) (g.supp₃ u h)⟩⟩

/-- Before and after the contact all pulses are zero. -/
theorem comb_off (c : ℝ × ℝ × ℝ) {u : ℝ} (h : u ≤ 0 ∨ 1 ≤ u) : comb g c u = 0 ∧ comb' g c u = 0 := by
  obtain ⟨h1, h2, h3⟩ := pulse_off g u
  obtain ⟨a1, b1⟩ := h1 (h.imp_right fun h => by linarith)
  obtain ⟨a2, b2⟩ := h2 (h.imp (fun h => by linarith) fun h => by linarith)
  obtain ⟨a3, b3⟩ := h3 (h.imp_left fun h => by linarith)
  simp only [comb, comb', a1, a2, a3, b1, b2, b3, mul_zero, add_zero, and_self]

/-- Of the coefficients only that of the active pulse matters. -/
theorem comb_congr {c c' : ℝ × ℝ × ℝ} {u : ℝ} (h1 : 0 < u → u < 1 / 3 → c.1 = c'.1) (h2 : 1 / 3 < u → u < 2 / 3 → c.2.1 = c'.2.1)
    (h3 : 2 / 3 < u → u < 1 → c.2.2 = c'.2.2) : comb g c u = comb g c' u ∧ comb' g c u = comb' g c' u := by
  obtain ⟨p1, p2, p3⟩ := pulse_off g u
  have e1 : c.1 * g.g₁ u = c'.1 * g.g₁ u ∧ c.1 * deriv g.g₁ u = c'.1 * deriv g.g₁ u := by
    by_cases h : u ≤ 0 ∨ 1 / 3 ≤ u
    · rw [(p1 h).1, (p1 h).2]; simp
    · push Not at h; rw [h1 h.1 h.2]; simp
  have e2 : c.2.1 * g.g₂ u = c'.2.1 * g.g₂ u ∧ c.2.1 * deriv g.g₂ u = c'.2.1 * deriv g.g₂ u := by
    by_cases h : u ≤ 1 / 3 ∨ 2 / 3 ≤ u
    · rw [(p2 h).1, (p2 h).2]; simp
    · push Not at h; rw [h2 h.1 h.2]; simp
  have e3 : c.2.2 * g.g₃ u = c'.2.2 * g.g₃ u ∧ c.2.2 * deriv g.g₃ u = c'.2.2 * deriv g.g₃ u := by
    by_cases h : u ≤ 2 / 3 ∨ 1 ≤ u
    · rw [(p3 h).1, (p3 h).2]; simp
    · push Not at h; rw [h3 h.1 h.2]; simp
  exact ⟨by unfold comb; rw [e1.1, e2.1, e3.1], by unfold comb'; rw [e1.2, e2.2, e3.2]⟩

/-- The three coefficients of the pulses in the energy of a pair. -/
def coef (y : Pair) : ℝ × ℝ × ℝ :=
  (2 * Real.pi / P.N * P.m (digit P y.1.1 y.2.1) * V P.N y.1.1 y.1.2 y.2.1 y.2.2, 6 * Real.pi * V 1 y.1.1 y.1.2 y.2.1 y.2.2,
    Real.pi * P.b * (y.1.2 + y.2.2) ^ 2)

/-- `pairEnergyL` as a function on pairs. -/
def peL (u : ℝ) (y : Pair) : ℝ := comb g (coef P y) u

theorem pairEnergyL_eq (u p i q j : ℝ) : pairEnergyL P g u p i q j = peL P g u ((p, i), (q, j)) := by
  simp only [pairEnergyL, peL, comb, coef]; ring

theorem peL_off {u : ℝ} (h : u ≤ 0 ∨ 1 ≤ u) (y : Pair) : peL P g u y = 0 := (comb_off g _ h).1

/-- The pair energy of a contact that begins at the time `T` and lasts for the time `d`, as it occurs in the Hamiltonian at the time `s`. Before and after the
contact it is zero. -/
def ce (T d s : ℝ) (y : Pair) : ℝ := d⁻¹ * peL P g ((s - T) / d) y

theorem ce_off {T d s : ℝ} (hd : 0 < d) (h : s ≤ T ∨ T + d ≤ s) (y : Pair) : ce P g T d s y = 0 := by
  rw [ce, peL_off P g (h.imp (fun h => div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le) fun h => (one_le_div hd).mpr (by linarith)), mul_zero]

/-- Until the end of the first third the pair energy is that of a pulse with `n = P.N` and the strengths `P.m`. -/
theorem ce_first {T d s : ℝ} (h : (s - T) / d ≤ 1 / 3) (y : Pair) :
    ce P g T d s y = 2 * Real.pi / P.N * (g.g₁ ((s - T) / d) / d * W P.N P.m y.1.1 y.1.2 y.2.1 y.2.2) := by
  obtain ⟨-, h2, h3⟩ := pulse_off g ((s - T) / d)
  simp only [ce, peL, comb, coef, (h2 (Or.inl h)).1, (h3 (Or.inl (by linarith))).1, W, digit]
  ring

/-- In the second third it is that of a pulse with `n = 1` and the strength `3`. -/
theorem ce_second {T d s : ℝ} (h : 1 / 3 ≤ (s - T) / d) (h' : (s - T) / d ≤ 2 / 3) (y : Pair) :
    ce P g T d s y = 2 * Real.pi / (1 : ℕ) * (g.g₂ ((s - T) / d) / d * W 1 (fun _ => 3) y.1.1 y.1.2 y.2.1 y.2.2) := by
  obtain ⟨h1, -, h3⟩ := pulse_off g ((s - T) / d)
  simp only [ce, peL, comb, coef, (h1 (Or.inr h)).1, (h3 (Or.inl h')).1, W]
  push_cast; ring

/-- From the last third on it depends only on the total action. -/
theorem ce_third {T d s : ℝ} (h : 2 / 3 ≤ (s - T) / d) (y : Pair) :
    ce P g T d s y = Real.pi * P.b * (g.g₃ ((s - T) / d) / d) * (y.1.2 + y.2.2) ^ 2 := by
  obtain ⟨h1, h2, -⟩ := pulse_off g ((s - T) / d)
  simp only [ce, peL, comb, coef, (h1 (Or.inr (by linarith))).1, (h2 (Or.inr h)).1]
  ring

/-- If the actions are positive, the coefficients are not negative (the last one if `P.b ≥ 0`). -/
theorem coef_nonneg {y : Pair} (h1 : 0 < y.1.2) (h2 : 0 < y.2.2) : 0 ≤ (coef P y).1 ∧ 0 ≤ (coef P y).2.1 ∧ (0 ≤ P.b → 0 ≤ (coef P y).2.2) := by
  have hV : ∀ n, 0 ≤ V n y.1.1 y.1.2 y.2.1 y.2.2 := fun n => by
    rw [V_eq]; exact le_min (by positivity) (mul_nonneg (by positivity) (psi_nonneg _))
  have := hV P.N; have := hV 1
  refine ⟨?_, ?_, fun hb => ?_⟩ <;> simp only [coef] <;> positivity

/-! ## The state after a contact -/

/-- The state of a pair after a contact in the frame that rotates with the free atoms. The phases are real numbers. -/
def after (y : Pair) : Pair := ((quarter 1)^[3] ((quarter P.N)^[P.m (digit P y.1.1 y.2.1)] y)).rotate (-(P.b * (y.1.2 + y.2.2)))

/-- **The pulses of a contact make the contact rule `meetL`.** The phases agree modulo one, the actions are equal. -/
theorem after_eq {y : Pair} (h : Inside P.N y) :
    (Int.fract (after P y).1.1, (after P y).1.2) = (meetL P y.1.1 y.1.2 y.2.1 y.2.2).1 ∧
      (Int.fract (after P y).2.1, (after P y).2.2) = (meetL P y.1.1 y.1.2 y.2.1 y.2.2).2 := by
  obtain ⟨h1, h2⟩ := quarter_contact P (p := y.1.1) (i := y.1.2) (q := y.2.1) (j := y.2.2) h
  have hy : ((y.1.1, y.1.2), (y.2.1, y.2.2)) = y := rfl
  rw [hy] at h1 h2
  simp only [Pair.rotate, contact, Prod.mk.injEq] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rw [Int.fract_eq_fract] at h1 h2
  obtain ⟨z₁, h1⟩ := h1
  obtain ⟨z₂, h2⟩ := h2
  simp only [after, meetL, Pair.rotate, Prod.mk.injEq]
  refine ⟨⟨Int.fract_eq_fract.mpr ⟨z₁, ?_⟩, h1'⟩, Int.fract_eq_fract.mpr ⟨z₂, ?_⟩, h2'⟩
  · rw [← h1]; unfold shift; ring
  · rw [← h2]; unfold shift; ring

/-! ## One contact of one pair -/

section contact
variable {P g}

/-- Whether Hamilton's equations of a pair hold at time `s` depends only on the curve near `s`. -/
theorem pairAt_congr {ω : ℝ} {e : Pair → ℝ} {Y Y' : ℝ → Pair} {s : ℝ} (h : PairAt ω e Y s) (he : Y' =ᶠ[𝓝 s] Y) : PairAt ω e Y' s := by
  unfold PairAt at h ⊢
  rw [he.self_of_nhds]
  obtain ⟨⟨a, h1, h1'⟩, ⟨b, h2, h2'⟩, ⟨c, h3, h3'⟩, ⟨d, h4, h4'⟩⟩ := h
  exact ⟨⟨a, h1, h1'.congr_of_eventuallyEq (he.fun_comp fun y => y.1.1)⟩, ⟨b, h2, h2'.congr_of_eventuallyEq (he.fun_comp fun y => y.1.2)⟩,
    ⟨c, h3, h3'.congr_of_eventuallyEq (he.fun_comp fun y => y.2.1)⟩, ⟨d, h4, h4'.congr_of_eventuallyEq (he.fun_comp fun y => y.2.2)⟩⟩

/-- Without a pair energy both atoms rotate freely. -/
theorem free_of_pairAt {ω : ℝ} {e : Pair → ℝ} {Y : ℝ → Pair} {s : ℝ} (he : ∀ y, e y = 0) (h : PairAt ω e Y s) :
    HasDerivAt (fun r => (Y r).1.1) (ω / (2 * Real.pi)) s ∧ HasDerivAt (fun r => (Y r).1.2) 0 s ∧
      HasDerivAt (fun r => (Y r).2.1) (ω / (2 * Real.pi)) s ∧ HasDerivAt (fun r => (Y r).2.2) 0 s := by
  obtain ⟨⟨a, h1, h1'⟩, ⟨b, h2, h2'⟩, ⟨c, h3, h3'⟩, ⟨d, h4, h4'⟩⟩ := h
  simp only [he] at h1 h2 h3 h4
  obtain rfl := h1.unique (hasDerivAt_const _ _)
  obtain rfl := h2.unique (hasDerivAt_const _ _)
  obtain rfl := h3.unique (hasDerivAt_const _ _)
  obtain rfl := h4.unique (hasDerivAt_const _ _)
  exact ⟨h1'.congr_deriv (by rw [sub_zero]), h2'.congr_deriv (zero_div _), h3'.congr_deriv (by rw [sub_zero]), h4'.congr_deriv (zero_div _)⟩

/-- A pulse that vanishes outside of `[α, β]`, stretched to the duration `d` of the contact, has the integral one over every interval from the beginning of its
support to a point behind the support. -/
theorem integral_stretched {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∫ u in (0 : ℝ)..1, f u = 1) {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (h0 : ∀ u, u ≤ α ∨ β ≤ u → f u = 0) {T d s₁ s₂ : ℝ} (hd : 0 < d) (hs₁ : (s₁ - T) / d = α) (hs₂ : β ≤ (s₂ - T) / d) :
    ∫ s in s₁..s₂, f ((s - T) / d) / d = 1 := by
  have hi : ∀ x y : ℝ, IntervalIntegrable f volume x y := fun x y => hf.intervalIntegrable _ _
  have hz : ∀ x y : ℝ, (∀ u ∈ uIcc x y, f u = 0) → ∫ u in x..y, f u = 0 := fun x y h => by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) h, intervalIntegral.integral_zero]
  have e1 := hz 0 α fun u hu => h0 u (Or.inl (by rw [uIcc_of_le hα] at hu; exact hu.2))
  have e2 := hz 1 ((s₂ - T) / d) fun u hu => h0 u (Or.inr ((le_min hβ hs₂).trans hu.1))
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hi 0 α) (hi α ((s₂ - T) / d))
  have e4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 ((s₂ - T) / d))
  have e5 : ∫ s in s₁..s₂, f ((s - T) / d) = d * ∫ u in α..(s₂ - T) / d, f u := by
    have h := intervalIntegral.integral_comp_div_sub (a := s₁) (b := s₂) f hd.ne' (T / d)
    simp only [← sub_div, hs₁, smul_eq_mul] at h
    exact h
  rw [intervalIntegral.integral_div, e5, mul_div_cancel_left₀ _ hd.ne']
  linarith

end contact

/-- **One contact of one pair.** The contact begins at the time `T` and lasts for the time `d`. If the pair is inside of an arc at the beginning, there is a
motion `M` for all times. It satisfies Hamilton's equations with the pair energy `ce` outside of a countable set, and after the contact it rotates freely from
the state `after P y`. Along the motion the pair energy is the linear combination of the pulses with the constant coefficients `C`, and it has the derivative of
this combination if only the pulses change. -/
theorem contact_motion (hU : PulseUnique) (hE : PulseExists) {T d : ℝ} (hd : 0 < d) {y : Pair} (hy : Inside P.N y) :
    ∃ (M : ℝ → Pair) (E : Set ℝ) (C : ℝ × ℝ × ℝ), Continuous M ∧ E.Countable ∧ M T = y ∧ (0 ≤ P.b → 0 ≤ C.1 ∧ 0 ≤ C.2.1 ∧ 0 ≤ C.2.2) ∧
      (∀ s, s ∉ E → PairAt P.ω (ce P g T d s) M s) ∧
      (∀ s, T ≤ s → comb g (coef P (M s)) ((s - T) / d) = comb g C ((s - T) / d) ∧ comb' g (coef P (M s)) ((s - T) / d) = comb' g C ((s - T) / d)) ∧
      ∀ s, T + d ≤ s → M s = (after P y).rotate (P.ω / (2 * Real.pi) * (s - T)) := by
  set κ := P.ω / (2 * Real.pi) with hκ
  set T₁ := T + d / 3 with hT₁
  set T₂ := T + 2 * d / 3 with hT₂
  -- the three pulses as functions of time
  have c1 : Continuous fun s => g.g₁ ((s - T) / d) / d := (g.diff₁.continuous.comp (by fun_prop)).div_const d
  have c2 : Continuous fun s => g.g₂ ((s - T) / d) / d := (g.diff₂.continuous.comp (by fun_prop)).div_const d
  have c3 : Continuous fun s => g.g₃ ((s - T) / d) / d := (g.diff₃.continuous.comp (by fun_prop)).div_const d
  have n1 : ∀ s, 0 ≤ g.g₁ ((s - T) / d) / d := fun s => div_nonneg (g.nonneg _).1 hd.le
  have n2 : ∀ s, 0 ≤ g.g₂ ((s - T) / d) / d := fun s => div_nonneg (g.nonneg _).2.1 hd.le
  have i1 : ∫ s in T..T₁, g.g₁ ((s - T) / d) / d = 1 := integral_stretched g.diff₁.continuous g.int₁ le_rfl (by norm_num) g.supp₁ hd (by simp)
    (le_of_eq (by rw [hT₁]; field_simp; ring))
  have i2 : ∫ s in T₁..T₂, g.g₂ ((s - T) / d) / d = 1 := integral_stretched g.diff₂.continuous g.int₂ (by norm_num) (by norm_num) g.supp₂ hd
    (by rw [hT₁]; field_simp; ring) (le_of_eq (by rw [hT₂]; field_simp; ring))
  have i3 : ∀ s, T + d ≤ s → ∫ s in T₂..s, g.g₃ ((s - T) / d) / d = 1 := fun s hs => integral_stretched g.diff₃.continuous g.int₃ (by norm_num) le_rfl
    g.supp₃ hd (by rw [hT₂]; field_simp; ring) ((one_le_div hd).mpr (by linarith))
  -- the motions of the three pulses, one after the other
  obtain ⟨X₁, E₁, cX₁, hE₁, s1, I1, o1⟩ := hE P.N P.m κ T _ y (RingAux.N_pos P) (m_pos P) c1 n1 hy
  obtain ⟨u1, -⟩ := hU P.N P.m κ T T₁ _ X₁ E₁ (RingAux.N_pos P) (m_pos P) (by linarith) c1 n1 i1 cX₁.continuousOn hE₁ (fun t _ h => o1 t h) (I1 T)
  obtain ⟨X₂, E₂, cX₂, hE₂, s2, I2, o2⟩ := hE 1 (fun _ => 3) κ T₁ _ (X₁ T₁) one_pos (fun _ => by norm_num) c2 n2 (inside_one (I1 T₁))
  obtain ⟨u2, -⟩ := hU 1 (fun _ => 3) κ T₁ T₂ _ X₂ E₂ one_pos (fun _ => by norm_num) (by linarith) c2 n2 i2 cX₂.continuousOn hE₂ (fun t _ h => o2 t h) (I2 T₁)
  set X₃ : ℝ → Pair := fun s => (X₂ T₂).rotate (κ * (s - T₂) - P.b * ((X₂ T₂).1.2 + (X₂ T₂).2.2) * ∫ r in T₂..s, g.g₃ ((r - T) / d) / d) with hX₃
  have o3 := fun s => pairAt_rotate (ω := P.ω) (β := P.b) (c := T₂) c3 (X₂ T₂) s
  rw [← hκ] at o3
  have s3 : X₃ T₂ = X₂ T₂ := by simp [hX₃, Pair.rotate]
  have cX₃ : Continuous X₃ := by
    refine ((continuous_iff_continuousAt.mpr fun t => ?_).prodMk continuous_const).prodMk
      ((continuous_iff_continuousAt.mpr fun t => ?_).prodMk continuous_const)
    · obtain ⟨⟨_, _, h⟩, -⟩ := o3 t; exact h.continuousAt
    · obtain ⟨-, -, ⟨_, _, h⟩, -⟩ := o3 t; exact h.continuousAt
  have h12 : T₁ < T₂ := by linarith
  set M : ℝ → Pair := fun s => if s ≤ T₁ then X₁ s else if s ≤ T₂ then X₂ s else X₃ s with hM
  have M1 : ∀ s, s ≤ T₁ → M s = X₁ s := fun s h => if_pos h
  have M2 : ∀ s, T₁ < s → s ≤ T₂ → M s = X₂ s := fun s h h' => by simp only [hM]; rw [if_neg (not_le.mpr h), if_pos h']
  have M3 : ∀ s, T₂ < s → M s = X₃ s := fun s h => by simp only [hM]; rw [if_neg (not_le.mpr (h12.trans h)), if_neg (not_le.mpr h)]
  refine ⟨M, E₁ ∪ E₂ ∪ {T₁, T₂}, ((coef P y).1, (coef P (X₁ T₁)).2.1, (coef P (X₂ T₂)).2.2), ?_, (hE₁.union hE₂).union (Set.toFinite _).countable,
    (M1 T (by linarith)).trans s1, fun hb => ⟨(coef_nonneg P hy.1 hy.2.1).1, (coef_nonneg P (I1 T₁).1 (I1 T₁).2.1).2.1,
      (coef_nonneg P (I2 T₂).1 (I2 T₂).2.1).2.2 hb⟩, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · -- the pieces fit together
    refine Continuous.if_le cX₁ (Continuous.if_le cX₂ cX₃ continuous_id continuous_const fun s h => ?_) continuous_id continuous_const fun s h => ?_
    · rw [show s = T₂ from h, s3]
    · rw [show s = T₁ from h, if_pos h12.le, s2]
  · -- Hamilton's equations
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hs
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs
    rcases lt_or_gt_of_ne h3 with h | h
    · refine pairAt_congr ((pairAt_iff_ode (RingAux.N_pos P) P.m P.ω _ (ce_first P g ?_) X₁ s).mpr (o1 s h1)) ?_
      · rw [div_le_iff₀ hd]; linarith
      · filter_upwards [Iio_mem_nhds h] with r hr using M1 r (le_of_lt hr)
    · rcases lt_or_gt_of_ne h4 with h' | h'
      · refine pairAt_congr ((pairAt_iff_ode one_pos (fun _ => 3) P.ω _ (ce_second P g ?_ ?_) X₂ s).mpr (o2 s h2)) ?_
        · rw [le_div_iff₀ hd]; linarith
        · rw [div_le_iff₀ hd]; linarith
        · filter_upwards [Ioo_mem_nhds h h'] with r hr using M2 r hr.1 (le_of_lt hr.2)
      · have e : ce P g T d s = fun y => Real.pi * P.b * (g.g₃ ((s - T) / d) / d) * (y.1.2 + y.2.2) ^ 2 :=
          funext (ce_third P g (by rw [le_div_iff₀ hd]; linarith))
        rw [e]
        refine pairAt_congr (o3 s) ?_
        filter_upwards [Ioi_mem_nhds h'] with r hr using M3 r hr
  · -- arc, `V` and the total action are constant during the pulses in which they matter
    have lt_iff : ∀ c : ℝ, (s - T) / d < c ↔ s - T < c * d := fun c => div_lt_iff₀ hd
    have gt_iff : ∀ c : ℝ, c < (s - T) / d ↔ c * d < s - T := fun c => lt_div_iff₀ hd
    refine comb_congr g (fun h h' => ?_) (fun h h' => ?_) (fun h h' => ?_)
    · rw [lt_iff] at h'
      rw [M1 s (by linarith)]
      obtain ⟨-, -, e1, e2⟩ := conserved (RingAux.N_pos P) n1 (cX₁.continuousOn (s := Icc T T₁)) hE₁ (fun t _ h => o1 t h) (I1 T) (t := s) ⟨hs, by linarith⟩
      simp only [coef, digit]
      rw [e2, arc_eq (RingAux.N_pos P), e1, ← arc_eq (RingAux.N_pos P), s1]
    · rw [lt_iff] at h'
      rw [gt_iff] at h
      rw [M2 s (by linarith) (by linarith)]
      obtain ⟨-, -, -, e2⟩ := conserved one_pos n2 (cX₂.continuousOn (s := Icc T₁ T₂)) hE₂ (fun t _ h => o2 t h) (I2 T₁) (t := s) ⟨by linarith, by linarith⟩
      simp only [coef]
      rw [e2, s2]
    · rw [gt_iff] at h
      rw [M3 s (by linarith)]
      simp only [coef, hX₃, Pair.rotate]
  · -- the end
    rw [M3 s (by linarith)]
    simp only [hX₃]
    rw [i3 s hs, u2, s2, u1, s1, quarter_rotate, rotate_rotate, rotate_rotate, after, rotate_rotate]
    simp only [Pair.rotate, quarter_sum]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> simp only [digit] <;> ring

end LExistsAux

end Osc.Loc
