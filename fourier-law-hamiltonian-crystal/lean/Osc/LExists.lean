import Osc.LExists2

/-!
# Motions of the chain with local clocks, part 3: the clocks, and the existence of a motion for all times

`LExists2` gives the motion of the atoms during one period `[m, m + 1]`, when the clocks have the angles `a x + s`. Here the actions of the clocks are added.
The energy of the contact of the bond `x` is `f(u) / dur θ x` with a combination `f` of the three pulses and with the elapsed fraction
`u = fract (θ x) / dur θ x`. Along the motion all angles grow with the speed one, so that `d/ds (f(u) ∂u/∂θ y) = ∂/∂θ y (f(u) / dur θ x)`. Therefore the action
`I₀ y + ∑ x, f(u) ∂u/∂θ y` satisfies Hamilton's equation (`clockI`, `hamilton_period`). Between the periods no contact is in progress, and all clocks have the
actions `I₀` again. So the motions of the periods can be put together (`exists_motionL`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace Osc.Loc
namespace LExistsAux
open Osc.RingAux

variable {P : Params} {g : LPulses} {L : ℕ} {a : LField L}

/-! ## The duration of a contact as a function of the angles -/

theorem ne_int_of_fract {x : ℝ} (h : Int.fract x ≠ 0) (z : ℤ) : x ≠ z := by
  rintro rfl
  simp at h

theorem hasDerivAt_fract {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) : HasDerivAt Int.fract 1 x := by
  refine ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_floor hx] with y hy
  simp only [Int.fract, hy, id]

theorem hasDerivAt_update (f : LField L) (y x : ZMod L) : HasDerivAt (fun v => Function.update f y v x) (if x = y then 1 else 0) (f y) := by
  split_ifs with h
  · subst h; simpa using hasDerivAt_id' (f x)
  · simpa [h] using hasDerivAt_const (f y) (f x)

/-- The derivative of the duration `dur θ x` with respect to the angle `θ y`. -/
def ddur (θ : LField L) (x y : ZMod L) : ℝ :=
  (((if x = y then 1 else 0) - if x - 1 = y then 1 else 0) * Int.fract (θ x - θ (x + 1)) +
    Int.fract (θ x - θ (x - 1)) * ((if x = y then 1 else 0) - if x + 1 = y then 1 else 0)) / 2

section duration
variable {θ : LField L} {x : ZMod L}

/-- If the duration is not zero, no neighbouring clock strikes at the same time, and the duration is a differentiable function of all angles. -/
theorem hasDerivAt_dur (hd : dur θ x ≠ 0) (y : ZMod L) : HasDerivAt (fun v => dur (Function.update θ y v) x) (ddur θ x y) (θ y) := by
  have e := Function.update_eq_self y θ
  have k : ∀ x' : ZMod L, Int.fract (θ x - θ x') ≠ 0 → HasDerivAt (fun v => Int.fract (Function.update θ y v x - Function.update θ y v x'))
      ((if x = y then 1 else 0) - if x' = y then 1 else 0) (θ y) := fun x' h =>
    (HasDerivAt.comp (θ y) (h₂ := Int.fract) (by rw [e]; exact hasDerivAt_fract (ne_int_of_fract h))
      ((hasDerivAt_update θ y x).fun_sub (hasDerivAt_update θ y x'))).congr_deriv (one_mul _)
  have hd' := (div_ne_zero_iff.mp hd).1
  exact (((k _ (left_ne_zero_of_mul hd')).mul (k _ (right_ne_zero_of_mul hd'))).div_const 2).congr_deriv (by rw [e]; rfl)

/-- **Derivative of the energy of a contact with respect to an angle**, when the atoms are at rest. -/
theorem hasDerivAt_term (h0 : Int.fract (θ x) ≠ 0) (hd : dur θ x ≠ 0) (y : ZMod L) (p : Pair) :
    HasDerivAt (fun v => (dur (Function.update θ y v) x)⁻¹ * peL P g (elapsed (Function.update θ y v) x) p)
      (-ddur θ x y / dur θ x ^ 2 * comb g (coef P p) (elapsed θ x) + (dur θ x)⁻¹ * (comb' g (coef P p) (elapsed θ x) *
        (((if x = y then 1 else 0) * dur θ x - Int.fract (θ x) * ddur θ x y) / dur θ x ^ 2))) (θ y) := by
  have e := Function.update_eq_self y θ
  have kd := hasDerivAt_dur hd y
  have k0 : HasDerivAt (fun v => Int.fract (Function.update θ y v x)) (if x = y then 1 else 0) (θ y) :=
    (HasDerivAt.comp (θ y) (h₂ := Int.fract) (by rw [e]; exact hasDerivAt_fract (ne_int_of_fract h0)) (hasDerivAt_update θ y x)).congr_deriv (one_mul _)
  have ke : HasDerivAt (fun v => elapsed (Function.update θ y v) x) (((if x = y then 1 else 0) * dur θ x - Int.fract (θ x) * ddur θ x y) / dur θ x ^ 2) (θ y) :=
    (k0.div kd (by rw [e]; exact hd)).congr_deriv (by rw [e])
  have kp : HasDerivAt (fun v => peL P g (elapsed (Function.update θ y v) x) p) _ (θ y) :=
    HasDerivAt.comp (θ y) (h₂ := comb g (coef P p)) (by rw [e]; exact hasDerivAt_comb g _ _) ke
  exact ((kd.inv (by rw [e]; exact hd)).mul kp).congr_deriv (by simp only [Pi.inv_apply, e]; rfl)

end duration

/-- The duration of a contact grows at most as fast as the angle of its own clock, and it does not grow with the other angles. -/
theorem ddur_le (θ : LField L) (x y : ZMod L) : ddur θ x y ≤ if x = y then 1 else 0 := by
  have h1 := Int.fract_nonneg (θ x - θ (x - 1))
  have h2 := Int.fract_nonneg (θ x - θ (x + 1))
  have h3 := (Int.fract_lt_one (θ x - θ (x - 1))).le
  have h4 := (Int.fract_lt_one (θ x - θ (x + 1))).le
  unfold ddur
  split_ifs <;> linarith

/-! ## The clocks run with the speed one -/

/-- The angles of the clocks at the time `s`. -/
def angle (a : LField L) (s : ℝ) : LField L := fun x => a x + s

theorem dur_angle (s : ℝ) (x : ZMod L) : dur (angle a s) x = dur a x := dur_add a s x

theorem ddur_angle (s : ℝ) (x y : ZMod L) : ddur (angle a s) x y = ddur a x y := by simp only [ddur, angle, add_sub_add_right_eq_sub]

/-- The place of the clock `x` in the period that begins at the time `m`. Before it strikes, the last contact of its bond is over. -/
theorem clock_place (ha : Admissible a) (m : ℕ) {s : ℝ} (hs : s ∈ Ioo (m : ℝ) (m + 1)) (x : ZMod L) (hne : s ≠ m + strike a x) :
    0 < Int.fract (angle a s x) ∧ ((s < m + strike a x ∧ 1 ≤ elapsed (angle a s) x) ∨
      (m + strike a x < s ∧ Int.fract (angle a s x) = s - (m + strike a x))) := by
  obtain ⟨⟨h0, h1⟩, -, hd⟩ := ha x
  have hd0 := ha.dur_pos x
  unfold strike at hne ⊢
  rcases lt_or_gt_of_ne hne with h | h
  · have e : Int.fract (angle a s x) = a x + (s - m) :=
      Int.fract_eq_iff.mpr ⟨by linarith [hs.1], by linarith, m, by simp only [angle]; push_cast; ring⟩
    refine ⟨by rw [e]; linarith [hs.1], Or.inl ⟨h, ?_⟩⟩
    rw [elapsed, dur_angle, one_le_div hd0, e]
    linarith [hs.1]
  · have e : Int.fract (angle a s x) = s - (m + (1 - a x)) :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hs.2], m + 1, by simp only [angle]; push_cast; ring⟩
    exact ⟨by rw [e]; linarith, Or.inr ⟨h, e⟩⟩

variable [NeZero L]

/-- The energy of the contacts when the clocks have the angles `a x + s`. -/
theorem HL_angle (ha : Admissible a) (m : ℕ) {s : ℝ} (hs : s ∈ Ioo (m : ℝ) (m + 1)) (hne : ∀ x, s ≠ m + strike a x) (I φ J : LField L) :
    HL P g ⟨angle a s, I, φ, J⟩ = ∑ x, (I x + P.ω * J x) - ∑ x, ce P g (m + strike a x) (dur a x) s (pair x (φ, J)) := by
  unfold HL
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pairEnergyL_eq, ce, dur_angle]
  congr 1
  change peL P g _ (pair x (φ, J)) = peL P g _ (pair x (φ, J))
  have hd0 := ha.dur_pos x
  rcases (clock_place ha m hs x (hne x)).2 with ⟨h, h1⟩ | ⟨h, h1⟩
  · rw [peL_off P g (Or.inr h1), peL_off P g (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le))]
  · rw [elapsed, dur_angle, h1]

/-! ## The equations of the atoms -/

omit [NeZero L] in
/-- The windows of neighbouring bonds have no time in common. -/
theorem act_disjoint (ha : Admissible a) {m s : ℝ} {x y : ZMod L} (hxy : y = x + 1 ∨ y + 1 = x) (h : act a m x s) : ¬ act a m y s := fun h' => by
  rcases le_total (strike a y) (strike a x) with hle | hle
  · linarith [window_before ha hxy hle, h.1, h'.2]
  · linarith [window_before ha (hxy.symm.imp Eq.symm Eq.symm) hle, h.2, h'.1]

/-- A finite sum in which only one term depends on the variable. -/
theorem hasDerivAt_sum_single {F : ZMod L → ℝ → ℝ} {A v₀ : ℝ} (x₀ : ZMod L) (h0 : HasDerivAt (F x₀) A v₀) (c : ZMod L → ℝ)
    (h : ∀ x, x ≠ x₀ → ∀ v, F x v = c x) : HasDerivAt (fun v => ∑ x, F x v) A v₀ := by
  refine (HasDerivAt.fun_sum (A' := fun x => if x = x₀ then A else 0) fun x _ => ?_).congr_deriv (by simp)
  by_cases hx : x = x₀
  · subst hx; simpa using h0
  · rw [if_neg hx, show F x = fun _ => c x from funext (h x hx)]
    exact hasDerivAt_const _ _

omit [NeZero L] in
/-- The energy of the bond `x` does not depend on the atom `y` if it is zero or if `y` is not an atom of this bond. -/
theorem indep {G : Pair → ℝ} {x y : ZMod L} (h : (∀ p, G p = 0) ∨ (x ≠ y ∧ x + 1 ≠ y)) (z : LState L) (v : ℝ) :
    G (pair x (z.1, Function.update z.2 y v)) = G (pair x z) ∧ G (pair x (Function.update z.1 y v, z.2)) = G (pair x z) := by
  rcases h with h | ⟨h, h'⟩
  · simp only [h, and_self]
  · simp only [pair, Function.update_of_ne h, Function.update_of_ne h', and_self]

/-- **The equations of the atom `y`**, when all contacts of the period take place. -/
theorem atom_eqs (h2 : 2 ≤ L) (ha : Admissible a) {m : ℝ} {l : List (ZMod L)} (hl : ∀ x, x ∈ l) {w : LState L} {Y : ℝ → LState L} {E : Set ℝ}
    {C : ZMod L → ℝ × ℝ × ℝ} (h : Part P g a m l w Y E C) {s : ℝ} (hs : s ∉ E) (y : ZMod L) :
    (∃ A, HasDerivAt (fun v => ∑ x, ce P g (m + strike a x) (dur a x) s (pair x ((Y s).1, Function.update (Y s).2 y v))) A ((Y s).2 y) ∧
      HasDerivAt (fun r => (Y r).1 y) ((P.ω - A) / (2 * Real.pi)) s) ∧
    ∃ B, HasDerivAt (fun v => ∑ x, ce P g (m + strike a x) (dur a x) s (pair x (Function.update (Y s).1 y v, (Y s).2))) B ((Y s).1 y) ∧
      HasDerivAt (fun r => (Y r).2 y) (B / (2 * Real.pi)) s := by
  -- without a contact there is no energy
  have hoff : ∀ x, ¬ act a m x s → ∀ p, ce P g (m + strike a x) (dur a x) s p = 0 := fun x hx p => ce_off P g (ha.dur_pos x) (by
    by_contra hcon
    push Not at hcon
    exact hx hcon) p
  by_cases h1 : act a m y s
  · -- the atom `y` is the first atom of the pair in contact
    obtain ⟨⟨A, kA, kA'⟩, ⟨B, kB, kB'⟩, -, -⟩ := h.pairs s hs y (hl y) h1
    have hi : ∀ x, x ≠ y → (∀ p, ce P g (m + strike a x) (dur a x) s p = 0) ∨ (x ≠ y ∧ x + 1 ≠ y) := fun x hx => by
      by_cases hx' : x + 1 = y
      · exact Or.inl (hoff x (act_disjoint ha (Or.inr hx') h1))
      · exact Or.inr ⟨hx, hx'⟩
    have hy := succ_ne h2 y
    refine ⟨⟨A, hasDerivAt_sum_single y (hasDerivAt_eq kA (fun v => ?_) rfl) _ fun x hx v => (indep (hi x hx) (Y s) v).1, kA'⟩,
      ⟨B, hasDerivAt_sum_single y (hasDerivAt_eq kB (fun v => ?_) rfl) _ fun x hx v => (indep (hi x hx) (Y s) v).2, kB'⟩⟩ <;>
      simp only [pair, Function.update_self, Function.update_of_ne hy]
  · by_cases h1' : act a m (y - 1) s
    · -- it is the second atom
      obtain ⟨x₀, rfl⟩ : ∃ x₀, y = x₀ + 1 := ⟨y - 1, (sub_add_cancel y 1).symm⟩
      rw [add_sub_cancel_right] at h1'
      obtain ⟨-, -, ⟨A, kA, kA'⟩, ⟨B, kB, kB'⟩⟩ := h.pairs s hs x₀ (hl x₀) h1'
      have hi : ∀ x, x ≠ x₀ → (∀ p, ce P g (m + strike a x) (dur a x) s p = 0) ∨ (x ≠ x₀ + 1 ∧ x + 1 ≠ x₀ + 1) := fun x hx => by
        by_cases hx' : x = x₀ + 1
        · exact Or.inl (hoff x (hx' ▸ h1))
        · exact Or.inr ⟨hx', fun h => hx (add_right_cancel h)⟩
      have hy := (succ_ne h2 x₀).symm
      refine ⟨⟨A, hasDerivAt_sum_single x₀ (hasDerivAt_eq kA (fun v => ?_) rfl) _ fun x hx v => (indep (hi x hx) (Y s) v).1, kA'⟩,
        ⟨B, hasDerivAt_sum_single x₀ (hasDerivAt_eq kB (fun v => ?_) rfl) _ fun x hx v => (indep (hi x hx) (Y s) v).2, kB'⟩⟩ <;>
        simp only [pair, Function.update_self, Function.update_of_ne hy]
    · -- the atom is free
      obtain ⟨k1, k2⟩ := h.free s hs y (fun _ => h1) (fun _ => h1')
      have hi : ∀ x, (∀ p, ce P g (m + strike a x) (dur a x) s p = 0) ∨ (x ≠ y ∧ x + 1 ≠ y) := fun x => by
        by_cases hx : x = y
        · exact Or.inl (hoff x (hx ▸ h1))
        · by_cases hx' : x + 1 = y
          · exact Or.inl (hoff x (by rw [← hx', add_sub_cancel_right] at h1'; exact h1'))
          · exact Or.inr ⟨hx, hx'⟩
      refine ⟨⟨0, ?_, k1.congr_deriv (by rw [sub_zero])⟩, ⟨0, ?_, k2.congr_deriv (zero_div _).symm⟩⟩
      · simp only [(indep (hi _) (Y s) _).1]; exact hasDerivAt_const _ _
      · simp only [(indep (hi _) (Y s) _).2]; exact hasDerivAt_const _ _

/-! ## The actions of the clocks -/

/-- The action of the clock `y` at the time `s` of the period that begins at the time `m`: the sum over the bonds `x` of the pulse combination `C x` at the
elapsed fraction of the contact, times the derivative of this fraction with respect to the angle of the clock `y`. -/
def clockI (g : LPulses) (a : LField L) (m : ℝ) (C : ZMod L → ℝ × ℝ × ℝ) (I₀ : LField L) (s : ℝ) : LField L := fun y =>
  I₀ y + ∑ x, comb g (C x) ((s - (m + strike a x)) / dur a x) *
    (((if x = y then 1 else 0) * dur a x - (s - (m + strike a x)) * ddur a x y) / dur a x ^ 2)

theorem hasDerivAt_clockI (g : LPulses) (a : LField L) (m : ℝ) (C : ZMod L → ℝ × ℝ × ℝ) (I₀ : LField L) (y : ZMod L) (s : ℝ) :
    HasDerivAt (fun r => clockI g a m C I₀ r y) (∑ x, (comb' g (C x) ((s - (m + strike a x)) / dur a x) * (1 / dur a x) *
        (((if x = y then 1 else 0) * dur a x - (s - (m + strike a x)) * ddur a x y) / dur a x ^ 2) +
      comb g (C x) ((s - (m + strike a x)) / dur a x) * (-ddur a x y / dur a x ^ 2))) s := by
  refine (HasDerivAt.fun_sum fun x _ => ?_).const_add (I₀ y)
  have k1 : HasDerivAt (fun r : ℝ => r - (m + strike a x)) 1 s := (hasDerivAt_id s).sub_const _
  have k2 := HasDerivAt.comp s (h₂ := comb g (C x)) (hasDerivAt_comb g (C x) _) (k1.div_const (dur a x))
  have k3 := (((k1.mul_const (ddur a x y)).const_sub ((if x = y then (1 : ℝ) else 0) * dur a x)).div_const (dur a x ^ 2))
  exact (k2.mul k3).congr_deriv (by rw [one_mul]; rfl)

/-- At the ends of the period no contact is in progress, and the actions of the clocks are `I₀`. -/
theorem clockI_ends (ha : Admissible a) (m : ℝ) (C : ZMod L → ℝ × ℝ × ℝ) (I₀ : LField L) : clockI g a m C I₀ m = I₀ ∧ clockI g a m C I₀ (m + 1) = I₀ := by
  have key : ∀ s, (∀ x, (s - (m + strike a x)) / dur a x ≤ 0 ∨ 1 ≤ (s - (m + strike a x)) / dur a x) → clockI g a m C I₀ s = I₀ := fun s h => by
    funext y
    simp only [clockI, (comb_off g _ (h _)).1, zero_mul, Finset.sum_const_zero, add_zero]
  refine ⟨key m fun x => Or.inl ?_, key (m + 1) fun x => Or.inr ?_⟩
  · refine div_nonpos_of_nonpos_of_nonneg ?_ (ha.dur_pos x).le
    unfold strike; linarith [(ha x).1.2]
  · rw [one_le_div (ha.dur_pos x)]
    unfold strike; linarith [(ha x).2.2]

/-- If the coefficients of the pulses are not negative, the actions of the clocks are never smaller than `I₀`. -/
theorem le_clockI (ha : Admissible a) (m : ℝ) {C : ZMod L → ℝ × ℝ × ℝ} (hC : ∀ x, 0 ≤ (C x).1 ∧ 0 ≤ (C x).2.1 ∧ 0 ≤ (C x).2.2) (I₀ : LField L)
    (s : ℝ) (y : ZMod L) : I₀ y ≤ clockI g a m C I₀ s y := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => ?_)
  have hd := ha.dur_pos x
  set u := (s - (m + strike a x)) / dur a x with hu
  by_cases h : u ≤ 0 ∨ 1 ≤ u
  · rw [(comb_off g _ h).1, zero_mul]
  · push Not at h
    have e : s - (m + strike a x) = u * dur a x := by rw [hu]; field_simp
    have h3 := ddur_le a x y
    have h4 : u * ddur a x y ≤ if x = y then 1 else 0 := by
      split_ifs at h3 ⊢ <;> nlinarith [h.1, h.2]
    obtain ⟨n1, n2, n3⟩ := g.nonneg u
    obtain ⟨c1, c2, c3⟩ := hC x
    refine mul_nonneg (by unfold comb; positivity) (div_nonneg ?_ (by positivity))
    rw [e, show ((if x = y then 1 else 0) * dur a x - u * dur a x * ddur a x y : ℝ) = ((if x = y then 1 else 0) - u * ddur a x y) * dur a x by ring]
    exact mul_nonneg (by linarith) hd.le

/-! ## Hamilton's equations -/

/-- The curve of atoms and clocks. -/
def full (a : LField L) (I : ℝ → LField L) (Y : ℝ → LState L) (s : ℝ) : LFull L := ⟨angle a s, I s, (Y s).1, (Y s).2⟩

/-- **Hamilton's equations during one period.** -/
theorem hamilton_period (h2 : 2 ≤ L) (ha : Admissible a) (m : ℕ) {l : List (ZMod L)} (hl : ∀ x, x ∈ l) {w : LState L} {Y : ℝ → LState L} {E : Set ℝ}
    {C : ZMod L → ℝ × ℝ × ℝ} (h : Part P g a m l w Y E C) (I₀ : LField L) {s : ℝ} (hs : s ∈ Ioo (m : ℝ) (m + 1)) (hsE : s ∉ E)
    (hne : ∀ x, s ≠ m + strike a x) : HamiltonAtL (HL P g) (full a (clockI g a m C I₀) Y) s := by
  intro y
  obtain ⟨⟨A, kA, kA'⟩, ⟨B, kB, kB'⟩⟩ := atom_eqs h2 ha hl h hsE y
  have hω : HasDerivAt (fun v => ∑ x, (clockI g a m C I₀ s x + P.ω * Function.update (Y s).2 y v x)) P.ω ((Y s).2 y) :=
    (HasDerivAt.fun_sum fun x _ => ((hasDerivAt_update (Y s).2 y x).const_mul P.ω).const_add _).congr_deriv (by simp)
  have hI : HasDerivAt (fun v => ∑ x, (Function.update (clockI g a m C I₀ s) y v x + P.ω * (Y s).2 x)) 1 (clockI g a m C I₀ s y) :=
    (HasDerivAt.fun_sum fun x _ => (hasDerivAt_update (clockI g a m C I₀ s) y x).add_const _).congr_deriv (by simp)
  refine ⟨⟨1, ?_, (hasDerivAt_id s).const_add (a y)⟩,
    ⟨-∑ x, (-ddur a x y / dur a x ^ 2 * comb g (coef P (pair x (Y s))) (elapsed (angle a s) x) +
      (dur a x)⁻¹ * (comb' g (coef P (pair x (Y s))) (elapsed (angle a s) x) *
        (((if x = y then 1 else 0) * dur a x - Int.fract (angle a s x) * ddur a x y) / dur a x ^ 2))),
      ?_, (hasDerivAt_clockI g a m C I₀ y s).congr_deriv ?_⟩, ⟨P.ω - A, ?_, kA'⟩, ⟨-B, ?_, ?_⟩⟩
  · -- the derivative with respect to the action of a clock
    exact hasDerivAt_eq (hI.sub_const _) (fun v => HL_angle ha m hs hne _ _ _) rfl
  · -- the derivative with respect to the angle of a clock
    have k := HasDerivAt.fun_sum (u := Finset.univ) fun (x : ZMod L) _ => hasDerivAt_term (P := P) (g := g) (θ := angle a s) (x := x)
      (clock_place ha m hs x (hne x)).1.ne' (by rw [dur_angle]; exact (ha.dur_pos x).ne') y (pair x (Y s))
    simp only [dur_angle, ddur_angle] at k
    exact hasDerivAt_eq (k.const_sub (∑ x, (clockI g a m C I₀ s x + P.ω * (Y s).2 x))) (fun v => by simp only [HL, full, pairEnergyL_eq]; rfl) rfl
  · -- it is the derivative of the action with respect to time
    rw [neg_neg]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hd := ha.dur_pos x
    rcases (clock_place ha m hs x (hne x)).2 with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · obtain ⟨o1, o2⟩ := comb_off g (coef P (pair x (Y s))) (Or.inr h3)
      obtain ⟨o3, o4⟩ := comb_off g (C x) (u := (s - (m + strike a x)) / dur a x) (Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
      rw [o1, o2, o3, o4]; ring
    · rw [show elapsed (angle a s) x = (s - (m + strike a x)) / dur a x by rw [elapsed, h3, dur_angle], h3]
      have e : comb g (coef P (pair x (Y s))) ((s - (m + strike a x)) / dur a x) = comb g (C x) ((s - (m + strike a x)) / dur a x) ∧
          comb' g (coef P (pair x (Y s))) ((s - (m + strike a x)) / dur a x) = comb' g (C x) ((s - (m + strike a x)) / dur a x) := by
        by_cases h4 : s < m + strike a x + dur a x
        · exact h.energy x (hl x) s ⟨h1, h4⟩
        · have h5 : 1 ≤ (s - (m + strike a x)) / dur a x := (one_le_div hd).mpr (by linarith)
          rw [(comb_off g _ (Or.inr h5)).1, (comb_off g _ (Or.inr h5)).2, (comb_off g _ (Or.inr h5)).1, (comb_off g _ (Or.inr h5)).2]
          exact ⟨rfl, rfl⟩
      rw [e.1, e.2]; ring
  · -- the derivative with respect to the action of an atom
    exact hasDerivAt_eq (hω.sub kA) (fun v => HL_angle ha m hs hne _ _ _) rfl
  · -- the derivative with respect to the phase of an atom
    exact hasDerivAt_eq (kB.const_sub (∑ x, (clockI g a m C I₀ s x + P.ω * (Y s).2 x))) (fun v => HL_angle ha m hs hne _ _ _) rfl
  · rw [neg_neg]; exact kB'

/-! ## One period -/

/-- The state `z'` of the atoms at the time `s` is given by the contact process that starts at the state `z`. -/
def Rep (P : Params) (z : LState L) (s : ℝ) (z' : LState L) : Prop := ∃ l, ∀ y, RepAt (runL P l z) (P.ω / (2 * Real.pi) * s) z' y

/-- **The motion of atoms and clocks during one period.** At both ends of the period all clocks have the actions `I₀`. -/
theorem exists_period (hU : PulseUnique) (hE : PulseExists) (g : LPulses) (h2 : 2 ≤ L) (ha : Admissible a) {z : LState L} (hz : RegularL P z)
    (I₀ : LField L) (m : ℕ) {z₀ : LState L} (h0 : Rep P z m z₀) :
    ∃ (I : ℝ → LField L) (Y : ℝ → LState L) (E : Set ℝ), Continuous I ∧ Continuous Y ∧ E.Countable ∧
      (I m = I₀ ∧ I (m + 1) = I₀) ∧ (Y m = z₀ ∧ Rep P z (m + 1) (Y (m + 1))) ∧ (0 ≤ P.b → ∀ s x, I₀ x ≤ I s x) ∧
      ∀ s ∈ Ioo (m : ℝ) (m + 1), s ∉ E → HamiltonAtL (HL P g) (full a I Y) s := by
  obtain ⟨l₀, h0⟩ := h0
  obtain ⟨l, hl, hl'⟩ := exists_order a
  obtain ⟨Y, E, C, Y0, h⟩ := exists_part (g := g) hU hE h2 ha hz m l₀ h0 l hl'
  refine ⟨clockI g a m C I₀, Y, E ∪ range fun x => m + strike a x, ?_, h.cont, h.countable.union (countable_range _), clockI_ends ha m C I₀,
    ⟨Y0, l ++ l₀, fun y => h.state y _ fun x _ _ => ?_⟩, fun hb s x => le_clockI ha m (fun x => h.sign hb x (hl x)) I₀ s x, fun s hs hsE => ?_⟩
  · exact continuous_pi fun y => continuous_iff_continuousAt.mpr fun s => (hasDerivAt_clockI g a m C I₀ y s).continuousAt
  · unfold strike; linarith [(ha x).2.2]
  · simp only [mem_union, mem_range, not_or, not_exists] at hsE
    exact hamilton_period h2 ha m hl h I₀ hs hsE.1 fun x hx => hsE.2 x hx.symm

omit [NeZero L] in
/-- Whether Hamilton's equations hold at the time `s` depends only on the curve near `s`. -/
theorem hamiltonAtL_congr {H : LFull L → ℝ} {X X' : ℝ → LFull L} {s : ℝ} (h : HamiltonAtL H X s) (e : X' =ᶠ[𝓝 s] X) : HamiltonAtL H X' s := by
  unfold HamiltonAtL at h ⊢
  rw [e.self_of_nhds]
  intro x
  obtain ⟨⟨a₁, h1, h1'⟩, ⟨a₂, h2, h2'⟩, ⟨a₃, h3, h3'⟩, ⟨a₄, h4, h4'⟩⟩ := h x
  exact ⟨⟨a₁, h1, h1'.congr_of_eventuallyEq (e.fun_comp fun s => s.θ x)⟩, ⟨a₂, h2, h2'.congr_of_eventuallyEq (e.fun_comp fun s => s.I x)⟩,
    ⟨a₃, h3, h3'.congr_of_eventuallyEq (e.fun_comp fun s => s.φ x)⟩, ⟨a₄, h4, h4'.congr_of_eventuallyEq (e.fun_comp fun s => s.J x)⟩⟩

end LExistsAux

variable (P : Params) {L : ℕ} [NeZero L]

open LExistsAux in
/-- **From every regular state of the atoms and from all admissible angles of the clocks there is a motion for all times**, with any actions `I₀` of the clocks
at the beginning. If `P.b ≥ 0`, the pair energies have the same sign, and the action of a clock is never smaller than at the beginning. -/
theorem exists_motionL (hU : PulseUnique) (hE : PulseExists) (h3 : 3 ≤ L) (g : LPulses) {a : LField L} (ha : Admissible a) {z : LState L} (hz : RegularL P z)
    (I₀ : LField L) :
    ∃ X : ℝ → LFull L, IsMotionL P g X ∧ StartsL X a z ∧ (X 0).I = I₀ ∧ (0 ≤ P.b → ∀ s, 0 ≤ s → ∀ x, I₀ x ≤ (X s).I x) := by
  choose I Y E cI cY hE' hI hY hb hH using fun (k : ℕ) (y : {y : LState L // Rep P z k y}) => exists_period hU hE g (by omega) ha hz I₀ k y.2
  -- the states of the atoms at the ends of the periods, the motions `F k` during the periods, and the motion `X` for all times
  let st : (k : ℕ) → {y : LState L // Rep P z k y} := fun k => Nat.rec
    ⟨z, [], fun y => ⟨by rw [Nat.cast_zero, mul_zero, sub_zero]; exact Int.fract_eq_self.mpr (hz.1 y), rfl⟩⟩
    (fun k y => ⟨Y k y (k + 1), by rw [Nat.cast_succ]; exact (hY k y).2⟩) k
  let F : ℕ → ℝ → LFull L := fun k => full a (I k (st k)) (Y k (st k))
  let X : ℝ → LFull L := fun s => F ⌊s⌋₊ s
  have hF : ∀ (k : ℕ) (r : ℝ), r = k → F k r = ⟨angle a r, I₀, (st k).1.1, (st k).1.2⟩ := by
    rintro k _ rfl
    simp only [F, full]
    rw [(hI k (st k)).1, (hY k (st k)).1]
  have hX : ∀ k : ℕ, ∀ s ∈ Icc (k : ℝ) (k + 1), X s = F k s := by
    intro k s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · have h1 : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
      change F ⌊(k : ℝ) + 1⌋₊ (k + 1) = F k (k + 1)
      rw [h1, hF (k + 1) (k + 1) (Nat.cast_succ k).symm]
      simp only [F, full]
      rw [(hI k (st k)).2]
    · have h1 : ⌊s⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hs.1)).mpr ⟨hs.1, hlt⟩
      change F ⌊s⌋₊ s = F k s
      rw [h1]
  have hfl : ∀ s : ℝ, 0 ≤ s → s ∈ Icc (⌊s⌋₊ : ℝ) (⌊s⌋₊ + 1) := fun s hs => ⟨Nat.floor_le hs, (Nat.lt_floor_add_one s).le⟩
  have hX0 : X 0 = ⟨a, I₀, z.1, z.2⟩ := by
    rw [hX 0 0 (by simp), hF 0 0 Nat.cast_zero.symm, show angle a 0 = a from funext fun x => add_zero (a x)]
    rfl
  have hcont : ∀ f : LFull L → ℝ, (∀ k, Continuous fun s => f (F k s)) → ContinuousOn (fun s => f (X s)) (Ici 0) := fun f hf =>
    RingAux.continuousOn_slots fun k => (hf k).continuousOn.congr fun s hs => by simp only [hX k s hs]
  refine ⟨X, ⟨fun x => ⟨hcont (fun s => s.θ x) fun k => continuous_const.add continuous_id, hcont (fun s => s.I x) fun k => (continuous_apply x).comp (cI _ _),
    hcont (fun s => s.φ x) fun k => (continuous_apply x).comp (cY _ _).fst, hcont (fun s => s.J x) fun k => (continuous_apply x).comp (cY _ _).snd⟩,
    (⋃ k, E k (st k)) ∪ range (Nat.cast : ℕ → ℝ), (countable_iUnion fun k => hE' _ _).union (countable_range _), fun s hs hsE => ?_⟩,
    ⟨by rw [hX0], by rw [hX0], by rw [hX0]⟩, by rw [hX0], fun hb0 s hs x => ?_⟩
  · -- between two integers the motion is that of one period
    simp only [mem_union, mem_iUnion, mem_range, not_or, not_exists] at hsE
    have hs' : s ∈ Ioo (⌊s⌋₊ : ℝ) (⌊s⌋₊ + 1) := ⟨lt_of_le_of_ne (hfl s hs.le).1 (hsE.2 _), Nat.lt_floor_add_one s⟩
    refine hamiltonAtL_congr (hH ⌊s⌋₊ (st ⌊s⌋₊) s hs' (hsE.1 _)) ?_
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr using hX _ r ⟨hr.1.le, hr.2.le⟩
  · rw [hX _ s (hfl s hs)]
    exact hb _ _ hb0 s x

end Osc.Loc
