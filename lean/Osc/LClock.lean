import Osc.LMoments

/-!
# The clocks of the bonds and the windows of the contacts

At the time `s` the clock of the bond `x` has the angle `a x + s`. The contact of the bond `x` is in progress if `Int.fract (a x + s) < dur a x`. This set of
times is the window of the bond. For admissible initial angles `a` and `0 ≤ s` it consists of the intervals `[m + strike a x, m + strike a x + dur a x)` with
`m = 0, 1, 2, ...`. Each of them lies in `[m, m + 1]`, and the windows of neighbouring bonds are disjoint.
-/

open Set

noncomputable section
namespace Osc.Loc

variable {L : ℕ}

/-- The duration of a contact depends only on the differences of the angles. -/
theorem dur_add (a : LField L) (s : ℝ) (x : ZMod L) : dur (fun y => a y + s) x = dur a x := by
  simp only [dur, add_sub_add_right_eq_sub]

/-- The part of the contact that is over at the time `s`. -/
theorem elapsed_add (a : LField L) (s : ℝ) (x : ZMod L) : elapsed (fun y => a y + s) x = Int.fract (a x + s) / dur a x := by
  simp only [elapsed, dur_add]

/-- Different angles between 0 and 1 have a difference that is not an integer. -/
theorem fract_sub_pos {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : u ≠ v) : 0 < Int.fract (u - v) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => h ?_
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0.symm
  have h1 : (-1 : ℝ) < z := by rw [hz]; linarith [hu.1, hv.2]
  have h2 : (z : ℝ) < 1 := by rw [hz]; linarith [hu.2, hv.1]
  have h3 : -1 < z := by exact_mod_cast h1
  have h4 : z < 1 := by exact_mod_cast h2
  obtain rfl : z = 0 := by omega
  rw [Int.cast_zero] at hz
  linarith

/-- The duration of a contact is never negative, for any angles. -/
theorem dur_nonneg (a : LField L) (x : ZMod L) : 0 ≤ dur a x :=
  div_nonneg (mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _)) two_pos.le

/-- A contact lasts at most half of the time to the next strike of the right neighbour. -/
theorem dur_le_right (a : LField L) (x : ZMod L) : dur a x ≤ Int.fract (a x - a (x + 1)) / 2 := by
  unfold dur
  have h1 := Int.fract_nonneg (a x - a (x + 1))
  have h2 := (Int.fract_lt_one (a x - a (x - 1))).le
  linarith [mul_le_of_le_one_left h1 h2]

/-- A contact lasts at most half of the time to the next strike of the left neighbour. -/
theorem dur_le_left (a : LField L) (x : ZMod L) : dur a x ≤ Int.fract (a x - a (x - 1)) / 2 := by
  unfold dur
  have h1 := Int.fract_nonneg (a x - a (x - 1))
  have h2 := (Int.fract_lt_one (a x - a (x + 1))).le
  linarith [mul_le_of_le_one_right h1 h2]

/-- A contact is shorter than half a period, for any angles. -/
theorem dur_lt_half (a : LField L) (x : ZMod L) : dur a x < 1 / 2 := by
  have h1 := dur_le_right a x
  have h2 := Int.fract_lt_one (a x - a (x + 1))
  linarith

/-- For admissible angles every contact has a positive duration. -/
theorem Admissible.dur_pos {a : LField L} (ha : Admissible a) (x : ZMod L) : 0 < dur a x := by
  have h1 : 0 < Int.fract (a x - a (x + 1)) := fract_sub_pos (ha x).1 (ha (x + 1)).1 (ha x).2.1
  have h2 : 0 < Int.fract (a x - a (x - 1)) := fract_sub_pos (ha x).1 (ha (x - 1)).1 fun h => (ha (x - 1)).2.1 (by rw [sub_add_cancel]; exact h.symm)
  exact div_pos (mul_pos h2 h1) two_pos

/-- The strike times of clocks with admissible initial angles. -/
theorem Admissible.strikes {a : LField L} (ha : Admissible a) : Strikes (strike a) := fun x => by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := ha x
  exact ⟨⟨by simp only [strike]; linarith, by simp only [strike]; linarith⟩, fun h => h3 (by simp only [strike] at h; linarith)⟩

/-- Every contact begins and ends inside of one period `[m, m + 1]`. -/
theorem Admissible.strike_add_dur_le {a : LField L} (ha : Admissible a) (x : ZMod L) : strike a x + dur a x ≤ 1 := by
  have := (ha x).2.2; simp only [strike]; linarith

/-- There are at least two atoms. -/
theorem Admissible.two_le [NeZero L] {a : LField L} (ha : Admissible a) : 2 ≤ L := two_le_of_strikes ha.strikes

/-! ## The windows of neighbouring bonds are disjoint -/

/-- Two clocks with the angles `u + s` and `v + s`. If the window of each clock is at most half as long as the time from its strike to the next strike of the
other clock, the windows are disjoint. -/
theorem not_both {u v s d e : ℝ} (h1 : d ≤ Int.fract (u - v) / 2) (h2 : e ≤ Int.fract (v - u) / 2) (hu : Int.fract (u + s) < d) : e ≤ Int.fract (v + s) := by
  by_contra! hv
  have key : ∀ p q : ℝ, Int.fract (q + s) ≤ Int.fract (p + s) → Int.fract (p - q) = Int.fract (p + s) - Int.fract (q + s) := fun p q h => by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith [Int.fract_lt_one (p + s), Int.fract_nonneg (q + s)], ⌊p + s⌋ - ⌊q + s⌋, ?_⟩
    rw [Int.fract, Int.fract]; push_cast; ring
  rcases le_total (Int.fract (v + s)) (Int.fract (u + s)) with h | h
  · linarith [key u v h, Int.fract_nonneg (v + s), Int.fract_nonneg (u + s)]
  · linarith [key v u h, Int.fract_nonneg (v + s), Int.fract_nonneg (u + s)]

/-- During a contact of the bond `x` there is no contact of the bond `x + 1`. -/
theorem window_right (a : LField L) {x : ZMod L} {s : ℝ} (h : Int.fract (a x + s) < dur a x) : dur a (x + 1) ≤ Int.fract (a (x + 1) + s) := by
  have h2 := dur_le_left a (x + 1)
  rw [add_sub_cancel_right] at h2
  exact not_both (dur_le_right a x) h2 h

/-- During a contact of the bond `x` there is no contact of the bond `x - 1`. -/
theorem window_left (a : LField L) {x : ZMod L} {s : ℝ} (h : Int.fract (a x + s) < dur a x) : dur a (x - 1) ≤ Int.fract (a (x - 1) + s) := by
  have h2 := dur_le_right a (x - 1)
  rw [sub_add_cancel] at h2
  exact not_both (dur_le_left a x) h2 h

/-- During a contact of the bond `x` there is no contact of a neighbouring bond. -/
theorem window_disjoint (a : LField L) {x y : ZMod L} (hy : y = x + 1 ∨ y = x - 1) {s : ℝ} (h : Int.fract (a x + s) < dur a x) :
    dur a y ≤ Int.fract (a y + s) := by
  rcases hy with rfl | rfl
  · exact window_right a h
  · exact window_left a h

/-! ## The windows as intervals of time -/

/-- Between two strikes the angle of the clock (modulo one) is the time since the last strike. The strike before the time zero has the number `m = -1`. -/
theorem fract_clock (a : LField L) {x : ZMod L} {m : ℤ} {s : ℝ} (h1 : m + strike a x ≤ s) (h2 : s < m + 1 + strike a x) :
    Int.fract (a x + s) = s - (m + strike a x) := by
  simp only [strike] at h1 h2 ⊢
  rw [Int.fract_eq_iff]
  refine ⟨by linarith, by linarith, m + 1, ?_⟩
  push_cast; ring

/-- The contact number `m` of the bond `x` is in progress from the time `m + strike a x` to the time `m + strike a x + dur a x`. -/
theorem window_mem (a : LField L) {x : ZMod L} {m : ℤ} {s : ℝ} (h1 : m + strike a x ≤ s) (h2 : s < m + strike a x + dur a x) :
    Int.fract (a x + s) < dur a x := by
  rw [fract_clock a h1 (by linarith [dur_lt_half a x])]; linarith

/-- From the end of a contact to the next strike no contact of the bond is in progress. -/
theorem window_not_mem (a : LField L) {x : ZMod L} {m : ℤ} {s : ℝ} (h1 : m + strike a x + dur a x ≤ s) (h2 : s < m + 1 + strike a x) :
    dur a x ≤ Int.fract (a x + s) := by
  rw [fract_clock a (by linarith [dur_nonneg a x]) h2]; linarith

/-- The contact number `m` of the bond `x` is in progress at the time `s`, and `k` is the number of the last strike of a neighbouring bond `y` before or at `s`.
Then this contact of `y` is over at the strike of `x`, and the next one does not begin before the end of the contact of `x`. -/
theorem window_order {a : LField L} (ha : Admissible a) {x y : ZMod L} (hy : y = x + 1 ∨ y = x - 1) {m k : ℤ} {s : ℝ} (h1 : m + strike a x ≤ s)
    (h2 : s < m + strike a x + dur a x) (h3 : k + strike a y ≤ s) (h4 : s < k + 1 + strike a y) :
    k + strike a y + dur a y ≤ m + strike a x ∧ m + strike a x + dur a x ≤ k + 1 + strike a y := by
  have hy' : 0 < dur a y := ha.dur_pos y
  have hx' : 0 < dur a x := ha.dur_pos x
  -- a strike of `y` during the contact of `x` is impossible
  have key : ∀ i : ℤ, m + strike a x ≤ i + strike a y → i + strike a y < m + strike a x + dur a x → False := fun i i1 i2 => by
    have j1 := window_disjoint a hy (window_mem a i1 i2)
    rw [fract_clock a (m := i) le_rfl (by linarith)] at j1
    linarith
  have h5 : (k : ℝ) + strike a y < m + strike a x := by
    by_contra! h
    exact key k h (by linarith)
  constructor
  · -- at the strike of `x` the contact of `y` is over
    have j1 := window_disjoint a hy (window_mem a (m := m) le_rfl (by linarith))
    rw [fract_clock a (m := k) h5.le (by linarith)] at j1
    linarith
  · by_contra! h
    exact key (k + 1) (by push_cast; linarith) (by push_cast; linarith)

end Osc.Loc
