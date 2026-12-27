import Osc.LClock
import Osc.LExists1

/-!
# Motions of the chain with local clocks, part 2: the atoms during one period

The clocks have the angles `a x + s` at the time `s`. In the period `[m, m + 1]` every bond `x` has exactly one contact, from the time `m + strike a x` on, for
the time `dur a x`. The contacts of neighbouring bonds do not overlap (`window_before`), but those of other bonds may.

`exists_part` constructs the motion of the atoms for a period by induction over the list of the contacts of this period in the order of their beginnings. A new
contact of the bond `x` changes the motion of the atoms `x` and `x + 1` only after its beginning, and at this time the earlier contacts of the neighbouring
bonds are over. So both atoms rotate freely until then, and their state is given by the contact process `runL`. After the contact both rotate freely again.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace Osc.Loc.LExistsAux
open Osc.RingAux

variable {P : Params} {g : LPulses} {L : ℕ} {a : LField L}

/-! ## The windows of the contacts in one period -/

/-- **Contacts of neighbouring bonds do not overlap**: if the bond `y` strikes before its neighbour `x`, its contact is over when the bond `x` strikes. -/
theorem window_before (ha : Admissible a) {x y : ZMod L} (hxy : y = x + 1 ∨ y + 1 = x) (h : strike a y ≤ strike a x) : strike a y + dur a y < strike a x := by
  have hne : a x ≠ a y := by
    rcases hxy with rfl | rfl
    · exact (ha x).2.1
    · exact (ha y).2.1.symm
  have h1 : dur a y ≤ Int.fract (a y - a x) / 2 := by
    rcases hxy with rfl | rfl
    · simpa only [add_sub_cancel_right] using dur_le_left a (x + 1)
    · exact dur_le_right a y
  unfold strike at h ⊢
  have hlt : a x < a y := lt_of_le_of_ne (by linarith) hne
  rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [(ha y).1.2, (ha x).1.1]⟩] at h1
  linarith

/-! ## Pairs of atoms -/

/-- The atoms of the bond `x`. -/
def pair (x : ZMod L) (z : LState L) : Pair := ((z.1 x, z.2 x), (z.1 (x + 1), z.2 (x + 1)))

/-- The state in which the atoms of the bond `x` are replaced by the pair `y`. -/
def put (x : ZMod L) (y : Pair) (z : LState L) : LState L :=
  (Function.update (Function.update z.1 x y.1.1) (x + 1) y.2.1, Function.update (Function.update z.2 x y.1.2) (x + 1) y.2.2)

theorem bondMap_eq (x : ZMod L) (z : LState L) : bondMap P x z = put x (meetL P (z.1 x) (z.2 x) (z.1 (x + 1)) (z.2 (x + 1))) z := rfl

theorem put_first (h2 : 2 ≤ L) (x : ZMod L) (y : Pair) (z : LState L) : (put x y z).1 x = y.1.1 ∧ (put x y z).2 x = y.1.2 := by
  simp [put, (succ_ne h2 x).symm]

theorem put_second (x : ZMod L) (y : Pair) (z : LState L) : (put x y z).1 (x + 1) = y.2.1 ∧ (put x y z).2 (x + 1) = y.2.2 := by simp [put]

theorem put_other {x c : ZMod L} (h1 : c ≠ x) (h2 : c ≠ x + 1) (y : Pair) (z : LState L) : (put x y z).1 c = z.1 c ∧ (put x y z).2 c = z.2 c := by
  simp [put, h1, h2]

theorem pair_put (h2 : 2 ≤ L) (x : ZMod L) (y : Pair) (z : LState L) : pair x (put x y z) = y :=
  Prod.ext (Prod.ext (put_first h2 x y z).1 (put_first h2 x y z).2) (Prod.ext (put_second x y z).1 (put_second x y z).2)

theorem put_pair (x : ZMod L) (z : LState L) : put x (pair x z) z = z := by simp [put, pair]

/-- A change of the atoms of the bond `x` does not matter for the pair `x'` if both bonds have no atom in common. -/
theorem pair_put_other {x x' : ZMod L} (h1 : x' ≠ x) (h2 : x' ≠ x + 1) (h3 : x' + 1 ≠ x) (y : Pair) (z : LState L) : pair x' (put x y z) = pair x' z := by
  have h4 : x' + 1 ≠ x + 1 := fun h => h1 (add_right_cancel h)
  obtain ⟨e1, e2⟩ := put_other h1 h2 y z
  obtain ⟨e3, e4⟩ := put_other h3 h4 y z
  simp only [pair, e1, e2, e3, e4]

theorem continuous_put (x : ZMod L) {M : ℝ → Pair} {Y : ℝ → LState L} (hM : Continuous M) (hY : Continuous Y) : Continuous fun s => put x (M s) (Y s) :=
  ((hY.fst.update x hM.fst.fst).update (x + 1) hM.snd.fst).prodMk ((hY.snd.update x hM.fst.snd).update (x + 1) hM.snd.snd)

/-! ## The state in the rotating frame -/

/-- The atom `y` of the state `z` agrees with that of the state `w` if the phase is measured in a frame that has rotated by `c`, modulo one. -/
def RepAt (w : LState L) (c : ℝ) (z : LState L) (y : ZMod L) : Prop := Int.fract (z.1 y - c) = w.1 y ∧ z.2 y = w.2 y

/-- Actions stay positive. -/
theorem runL_pos {z : LState L} (hz : ∀ x, 0 < z.2 x) (l : List (ZMod L)) (x : ZMod L) : 0 < (runL P l z).2 x := by
  induction l generalizing x with
  | nil => exact hz x
  | cons b l ih =>
    have h := share_pos P (digit_lt P ((runL P l z).1 b) ((runL P l z).1 (b + 1))) (ih b) (ih (b + 1))
    simp only [runL, Function.comp_apply, bondMap, meetL, Function.update_apply]
    split_ifs
    · exact h.2
    · exact h.1
    · exact ih x

/-- If the state is given by the contact process, every pair is inside of an arc. -/
theorem inside_of_rep {z : LState L} (hz : RegularL P z) {l : List (ZMod L)} {c : ℝ} {z' : LState L} {x : ZMod L} (h1 : RepAt (runL P l z) c z' x)
    (h2 : RepAt (runL P l z) c z' (x + 1)) : Inside P.N (pair x z') := by
  refine ⟨by simp only [pair, h1.2]; exact runL_pos hz.2.1 _ _, by simp only [pair, h2.2]; exact runL_pos hz.2.1 _ _, fun i hi => ?_⟩
  apply hz.2.2 l x (i - P.N * ⌊z'.1 x - z'.1 (x + 1)⌋)
  rw [← h1.1, ← h2.1, lead_fract]
  simp only [pair] at hi
  unfold lead; rw [sub_sub_sub_cancel_right, Int.fract]; push_cast; linarith

/-- The contact rule in a rotating frame. -/
theorem after_rep {y : Pair} (h : Inside P.N y) {c p q : ℝ} (hp : Int.fract (y.1.1 - c) = p) (hq : Int.fract (y.2.1 - c) = q) :
    (Int.fract ((after P y).1.1 - c) = (meetL P p y.1.2 q y.2.2).1.1 ∧ (after P y).1.2 = (meetL P p y.1.2 q y.2.2).1.2) ∧
      Int.fract ((after P y).2.1 - c) = (meetL P p y.1.2 q y.2.2).2.1 ∧ (after P y).2.2 = (meetL P p y.1.2 q y.2.2).2.2 := by
  subst hp hq
  have hl : lead (Int.fract (y.1.1 - c)) (Int.fract (y.2.1 - c)) = lead y.1.1 y.2.1 := by rw [lead_fract, lead, lead, sub_sub_sub_cancel_right]
  have hd : digit P (Int.fract (y.1.1 - c)) (Int.fract (y.2.1 - c)) = digit P y.1.1 y.2.1 := by unfold digit; rw [hl]
  obtain ⟨h1, h2⟩ := after_eq P h
  simp only [meetL, Prod.mk.injEq, hd, hl] at h1 h2 ⊢
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  obtain ⟨z₁, h1⟩ := Int.fract_eq_fract.mp h1
  obtain ⟨z₂, h2⟩ := Int.fract_eq_fract.mp h2
  refine ⟨⟨Int.fract_eq_fract.mpr ⟨z₁ + ⌊y.2.1 - c⌋, ?_⟩, h1'⟩, Int.fract_eq_fract.mpr ⟨z₂ + ⌊y.2.1 - c⌋, ?_⟩, h2'⟩
  · push_cast; rw [← h1, Int.fract]; ring
  · push_cast; rw [← h2, Int.fract]; ring

/-! ## The motion of the atoms during one period -/

/-- The contact of the bond `x` in the period that begins at the time `m` is in progress at the time `s`. -/
def act (a : LField L) (m : ℝ) (x : ZMod L) (s : ℝ) : Prop := m + strike a x < s ∧ s < m + strike a x + dur a x

/-- `Y` is a motion of the atoms if in the period that begins at the time `m` only the contacts of the bonds of the list `l` take place. `E` are the exceptional
times, `C x` are the coefficients of the pulses in the energy of the pair `x`. When all contacts of an atom are over, its state is that of `w` in the rotating
frame. -/
structure Part (P : Params) (g : LPulses) (a : LField L) (m : ℝ) (l : List (ZMod L)) (w : LState L) (Y : ℝ → LState L) (E : Set ℝ)
    (C : ZMod L → ℝ × ℝ × ℝ) : Prop where
  cont : Continuous Y
  countable : E.Countable
  pairs : ∀ s, s ∉ E → ∀ x ∈ l, act a m x s → PairAt P.ω (ce P g (m + strike a x) (dur a x) s) (fun r => pair x (Y r)) s
  free : ∀ s, s ∉ E → ∀ y, (y ∈ l → ¬ act a m y s) → (y - 1 ∈ l → ¬ act a m (y - 1) s) →
    HasDerivAt (fun r => (Y r).1 y) (P.ω / (2 * Real.pi)) s ∧ HasDerivAt (fun r => (Y r).2 y) 0 s
  sign : 0 ≤ P.b → ∀ x ∈ l, 0 ≤ (C x).1 ∧ 0 ≤ (C x).2.1 ∧ 0 ≤ (C x).2.2
  energy : ∀ x ∈ l, ∀ s, act a m x s →
    comb g (coef P (pair x (Y s))) ((s - (m + strike a x)) / dur a x) = comb g (C x) ((s - (m + strike a x)) / dur a x) ∧
      comb' g (coef P (pair x (Y s))) ((s - (m + strike a x)) / dur a x) = comb' g (C x) ((s - (m + strike a x)) / dur a x)
  state : ∀ y s, (∀ x ∈ l, x = y ∨ x + 1 = y → m + strike a x + dur a x ≤ s) → RepAt w (P.ω / (2 * Real.pi) * s) (Y s) y

/-- **The motion of the atoms during one period**, by induction over the contacts of this period in the order of their beginnings. At the time `m` the state of
the atoms is given by the contact process after the contacts of the list `l₀`. -/
theorem exists_part (hU : PulseUnique) (hE : PulseExists) (h2 : 2 ≤ L) (ha : Admissible a) {z : LState L} (hz : RegularL P z) (m : ℝ)
    (l₀ : List (ZMod L)) {z₀ : LState L} (h0 : ∀ y, RepAt (runL P l₀ z) (P.ω / (2 * Real.pi) * m) z₀ y) (l : List (ZMod L))
    (hl : l.Pairwise fun x y => x ≠ y ∧ strike a y ≤ strike a x) :
    ∃ Y E C, Y m = z₀ ∧ Part P g a m l (runL P (l ++ l₀) z) Y E C := by
  set κ := P.ω / (2 * Real.pi) with hκ
  induction l with
  | nil =>
    -- without a contact all atoms rotate freely
    refine ⟨fun s => (fun y => z₀.1 y + κ * (s - m), z₀.2), ∅, 0, by simp, by fun_prop, countable_empty, by simp, fun s _ y _ _ => ⟨?_, ?_⟩, by simp, by simp,
      fun y s _ => ⟨?_, (h0 y).2⟩⟩
    · exact ((((hasDerivAt_id s).sub_const m).const_mul κ).const_add (z₀.1 y)).congr_deriv (mul_one _)
    · exact hasDerivAt_const _ _
    · rw [List.nil_append, ← (h0 y).1]; congr 1; dsimp only; ring
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨Y, E, C, Y0, h⟩ := ih hl
    set w := runL P (l ++ l₀) z with hw
    have hxl : x ∉ l := fun h => (hx x h).1 rfl
    have hne : ∀ x' ∈ l, x' ≠ x := fun x' hx' => (hx x' hx').1.symm
    set T := m + strike a x with hT
    set d := dur a x with hd
    have hd0 : 0 < d := ha.dur_pos x
    have hmT : m < T := by have := (ha x).1.2; rw [hT, strike]; linarith
    -- the earlier contacts of the neighbouring bonds are over when the bond `x` strikes
    have hnb : ∀ x' ∈ l, x' = x + 1 ∨ x' + 1 = x → m + strike a x' + dur a x' < T := fun x' hx' h => by
      have := window_before ha h (hx x' hx').2
      rw [hT]; linarith
    have r1 : RepAt w (κ * T) (Y T) x := h.state x T fun x' hx' h => by
      rcases h with rfl | h
      · exact absurd hx' hxl
      · exact (hnb x' hx' (Or.inr h)).le
    have r2 : RepAt w (κ * T) (Y T) (x + 1) := h.state (x + 1) T fun x' hx' h => by
      rcases h with rfl | h
      · exact (hnb _ hx' (Or.inl rfl)).le
      · exact absurd (add_right_cancel h) (hne x' hx')
    -- the contact of the bond `x`
    have hI : Inside P.N (pair x (Y T)) := inside_of_rep hz r1 r2
    obtain ⟨M, E', c, cM, hE', M0, hc, hM, hfr, hend⟩ := contact_motion P g hU hE (T := T) hd0 hI
    set Y' : ℝ → LState L := fun s => if s ≤ T then Y s else put x (M s) (Y s) with hY'
    have e1 : ∀ s, s ≤ T → Y' s = Y s := fun s h => if_pos h
    have e2 : ∀ s, T < s → Y' s = put x (M s) (Y s) := fun s h => if_neg (not_le.mpr h)
    have n1 : ∀ s, s < T → ∀ᶠ r in 𝓝 s, Y' r = Y r := fun s h => by filter_upwards [Iio_mem_nhds h] with r hr using e1 r (le_of_lt hr)
    have n2 : ∀ s, T < s → ∀ᶠ r in 𝓝 s, Y' r = put x (M r) (Y r) := fun s h => by filter_upwards [Ioi_mem_nhds h] with r hr using e2 r hr
    -- a bond whose contact is in progress after the time `T` has no atom in common with the bond `x`
    have hfar : ∀ x' ∈ l, ∀ s, T < s → act a m x' s → ∀ r, T < r → pair x' (Y' r) = pair x' (Y r) := fun x' hx' s hs hact r hr => by
      rw [e2 r hr]
      refine pair_put_other (hne x' hx') (fun h => ?_) (fun h => ?_) _ _
      · linarith [hnb x' hx' (Or.inl h), hact.2]
      · linarith [hnb x' hx' (Or.inr h), hact.2]
    refine ⟨Y', E ∪ E' ∪ {T, T + d}, Function.update C x c, (e1 m hmT.le).trans Y0, ?_, (h.countable.union hE').union (Set.toFinite _).countable,
      ?_, ?_, ?_, ?_, ?_⟩
    · -- continuity
      refine Continuous.if_le h.cont (continuous_put x cM h.cont) continuous_id continuous_const fun s hs => ?_
      rw [show s = T from hs, M0, put_pair]
    · -- the pairs in contact
      intro s hs x' hx' hact
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hs
      obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := hs
      rcases List.mem_cons.mp hx' with rfl | hx'
      · refine pairAt_congr (hM s hs2) ?_
        filter_upwards [n2 s hact.1] with r hr
        rw [hr, pair_put h2]
      · refine pairAt_congr (h.pairs s hs1 x' hx' hact) ?_
        rcases lt_or_gt_of_ne hs3 with hlt | hgt
        · filter_upwards [n1 s hlt] with r hr
          rw [hr]
        · filter_upwards [Ioi_mem_nhds hgt] with r hr using hfar x' hx' s hgt hact r hr
    · -- the free atoms
      intro s hs y hy1 hy2
      simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hs
      obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := hs
      obtain ⟨f1, f2⟩ := h.free s hs1 y (fun h => hy1 (List.mem_cons_of_mem _ h)) (fun h => hy2 (List.mem_cons_of_mem _ h))
      rcases lt_or_gt_of_ne hs3 with hlt | hgt
      · exact ⟨f1.congr_of_eventuallyEq ((n1 s hlt).mono fun r hr => by simp only [hr]),
          f2.congr_of_eventuallyEq ((n1 s hlt).mono fun r hr => by simp only [hr])⟩
      · -- the free rotation of the pair `x` after its contact
        have hfree : ¬ act a m x s → _ := fun hna => free_of_pairAt (fun y => ce_off P g hd0 (Or.inr (by
          by_contra hcon
          exact hna ⟨hgt, not_le.mp hcon⟩)) y) (hM s hs2)
        by_cases hyx : y = x
        · subst hyx
          obtain ⟨k1, k2, -, -⟩ := hfree (hy1 List.mem_cons_self)
          exact ⟨k1.congr_of_eventuallyEq ((n2 s hgt).mono fun r hr => by simp only [hr]; exact (put_first h2 y _ _).1),
            k2.congr_of_eventuallyEq ((n2 s hgt).mono fun r hr => by simp only [hr]; exact (put_first h2 y _ _).2)⟩
        · by_cases hyx' : y = x + 1
          · subst hyx'
            rw [add_sub_cancel_right] at hy2
            obtain ⟨-, -, k3, k4⟩ := hfree (hy2 List.mem_cons_self)
            exact ⟨k3.congr_of_eventuallyEq ((n2 s hgt).mono fun r hr => by simp only [hr]; exact (put_second x _ _).1),
              k4.congr_of_eventuallyEq ((n2 s hgt).mono fun r hr => by simp only [hr]; exact (put_second x _ _).2)⟩
          · exact ⟨f1.congr_of_eventuallyEq ((n2 s hgt).mono fun r hr => by simp only [hr]; exact (put_other hyx hyx' _ _).1),
              f2.congr_of_eventuallyEq ((n2 s hgt).mono fun r hr => by simp only [hr]; exact (put_other hyx hyx' _ _).2)⟩
    · -- the sign of the energies
      intro hb x' hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · rw [Function.update_self]; exact hc hb
      · rw [Function.update_of_ne (hne x' hx')]; exact h.sign hb x' hx'
    · -- the energies
      intro x' hx' s hact
      rcases List.mem_cons.mp hx' with rfl | hx'
      · rw [Function.update_self, e2 s hact.1, pair_put h2]
        exact hfr s hact.1.le
      · rw [Function.update_of_ne (hne x' hx')]
        rcases le_or_gt s T with hle | hgt
        · rw [e1 s hle]; exact h.energy x' hx' s hact
        · rw [hfar x' hx' s hgt hact s hgt]; exact h.energy x' hx' s hact
    · -- the state after the contacts
      intro y s hs
      have hrun : runL P (x :: l ++ l₀) z = bondMap P x w := rfl
      rw [hrun, bondMap_eq]
      -- the pair `x` after its contact
      have hafter : T + d ≤ s → RepAt (put x (meetL P (w.1 x) (w.2 x) (w.1 (x + 1)) (w.2 (x + 1))) w) (κ * s) (Y' s) x ∧
          RepAt (put x (meetL P (w.1 x) (w.2 x) (w.1 (x + 1)) (w.2 (x + 1))) w) (κ * s) (Y' s) (x + 1) := fun hTs => by
        have k := after_rep hI (c := κ * T) r1.1 r2.1
        rw [show (pair x (Y T)).1.2 = w.2 x from r1.2, show (pair x (Y T)).2.2 = w.2 (x + 1) from r2.2] at k
        have hsh : ∀ q : ℝ, q + κ * (s - T) - κ * s = q - κ * T := fun q => by ring
        simp only [RepAt, e2 s (by linarith), (put_first h2 x _ _).1, (put_first h2 x _ _).2, (put_second x _ _).1, (put_second x _ _).2, hend s hTs,
          Pair.rotate, ← hκ, hsh]
        exact k
      by_cases hyx : y = x
      · subst hyx
        exact (hafter (hs y List.mem_cons_self (Or.inl rfl))).1
      · by_cases hyx' : y = x + 1
        · subst hyx'
          exact (hafter (hs x List.mem_cons_self (Or.inr rfl))).2
        · have k := h.state y s fun x' hx' => hs x' (List.mem_cons_of_mem _ hx')
          obtain ⟨q1, q2⟩ := put_other hyx hyx' (meetL P (w.1 x) (w.2 x) (w.1 (x + 1)) (w.2 (x + 1))) w
          rw [RepAt, q1, q2]
          rcases le_or_gt s T with hle | hgt
          · rw [e1 s hle]; exact k
          · obtain ⟨q3, q4⟩ := put_other hyx hyx' (M s) (Y s)
            rw [e2 s hgt, q3, q4]; exact k

/-- A list of all bonds in the order of their strikes, the latest one first. -/
theorem exists_order [NeZero L] (a : LField L) : ∃ l : List (ZMod L), (∀ x, x ∈ l) ∧ l.Pairwise fun x y => x ≠ y ∧ strike a y ≤ strike a x := by
  classical
  let r : ZMod L → ZMod L → Prop := fun x y => strike a y ≤ strike a x
  have : Std.Total r := ⟨fun x y => le_total _ _⟩
  have : IsTrans (ZMod L) r := ⟨fun x y z h1 h2 => le_trans h2 h1⟩
  have hp := List.perm_insertionSort r (Finset.univ : Finset (ZMod L)).toList
  exact ⟨List.insertionSort r Finset.univ.toList, fun x => hp.mem_iff.mpr (by simp),
    (hp.nodup_iff.mpr (Finset.nodup_toList _)).and (List.pairwise_insertionSort r _)⟩

end Osc.Loc.LExistsAux
