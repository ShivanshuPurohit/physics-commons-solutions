import Osc.LMoments

/-! The contacts of the chain with local clocks in the order of time.

`exists_reach` says that the contacts up to the time `s` can be written as a list in which every contact comes after the last and before the next contact of
both neighbouring bonds (`Reach`). The proof removes a contact with the latest time. The remaining numbers of contacts still fit together (`LOrderAux.Fit`). -/

noncomputable section
namespace Osc.Loc

variable {L : ℕ} [NeZero L]

namespace LOrderAux

/-- The numbers `n` of contacts fit together: the last contact of a bond comes before the next contact of each neighbouring bond. -/
def Fit (t : LField L) (n : ZMod L → ℕ) : Prop := ∀ x y, (y = x + 1 ∨ y = x - 1) → 1 ≤ n x → t x + n x - 1 < t y + n y

omit [NeZero L] in
theorem near_symm {x y : ZMod L} (h : y = x + 1 ∨ y = x - 1) : x = y + 1 ∨ x = y - 1 := by
  rcases h with rfl | rfl
  · right; ring
  · left; ring

theorem near_ne {t : LField L} (ht : Strikes t) {x y : ZMod L} (h : y = x + 1 ∨ y = x - 1) : y ≠ x := by
  have h2 := two_le_of_strikes ht
  rcases h with rfl | rfl
  · exact succ_ne h2 x
  · intro h; have := succ_ne h2 (x - 1); rw [sub_add_cancel] at this; exact this h.symm

omit [NeZero L] in
/-- Contacts of neighbouring bonds never happen at the same time. -/
theorem time_ne {t : LField L} (ht : Strikes t) {x y : ZMod L} (h : y = x + 1 ∨ y = x - 1) (a b : ℕ) : t y + a ≠ t x + b := by
  have hne : t y ≠ t x := by
    rcases h with rfl | rfl
    · exact (ht x).2.symm
    · have := (ht (x - 1)).2; rwa [sub_add_cancel] at this
  intro e
  obtain ⟨⟨hx0, hx1⟩, -⟩ := ht x
  obtain ⟨⟨hy0, hy1⟩, -⟩ := ht y
  have h1 : (a : ℝ) < b + 1 := by linarith
  have h2 : (b : ℝ) < a + 1 := by linarith
  have h3 : a = b := by
    have h1' : a < b + 1 := by exact_mod_cast h1
    have h2' : b < a + 1 := by exact_mod_cast h2
    omega
  subst h3
  exact hne (by linarith)

/-- Numbers of contacts that fit together can be reached. Induction on the number of all contacts. -/
theorem reach_of_fit {t : LField L} (ht : Strikes t) : ∀ (k : ℕ) (n : ZMod L → ℕ), ∑ x, n x = k → Fit t n → ∃ l, Reach t n l := by
  intro k
  induction k with
  | zero =>
    intro n hk _
    have h0 : n = 0 := funext fun x => (Finset.sum_eq_zero_iff.mp hk) x (Finset.mem_univ x)
    exact ⟨[], h0 ▸ Reach.nil⟩
  | succ k ih =>
    intro n hk hn
    -- a bond `x` whose last contact is the latest of all
    have hne : (Finset.univ.filter fun x => 1 ≤ n x).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ x, n x = 0 := Finset.sum_eq_zero fun x hx => by have := h hx; omega
      omega
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (fun x => t x + n x) hne
    have hx1 : 1 ≤ n x := (Finset.mem_filter.mp hx).2
    have hlast : ∀ y, (y = x + 1 ∨ y = x - 1) → 1 ≤ n y → t y + n y < t x + n x := fun y hy h1 =>
      lt_of_le_of_ne (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1⟩)) (time_ne ht hy _ _)
    -- the numbers without this contact
    obtain ⟨m, hm⟩ : ∃ m, m = Function.update n x (n x - 1) := ⟨_, rfl⟩
    have hmx : m x = n x - 1 := by rw [hm, Function.update_self]
    have hmx' : (m x : ℝ) = n x - 1 := by rw [hmx, Nat.cast_sub hx1, Nat.cast_one]
    have hmy : ∀ y, y ≠ x → m y = n y := fun y hy => by rw [hm, Function.update_of_ne hy]
    have hnm : n = Function.update m x (m x + 1) := by
      funext y
      by_cases hy : y = x
      · subst hy; rw [Function.update_self, hmx]; omega
      · rw [Function.update_of_ne hy, hmy y hy]
    have hsum : ∑ y, m y = k := by
      have h1 : ∑ y, n y = m x + 1 + ∑ y ∈ Finset.univ \ {x}, m y := by
        conv_lhs => rw [hnm]
        exact Finset.sum_update_of_mem (Finset.mem_univ x) _ _
      have h2 : ∑ y, m y = m x + ∑ y ∈ Finset.univ \ {x}, m y := by
        have h := Finset.sum_update_of_mem (Finset.mem_univ x) m (m x)
        rwa [Function.update_eq_self] at h
      omega
    have hfit : Fit t m := by
      intro z y hzy hz
      by_cases hy : y = x
      · subst hy
        have hzx : z ≠ y := near_ne ht (near_symm hzy)
        rw [hmy z hzx] at hz ⊢
        have := hlast z (near_symm hzy) hz
        rw [hmx']; linarith
      · rw [hmy y hy]
        by_cases hz' : z = x
        · subst hz'
          have := hn z y hzy hx1
          rw [hmx']; linarith
        · rw [hmy z hz'] at hz ⊢
          exact hn z y hzy hz
    obtain ⟨l, hl⟩ := ih m hsum hfit
    refine ⟨x :: l, ?_⟩
    rw [hnm]
    refine Reach.cons hl fun y hy => ?_
    rw [hmy y (near_ne ht hy), hmx']
    refine ⟨?_, by have := hn x y hy hx1; linarith⟩
    rcases Nat.eq_zero_or_pos (n y) with h0 | h0
    · have h1 := (ht y).1.2
      have h2 := (ht x).1.1
      have h3 : (1 : ℝ) ≤ n x := by exact_mod_cast hx1
      rw [h0, Nat.cast_zero]; linarith
    · have := hlast y hy h0
      linarith

end LOrderAux

open LOrderAux

/-- All contacts up to the time `s` in the order of time. The bond `x` has struck at the times `t x, t x + 1, ...` that are at most `s`. -/
theorem exists_reach {t : LField L} (ht : Strikes t) {s : ℝ} (hs : 0 ≤ s) : ∃ l, Reach t (fun x => ⌊s + 1 - t x⌋₊) l := by
  refine reach_of_fit ht _ _ rfl fun x y _ _ => ?_
  have h1 : (⌊s + 1 - t x⌋₊ : ℝ) ≤ s + 1 - t x := Nat.floor_le (by linarith [(ht x).1.2])
  have h2 : s + 1 - t y < ⌊s + 1 - t y⌋₊ + 1 := Nat.lt_floor_add_one _
  linarith

/-- Every bond has had `K` contacts. -/
theorem exists_reach_const {t : LField L} (ht : Strikes t) (K : ℕ) : ∃ l, Reach t (fun _ => K) l := by
  obtain ⟨l, hl⟩ := exists_reach ht (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  have h : (fun x => ⌊(K : ℝ) + 1 - t x⌋₊) = fun _ => K := by
    funext x
    obtain ⟨⟨h0, h1⟩, -⟩ := ht x
    rw [Nat.floor_eq_iff (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)]
    constructor <;> linarith
  exact ⟨l, h ▸ hl⟩

/-- The length of a list of contacts is the sum of the numbers of contacts of all bonds. -/
theorem Reach.length_eq {t : LField L} {n : ZMod L → ℕ} {l : List (ZMod L)} (h : Reach t n l) : l.length = ∑ x, n x := by
  induction h with
  | nil => simp
  | @cons n l x _ _ ih =>
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ x) n (n x + 1)
    have h2 := Finset.sum_update_of_mem (Finset.mem_univ x) n (n x)
    rw [Function.update_eq_self] at h2
    rw [List.length_cons, ih, h1, h2]
    ring

end Osc.Loc
