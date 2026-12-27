import Osc.Digits
import Osc.GreenKubo
import Osc.Step
import Osc.Symbol

/-!
# Two quanta of energy

Let a field on the atoms be moved by independent uniform digits. Its means move like a quantum of energy that is followed backwards through the slots and that
goes to the partner of its atom with probability `σ`. Its second moments, with a factor `1/2` on the diagonal, move like two such quanta (`moments_slot`).
Quanta on different pairs move independently. From the same atom two quanta separate with the probability `ν = (N²-1)/(3N²)`, and from the two ends of a pair
they meet at each of its atoms with the probability `ν` (`pairStep`).

The number of slots `j ≤ k` in which the two quanta sit on a common pair has a mean of the order `ℓ + k/ℓ`. This is proved with a comparison function `visits`.
Followed backwards through a slot it falls in the mean by at least one if the quanta sit on a common pair, and otherwise it does not grow (`pairStep_visits`).

Let `pos k a` be the place of the atom `a`, shifted by `D` lattice constants towards its partner in slot `k`. In one step `pos` changes by one lattice constant
in the direction of the partner (move) or by `2D` lattice constants in the opposite direction (stay), and the mean of the change is zero. So for the concave
function `bump x = {x}(1-{x})` on the circle the mean of `bump (pos a - pos b)` decreases only by `O(ℓ⁻²)`, and it grows by the order `ℓ⁻¹` if the quanta sit on
the same atom.

The result is `twoPoint_law_le`. If the second moments are products of the means at the beginning, then after `k` slots they exceed these products by
`O(ℓ + k/ℓ)` times the largest square of a difference of the means at the two ends of a pair that meets.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ}

namespace VisitsAux

/-! ### Constants -/

/-- `ν`, the probability that two quanta at the same atom separate, and also that two quanta at the two ends of a pair meet at a given one of its atoms. -/
def sep : ℝ := ((P.N : ℝ) ^ 2 - 1) / (3 * P.N ^ 2)
/-- Probability that two quanta at the same atom both stay. -/
def stay : ℝ := ((P.N : ℝ) + 1) * (2 * P.N + 1) / (6 * P.N ^ 2)
/-- Probability that two quanta at the same atom both move. -/
def move : ℝ := ((P.N : ℝ) - 1) * (2 * P.N - 1) / (6 * P.N ^ 2)

theorem quarter_le_sep : 1 / 4 ≤ sep P := by
  have h := P.two_le_N; have h0 := P.N_pos
  unfold sep; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith

theorem sep_le_third : sep P ≤ 1 / 3 := by
  have h0 := P.N_pos
  unfold sep; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem stay_nonneg : 0 ≤ stay P := by have h0 := P.N_pos; unfold stay; positivity

theorem move_nonneg : 0 ≤ move P := by
  have h := P.two_le_N
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem stay_add_move : stay P + move P = 1 - sep P := by
  have h0 := P.N_pos.ne'
  unfold stay move sep; field_simp; ring

/-- `σ = 2D(1-σ)`: the shift `D` makes the mean change of `pos` vanish. -/
theorem σ_eq : P.σ = 2 * P.D * (1 - P.σ) := by
  have h : 1 - P.σ ≠ 0 := by have := P.σ_lt_one; linarith
  rw [P.D_eq]; field_simp

theorem sixth_le_D : 1 / 6 ≤ P.D := by
  have h := P.two_le_N
  unfold Params.D; rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

theorem D_le_half : P.D ≤ 1 / 2 := by
  have h := P.two_le_N
  unfold Params.D; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- The mean distance of two quanta that start at the two ends of a pair does not decrease. -/
theorem ends_le : 1 - 2 * P.D ≤ (1 - 2 * sep P) * (1 + 2 * P.D) := by
  have h := P.two_le_N
  have h0 := P.N_pos
  have h1 : (P.N : ℝ) + 1 ≠ 0 := by linarith
  have e : (1 - 2 * sep P) * (1 + 2 * P.D) - (1 - 2 * P.D) = 2 * (P.N - 1) * (P.N - 2) / (3 * P.N * (P.N + 1)) := by
    unfold sep Params.D; field_simp; ring
  have : 0 ≤ 2 * ((P.N : ℝ) - 1) * (P.N - 2) / (3 * P.N * (P.N + 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

/-! ### One slot for two quanta -/

/-- One slot of two quanta, followed backwards in time. -/
def pairStep (k : ℕ) (F : Atom ℓ → Atom ℓ → ℝ) (a b : Atom ℓ) : ℝ :=
  if a = b then stay P * F a a + sep P * F a (partner k a) + move P * F (partner k a) (partner k a)
  else if b = partner k a then sep P * F a a + sep P * F (partner k a) (partner k a) + (1 - 2 * sep P) * F a (partner k a)
  else (1 - P.σ) * ((1 - P.σ) * F a b + P.σ * F (partner k a) b) + P.σ * ((1 - P.σ) * F a (partner k b) + P.σ * F (partner k a) (partner k b))

/-- All coefficients are nonnegative. -/
theorem pairStep_mono (k : ℕ) {F G : Atom ℓ → Atom ℓ → ℝ} (h : ∀ a b, F a b ≤ G a b) (a b : Atom ℓ) : pairStep P k F a b ≤ pairStep P k G a b := by
  have h1 := stay_nonneg P
  have h2 := move_nonneg P
  have h3 : 0 ≤ sep P := by linarith [quarter_le_sep P]
  have h4 : 0 ≤ 1 - 2 * sep P := by linarith [sep_le_third P]
  have h5 := P.σ_pos.le
  have h6 : 0 ≤ 1 - P.σ := by linarith [P.σ_lt_one]
  unfold pairStep
  split_ifs <;> gcongr <;> apply h

theorem pairStep_smul (k : ℕ) (δ : ℝ) (F : Atom ℓ → Atom ℓ → ℝ) (a b : Atom ℓ) : pairStep P k (fun a b => δ * F a b) a b = δ * pairStep P k F a b := by
  unfold pairStep; split_ifs <;> ring

theorem pairStep_sub (k : ℕ) (F G : Atom ℓ → Atom ℓ → ℝ) (a b : Atom ℓ) :
    pairStep P k (fun a b => F a b - G a b) a b = pairStep P k F a b - pairStep P k G a b := by
  unfold pairStep; split_ifs <;> ring

/-- For a product `h ⊗ h` the step of two quanta gives the product of the two steps of one quantum, and in addition `ν/4 (h x - h y)²` on every pair
`x, y`. -/
theorem pairStep_mul (k : ℕ) (h : Atom ℓ → ℝ) (a b : Atom ℓ) : pairStep P k (fun a b => h a * h b) a b =
    ((1 - P.σ) * h a + P.σ * h (partner k a)) * ((1 - P.σ) * h b + P.σ * h (partner k b)) +
      if a = b ∨ b = partner k a then sep P / 4 * (h a - h (partner k a)) ^ 2 else 0 := by
  have hN := P.N_pos.ne'
  by_cases hab : a = b
  · subst hab
    simp only [pairStep, if_true, true_or]
    unfold stay sep move Params.σ; field_simp; ring
  · by_cases hb : b = partner k a
    · subst hb
      simp only [pairStep, if_neg hab, if_true, or_true, partner_partner]
      unfold sep Params.σ; field_simp; ring
    · have hor : ¬(a = b ∨ b = partner k a) := by tauto
      simp only [pairStep, if_neg hab, if_neg hb, if_neg hor]
      ring

/-! ### A concave function on the circle -/

/-- `{x}(1-{x})` -/
def bump (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

theorem bump_add_int (x : ℝ) (n : ℤ) : bump (x + n) = bump x := by unfold bump; rw [Int.fract_add_intCast]

theorem bump_le (x : ℝ) : bump x ≤ 1 / 4 := by unfold bump; nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

/-- The parabola `x(1-x)` lies below `bump`. -/
theorem le_bump (x : ℝ) : x * (1 - x) ≤ bump x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have hx : x = ⌊x⌋ + Int.fract x := (Int.floor_add_fract x).symm
  have e : bump x - x * (1 - x) = (⌊x⌋ : ℝ) * (⌊x⌋ - 1 + 2 * Int.fract x) := by
    unfold bump; nth_rewrite 3 4 [hx]; ring
  have : 0 ≤ (⌊x⌋ : ℝ) * (⌊x⌋ - 1 + 2 * Int.fract x) := by
    rcases lt_trichotomy ⌊x⌋ 0 with h | h | h
    · have h' : (⌊x⌋ : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊x⌋ ≤ -1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · simp [h]
    · have h' : (1 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋)
      exact mul_nonneg (by linarith) (by linarith)
  linarith

theorem bump_neg (x : ℝ) : bump (-x) = bump x := by
  unfold bump
  by_cases h : Int.fract x = 0
  · rw [h, Int.fract_neg_eq_zero.mpr h]
  · rw [Int.fract_neg h]; ring

theorem bump_le_self {x : ℝ} (hx : 0 ≤ x) : bump x ≤ x := by
  have h0 := Int.fract_nonneg x
  have h1 : (0 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx
  have h2 := Int.floor_add_fract x
  unfold bump; nlinarith

/-- `bump` after a shift by `d`, compared with the parabola through the present point. -/
theorem le_bump_shift (x d : ℝ) (n : ℤ) : (Int.fract x + d) * (1 - (Int.fract x + d)) ≤ bump (x + d + n) := by
  have e : bump (x + d + n) = bump (Int.fract x + d) := by
    have h := Int.floor_add_fract x
    rw [bump_add_int, ← bump_add_int (Int.fract x + d) ⌊x⌋]
    congr 1; linarith
  rw [e]; exact le_bump _

/-! ### Partners and positions -/

theorem partner_ne (k : ℕ) (a : Atom ℓ) : partner k a ≠ a := fun h => by
  have := SymbolAux.partner_snd k a
  rw [h] at this
  cases h' : a.2 <;> simp [h'] at this

theorem pairOf_partner (k : ℕ) (a : Atom ℓ) : pairOf k (partner k a) = pairOf k a := by unfold partner; split_ifs <;> simp

theorem isFirst_partner (k : ℕ) (a : Atom ℓ) : isFirst k (partner k a) ↔ ¬isFirst k a := by
  unfold partner; split_ifs with h <;> simp [h]

/-- The only atoms of the pair of `a` are `a` and its partner. -/
theorem pairOf_ne {k : ℕ} {a b : Atom ℓ} (hab : a ≠ b) (hb : b ≠ partner k a) : pairOf k a ≠ pairOf k b := by
  intro h
  by_cases ha : isFirst k a <;> by_cases hb' : isFirst k b
  · exact hab (ha.trans (by rw [h]; exact hb'.symm))
  · exact hb (by rw [partner, if_pos ha, h]; exact eq_second_of_not_isFirst k hb')
  · exact hb (by rw [partner, if_neg ha, h]; exact hb')
  · exact hab ((eq_second_of_not_isFirst k ha).trans (by rw [h]; exact (eq_second_of_not_isFirst k hb').symm))

/-- The direction in which the partner of `a` in slot `k` sits: `1` to the right, `-1` to the left. -/
def dir (k : ℕ) (a : Atom ℓ) : ℝ := (if Even k then 1 else -1) * (if a.2 then 1 else -1)

theorem dir_eq (k : ℕ) (a : Atom ℓ) : dir k a = 1 ∨ dir k a = -1 := by
  unfold dir; split_ifs <;> norm_num

theorem dir_sq (k : ℕ) (a : Atom ℓ) : dir k a ^ 2 = 1 := by rcases dir_eq k a with h | h <;> rw [h] <;> norm_num

theorem dir_succ (k : ℕ) (a : Atom ℓ) : dir (k + 1) a = -dir k a := by
  unfold dir; by_cases h : Even k <;> cases a.2 <;> simp [Nat.even_add_one, h]

theorem dir_partner (k : ℕ) (a : Atom ℓ) : dir k (partner k a) = -dir k a := by
  unfold dir; rw [SymbolAux.partner_snd]; cases a.2 <;> simp

/-- The place of an atom, shifted by `D` lattice constants towards its partner in slot `k`. -/
def pos (k : ℕ) (a : Atom ℓ) : ℝ := place a + P.D * dir k a / (2 * ℓ)

/-- A quantum that stays. -/
theorem pos_stay (k : ℕ) (a : Atom ℓ) : pos P k a = pos P (k + 1) a - 2 * P.D * dir (k + 1) a / (2 * ℓ) := by
  unfold pos; rw [dir_succ]; ring

variable [NeZero ℓ]

/-- The right neighbour of `(x, true)` sits one lattice constant to the right, also at the end of the ring. -/
theorem place_add_one (x : ZMod ℓ) : ∃ n : ℤ, place (x + 1, false) = place (x, true) + 1 / (2 * ℓ) + n := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have h1 : (x + 1).val = (x.val + 1) % ℓ := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have h := Nat.mod_add_div (x.val + 1) ℓ
  rw [← h1] at h
  generalize (x.val + 1) / ℓ = q at h
  have h2 : ((x + 1).val : ℝ) + ℓ * q = x.val + 1 := by exact_mod_cast h
  refine ⟨-(q : ℤ), ?_⟩
  have h3 : ((x + 1).val : ℝ) = x.val + 1 - ℓ * q := by linarith
  simp only [place, Bool.false_eq_true, if_false, if_true, h3]
  push_cast
  field_simp
  ring

/-- The partner of an atom sits one lattice constant away, modulo the length 1 of the ring. -/
theorem place_partner (k : ℕ) (a : Atom ℓ) : ∃ n : ℤ, place (partner k a) = place a + dir k a / (2 * ℓ) + n := by
  obtain ⟨x, t⟩ := a
  by_cases hk : Even k
  · cases t
    · obtain ⟨n, hn⟩ := place_add_one (x - 1)
      rw [sub_add_cancel] at hn
      refine ⟨-n, ?_⟩
      rw [(SymbolAux.partner_even hk x).1, hn]
      simp [dir, hk]; ring
    · obtain ⟨n, hn⟩ := place_add_one x
      refine ⟨n, ?_⟩
      rw [(SymbolAux.partner_even hk x).2, hn]
      simp [dir, hk]
  · refine ⟨0, ?_⟩
    cases t
    · rw [(SymbolAux.partner_odd hk x).1]; simp [dir, hk, place]; ring
    · rw [(SymbolAux.partner_odd hk x).2]; simp [dir, hk, place]; ring

/-- A quantum that moves. -/
theorem pos_move (k : ℕ) (a : Atom ℓ) : ∃ n : ℤ, pos P k (partner (k + 1) a) = pos P (k + 1) a + dir (k + 1) a / (2 * ℓ) + n := by
  obtain ⟨n, hn⟩ := place_partner (k + 1) a
  refine ⟨n, ?_⟩
  have h : dir k (partner (k + 1) a) = dir (k + 1) a := by
    have h1 := dir_succ k (partner (k + 1) a)
    rw [dir_partner] at h1; linarith
  unfold pos; rw [hn, h]; ring

/-- The two ends of a pair have the distance `1 - 2D` lattice constants. -/
theorem pos_ends (k : ℕ) (a : Atom ℓ) : ∃ n : ℤ, pos P k (partner k a) = pos P k a + (1 - 2 * P.D) * dir k a / (2 * ℓ) + n := by
  obtain ⟨n, hn⟩ := place_partner k a
  refine ⟨n, ?_⟩
  unfold pos; rw [hn, dir_partner]; ring

/-! ### The comparison function -/

/-- Mean of the parabola after one step of one quantum. -/
theorem mean_parabola (f u e : ℝ) (hu : u ^ 2 = 1) :
    (1 - P.σ) * ((f - 2 * P.D * u * e) * (1 - (f - 2 * P.D * u * e))) + P.σ * ((f + u * e) * (1 - (f + u * e))) = f * (1 - f) - 2 * P.D * e ^ 2 := by
  linear_combination ((1 - 2 * f) * u * e - u ^ 2 * e ^ 2 * (1 - 2 * P.D)) * σ_eq P - 2 * P.D * e ^ 2 * hu

/-- The comparison function for the number of the slots `i ≤ j` in which two quanta, which sit at `a` and `b` after slot `j`, are on a common pair. The first
term is largest if the two positions agree. The second one pays for the loss of `bump` in every slot. The last one is needed at the two ends of a pair: there
the first term need not fall, but with the probability `2 ν ≥ 1/2` the quanta meet, and this lowers the function by 2. -/
def visits (j : ℕ) (a b : Atom ℓ) : ℝ :=
  6 * (2 * ℓ * (1 / 4 - bump (pos P j a - pos P j b))) + 24 * (j / (2 * ℓ)) - if a = b then 2 else 0

theorem visits_zero_nonneg (a b : Atom ℓ) : 0 ≤ visits P 0 a b := by
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast NeZero.pos ℓ
  have h := bump_le (pos P 0 a - pos P 0 b)
  unfold visits
  split_ifs with hab
  · subst hab; simp only [sub_self, bump, Int.fract_zero]; push_cast; ring_nf; linarith
  · have : 0 ≤ 6 * (2 * (ℓ : ℝ) * (1 / 4 - bump (pos P 0 a - pos P 0 b))) := by
      have : 0 ≤ 1 / 4 - bump (pos P 0 a - pos P 0 b) := by linarith
      positivity
    simpa using this

/-- At the same atom the comparison function is of the order `ℓ + j/ℓ`. -/
theorem visits_self_le (j : ℕ) (a : Atom ℓ) : visits P j a a ≤ 3 * ℓ + 12 * (j / ℓ) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have e : (j : ℝ) / (2 * ℓ) = j / ℓ / 2 := by field_simp
  unfold visits
  simp only [sub_self, bump, Int.fract_zero, if_true, e]
  linarith

/-- **The comparison function**, followed backwards through a slot, falls in the mean by at least one if the two quanta sit on a common pair, and otherwise it
does not grow. -/
theorem pairStep_visits (j : ℕ) (a b : Atom ℓ) :
    pairStep P (j + 1) (visits P j) a b + (if a = b ∨ b = partner (j + 1) a then 1 else 0) ≤ visits P (j + 1) a b := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hℓ : (0 : ℝ) < 2 * ℓ := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / (2 * ℓ) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have he1 : 2 * (ℓ : ℝ) * e = 1 := by rw [he]; field_simp
  have hdiv : ∀ y : ℝ, y / (2 * ℓ) = y * e := fun y => by rw [he]; ring
  have hD0 := sixth_le_D P
  have hD1 := D_le_half P
  have hν0 := quarter_le_sep P
  have hν1 := sep_le_third P
  have hsm := stay_add_move P
  have hu := dir_eq (j + 1) a
  obtain ⟨n, hn⟩ := pos_move P j a
  have hs := pos_stay P j a
  rw [hdiv] at hn hs
  -- the distance of the two quanta if they stay or come to the two ends of the pair of `a`
  have hends : bump (pos P j a - pos P j (partner (j + 1) a)) = bump ((1 + 2 * P.D) * e) := by
    rw [hn, hs]
    rcases hu with h | h <;> rw [h]
    · rw [← bump_neg, ← bump_add_int _ (-n)]; congr 1; push_cast; ring
    · rw [← bump_add_int _ n]; congr 1; ring
  have hlow : (1 + 2 * P.D) - 4 * e ≤ 2 * ℓ * bump ((1 + 2 * P.D) * e) := by
    have h1 : 2 * (ℓ : ℝ) * ((1 + 2 * P.D) * e * (1 - (1 + 2 * P.D) * e)) = (1 + 2 * P.D) - (1 + 2 * P.D) ^ 2 * e := by
      linear_combination (1 + 2 * P.D) * (1 - (1 + 2 * P.D) * e) * he1
    have h2 : (1 + 2 * P.D) ^ 2 * e ≤ 4 * e := by gcongr; nlinarith
    have h3 : 2 * (ℓ : ℝ) * ((1 + 2 * P.D) * e * (1 - (1 + 2 * P.D) * e)) ≤ 2 * ℓ * bump ((1 + 2 * P.D) * e) := by gcongr; exact le_bump _
    linarith
  have h0 : ∀ y : ℝ, bump (y - y) = 0 := fun y => by simp [bump]
  have hne := partner_ne (j + 1) a
  by_cases hab : a = b
  · -- both quanta at the same atom: with probability `ν` they separate
    subst hab
    simp only [pairStep, visits, if_true, true_or, h0, hends, if_neg hne.symm]
    simp only [hdiv]
    push_cast
    have h3 : 4 / 3 - 4 * e ≤ 2 * ℓ * bump ((1 + 2 * P.D) * e) := by linarith
    have h4 : sep P * (4 / 3 - 4 * e) ≤ sep P * (2 * ℓ * bump ((1 + 2 * P.D) * e)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : sep P * e ≤ 1 / 3 * e := mul_le_mul_of_nonneg_right hν1 he0.le
    have e1 : stay P = 1 - sep P - move P := by linarith
    rw [e1]
    nlinarith
  · by_cases hb : b = partner (j + 1) a
    · -- the two ends of a pair: with probability `2 ν` they meet
      obtain ⟨m, hm⟩ := pos_ends P (j + 1) a
      rw [hdiv] at hm
      have hin : bump (pos P (j + 1) a - pos P (j + 1) (partner (j + 1) a)) ≤ (1 - 2 * P.D) * e := by
        have : bump (pos P (j + 1) a - pos P (j + 1) (partner (j + 1) a)) = bump ((1 - 2 * P.D) * e) := by
          rw [hm]
          rcases hu with h | h <;> rw [h]
          · rw [← bump_neg, ← bump_add_int _ (-m)]; congr 1; push_cast; ring
          · rw [← bump_add_int _ m]; congr 1; ring
        rw [this]; exact bump_le_self (mul_nonneg (by linarith) he0.le)
      subst hb
      simp only [pairStep, visits, if_true, or_true, h0, hends, if_neg hne.symm]
      simp only [hdiv]
      push_cast
      have h4 := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 1 - 2 * sep P by linarith)
      have h5 := ends_le P
      have h6 : 2 * (ℓ : ℝ) * bump (pos P (j + 1) a - pos P (j + 1) (partner (j + 1) a)) ≤ 1 - 2 * P.D := by
        calc _ ≤ 2 * (ℓ : ℝ) * ((1 - 2 * P.D) * e) := by gcongr
          _ = 1 - 2 * P.D := by linear_combination (1 - 2 * P.D) * he1
      have h7 : (1 - 2 * sep P) * e ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right (by linarith) he0.le
      nlinarith
    · -- different pairs: the quanta move independently
      obtain ⟨m, hm⟩ := pos_move P j b
      have ht := pos_stay P j b
      rw [hdiv] at hm ht
      have hv := dir_sq (j + 1) b
      have hu2 := dir_sq (j + 1) a
      have n1 : partner (j + 1) a ≠ b := fun h => hb h.symm
      have n2 : a ≠ partner (j + 1) b := fun h => hb (by rw [h, partner_partner])
      have n3 : partner (j + 1) a ≠ partner (j + 1) b := fun h => hab (by rw [← partner_partner (j + 1) a, h, partner_partner])
      have hor : ¬(a = b ∨ b = partner (j + 1) a) := by tauto
      simp only [pairStep, visits, if_neg hab, if_neg hb, if_neg n1, if_neg n2, if_neg n3, if_neg hor]
      simp only [hdiv]
      push_cast
      generalize hx : pos P (j + 1) a - pos P (j + 1) b = x
      generalize dir (j + 1) a = u at *
      generalize dir (j + 1) b = v at *
      -- the four possible distances after the step
      have b1 := le_bump_shift x (-(2 * P.D * u * e) + 2 * P.D * v * e) 0
      have b2 := le_bump_shift x (u * e + 2 * P.D * v * e) n
      have b3 := le_bump_shift x (-(2 * P.D * u * e) - v * e) (-m)
      have b4 := le_bump_shift x (u * e - v * e) (n - m)
      rw [show x + (-(2 * P.D * u * e) + 2 * P.D * v * e) + ((0 : ℤ) : ℝ) = pos P j a - pos P j b by rw [hs, ht, ← hx]; push_cast; ring] at b1
      rw [show x + (u * e + 2 * P.D * v * e) + (n : ℝ) = pos P j (partner (j + 1) a) - pos P j b by rw [hn, ht, ← hx]; ring] at b2
      rw [show x + (-(2 * P.D * u * e) - v * e) + ((-m : ℤ) : ℝ) = pos P j a - pos P j (partner (j + 1) b) by
        rw [hs, hm, ← hx]; push_cast; ring] at b3
      rw [show x + (u * e - v * e) + ((n - m : ℤ) : ℝ) = pos P j (partner (j + 1) a) - pos P j (partner (j + 1) b) by
        rw [hn, hm, ← hx]; push_cast; ring] at b4
      have hσ0 := P.σ_pos.le
      have hσ1 : 0 ≤ 1 - P.σ := by linarith [P.σ_lt_one]
      -- the mean over both steps
      have key : bump x - 4 * P.D * e ^ 2 ≤
          (1 - P.σ) * ((1 - P.σ) * bump (pos P j a - pos P j b) + P.σ * bump (pos P j (partner (j + 1) a) - pos P j b)) +
          P.σ * ((1 - P.σ) * bump (pos P j a - pos P j (partner (j + 1) b)) + P.σ * bump (pos P j (partner (j + 1) a) - pos P j (partner (j + 1) b))) := by
        have m1 := mean_parabola P (Int.fract x + 2 * P.D * v * e) u e hu2
        have m2 := mean_parabola P (Int.fract x - v * e) u e hu2
        have m3 := mean_parabola P (Int.fract x) (-v) e (by linarith [neg_sq v])
        let q : ℝ → ℝ := fun y => (Int.fract x + y) * (1 - (Int.fract x + y))
        calc bump x - 4 * P.D * e ^ 2
            = (1 - P.σ) * ((1 - P.σ) * q (-(2 * P.D * u * e) + 2 * P.D * v * e) + P.σ * q (u * e + 2 * P.D * v * e)) +
                P.σ * ((1 - P.σ) * q (-(2 * P.D * u * e) - v * e) + P.σ * q (u * e - v * e)) := by
              simp only [q]
              unfold bump
              linear_combination (-(1 - P.σ)) * m1 - P.σ * m2 - m3
          _ ≤ _ := by gcongr
      have key2 : 2 * (ℓ : ℝ) * (bump x - 4 * P.D * e ^ 2) = 2 * ℓ * bump x - 4 * P.D * e := by linear_combination (-(4 * P.D * e)) * he1
      have key3 := mul_le_mul_of_nonneg_left key hℓ.le
      rw [key2] at key3
      have key4 : P.D * e ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right hD1 he0.le
      linarith

/-! ### First and second moments after a slot -/

omit [NeZero ℓ] in
/-- The new value at an atom is its mean over the digits plus a multiple of the deviation `fluct` of the digit of the pair. -/
theorem slotJ_eq (k : ℕ) (c : ZMod ℓ → Fin P.N) (w : Field ℓ) (a : Atom ℓ) : slotJ P k c w a = ((1 - P.σ) * w a + P.σ * w (partner k a)) +
    (if isFirst k a then 1 else -1) * (w a + w (partner k a)) * StepAux.fluct P (c (pairOf k a)) := by
  have hN := P.N_pos.ne'
  by_cases h : isFirst k a
  · have h' : first k (pairOf k a) = a := h.symm
    simp only [slotJ, partner, if_pos h, h', share, StepAux.fluct, Params.σ]; field_simp; ring
  · have h' : second k (pairOf k a) = a := (eq_second_of_not_isFirst k h).symm
    simp only [slotJ, partner, if_neg h, h', share, StepAux.fluct, Params.σ]; field_simp; ring

/-- Mean over all digits of a product of two such expressions. -/
theorem mean_mul (x y : ZMod ℓ) (A B α β : ℝ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, (A + α * StepAux.fluct P (c x)) * (B + β * StepAux.fluct P (c y)) =
      A * B + if x = y then α * β * (sep P / 4) else 0 := by
  have hK : (P.N : ℝ) ^ ℓ ≠ 0 := pow_ne_zero _ P.N_pos.ne'
  have h1 : ∀ x : ZMod ℓ, ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, StepAux.fluct P (c x) = 0 := fun x => by
    rw [StepAux.mean_one P x (StepAux.fluct P), StepAux.mean_fluct]
  have h2 : ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, StepAux.fluct P (c x) * StepAux.fluct P (c y) = if x = y then sep P / 4 else 0 := by
    split_ifs with h
    · rw [h, StepAux.mean_one P y fun j => StepAux.fluct P j * StepAux.fluct P j, StepAux.mean_fluct_sq]
      have := P.N_pos.ne'; unfold sep; field_simp; ring
    · rw [StepAux.mean_two P h, StepAux.mean_fluct, zero_mul]
  have e : ∀ c : ZMod ℓ → Fin P.N, (A + α * StepAux.fluct P (c x)) * (B + β * StepAux.fluct P (c y)) =
      A * B + A * β * StepAux.fluct P (c y) + B * α * StepAux.fluct P (c x) + α * β * (StepAux.fluct P (c x) * StepAux.fluct P (c y)) := fun c => by ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  rw [mul_left_comm _ (A * β), mul_left_comm _ (B * α), mul_left_comm _ (α * β), h1, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, mul_left_comm _ A, inv_mul_cancel_left₀ hK]
  split_ifs <;> ring

/-- Mean of a new value over the digits of a slot. -/
theorem mean_slotJ (k : ℕ) (w : Field ℓ) (a : Atom ℓ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, slotJ P k c w a = (1 - P.σ) * w a + P.σ * w (partner k a) := by
  simpa [slotJ_eq] using mean_mul P (pairOf k a) (pairOf k a) ((1 - P.σ) * w a + P.σ * w (partner k a)) 1
    ((if isFirst k a then 1 else -1) * (w a + w (partner k a))) 0

/-- Mean of the product of two new values over the digits of a slot. -/
theorem mean_slotJ_mul (k : ℕ) (w : Field ℓ) (a b : Atom ℓ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, slotJ P k c w a * slotJ P k c w b =
      if a = b then stay P * (w a * w a) + 2 * sep P * (w a * w (partner k a)) + move P * (w (partner k a) * w (partner k a))
      else if b = partner k a then sep P / 2 * (w a * w a) + sep P / 2 * (w (partner k a) * w (partner k a)) + (1 - 2 * sep P) * (w a * w (partner k a))
      else ((1 - P.σ) * w a + P.σ * w (partner k a)) * ((1 - P.σ) * w b + P.σ * w (partner k b)) := by
  have hN := P.N_pos.ne'
  simp_rw [slotJ_eq]
  rw [mean_mul]
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    split_ifs <;> unfold stay sep move Params.σ <;> field_simp <;> ring
  · by_cases hb : b = partner k a
    · subst hb
      simp only [if_neg hab, if_true, pairOf_partner, partner_partner, isFirst_partner]
      split_ifs <;> first | contradiction | (unfold sep Params.σ; field_simp; ring)
    · rw [if_neg hab, if_neg hb, if_neg (pairOf_ne hab hb), add_zero]

/-- Integrals after a slot. -/
theorem integral_avg {μ : Measure (Field ℓ)} (k : ℕ) {F : Field ℓ → ℝ} (hF : Measurable F) (h : ∀ c, Integrable (fun w => F (slotJ P k c w)) μ) :
    Integrable F (avg P (slotJ P k) μ) ∧
      ∫ w, F w ∂(avg P (slotJ P k) μ) = ∫ w, ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, F (slotJ P k c w) ∂μ := by
  have h1 : Integrable F (avg P (slotJ P k) μ) := (integrable_finsetSum_measure.mpr fun c _ =>
    (integrable_map_measure hF.aestronglyMeasurable (measurable_slotJ P k c).aemeasurable).mpr (h c)).smul_measure (GreenKuboAux.inv_pow_ne_top P)
  exact ⟨h1, GreenKuboAux.integral_avg P μ (measurable_slotJ P k) hF h1⟩

/-- Second moments, with a factor `1/2` on the diagonal. -/
def twoPoint (μ : Measure (Field ℓ)) (a b : Atom ℓ) : ℝ := (if a = b then 1 / 2 else 1) * ∫ w, w a * w b ∂μ

/-- **One slot.** The means move like one quantum and the second moments like two quanta of energy. -/
theorem moments_slot {μ : Measure (Field ℓ)} [IsFiniteMeasure μ] (hμ : ∀ a, MemLp (fun w : Field ℓ => w a) 2 μ) (k : ℕ) :
    (∀ a, MemLp (fun w : Field ℓ => w a) 2 (avg P (slotJ P k) μ)) ∧
    (∀ a, ∫ w, w a ∂(avg P (slotJ P k) μ) = (1 - P.σ) * ∫ w, w a ∂μ + P.σ * ∫ w, w (partner k a) ∂μ) ∧
    ∀ a b, twoPoint (avg P (slotJ P k) μ) a b = pairStep P k (twoPoint μ) a b := by
  -- every new value is a combination of two old ones
  have hc : ∀ c a, MemLp (fun w : Field ℓ => slotJ P k c w a) 2 μ := by
    intro c a
    obtain ⟨⟨x, s⟩, rfl⟩ := (pairEquiv k).surjective a
    simp_rw [StepAux.slotJ_pair]
    exact ((hμ _).const_mul _).add ((hμ _).const_mul _)
  have i1 : ∀ a, Integrable (fun w : Field ℓ => w a) μ := fun a => (hμ a).integrable one_le_two
  have i2 : ∀ (r : ℝ) a b, Integrable (fun w : Field ℓ => r * (w a * w b)) μ := fun r a b => ((hμ a).integrable_mul (hμ b)).const_mul r
  have h2 := fun a b => integral_avg P (μ := μ) k (F := fun w => w a * w b) (by fun_prop) fun c => (hc c a).integrable_mul (hc c b)
  refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · rw [memLp_two_iff_integrable_sq (measurable_pi_apply a).aestronglyMeasurable]
    simpa only [sq] using (h2 a a).1
  · rw [(integral_avg P (μ := μ) k (F := fun w => w a) (measurable_pi_apply a) fun c => (hc c a).integrable one_le_two).2]
    simp_rw [mean_slotJ]
    rw [integral_add ((i1 _).const_mul _) ((i1 _).const_mul _), integral_const_mul, integral_const_mul]
  · unfold twoPoint pairStep
    rw [(h2 a b).2]
    simp_rw [mean_slotJ_mul]
    have hne := (partner_ne k a).symm
    by_cases hab : a = b
    · subst hab
      simp only [if_true, if_neg hne]
      rw [integral_add ((i2 _ _ _).fun_add (i2 _ _ _)) (i2 _ _ _), integral_add (i2 _ _ _) (i2 _ _ _)]
      simp only [integral_const_mul]
      ring
    · by_cases hb : b = partner k a
      · subst hb
        simp only [if_true, if_neg hab]
        rw [integral_add ((i2 _ _ _).fun_add (i2 _ _ _)) (i2 _ _ _), integral_add (i2 _ _ _) (i2 _ _ _)]
        simp only [integral_const_mul]
        ring
      · have n1 : partner k a ≠ b := fun h => hb h.symm
        have n2 : a ≠ partner k b := fun h => hb (by rw [h, partner_partner])
        have n3 : partner k a ≠ partner k b := fun h => hab (by rw [← partner_partner k a, h, partner_partner])
        have e : ∀ w : Field ℓ, ((1 - P.σ) * w a + P.σ * w (partner k a)) * ((1 - P.σ) * w b + P.σ * w (partner k b)) =
            (1 - P.σ) * (1 - P.σ) * (w a * w b) + (1 - P.σ) * P.σ * (w (partner k a) * w b) + P.σ * (1 - P.σ) * (w a * w (partner k b)) +
              P.σ * P.σ * (w (partner k a) * w (partner k b)) := fun w => by ring
        simp only [if_neg hab, if_neg hb, if_neg n1, if_neg n2, if_neg n3, e]
        rw [integral_add (((i2 _ _ _).fun_add (i2 _ _ _)).fun_add (i2 _ _ _)) (i2 _ _ _), integral_add ((i2 _ _ _).fun_add (i2 _ _ _)) (i2 _ _ _),
          integral_add (i2 _ _ _) (i2 _ _ _)]
        simp only [integral_const_mul]
        ring

/-- The second moments stay finite. -/
theorem memLp_law {μ : Measure (Field ℓ)} [IsFiniteMeasure μ] (hμ : ∀ a, MemLp (fun w : Field ℓ => w a) 2 μ) (j : ℕ) :
    ∀ a, MemLp (fun w : Field ℓ => w a) 2 (law P μ j) := by
  induction j with
  | zero => exact hμ
  | succ j ih => have := isFiniteMeasure_law P μ j; exact (moments_slot P ih (j + 1)).1

/-! ### The result -/

/-- **Two quanta.** Let a field have second moments, and at the beginning let `E w a w b` be the product of the means, with a factor 2 for `a = b`. If the
means at the two ends `x`, `y` of the pairs that meet differ by so little that `ν/4 (E w x - E w y)² ≤ δ`, then after `k` slots half of the second moment at
an atom exceeds the square of the mean at most by `δ (3 ℓ + 12 k/ℓ)`. -/
theorem twoPoint_law_le {μ : Measure (Field ℓ)} [IsFiniteMeasure μ] (hμ : ∀ a, MemLp (fun w : Field ℓ => w a) 2 μ)
    (h0 : ∀ a b, twoPoint μ a b = (∫ w, w a ∂μ) * ∫ w, w b ∂μ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    (hd : ∀ j < k, ∀ a, sep P / 4 * (∫ w, w a ∂(law P μ j) - ∫ w, w (partner (j + 1) a) ∂(law P μ j)) ^ 2 ≤ δ) (a : Atom ℓ) :
    twoPoint (law P μ k) a a ≤ (∫ w, w a ∂(law P μ k)) ^ 2 + δ * (3 * ℓ + 12 * (k / ℓ)) := by
  -- the excess is bounded by `δ` times the comparison function
  have key : ∀ j ≤ k, ∀ a b, twoPoint (law P μ j) a b - (∫ w, w a ∂(law P μ j)) * ∫ w, w b ∂(law P μ j) ≤ δ * visits P j a b := by
    intro j
    induction j with
    | zero => intro _ a b; rw [law, h0, sub_self]; exact mul_nonneg hδ (visits_zero_nonneg P a b)
    | succ j ih =>
      intro hj a b
      have := isFiniteMeasure_law P μ j
      obtain ⟨-, m1, m2⟩ := moments_slot P (memLp_law P hμ j) (j + 1)
      have h1 := pairStep_mono P (j + 1) (ih (by omega)) a b
      rw [pairStep_sub P (j + 1) (twoPoint (law P μ j)) (fun a b => (∫ w, w a ∂(law P μ j)) * ∫ w, w b ∂(law P μ j)), pairStep_smul,
        pairStep_mul P (j + 1) fun a => ∫ w, w a ∂(law P μ j)] at h1
      have h2 := mul_le_mul_of_nonneg_left (pairStep_visits P j a b) hδ
      have h3 := hd j (by omega) a
      rw [law, m1, m1, m2]
      split_ifs at h1 h2 <;> linarith
  have h1 := key k le_rfl a a
  have h2 := mul_le_mul_of_nonneg_left (visits_self_le P k a) hδ
  linarith [sq (∫ w, w a ∂(law P μ k))]

end VisitsAux
end Osc
