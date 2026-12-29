import Osc.LOrder

/-!
Plane waves that are pulled back through the contacts of the chain with local clocks follow the heat equation, uniformly in the strike times.

Let `f` be the plane wave with the wave number `j`, pulled back through the later contacts, so that every bond `y` still has `n y` contacts before it.
Put `μ = 2πj/L`. Then `f x` is close to `Z n x = exp (i μ (x + off n x) + D μ² (lev n x - 2 s))`. The shift `off n x` is `D` if the next contact of the
atom `x` is the one with its right neighbour, and `-D` otherwise. The level `lev n x` is twice the number of contacts of the bond of this next contact, plus
a potential `b` that depends on the order of the strikes, plus a small constant.

To pull back through a contact means to take the averages `(1-σ) · + σ ·` over its two atoms. This maps `Z` to itself up to an error of the order `|μ|³`
(`LMeanAux.Z_step`, `LMeanAux.local_estimate`), and the averages of the levels are larger by exactly one than the new levels. So the bound
`|f - Z n| ≤ w + δ (K - lev n)` is preserved by all contacts (`LMeanAux.induct`). Here `w` is of the order `1/L`, `δ` is of the order `1/L³`, and `K` is of the
order `L²`.
-/

open scoped ENNReal

noncomputable section
namespace Osc.Loc

variable (P : Params) {L : ℕ}

namespace LMeanAux

/-! ## The potential of the order of the strikes -/

/-- A sum over the ring as a sum over `0, ..., L - 1`. -/
theorem sum_range_cast [NeZero L] (g : ZMod L → ℝ) : ∑ i ∈ Finset.range L, g (i : ZMod L) = ∑ y, g y := by
  symm
  refine Finset.sum_nbij ZMod.val (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun x _ y _ h => ZMod.val_injective L h) (fun i hi => ?_) (fun x _ => ?_)
  · have hi' : i < L := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    exact ⟨(i : ZMod L), Finset.mem_coe.mpr (Finset.mem_univ _), ZMod.val_natCast_of_lt hi'⟩
  · rw [ZMod.natCast_zmod_val]

/-- A function on the ring with the sum zero is the difference of a potential. -/
theorem exists_potential [NeZero L] {g : ZMod L → ℝ} (h0 : ∑ y, g y = 0) (h2 : ∀ y, |g y| ≤ 2) :
    ∃ b : ZMod L → ℝ, (∀ y, b (y + 1) = b y + g y) ∧ ∀ y, |b y| ≤ 2 * L := by
  refine ⟨fun y => ∑ i ∈ Finset.range y.val, g (i : ZMod L), fun y => ?_, fun y => ?_⟩
  · have hval : (y + 1).val = (y.val + 1) % L := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    have hs : ∑ i ∈ Finset.range (y.val + 1), g (i : ZMod L) = ∑ i ∈ Finset.range y.val, g (i : ZMod L) + g y := by
      rw [Finset.sum_range_succ, ZMod.natCast_zmod_val]
    rcases Nat.lt_or_ge (y.val + 1) L with h | h
    · simp only [hval, Nat.mod_eq_of_lt h, hs]
    · have h' : y.val + 1 = L := le_antisymm (ZMod.val_lt y) h
      simp only [hval, h', Nat.mod_self, Finset.range_zero, Finset.sum_empty]
      rw [← hs, h', sum_range_cast, h0]
  · calc _ ≤ ∑ i ∈ Finset.range y.val, |g (i : ZMod L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range y.val, (2 : ℝ) := Finset.sum_le_sum fun i _ => h2 _
      _ = 2 * y.val := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by gcongr; exact (ZMod.val_lt y).le

/-- `1` if the bond `y` strikes before the bond `y + 1` in every period, `-1` otherwise. -/
def sgn (t : LField L) (y : ZMod L) : ℝ := if t y < t (y + 1) then 1 else -1

theorem abs_sgn (t : LField L) (y : ZMod L) : |sgn t y| = 1 := by
  unfold sgn; split_ifs <;> simp

/-- The signs `sgn` have a mean `-2η`, and `sgn + 2η` is the difference of a potential `b`. -/
theorem exists_drift [NeZero L] (t : LField L) :
    ∃ (η : ℝ) (b : LField L), |η| ≤ 1 / 2 ∧ (∀ y, b (y + 1) = b y + (2 * η + sgn t y)) ∧ ∀ y, |b y| ≤ 2 * L := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ y, sgn t y := ⟨_, rfl⟩
  have hT1 : |T| ≤ L := by
    rw [hT]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_sgn, ZMod.card]
  have hη : |-T / (2 * L)| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * L), div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨b, hb1, hb2⟩ := exists_potential (g := fun y => 2 * (-T / (2 * L)) + sgn t y)
    (by
      rw [Finset.sum_add_distrib, ← hT, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp; ring)
    (fun y => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_sgn, abs_mul, abs_two]
      linarith)
  exact ⟨-T / (2 * L), b, hη, hb1, hb2⟩

/-! ## Shifts and levels -/

/-- The number of contacts of the right neighbour of a bond that is about to strike. -/
theorem next_right {t : LField L} (ht : Strikes t) {n : ZMod L → ℕ} {y : ZMod L} (h : Next t n y) : 2 * (n (y + 1) : ℝ) = 2 * n y + (1 - sgn t y) := by
  obtain ⟨h1, h2⟩ := h (y + 1) (Or.inl rfl)
  obtain ⟨⟨a0, a1⟩, hne⟩ := ht y
  obtain ⟨⟨b0, b1⟩, -⟩ := ht (y + 1)
  unfold sgn
  by_cases hlt : t y < t (y + 1)
  · rw [if_pos hlt]
    have e1 : n (y + 1) < n y + 1 := by exact_mod_cast (by linarith : (n (y + 1) : ℝ) < n y + 1)
    have e2 : n y < n (y + 1) + 1 := by exact_mod_cast (by linarith : (n y : ℝ) < n (y + 1) + 1)
    have e : n (y + 1) = n y := by omega
    rw [e]; ring
  · rw [if_neg hlt]
    have hlt' : t (y + 1) < t y := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have e1 : n (y + 1) < n y + 2 := by exact_mod_cast (by linarith : (n (y + 1) : ℝ) < n y + 2)
    have e2 : n y < n (y + 1) := by exact_mod_cast (by linarith : (n y : ℝ) < n (y + 1))
    have e : n (y + 1) = n y + 1 := by omega
    rw [e]; push_cast; ring

/-- The number of contacts of the left neighbour of a bond that is about to strike. -/
theorem next_left {t : LField L} (ht : Strikes t) {n : ZMod L → ℕ} {y : ZMod L} (h : Next t n y) :
    2 * (n (y - 1) : ℝ) = 2 * n y + (1 + sgn t (y - 1)) := by
  obtain ⟨h1, h2⟩ := h (y - 1) (Or.inr rfl)
  obtain ⟨⟨a0, a1⟩, -⟩ := ht y
  obtain ⟨⟨b0, b1⟩, hne⟩ := ht (y - 1)
  unfold sgn
  rw [sub_add_cancel] at hne ⊢
  by_cases hlt : t (y - 1) < t y
  · rw [if_pos hlt]
    have e1 : n (y - 1) < n y + 2 := by exact_mod_cast (by linarith : (n (y - 1) : ℝ) < n y + 2)
    have e2 : n y < n (y - 1) := by exact_mod_cast (by linarith : (n y : ℝ) < n (y - 1))
    have e : n (y - 1) = n y + 1 := by omega
    rw [e]; push_cast; ring
  · rw [if_neg hlt]
    have hlt' : t y < t (y - 1) := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have e1 : n (y - 1) < n y + 1 := by exact_mod_cast (by linarith : (n (y - 1) : ℝ) < n y + 1)
    have e2 : n y < n (y - 1) + 1 := by exact_mod_cast (by linarith : (n y : ℝ) < n (y - 1) + 1)
    have e : n (y - 1) = n y := by omega
    rw [e]; ring

/-- After `n` contacts the next contact of the atom `x` is the one with its right neighbour. -/
def Right (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : Prop := t x + n x < t (x - 1) + n (x - 1)

instance (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : Decidable (Right t n x) := by unfold Right; infer_instance

/-- Shift of the atom `x` in the direction of its next contact. -/
def off (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : ℝ := if Right t n x then P.D else -P.D

/-- Level of the atom `x`: about twice the number of contacts of the bonds at `x`. -/
def lev (t : LField L) (η : ℝ) (b : LField L) (n : ZMod L → ℕ) (x : ZMod L) : ℝ :=
  if Right t n x then 2 * n x + b x + 2 * η * P.D else 2 * n (x - 1) + b (x - 1) + 2 * η * (1 - P.D)

theorem D_le_half : P.D ≤ 1 / 2 := by
  have h := P.two_le_N
  unfold Params.D
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- `2 D (1 - σ) = σ` -/
theorem two_D_mul : 2 * P.D * (1 - P.σ) = P.σ := by
  have h : 1 - P.σ ≠ 0 := (sub_pos.mpr P.σ_lt_one).ne'
  rw [P.D_eq]; field_simp

/-- Shifts and levels of the two atoms of the bond `y` before (`n`) and after (`n` with `n y` increased by one) a contact. -/
theorem step_values {t : LField L} (ht : Strikes t) (h2 : 2 ≤ L) {η : ℝ} {b : LField L} (hb : ∀ y, b (y + 1) = b y + (2 * η + sgn t y))
    {n : ZMod L → ℕ} {y : ZMod L} (h : Next t n y) :
    (off P t n y = P.D ∧ lev P t η b n y = 2 * n y + b y + 2 * η * P.D) ∧
    (off P t n (y + 1) = -P.D ∧ lev P t η b n (y + 1) = 2 * n y + b y + 2 * η * (1 - P.D)) ∧
    (off P t (Function.update n y (n y + 1)) y = -P.D ∧ lev P t η b (Function.update n y (n y + 1)) y = 2 * n y + b y + 1 - 2 * η * P.D) ∧
    (off P t (Function.update n y (n y + 1)) (y + 1) = P.D ∧
      lev P t η b (Function.update n y (n y + 1)) (y + 1) = 2 * n y + b y + 1 + 2 * η + 2 * η * P.D) := by
  have hr := next_right ht h
  have hl := next_left ht h
  obtain ⟨r1, r2⟩ := h (y + 1) (Or.inl rfl)
  obtain ⟨l1, l2⟩ := h (y - 1) (Or.inr rfl)
  have ne1 : y + 1 ≠ y := succ_ne h2 y
  have ne2 : y - 1 ≠ y := by
    intro h; have := succ_ne h2 (y - 1); rw [sub_add_cancel] at this; exact this h.symm
  have bl : b y = b (y - 1) + (2 * η + sgn t (y - 1)) := by have := hb (y - 1); rwa [sub_add_cancel] at this
  have br := hb y
  obtain ⟨n', hn'⟩ : ∃ n', n' = Function.update n y (n y + 1) := ⟨_, rfl⟩
  have n0 : (n' y : ℝ) = n y + 1 := by rw [hn', Function.update_self]; push_cast; ring
  have n1 : n' (y + 1) = n (y + 1) := by rw [hn', Function.update_of_ne ne1]
  have n2 : n' (y - 1) = n (y - 1) := by rw [hn', Function.update_of_ne ne2]
  rw [← hn']
  have c1 : Right t n y := l2
  have c2 : ¬ Right t n (y + 1) := by unfold Right; rw [add_sub_cancel_right]; exact not_lt.mpr r2.le
  have c3 : ¬ Right t n' y := by unfold Right; rw [n0, n2]; exact not_lt.mpr (by linarith)
  have c4 : Right t n' (y + 1) := by unfold Right; rw [add_sub_cancel_right, n0, n1]; linarith
  unfold off lev
  rw [if_pos c1, if_pos c1, if_neg c2, if_neg c2, if_neg c3, if_neg c3, if_pos c4, if_pos c4, add_sub_cancel_right, n1, n2]
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> linarith

/-- A contact of the bond `y` does not change shifts and levels of the other atoms. -/
theorem step_other (t : LField L) (η : ℝ) (b : LField L) (n : ZMod L → ℕ) {x y : ZMod L} (h1 : x ≠ y) (h2 : x ≠ y + 1) :
    off P t (Function.update n y (n y + 1)) x = off P t n x ∧ lev P t η b (Function.update n y (n y + 1)) x = lev P t η b n x := by
  have h3 : x - 1 ≠ y := fun h => h2 (by rw [← h, sub_add_cancel])
  have h : Right t (Function.update n y (n y + 1)) x ↔ Right t n x := by
    unfold Right; rw [Function.update_of_ne h1, Function.update_of_ne h3]
  unfold off lev
  rw [Function.update_of_ne h1, Function.update_of_ne h3]
  simp only [h, and_self]

theorem abs_off_le (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : |off P t n x| ≤ P.D := by
  have h := P.D_pos
  unfold off; split_ifs
  · rw [abs_of_pos h]
  · rw [abs_neg, abs_of_pos h]

/-- The level is twice a number of contacts up to an error of the order `L`. -/
theorem abs_lev_sub_le (t : LField L) {η : ℝ} (hη : |η| ≤ 1 / 2) {b : LField L} (hb : ∀ y, |b y| ≤ 2 * L) (n : ZMod L → ℕ) (x : ZMod L) :
    ∃ y, |lev P t η b n x - 2 * n y| ≤ 2 * L + 1 := by
  have h0 := P.D_pos
  have h1 := D_le_half P
  have key : ∀ d, 0 ≤ d → d ≤ 1 → |2 * η * d| ≤ 1 := by
    intro d hd0 hd1
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg hd0]
    nlinarith [abs_nonneg η]
  unfold lev; split_ifs
  · refine ⟨x, ?_⟩
    have e : 2 * (n x : ℝ) + b x + 2 * η * P.D - 2 * n x = b x + 2 * η * P.D := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hb x) (key _ h0.le (by linarith)))
  · refine ⟨x - 1, ?_⟩
    have e : 2 * (n (x - 1) : ℝ) + b (x - 1) + 2 * η * (1 - P.D) - 2 * n (x - 1) = b (x - 1) + 2 * η * (1 - P.D) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hb (x - 1)) (key _ (by linarith) (by linarith)))

/-! ## Estimates for exponentials -/

theorem norm_exp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

theorem norm_exp_sub_quadratic_le (z : ℂ) : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := by
  simpa [Finset.sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp z 3

/-- `exp x (1 - x) = 1 + O(x²)` -/
theorem abs_exp_mul_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp x * (1 - x) - 1| ≤ x ^ 2 * Real.exp x ^ 2 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-x : ℝ) : ℂ) 2
  have e1 : Complex.exp ((-x : ℝ) : ℂ) - ∑ m ∈ Finset.range 2, ((-x : ℝ) : ℂ) ^ m / (m.factorial : ℂ) = ((Real.exp (-x) - (1 - x) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ]; ring
  rw [e1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx] at h
  have e2 : Real.exp x * (1 - x) - 1 = -(Real.exp x * (Real.exp (-x) - (1 - x))) := by
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination this
  rw [e2, abs_neg, abs_mul, abs_of_pos (Real.exp_pos x)]
  calc _ ≤ Real.exp x * (x ^ 2 * Real.exp x) := by gcongr
    _ = _ := by ring

/-- **One contact on the approximate solution.** With `κ = i μ + β` and `|β| ≤ μ²` the mean of `exp (-2 D κ)` and `exp κ` with the weights `1 - σ` and `σ` is
`1 + D κ² + O(|κ|³)`, because `σ = 2 D (1 - σ)`. The factor `exp (D μ²)` compensates the term of second order. -/
theorem local_estimate {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ β : ℝ, |μ| ≤ M → |β| ≤ μ ^ 2 → ∀ κ X : ℂ, κ = μ * Complex.I + β →
    X = Complex.exp ((P.D * μ ^ 2 : ℝ) : ℂ) →
    ‖((1 - P.σ : ℝ) : ℂ) * (X * Complex.exp (-(2 * P.D * κ))) + (P.σ : ℂ) * (X * Complex.exp κ) - 1‖ ≤ C * |μ| ^ 3 ∧
    ‖X * Complex.exp (-(2 * P.D * κ)) - X * Complex.exp κ‖ ≤ C * |μ| := by
  have hD := P.D_pos
  have hD1 := D_le_half P
  have hσ := P.σ_pos
  have hσ1 : 0 < 1 - P.σ := sub_pos.mpr P.σ_lt_one
  have h2D : 2 * (P.D : ℂ) * (1 - P.σ) = P.σ := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (two_D_mul P)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (M ^ 2) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp ((1 + M) * M) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hF0 : 0 < F := hF ▸ Real.exp_pos _
  refine ⟨(M * E ^ 2 + E * (M + 1) + E * ((1 + M) ^ 3 * F)) + E * (2 * ((1 + M) * F)), by positivity, fun μ β hμ hβ κ X hκ hX => ?_⟩
  have h0 := abs_nonneg μ
  have hμ2 : μ ^ 2 ≤ M * |μ| := by rw [← sq_abs, sq]; gcongr
  have hμ4 : μ ^ 4 ≤ M * |μ| ^ 3 := by
    have e : μ ^ 4 = |μ| * |μ| ^ 3 := by rw [← pow_succ', Even.pow_abs ⟨2, rfl⟩]
    rw [e]; gcongr
  -- size of the factor `X`
  have hx : 0 ≤ P.D * μ ^ 2 := by positivity
  have hx1 : P.D * μ ^ 2 ≤ M ^ 2 := by
    have : μ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
    nlinarith [sq_nonneg μ]
  have hex : Real.exp (P.D * μ ^ 2) ≤ E := by rw [hE]; exact Real.exp_le_exp.mpr hx1
  have nX : ‖X‖ ≤ E := by rw [hX, Complex.norm_exp_ofReal]; exact hex
  -- size of the exponents
  have nκ : ‖κ‖ ≤ (1 + M) * |μ| := by
    rw [hκ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have nD : ‖-(2 * P.D * κ)‖ ≤ (1 + M) * |μ| := by
    refine le_trans ?_ nκ
    have e : ‖(2 * P.D : ℂ)‖ = 2 * P.D := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]; simp
    rw [norm_neg, norm_mul, e]
    nlinarith [norm_nonneg κ]
  have hsmall : (1 + M) * |μ| ≤ (1 + M) * M := by gcongr
  have hexp : ∀ z : ℂ, ‖z‖ ≤ (1 + M) * |μ| → Real.exp ‖z‖ ≤ F := fun z hz => by rw [hF]; exact Real.exp_le_exp.mpr (hz.trans hsmall)
  constructor
  · -- remainders of third order
    obtain ⟨R₁, hR₁⟩ : ∃ R, Complex.exp (-(2 * P.D * κ)) = 1 + -(2 * P.D * κ) + (-(2 * P.D * κ)) ^ 2 / 2 + R :=
      ⟨Complex.exp (-(2 * P.D * κ)) - (1 + -(2 * P.D * κ) + (-(2 * P.D * κ)) ^ 2 / 2), by ring⟩
    obtain ⟨R₂, hR₂⟩ : ∃ R, Complex.exp κ = 1 + κ + κ ^ 2 / 2 + R := ⟨Complex.exp κ - (1 + κ + κ ^ 2 / 2), by ring⟩
    have third : ∀ z R : ℂ, ‖z‖ ≤ (1 + M) * |μ| → Complex.exp z = 1 + z + z ^ 2 / 2 + R → ‖R‖ ≤ (1 + M) ^ 3 * F * |μ| ^ 3 := by
      intro z R hz hR
      have h := norm_exp_sub_quadratic_le z
      rw [hR, add_sub_cancel_left] at h
      calc _ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := h
        _ ≤ ((1 + M) * |μ|) ^ 3 * F := by gcongr; exact hexp z hz
        _ = _ := by ring
    have b1 := third _ _ nD hR₁
    have b2 := third _ _ nκ hR₂
    have e : ((1 - P.σ : ℝ) : ℂ) * (X * Complex.exp (-(2 * P.D * κ))) + (P.σ : ℂ) * (X * Complex.exp κ) - 1 =
        ((Real.exp (P.D * μ ^ 2) * (1 - P.D * μ ^ 2) - 1 : ℝ) : ℂ) + X * (((P.D * β ^ 2 : ℝ) : ℂ) + ((P.D * 2 * β * μ : ℝ) : ℂ) * Complex.I)
          + X * (((1 - P.σ : ℝ) : ℂ) * R₁ + (P.σ : ℂ) * R₂) := by
      rw [hR₁, hR₂, hκ]
      push_cast
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← hX]
      push_cast
      linear_combination X * ((-(μ * Complex.I + β) + (P.D - 1 / 2) * (μ * Complex.I + β) ^ 2) * h2D + P.D * μ ^ 2 * Complex.I_sq)
    have t1 : ‖((Real.exp (P.D * μ ^ 2) * (1 - P.D * μ ^ 2) - 1 : ℝ) : ℂ)‖ ≤ M * E ^ 2 * |μ| ^ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (P.D * μ ^ 2) ^ 2 * Real.exp (P.D * μ ^ 2) ^ 2 := abs_exp_mul_sub_le hx
        _ ≤ (M * |μ| ^ 3) * E ^ 2 := by
          gcongr
          have e : (P.D * μ ^ 2) ^ 2 = P.D ^ 2 * μ ^ 4 := by ring
          have e' : P.D ^ 2 ≤ 1 := by nlinarith
          have e'' : 0 ≤ μ ^ 4 := by positivity
          rw [e]; nlinarith
        _ = _ := by ring
    have t2 : ‖X * (((P.D * β ^ 2 : ℝ) : ℂ) + ((P.D * 2 * β * μ : ℝ) : ℂ) * Complex.I)‖ ≤ E * (M + 1) * |μ| ^ 3 := by
      have a1 : |P.D * β ^ 2| ≤ M * |μ| ^ 3 := by
        rw [abs_of_nonneg (by positivity)]
        have : β ^ 2 ≤ μ ^ 4 := by
          rw [← sq_abs]
          calc |β| ^ 2 ≤ (μ ^ 2) ^ 2 := by gcongr
            _ = _ := by ring
        nlinarith [sq_nonneg β]
      have a2 : |P.D * 2 * β * μ| ≤ |μ| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ P.D * 2)]
        calc _ ≤ 1 * μ ^ 2 * |μ| := by gcongr; linarith
          _ = _ := by rw [← sq_abs]; ring
      rw [norm_mul, mul_assoc E]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    have t3 : ‖X * (((1 - P.σ : ℝ) : ℂ) * R₁ + (P.σ : ℂ) * R₂)‖ ≤ E * ((1 + M) ^ 3 * F) * |μ| ^ 3 := by
      rw [norm_mul, mul_assoc E]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ1.le, Real.norm_of_nonneg hσ.le]
      nlinarith
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
    have : 0 ≤ E * (2 * ((1 + M) * F)) * |μ| ^ 3 := by positivity
    linarith
  · have first : ∀ z : ℂ, ‖z‖ ≤ (1 + M) * |μ| → ‖Complex.exp z - 1‖ ≤ (1 + M) * |μ| * F := fun z hz =>
      (norm_exp_sub_one_le z).trans (by gcongr; exact hexp z hz)
    have e : X * Complex.exp (-(2 * P.D * κ)) - X * Complex.exp κ = X * ((Complex.exp (-(2 * P.D * κ)) - 1) - (Complex.exp κ - 1)) := by ring
    rw [e, norm_mul]
    calc _ ≤ E * ((1 + M) * |μ| * F + (1 + M) * |μ| * F) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (first _ nD) (first _ nκ))
      _ = E * (2 * ((1 + M) * F)) * |μ| := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ M * E ^ 2 + E * (M + 1) + E * ((1 + M) ^ 3 * F) := by positivity
          linarith

/-! ## The approximate solution -/

/-- The angle by which the plane wave turns from one atom to the next. -/
def freq (j : ℤ) (L : ℕ) : ℝ := 2 * Real.pi * j / L

/-- The next atom, also at the end of the ring. -/
theorem waveL_succ [NeZero L] (j : ℤ) (x : ZMod L) : waveL j (x + 1) = waveL j x * Complex.exp ((freq j L : ℂ) * Complex.I) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 : (x + 1).val = (x.val + 1) % L := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (x.val + 1) / L = q := ⟨_, rfl⟩
  have h2 : ((x + 1).val : ℂ) = x.val + 1 - L * q := by
    have h := Nat.mod_add_div (x.val + 1) L
    rw [← h1, hq] at h
    have h' : (((x + 1).val + L * q : ℕ) : ℂ) = ((x.val + 1 : ℕ) : ℂ) := by rw [h]
    push_cast at h'
    rw [← h']; ring
  unfold waveL placeL freq
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(j * q), ?_⟩
  push_cast
  rw [h2]
  field_simp
  ring

theorem norm_waveL (j : ℤ) (x : ZMod L) : ‖waveL j x‖ = 1 := by
  have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * j * placeL x)
  rw [← h, waveL]; congr 2; push_cast; ring

/-- The approximate solution: the plane wave at the shifted place of the atom, with the decay `exp (-D μ² (2 s - lev))`. -/
def Z (t : LField L) (η : ℝ) (b : LField L) (j : ℤ) (s : ℝ) (n : ZMod L → ℕ) (x : ZMod L) : ℂ :=
  waveL j x * Complex.exp (((freq j L * off P t n x : ℝ) : ℂ) * Complex.I + ((P.D * freq j L ^ 2 * (lev P t η b n x - 2 * s) : ℝ) : ℂ))

theorem norm_Z (t : LField L) (η : ℝ) (b : LField L) (j : ℤ) (s : ℝ) (n : ZMod L → ℕ) (x : ZMod L) :
    ‖Z P t η b j s n x‖ = Real.exp (P.D * freq j L ^ 2 * (lev P t η b n x - 2 * s)) := by
  rw [Z, norm_mul, norm_waveL, one_mul, Complex.norm_exp, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add, Complex.ofReal_re]

/-- The values of the approximate solution on the two atoms of the bond `y` before and after a contact of this bond. Before the contact both atoms are shifted
towards each other, after it they are shifted towards their other neighbours. -/
theorem Z_step [NeZero L] {t : LField L} (ht : Strikes t) {η : ℝ} {b : LField L} (hb : ∀ y, b (y + 1) = b y + (2 * η + sgn t y)) (j : ℤ) (s : ℝ)
    {n : ZMod L → ℕ} {y : ZMod L} (h : Next t n y) {κ X : ℂ} (hκ : κ = freq j L * Complex.I + ((2 * η * P.D * freq j L ^ 2 : ℝ) : ℂ))
    (hX : X = Complex.exp ((P.D * freq j L ^ 2 : ℝ) : ℂ)) :
    (Z P t η b j s (Function.update n y (n y + 1)) y = Z P t η b j s n y * (X * Complex.exp (-(2 * P.D * κ))) ∧
      Z P t η b j s (Function.update n y (n y + 1)) (y + 1) = Z P t η b j s n y * (X * Complex.exp κ)) ∧
    (Z P t η b j s (Function.update n y (n y + 1)) (y + 1) = Z P t η b j s n (y + 1) * (X * Complex.exp (-(2 * P.D * -κ))) ∧
      Z P t η b j s (Function.update n y (n y + 1)) y = Z P t η b j s n (y + 1) * (X * Complex.exp (-κ))) := by
  obtain ⟨⟨o1, l1⟩, ⟨o2, l2⟩, ⟨o3, l3⟩, ⟨o4, l4⟩⟩ := step_values P ht (two_le_of_strikes ht) hb h
  simp only [Z, o1, l1, o2, l2, o3, l3, o4, l4, waveL_succ, hX, hκ, mul_assoc, ← Complex.exp_add]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> congr 2 <;> push_cast <;> ring

/-! ## Induction over the contacts -/

theorem popL_left (h2 : 2 ≤ L) (x : ZMod L) (f : ZMod L → ℂ) : popL P x f x = ((1 - P.σ : ℝ) : ℂ) * f x + (P.σ : ℂ) * f (x + 1) := by
  rw [popL, Function.update_of_ne (succ_ne h2 x).symm, Function.update_self]

theorem popL_right (x : ZMod L) (f : ZMod L → ℂ) : popL P x f (x + 1) = (P.σ : ℂ) * f x + ((1 - P.σ : ℝ) : ℂ) * f (x + 1) := by
  rw [popL, Function.update_self]

theorem popL_other {x y : ZMod L} (f : ZMod L → ℂ) (h1 : y ≠ x) (h2 : y ≠ x + 1) : popL P x f y = f y := by
  rw [popL, Function.update_of_ne h2, Function.update_of_ne h1]

/-- Average of two values with error bounds that depend on their levels. The new level is one less than the average of the levels, and this pays for the
further error `δ`. -/
theorem average_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) {u v Zu Zv z : ℂ} {Au Av A K w δ : ℝ} (hA : a * Au + c * Av = A + 1)
    (hu : ‖u - Zu‖ ≤ w + δ * (K - Au)) (hv : ‖v - Zv‖ ≤ w + δ * (K - Av)) (hz : ‖(a : ℂ) * Zu + (c : ℂ) * Zv - z‖ ≤ δ) :
    ‖(a : ℂ) * u + (c : ℂ) * v - z‖ ≤ w + δ * (K - A) := by
  have e : (a : ℂ) * u + (c : ℂ) * v - z = (a : ℂ) * (u - Zu) + (c : ℂ) * (v - Zv) + ((a : ℂ) * Zu + (c : ℂ) * Zv - z) := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  have h1 := mul_le_mul_of_nonneg_left hu ha
  have h2 := mul_le_mul_of_nonneg_left hv hc
  have h3 : a * (w + δ * (K - Au)) + c * (w + δ * (K - Av)) + δ = w + δ * (K - A) := by linear_combination (w + δ * K) * hac - δ * hA
  linarith

/-- **Induction over the contacts, beginning with the latest one.** `Z n` is an approximate solution with the levels `A n`. A contact maps it to itself up to
the error `δ` (`hstep`) as long as no bond has more than `N` contacts, and the averages of the levels are larger by one than the new levels (`hlev`). Then a
function that starts within the distance `w + δ (K - A)` of `Z` stays there, and the squared differences in the contacts are bounded. -/
theorem induct [NeZero L] {t : LField L} (h2 : 2 ≤ L) {Z : (ZMod L → ℕ) → ZMod L → ℂ} {A : (ZMod L → ℕ) → ZMod L → ℝ} {N K K₀ δ w G : ℝ} (hδ : 0 ≤ δ)
    (hlow : ∀ n x, -K₀ ≤ A n x)
    (hother : ∀ n y x, x ≠ y → x ≠ y + 1 → Z (Function.update n y (n y + 1)) x = Z n x ∧ A (Function.update n y (n y + 1)) x = A n x)
    (hlev : ∀ n y, Next t n y →
      (1 - P.σ) * A (Function.update n y (n y + 1)) y + P.σ * A (Function.update n y (n y + 1)) (y + 1) = A n y + 1 ∧
      P.σ * A (Function.update n y (n y + 1)) y + (1 - P.σ) * A (Function.update n y (n y + 1)) (y + 1) = A n (y + 1) + 1)
    (hstep : ∀ n y, (∀ x, (n x : ℝ) ≤ N) → Next t n y →
      ‖((1 - P.σ : ℝ) : ℂ) * Z (Function.update n y (n y + 1)) y + (P.σ : ℂ) * Z (Function.update n y (n y + 1)) (y + 1) - Z n y‖ ≤ δ ∧
      ‖(P.σ : ℂ) * Z (Function.update n y (n y + 1)) y + ((1 - P.σ : ℝ) : ℂ) * Z (Function.update n y (n y + 1)) (y + 1) - Z n (y + 1)‖ ≤ δ ∧
      ‖Z (Function.update n y (n y + 1)) y - Z (Function.update n y (n y + 1)) (y + 1)‖ ≤ G)
    {n : ZMod L → ℕ} {l : List (ZMod L)} (h : Reach t n l) :
    (∀ x, (n x : ℝ) ≤ N) → ∀ f : ZMod L → ℂ, (∀ x, ‖f x - Z n x‖ ≤ w + δ * (K - A n x)) →
      (∀ x, ‖downL P l f x - Z 0 x‖ ≤ w + δ * (K + K₀)) ∧
      gradL P l f ≤ l.length * ENNReal.ofReal ((G + 2 * (w + δ * (K + K₀))) ^ 2) := by
  have hσ := P.σ_pos.le
  have hσ1 : 0 ≤ 1 - P.σ := (sub_pos.mpr P.σ_lt_one).le
  have hW : ∀ n x, w + δ * (K - A n x) ≤ w + δ * (K + K₀) := fun n x => by gcongr; linarith [hlow n x]
  induction h with
  | nil => exact fun _ f hf => ⟨fun x => (hf x).trans (hW 0 x), by simp [gradL]⟩
  | @cons n l y _ hnext ih =>
    intro hN f hf
    have hN' : ∀ x, (n x : ℝ) ≤ N := fun x => by
      refine le_trans ?_ (hN x)
      by_cases hx : x = y
      · subst hx; rw [Function.update_self]; push_cast; linarith
      · rw [Function.update_of_ne hx]
    obtain ⟨s1, s2, s3⟩ := hstep n y hN' hnext
    obtain ⟨a1, a2⟩ := hlev n y hnext
    -- the function after the contact of the bond `y` is pulled back
    have hg : ∀ x, ‖popL P y f x - Z n x‖ ≤ w + δ * (K - A n x) := by
      intro x
      by_cases hx : x = y
      · subst hx
        rw [popL_left P h2]
        exact average_le hσ1 hσ (by ring) a1 (hf x) (hf (x + 1)) s1
      · by_cases hx' : x = y + 1
        · subst hx'
          rw [popL_right P]
          exact average_le hσ hσ1 (by ring) a2 (hf y) (hf (y + 1)) s2
        · rw [popL_other P f hx hx']
          have h1 := hf x
          rwa [(hother n y x hx hx').1, (hother n y x hx hx').2] at h1
    obtain ⟨i1, i2⟩ := ih hN' _ hg
    refine ⟨i1, ?_⟩
    -- the difference of the two atoms before the contact
    have hdiff : ‖f y - f (y + 1)‖ ≤ G + 2 * (w + δ * (K + K₀)) := by
      have h1 := (hf y).trans (hW _ y)
      have h3 := (hf (y + 1)).trans (hW _ (y + 1))
      have e : f y - f (y + 1) = (f y - Z (Function.update n y (n y + 1)) y) - (f (y + 1) - Z (Function.update n y (n y + 1)) (y + 1))
          + (Z (Function.update n y (n y + 1)) y - Z (Function.update n y (n y + 1)) (y + 1)) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) s3).trans ?_)
      linarith
    have hsq : ‖f y - f (y + 1)‖ₑ ^ 2 ≤ ENNReal.ofReal ((G + 2 * (w + δ * (K + K₀))) ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    rw [gradL, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add i2 hsq

/-- At the beginning and at the end the approximate solution is a plane wave up to an error of the order `|μ|`, because the shifts are bounded and the levels
are known up to `O(L)`. -/
theorem near_one [NeZero L] {M μ o a : ℝ} (hμ : |μ| * L ≤ M) (ho : |o| ≤ P.D) (ha : |a| ≤ 2 * L + 3) :
    ‖Complex.exp (((μ * o : ℝ) : ℂ) * Complex.I + ((P.D * μ ^ 2 * a : ℝ) : ℂ)) - 1‖ ≤ (1 + 5 * M) * Real.exp ((1 + 5 * M) * M) * |μ| := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h0 := abs_nonneg μ
  have hD := P.D_pos
  have hD1 := D_le_half P
  have hμM : |μ| ≤ M := le_trans (by nlinarith) hμ
  have hM : 0 ≤ M := h0.trans hμM
  have nz : ‖((μ * o : ℝ) : ℂ) * Complex.I + ((P.D * μ ^ 2 * a : ℝ) : ℂ)‖ ≤ (1 + 5 * M) * |μ| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ P.D * μ ^ 2)]
    have h1 : |μ| * |o| ≤ |μ| * 1 := by gcongr; linarith
    have h2 : P.D * μ ^ 2 * |a| ≤ 5 * M * |μ| := by
      have h3 : |a| ≤ 5 * L := by linarith
      calc _ ≤ 1 * μ ^ 2 * (5 * L) := by gcongr; linarith
        _ = 5 * (|μ| * L) * |μ| := by rw [← sq_abs]; ring
        _ ≤ _ := by gcongr
    linarith
  calc _ ≤ _ := norm_exp_sub_one_le _
    _ ≤ (1 + 5 * M) * |μ| * Real.exp ((1 + 5 * M) * M) := by
      gcongr
      exact nz.trans (by gcongr)
    _ = _ := by ring

end LMeanAux

open LMeanAux

/-- **Pulled back plane waves follow the heat equation**, uniformly in the strike times and in the order of the contacts. The error is of the order `1/L`, and
the squared differences in the contacts sum up to `O(L)`. -/
theorem waveStatement : WaveStatement P := by
  intro j S
  -- the constants; the angle `μ` satisfies `|μ| = M / L`
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Real.pi * |(j : ℝ)| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨C₁, hC₁, hloc⟩ := local_estimate P hM0
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (5 * M ^ 2) := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ Real.exp_pos _
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + 5 * M) * Real.exp ((1 + 5 * M) * M) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = c * M + B * C₁ * M ^ 3 * (|S| + 8) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hcC₂ : c * M ≤ C₂ := by rw [hC₂]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = B * C₁ * M + 2 * C₂ := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  refine ⟨2 * C₂ + (|S| + 1) * C₃ ^ 2, by positivity, fun L _ t ht n l hl s hs hsS hn => ?_⟩
  have h2 := two_le_of_strikes ht
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hsL : 2 * s ≤ |S| * L ^ 2 := hsS.trans (by gcongr; exact le_abs_self S)
  have hLL : (L : ℝ) ≤ L ^ 2 := by nlinarith
  have hD := P.D_pos
  have hD1 := D_le_half P
  have h2D := two_D_mul P
  obtain ⟨η, b, hη, hb, hb'⟩ := exists_drift t
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = freq j L := ⟨_, rfl⟩
  have hμM : |μ| = M / L := by rw [hμ, hM, freq, abs_div, abs_mul, abs_of_pos hL0, abs_of_pos Real.two_pi_pos]
  have hμL : |μ| * L = M := by rw [hμM]; field_simp
  have hμ1 : |μ| ≤ M := by rw [hμM]; exact div_le_self hM0 hL
  have hn1 : ∀ x, (n x : ℝ) ≤ s + 1 := fun x => by linarith [(abs_le.mp (hn x)).2]
  -- the levels lie between `-(2 L + 1)` and `2 s + 2 L + 3`
  have hlow : ∀ n x, -(2 * (L : ℝ) + 1) ≤ lev P t η b n x := fun n x => by
    obtain ⟨y, hy⟩ := abs_lev_sub_le P t hη hb' n x
    have h0 : (0 : ℝ) ≤ n y := Nat.cast_nonneg _
    linarith [(abs_le.mp hy).1]
  have hup : ∀ n : ZMod L → ℕ, (∀ x, (n x : ℝ) ≤ s + 1) → ∀ x, lev P t η b n x ≤ 2 * s + 2 * L + 3 := fun n hn x => by
    obtain ⟨y, hy⟩ := abs_lev_sub_le P t hη hb' n x
    linarith [(abs_le.mp hy).2, hn y]
  -- so the approximate solution is bounded
  have hZ : ∀ n : ZMod L → ℕ, (∀ x, (n x : ℝ) ≤ s + 1) → ∀ x, ‖Z P t η b j s n x‖ ≤ B := fun n hn x => by
    rw [norm_Z, hB, ← hμ]
    apply Real.exp_le_exp.mpr
    calc P.D * μ ^ 2 * (lev P t η b n x - 2 * s) ≤ 1 * μ ^ 2 * (5 * L) := by
          have h1 := hup n hn x
          have h3 : 0 ≤ P.D * μ ^ 2 := by positivity
          have h4 : P.D * μ ^ 2 ≤ 1 * μ ^ 2 := by gcongr; linarith
          calc _ ≤ P.D * μ ^ 2 * (5 * L) := by gcongr; linarith
            _ ≤ _ := by gcongr
      _ = 5 * |μ| * (|μ| * L) := by rw [← sq_abs]; ring
      _ ≤ 5 * M * M := by rw [hμL]; gcongr
      _ = _ := by ring
  -- induction over the contacts
  obtain ⟨main1, main2⟩ := induct P h2 (Z := Z P t η b j s) (A := lev P t η b) (N := s + 1) (K := 2 * s + 2 * L + 3) (K₀ := 2 * L + 1)
    (δ := B * (C₁ * |μ| ^ 3)) (w := c * |μ|) (G := B * (C₁ * |μ|)) (by positivity) hlow
    (fun n y x h1 h3 => by
      obtain ⟨e1, e2⟩ := step_other P t η b n h1 h3
      exact ⟨by unfold Z; rw [e1, e2], e2⟩)
    (fun n y h => by
      obtain ⟨⟨-, l1⟩, ⟨-, l2⟩, ⟨-, l3⟩, ⟨-, l4⟩⟩ := step_values P ht h2 hb h
      rw [l1, l2, l3, l4]
      exact ⟨by linear_combination (-(2 * η)) * h2D, by linear_combination (2 * η) * h2D⟩)
    (fun n y hn h => by
      obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = freq j L * Complex.I + ((2 * η * P.D * freq j L ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X : ℂ, X = Complex.exp ((P.D * freq j L ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
      obtain ⟨⟨z1, z2⟩, ⟨z3, z4⟩⟩ := Z_step P ht hb j s h hκ hX
      rw [← hμ] at hκ hX
      have hβ : |2 * η * P.D * μ ^ 2| ≤ μ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hD, abs_of_nonneg (sq_nonneg μ)]
        have : 2 * |η| * P.D ≤ 1 := by nlinarith [abs_nonneg η]
        nlinarith [sq_nonneg μ]
      obtain ⟨e1, e2⟩ := hloc μ _ hμ1 hβ κ X hκ hX
      have e3 := (hloc (-μ) (-(2 * η * P.D * μ ^ 2)) (by rwa [abs_neg]) (by rwa [abs_neg, neg_sq]) (-κ) X (by rw [hκ]; push_cast; ring) (by rw [hX, neg_sq])).1
      rw [abs_neg] at e3
      refine ⟨?_, ?_, ?_⟩
      · have e : ((1 - P.σ : ℝ) : ℂ) * Z P t η b j s (Function.update n y (n y + 1)) y + (P.σ : ℂ) * Z P t η b j s (Function.update n y (n y + 1)) (y + 1)
            - Z P t η b j s n y = Z P t η b j s n y *
              (((1 - P.σ : ℝ) : ℂ) * (X * Complex.exp (-(2 * P.D * κ))) + (P.σ : ℂ) * (X * Complex.exp κ) - 1) := by rw [z1, z2]; ring
        rw [e, norm_mul]
        exact mul_le_mul (hZ n hn y) e1 (norm_nonneg _) hB0.le
      · have e : (P.σ : ℂ) * Z P t η b j s (Function.update n y (n y + 1)) y + ((1 - P.σ : ℝ) : ℂ) * Z P t η b j s (Function.update n y (n y + 1)) (y + 1)
            - Z P t η b j s n (y + 1) = Z P t η b j s n (y + 1) *
              (((1 - P.σ : ℝ) : ℂ) * (X * Complex.exp (-(2 * P.D * -κ))) + (P.σ : ℂ) * (X * Complex.exp (-κ)) - 1) := by rw [z3, z4]; ring
        rw [e, norm_mul]
        exact mul_le_mul (hZ n hn (y + 1)) e3 (norm_nonneg _) hB0.le
      · have e : Z P t η b j s (Function.update n y (n y + 1)) y - Z P t η b j s (Function.update n y (n y + 1)) (y + 1) =
            Z P t η b j s n y * (X * Complex.exp (-(2 * P.D * κ)) - X * Complex.exp κ) := by rw [z1, z2]; ring
        rw [e, norm_mul]
        exact mul_le_mul (hZ n hn y) e2 (norm_nonneg _) hB0.le)
    hl hn1 (waveL j) (fun x => by
      -- at the beginning the approximate solution is close to the plane wave
      have hlev : |lev P t η b n x - 2 * s| ≤ 2 * L + 3 := by
        obtain ⟨y, hy⟩ := abs_lev_sub_le P t hη hb' n x
        have h1 := abs_le.mp hy
        have h3 := abs_le.mp (hn y)
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
      have h1 := near_one P hμL.le (abs_off_le P t n x) hlev
      have e : waveL j x - Z P t η b j s n x =
          -(waveL j x * (Complex.exp (((μ * off P t n x : ℝ) : ℂ) * Complex.I + ((P.D * μ ^ 2 * (lev P t η b n x - 2 * s) : ℝ) : ℂ)) - 1)) := by
        rw [Z, ← hμ]; ring
      rw [e, norm_neg, norm_mul, norm_waveL, one_mul]
      rw [← hc] at h1
      refine h1.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (hup n hn1 x)))))
  -- the bounds in terms of `L`
  have hW : c * |μ| + B * (C₁ * |μ| ^ 3) * (2 * s + 2 * L + 3 + (2 * L + 1)) ≤ C₂ / L := by
    calc _ ≤ c * |μ| + B * (C₁ * |μ| ^ 3) * ((|S| + 8) * L ^ 2) := by gcongr; nlinarith
      _ = _ := by rw [hμM, hC₂]; field_simp
  constructor
  · intro x
    -- at the end the approximate solution is close to the plane wave with the decay of the heat equation
    have hexp : -(4 * Real.pi ^ 2 * j ^ 2 * P.D * (2 * s / L ^ 2)) = -(2 * P.D * μ ^ 2 * s) := by rw [hμ, freq]; field_simp; ring
    have hlev : |lev P t η b 0 x| ≤ 2 * L + 3 := by
      obtain ⟨y, hy⟩ := abs_lev_sub_le P t hη hb' 0 x
      rw [Pi.zero_apply, Nat.cast_zero, mul_zero, sub_zero] at hy
      linarith
    have h1 := near_one P hμL.le (abs_off_le P t 0 x) hlev
    rw [← hc] at h1
    have e : Z P t η b j s 0 x - Real.exp (-(2 * P.D * μ ^ 2 * s)) * waveL j x = (Real.exp (-(2 * P.D * μ ^ 2 * s)) : ℂ) * waveL j x *
        (Complex.exp (((μ * off P t 0 x : ℝ) : ℂ) * Complex.I + ((P.D * μ ^ 2 * lev P t η b 0 x : ℝ) : ℂ)) - 1) := by
      have e' : Complex.exp (((μ * off P t 0 x : ℝ) : ℂ) * Complex.I + ((P.D * μ ^ 2 * (lev P t η b 0 x - 2 * s) : ℝ) : ℂ)) =
          (Real.exp (-(2 * P.D * μ ^ 2 * s)) : ℂ) * Complex.exp (((μ * off P t 0 x : ℝ) : ℂ) * Complex.I + ((P.D * μ ^ 2 * lev P t η b 0 x : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [Z, ← hμ, e']; ring
    have h3 : ‖Z P t η b j s 0 x - Real.exp (-(2 * P.D * μ ^ 2 * s)) * waveL j x‖ ≤ C₂ / L := by
      rw [e, norm_mul, norm_mul, norm_waveL, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ 1 * (c * |μ|) := by
            gcongr
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = c * M / L := by rw [hμM]; ring
        _ ≤ _ := by gcongr
    rw [hexp]
    calc _ ≤ ‖downL P l (waveL j) x - Z P t η b j s 0 x‖ + ‖Z P t η b j s 0 x - Real.exp (-(2 * P.D * μ ^ 2 * s)) * waveL j x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C₂ / L + C₂ / L := add_le_add ((main1 x).trans hW) h3
      _ = 2 * C₂ / L := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · -- every contact contributes `O(1/L²)`, and there are `O(L³)` contacts
    have hG : B * (C₁ * |μ|) + 2 * (c * |μ| + B * (C₁ * |μ| ^ 3) * (2 * s + 2 * L + 3 + (2 * L + 1))) ≤ C₃ / L := by
      calc _ ≤ B * (C₁ * |μ|) + 2 * (C₂ / L) := by gcongr
        _ = _ := by rw [hμM, hC₃]; ring
    have hG0 : 0 ≤ B * (C₁ * |μ|) + 2 * (c * |μ| + B * (C₁ * |μ| ^ 3) * (2 * s + 2 * L + 3 + (2 * L + 1))) := by positivity
    have hlen : (l.length : ℝ) ≤ (|S| + 1) * L ^ 3 := by
      rw [hl.length_eq, Nat.cast_sum]
      calc ∑ x, (n x : ℝ) ≤ ∑ _x : ZMod L, (|S| + 1) * L ^ 2 := Finset.sum_le_sum fun x _ => by nlinarith [hn1 x]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
    refine main2.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ ((|S| + 1) * L ^ 3) * (C₃ / L) ^ 2 := by gcongr
      _ = (|S| + 1) * C₃ ^ 2 * L := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end Osc.Loc
