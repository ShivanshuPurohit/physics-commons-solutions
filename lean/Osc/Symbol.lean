import Osc.Basic

/-! Plane waves under the random walk of the energy, and two facts of classical analysis (Riemann sums, Fourier coefficients of the heat equation).

The statements that other files use are in the namespace `Osc`, the auxiliary lemmas in `Osc.SymbolAux`.
A slot keeps the two coefficients of a plane wave bounded by one, and their difference bounded by `|ε|` (`SymbolAux.Small`); this uses `σ < 1/2`.
Mean `u` and half difference `± i y` of the coefficients follow a real recursion `SymbolAux.rot` that is the same in every slot, and `u - c ε y` with
`c = σ/(2(1-σ))` is multiplied by `1 - c ε²` up to `O(|ε|³)` (`SymbolAux.rot_step`). -/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-! ## Plane waves under one slot -/

namespace SymbolAux

omit [NeZero ℓ] in
theorem place_false (x : ZMod ℓ) : place (x, false) = (x.val : ℝ) / ℓ := by
  unfold place
  rw [if_neg Bool.false_ne_true, add_zero, mul_div_mul_left _ _ two_ne_zero]

omit [NeZero ℓ] in
theorem place_true (x : ZMod ℓ) : place (x, true) = ((x.val : ℝ) + 1 / 2) / ℓ := by
  unfold place
  rw [if_pos rfl, ← mul_div_mul_left ((x.val : ℝ) + 1 / 2) (ℓ : ℝ) two_ne_zero]
  ring_nf

omit [NeZero ℓ] in
theorem partner_even {k : ℕ} (hk : Even k) (x : ZMod ℓ) : partner k (x, false) = (x - 1, true) ∧ partner k (x, true) = (x + 1, false) := by
  have h1 := partner_second k (x - 1)
  have h2 := partner_first k x
  rw [first, second, if_pos hk, if_pos hk] at h1 h2
  exact ⟨by rwa [sub_add_cancel] at h1, h2⟩

omit [NeZero ℓ] in
theorem partner_odd {k : ℕ} (hk : ¬ Even k) (x : ZMod ℓ) : partner k (x, false) = (x, true) ∧ partner k (x, true) = (x, false) := by
  simpa [first, second, hk] using And.intro (partner_first k x) (partner_second k x)

omit [NeZero ℓ] in
/-- The partner of an even site is an odd site and conversely. -/
theorem partner_snd (k : ℕ) (a : Atom ℓ) : (partner k a).2 = !a.2 := by
  obtain ⟨x, t⟩ := a
  by_cases hk : Even k <;> cases t <;> simp [partner_even, partner_odd, hk]

/-- The sign of slot `k` in `sym`: `-1` for even `k` and `1` for odd `k`. -/
def slotSign (k : ℕ) : ℝ := if Even k then -1 else 1

theorem slotSign_succ (k : ℕ) : slotSign (k + 1) = -slotSign k := by
  unfold slotSign
  by_cases hk : Even k <;> simp [Nat.even_add_one, hk]

theorem abs_slotSign (k : ℕ) : |slotSign k| = 1 := by
  unfold slotSign
  by_cases hk : Even k <;> simp [hk]

/-- Going from `(x, false)` to `(x, true)` multiplies the plane wave by `exp (i ε)`. -/
theorem exp_place_true (j : ℤ) (x : ZMod ℓ) :
    Complex.exp (2 * Real.pi * Complex.I * j * (place (x, true) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * j * (place (x, false) : ℝ)) * Complex.exp ((Real.pi * j / ℓ : ℝ) * Complex.I) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [← Complex.exp_add, place_true, place_false]
  congr 1
  push_cast
  field_simp

/-- Going from `(x, true)` to `(x + 1, false)` multiplies the plane wave by `exp (i ε)`, also at the end of the ring. -/
theorem exp_place_add_one (j : ℤ) (x : ZMod ℓ) :
    Complex.exp (2 * Real.pi * Complex.I * j * (place (x + 1, false) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * j * (place (x, true) : ℝ)) * Complex.exp ((Real.pi * j / ℓ : ℝ) * Complex.I) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have h1 : (x + 1).val = (x.val + 1) % ℓ := by rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (x.val + 1) / ℓ = q := ⟨_, rfl⟩
  have h2 : ((x + 1).val : ℂ) = x.val + 1 - ℓ * q := by
    have h := Nat.mod_add_div (x.val + 1) ℓ
    rw [← h1, hq] at h
    have h' : (((x + 1).val + ℓ * q : ℕ) : ℂ) = ((x.val + 1 : ℕ) : ℂ) := by rw [h]
    push_cast at h'
    rw [← h']; ring
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int, place_true, place_false]
  refine ⟨-(j * q), ?_⟩
  push_cast
  rw [h2]
  field_simp
  ring

theorem eq_mul_exp_neg {A B : ℂ} {t : ℝ} (h : A = B * Complex.exp ((t : ℂ) * Complex.I)) : B = A * Complex.exp (-(t : ℂ) * Complex.I) := by
  rw [h, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Going to the partner multiplies the plane wave by `exp (i s ε)` on the even sites and by `exp (-i s ε)` on the odd ones, `s` the sign of the slot. -/
theorem exp_partner (j : ℤ) (k : ℕ) (x : Atom ℓ) :
    Complex.exp (2 * Real.pi * Complex.I * j * (place (partner k x) : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * j * (place x : ℝ)) *
        if x.2 then Complex.exp (-(slotSign k * (Real.pi * j / ℓ) : ℝ) * Complex.I)
        else Complex.exp ((slotSign k * (Real.pi * j / ℓ) : ℝ) * Complex.I) := by
  obtain ⟨x, t⟩ := x
  by_cases hk : Even k
  · have hs : slotSign k = -1 := if_pos hk
    cases t
    · have h := exp_place_add_one j (x - 1)
      rw [sub_add_cancel] at h
      simpa [partner_even hk, hs] using eq_mul_exp_neg h
    · simpa [partner_even hk, hs] using exp_place_add_one j x
  · have hs : slotSign k = 1 := if_neg hk
    cases t
    · simpa [partner_odd hk, hs] using exp_place_true j x
    · simpa [partner_odd hk, hs] using eq_mul_exp_neg (exp_place_true j x)

theorem sym_fst (ε : ℝ) (k : ℕ) (a : ℂ × ℂ) : (sym P ε k a).1 =
    ((1 - P.σ : ℝ) : ℂ) * a.1 + (P.σ : ℂ) * Complex.exp ((slotSign k * ε : ℝ) * Complex.I) * a.2 := rfl

theorem sym_snd (ε : ℝ) (k : ℕ) (a : ℂ × ℂ) : (sym P ε k a).2 =
    (P.σ : ℂ) * Complex.exp (-(slotSign k * ε : ℝ) * Complex.I) * a.1 + ((1 - P.σ : ℝ) : ℂ) * a.2 := rfl

end SymbolAux

open SymbolAux

/-- One step of the random walk maps a plane wave to a plane wave with the same wave number. The matrix `sym` acts on the two coefficients. -/
theorem Pop_wave (j : ℤ) (k : ℕ) (a : ℂ × ℂ) : Pop P k (wave j a : Obs ℓ) = wave j (sym P (Real.pi * j / ℓ) k a) := by
  funext x
  have h := exp_partner j k x
  have hp := partner_snd k x
  obtain ⟨x, t⟩ := x
  cases t
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at h hp
    simp only [Pop, wave, hp, h, sym_fst, Bool.false_eq_true, if_false, if_true]
    ring
  · simp only [if_true, Bool.not_true] at h hp
    simp only [Pop, wave, hp, h, sym_snd, Bool.false_eq_true, if_false, if_true]
    ring

/-- `k` steps of the random walk on plane waves. -/
theorem down_wave (j : ℤ) (k : ℕ) (a : ℂ × ℂ) : down P k (wave j a : Obs ℓ) = wave j (symDown P (Real.pi * j / ℓ) k a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [down, Pop_wave, ih, symDown]

/-! ## Bounds for the coefficients and for the gradients -/

namespace SymbolAux

theorem norm_exp_neg_mul_I (t : ℝ) : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
  have h := Complex.norm_exp_ofReal_mul_I (-t)
  rwa [Complex.ofReal_neg] at h

theorem norm_exp_mul_I_sub_one_le (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
  rwa [mul_comm Complex.I, Real.norm_eq_abs] at h

theorem norm_exp_neg_mul_I_sub_one_le (t : ℝ) : ‖Complex.exp (-(t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have h := norm_exp_mul_I_sub_one_le (-t)
  rwa [Complex.ofReal_neg, abs_neg] at h

/-- A plane wave has modulus one. -/
theorem norm_exp_wave (j : ℤ) (x : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * j * x)‖ = 1 := by
  have h := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * j * x)
  rw [← h]; congr 2; push_cast; ring

/-- The three bounds that every slot preserves. -/
def Small (ε : ℝ) (a : ℂ × ℂ) : Prop := ‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1 ∧ ‖a.1 - a.2‖ ≤ |ε|

theorem small_one (ε : ℝ) : Small ε (1, 1) := by simp [Small]

/-- One slot preserves the three bounds. -/
theorem small_sym {ε : ℝ} {a : ℂ × ℂ} (h : Small ε a) (k : ℕ) : Small ε (sym P ε k a) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hσ := P.σ_pos
  have hσ1 : 0 < 1 - P.σ := sub_pos.mpr P.σ_lt_one
  have hσ2 : 0 < 1 - 2 * P.σ := by have := P.σ_lt_half; linarith
  have n1 : ‖((1 - P.σ : ℝ) : ℂ)‖ = 1 - P.σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ1.le]
  have n2 : ‖(P.σ : ℂ)‖ = P.σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ.le]
  have n3 : ‖((1 - 2 * P.σ : ℝ) : ℂ)‖ = 1 - 2 * P.σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ2.le]
  have hs : |slotSign k * ε| = |ε| := by rw [abs_mul, abs_slotSign, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [sym_fst]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, n1, n2, Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  · rw [sym_snd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, n1, n2, norm_exp_neg_mul_I, mul_one]
    nlinarith
  · -- the difference of the coefficients is multiplied by `1 - 2σ ≥ 0`, and the two phase factors add at most `σ |ε|` each
    have e : (sym P ε k a).1 - (sym P ε k a).2 = ((1 - 2 * P.σ : ℝ) : ℂ) * (a.1 - a.2)
        + (P.σ : ℂ) * ((Complex.exp ((slotSign k * ε : ℝ) * Complex.I) - 1) * a.2)
        - (P.σ : ℂ) * ((Complex.exp (-(slotSign k * ε : ℝ) * Complex.I) - 1) * a.1) := by
      rw [sym_fst, sym_snd]; push_cast; ring
    have b : ∀ E z : ℂ, ‖E - 1‖ ≤ |slotSign k * ε| → ‖z‖ ≤ 1 → ‖(P.σ : ℂ) * ((E - 1) * z)‖ ≤ P.σ * |ε| := by
      intro E z hE hz
      rw [norm_mul, norm_mul, n2]
      gcongr
      calc _ ≤ |ε| * 1 := by gcongr; exact hE.trans hs.le
        _ = _ := mul_one _
    have b1 := b _ a.2 (norm_exp_mul_I_sub_one_le _) h2
    have b2 := b _ a.1 (norm_exp_neg_mul_I_sub_one_le _) h1
    have b3 : ‖((1 - 2 * P.σ : ℝ) : ℂ) * (a.1 - a.2)‖ ≤ (1 - 2 * P.σ) * |ε| := by rw [norm_mul, n3]; gcongr
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    linarith

theorem small_symDown {ε : ℝ} {a : ℂ × ℂ} (h : Small ε a) (k : ℕ) : Small ε (symDown P ε k a) := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih => exact ih (small_sym P h (k + 1))

/-- The values of a plane wave on the two atoms of a pair differ by the difference of the coefficients and by the phase `ε`. -/
theorem norm_wave_sub_le (j : ℤ) (k : ℕ) {a : ℂ × ℂ} (h : Small (Real.pi * j / ℓ) a) (x : Atom ℓ) :
    ‖(wave j a : Obs ℓ) x - (wave j a : Obs ℓ) (partner k x)‖ ≤ 2 * |Real.pi * j / ℓ| := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : |slotSign k * (Real.pi * j / ℓ)| = |Real.pi * j / ℓ| := by rw [abs_mul, abs_slotSign, one_mul]
  have key : ∀ A B E F : ℂ, ‖E‖ = 1 → ‖B‖ ≤ 1 → ‖A - B‖ ≤ |Real.pi * j / ℓ| → ‖F - 1‖ ≤ |slotSign k * (Real.pi * j / ℓ)| →
      ‖A * E - B * (E * F)‖ ≤ 2 * |Real.pi * j / ℓ| := by
    intro A B E F hE hB hAB hF
    have e : A * E - B * (E * F) = E * ((A - B) - B * (F - 1)) := by ring
    rw [e, norm_mul, hE, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have : ‖B * (F - 1)‖ ≤ 1 * |Real.pi * j / ℓ| := by rw [norm_mul]; gcongr; exact hF.trans hs.le
    linarith
  have he := exp_partner j k x
  have hp := partner_snd k x
  obtain ⟨x, t⟩ := x
  cases t
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at he hp
    simp only [wave, hp, he, Bool.false_eq_true, if_false, if_true]
    exact key _ _ _ _ (norm_exp_wave _ _) h2 h3 (norm_exp_mul_I_sub_one_le _)
  · simp only [if_true, Bool.not_true] at he hp
    simp only [wave, hp, he, Bool.false_eq_true, if_false, if_true]
    exact key _ _ _ _ (norm_exp_wave _ _) h1 (by rwa [norm_sub_rev]) (norm_exp_neg_mul_I_sub_one_le _)

/-- The squared gradient of a plane wave in one slot is of the order `ℓ ε²`. -/
theorem grad_wave_le (j : ℤ) (k : ℕ) {a : ℂ × ℂ} (h : Small (Real.pi * j / ℓ) a) :
    grad k (wave j a : Obs ℓ) ≤ ENNReal.ofReal (4 * ℓ * (Real.pi * j / ℓ) ^ 2) := by
  have h1 : ∀ x : ZMod ℓ, ‖(wave j a : Obs ℓ) (first k x) - (wave j a : Obs ℓ) (second k x)‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * (Real.pi * j / ℓ) ^ 2) := by
    intro x
    have h2 := norm_wave_sub_le j k h (first k x)
    rw [partner_first] at h2
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ (2 * |Real.pi * j / ℓ|) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, sq_abs]; norm_num
  unfold grad
  calc _ ≤ ∑ x : ZMod ℓ, ENNReal.ofReal (4 * (Real.pi * j / ℓ) ^ 2) := Finset.sum_le_sum fun x _ => h1 x
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring

end SymbolAux

/-- The coefficients stay bounded and close to each other, so the squared gradients of the plane wave are of the order `ε² = (π j/ℓ)²` in all slots. -/
theorem gradSum_wave_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ℓ : ℕ) (_ : NeZero ℓ) (j : ℤ) (K : ℕ),
    gradSum P K (wave j (1, 1) : Obs ℓ) ≤ ENNReal.ofReal (C * K * ℓ * (Real.pi * j / ℓ) ^ 2) := by
  refine ⟨4, by norm_num, fun ℓ _ j K => ?_⟩
  have main : ∀ (K : ℕ) (a : ℂ × ℂ), Small (Real.pi * j / ℓ) a →
      gradSum P K (wave j a : Obs ℓ) ≤ ENNReal.ofReal (4 * K * ℓ * (Real.pi * j / ℓ) ^ 2) := by
    intro K
    induction K with
    | zero => intro a _; simp [gradSum]
    | succ K ih =>
      intro a ha
      rw [gradSum, Pop_wave]
      calc _ ≤ ENNReal.ofReal (4 * ℓ * (Real.pi * j / ℓ) ^ 2) + ENNReal.ofReal (4 * K * ℓ * (Real.pi * j / ℓ) ^ 2) :=
              add_le_add (grad_wave_le j (K + 1) ha) (ih _ (small_sym P ha (K + 1)))
        _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; push_cast; ring
  exact main K _ (small_one _)

/-- The coefficients of the plane wave that starts with `(1, 1)` stay bounded by one. -/
theorem symDown_norm_le (ε : ℝ) (K : ℕ) : ‖(symDown P ε K (1, 1)).1‖ ≤ 1 ∧ ‖(symDown P ε K (1, 1)).2‖ ≤ 1 :=
  ⟨(small_symDown P (small_one ε) K).1, (small_symDown P (small_one ε) K).2.1⟩

omit [NeZero ℓ] in
/-- A plane wave whose coefficients have norm at most one is bounded by one. -/
theorem norm_wave_le (j : ℤ) (a : ℂ × ℂ) (h1 : ‖a.1‖ ≤ 1) (h2 : ‖a.2‖ ≤ 1) (x : Atom ℓ) : ‖(wave j a : Obs ℓ) x‖ ≤ 1 := by
  rw [wave, norm_mul, norm_exp_wave, mul_one]
  split_ifs <;> assumption

/-! ## The limit of long waves -/

namespace SymbolAux

/-- The real recursion behind `symDown`: `p.1` is the mean of the two coefficients and `± i p.2` half of their difference. -/
def rot (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - P.σ * (1 - Real.cos ε)) * p.1 - P.σ * Real.sin ε * p.2,
   P.σ * Real.sin ε * p.1 - (1 - P.σ - P.σ * Real.cos ε) * p.2)

theorem slotSign_sq (k : ℕ) : slotSign k ^ 2 = 1 := by
  rw [← sq_abs, abs_slotSign, one_pow]

theorem exp_slotSign (ε : ℝ) (k : ℕ) :
    Complex.exp ((slotSign k * ε : ℝ) * Complex.I) = Real.cos ε + slotSign k * Real.sin ε * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold slotSign
  by_cases hk : Even k <;> simp [hk]

theorem exp_neg_slotSign (ε : ℝ) (k : ℕ) :
    Complex.exp (-(slotSign k * ε : ℝ) * Complex.I) = Real.cos ε - slotSign k * Real.sin ε * Complex.I := by
  have h := exp_slotSign (-ε) k
  rw [Real.cos_neg, Real.sin_neg, mul_neg, Complex.ofReal_neg] at h
  rw [h]; push_cast; ring

/-- On coefficients of the form `u ∓ i s y`, with the sign `s` of the slot, `sym` acts as the real recursion `rot` on `(u, y)`. -/
theorem sym_rot (ε : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    sym P ε (k + 1) ((p.1 : ℂ) - slotSign (k + 1) * p.2 * Complex.I, (p.1 : ℂ) + slotSign (k + 1) * p.2 * Complex.I) =
      (((rot P ε p).1 : ℂ) - slotSign k * (rot P ε p).2 * Complex.I, ((rot P ε p).1 : ℂ) + slotSign k * (rot P ε p).2 * Complex.I) := by
  have hs : ((slotSign (k + 1) : ℝ) : ℂ) ^ 2 = 1 := by rw [← Complex.ofReal_pow, slotSign_sq, Complex.ofReal_one]
  have hk : ((slotSign k : ℝ) : ℂ) = -((slotSign (k + 1) : ℝ) : ℂ) := by rw [slotSign_succ]; push_cast; ring
  have hI := Complex.I_sq
  refine Prod.ext ?_ ?_
  · rw [sym_fst, exp_slotSign, hk]
    simp only [rot]
    push_cast
    linear_combination ((P.σ : ℂ) * Complex.sin ε * p.2 * (slotSign (k + 1) : ℂ) ^ 2) * hI - ((P.σ : ℂ) * Complex.sin ε * p.2) * hs
  · rw [sym_snd, exp_neg_slotSign, hk]
    simp only [rot]
    push_cast
    linear_combination ((P.σ : ℂ) * Complex.sin ε * p.2 * (slotSign (k + 1) : ℂ) ^ 2) * hI - ((P.σ : ℂ) * Complex.sin ε * p.2) * hs

theorem symDown_rot (ε : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    symDown P ε k ((p.1 : ℂ) - slotSign k * p.2 * Complex.I, (p.1 : ℂ) + slotSign k * p.2 * Complex.I) =
      ((((rot P ε)^[k] p).1 : ℂ) + ((rot P ε)^[k] p).2 * Complex.I, (((rot P ε)^[k] p).1 : ℂ) - ((rot P ε)^[k] p).2 * Complex.I) := by
  induction k generalizing p with
  | zero =>
    have h0 : slotSign 0 = -1 := by simp [slotSign]
    simp only [symDown, h0, Function.iterate_zero, id]
    refine Prod.ext ?_ ?_ <;> push_cast <;> ring
  | succ k ih => rw [symDown, sym_rot, ih, Function.iterate_succ_apply]

theorem symDown_one (ε : ℝ) (k : ℕ) : symDown P ε k (1, 1) =
    ((((rot P ε)^[k] (1, 0)).1 : ℂ) + ((rot P ε)^[k] (1, 0)).2 * Complex.I,
      (((rot P ε)^[k] (1, 0)).1 : ℂ) - ((rot P ε)^[k] (1, 0)).2 * Complex.I) := by
  rw [← symDown_rot]; simp

theorem abs_rot_fst_le (ε : ℝ) (k : ℕ) : |((rot P ε)^[k] (1, 0)).1| ≤ 1 := by
  have h := (symDown_norm_le P ε k).1
  rw [symDown_one] at h
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans h)
  simp

theorem abs_rot_snd_le (ε : ℝ) (k : ℕ) : |((rot P ε)^[k] (1, 0)).2| ≤ |ε| / 2 := by
  have h := (small_symDown P (small_one ε) k).2.2
  rw [symDown_one] at h
  have e : ∀ u y : ℝ, ((u : ℂ) + y * Complex.I) - ((u : ℂ) - y * Complex.I) = ((2 * y : ℝ) : ℂ) * Complex.I := by
    intro u y; push_cast; ring
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two] at h
  linarith

theorem abs_mul_mul_le {x k r δ : ℝ} (hx : |x| ≤ 1) (hk : 0 ≤ k) (hr : |r| ≤ δ) : |x * (k * r)| ≤ k * δ := by
  rw [abs_mul, abs_mul, abs_of_nonneg hk]
  calc _ ≤ 1 * (k * δ) := by gcongr
    _ = _ := one_mul _

/-- One step of the recursion multiplies `u - c ε y` by `1 - c ε²` up to an error of third order. -/
theorem rot_step {ε : ℝ} (hε : |ε| ≤ 1) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hc' : 2 * c * (1 - P.σ) = P.σ) (p : ℝ × ℝ)
    (hu : |p.1| ≤ 1) (hy : |p.2| ≤ 1) :
    |((rot P ε p).1 - c * ε * (rot P ε p).2) - (1 - c * ε ^ 2) * (p.1 - c * ε * p.2)| ≤ 2 * |ε| ^ 3 := by
  have hσ := P.σ_pos
  have hσ1 := P.σ_lt_half
  have h0 := abs_nonneg ε
  -- the remainders of cosine and sine
  obtain ⟨r₁, hr₁⟩ : ∃ r, Real.cos ε = 1 - ε ^ 2 / 2 + r := ⟨Real.cos ε - (1 - ε ^ 2 / 2), by ring⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, Real.sin ε = ε + r := ⟨Real.sin ε - ε, by ring⟩
  have p4 : |ε| ^ 4 ≤ |ε| ^ 3 := pow_le_pow_of_le_one h0 hε (by norm_num)
  have p5 : |ε| ^ 5 ≤ |ε| ^ 3 := pow_le_pow_of_le_one h0 hε (by norm_num)
  have p3 : 0 ≤ |ε| ^ 3 := by positivity
  have b1 : |r₁| ≤ |ε| ^ 3 := by
    have h := Real.cos_bound hε
    rw [hr₁, add_sub_cancel_left] at h
    linarith
  have b2 : |r₂| ≤ |ε| ^ 3 := by
    have h := Real.sin_bound hε
    rw [hr₂] at h
    have e : r₂ = (ε + r₂ - (ε - ε ^ 3 / 6)) + (-(ε ^ 3 / 6)) := by ring
    have h6 : |(-(ε ^ 3 / 6))| = |ε| ^ 3 / 6 := by rw [abs_neg, abs_div, abs_pow]; norm_num
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [h6]; linarith
  have b3 : |ε * r₁| ≤ |ε| ^ 3 := by
    rw [abs_mul]
    calc _ ≤ 1 * |ε| ^ 3 := by gcongr
      _ = _ := one_mul _
  have b4 : |ε * r₂| ≤ |ε| ^ 3 := by
    rw [abs_mul]
    calc _ ≤ 1 * |ε| ^ 3 := by gcongr
      _ = _ := one_mul _
  have b5 : |ε ^ 3| ≤ |ε| ^ 3 := (abs_pow ε 3).le
  have hcσ : 0 ≤ c * P.σ := by positivity
  have t1 := abs_le.mp (abs_mul_mul_le hu hσ.le b1)
  have t2 := abs_le.mp (abs_mul_mul_le hu hcσ b4)
  have t3 := abs_le.mp (abs_mul_mul_le hy hσ.le b2)
  have t4 := abs_le.mp (abs_mul_mul_le hy (by positivity : 0 ≤ c * P.σ / 2) b5)
  have t5 := abs_le.mp (abs_mul_mul_le hy hcσ b3)
  have t6 := abs_le.mp (abs_mul_mul_le hy (sq_nonneg c) b5)
  -- the terms up to second order cancel by the choice of `c`
  have e : ((rot P ε p).1 - c * ε * (rot P ε p).2) - (1 - c * ε ^ 2) * (p.1 - c * ε * p.2) =
      p.1 * (P.σ * r₁) - p.1 * (c * P.σ * (ε * r₂)) - p.2 * (P.σ * r₂) + p.2 * (c * P.σ / 2 * ε ^ 3)
        - p.2 * (c * P.σ * (ε * r₁)) - p.2 * (c ^ 2 * ε ^ 3) := by
    simp only [rot, hr₁, hr₂]
    linear_combination (p.1 * ε ^ 2 / 2 + p.2 * ε) * hc'
  have hA : (2 * P.σ + 5 / 2 * (c * P.σ) + c ^ 2) * |ε| ^ 3 ≤ 2 * |ε| ^ 3 := by
    gcongr
    nlinarith
  rw [e, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

/-- After `K` steps `u - c ε y` is `exp (-c ε² K)` up to `K` errors of third order. -/
theorem rot_iter {ε : ℝ} (hε : |ε| ≤ 1) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1 / 2) (hc' : 2 * c * (1 - P.σ) = P.σ) (K : ℕ) :
    |((rot P ε)^[K] (1, 0)).1 - c * ε * ((rot P ε)^[K] (1, 0)).2 - Real.exp (-(c * ε ^ 2 * K))| ≤ K * (3 * |ε| ^ 3) := by
  have hx : 0 ≤ c * ε ^ 2 := by positivity
  have hx1 : c * ε ^ 2 ≤ 1 := by
    have : ε ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg ε) hε
    nlinarith
  have p4 : |ε| ^ 4 ≤ |ε| ^ 3 := pow_le_pow_of_le_one (abs_nonneg ε) hε (by norm_num)
  have hquad : |Real.exp (-(c * ε ^ 2)) - 1 + c * ε ^ 2| ≤ |ε| ^ 3 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := -(c * ε ^ 2)) (by rwa [abs_neg, abs_of_nonneg hx])
    rw [sub_neg_eq_add] at h
    refine h.trans ?_
    have h4 : |ε| ^ 4 = ε ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    calc (-(c * ε ^ 2)) ^ 2 = c ^ 2 * |ε| ^ 4 := by rw [h4]; ring
      _ ≤ 1 * |ε| ^ 3 := by gcongr; nlinarith
      _ = _ := one_mul _
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    have hs := rot_step P hε hc hc1 hc' ((rot P ε)^[K] (1, 0)) (abs_rot_fst_le P ε K) ((abs_rot_snd_le P ε K).trans (by linarith))
    set q := (rot P ε)^[K] (1, 0) with hq
    set E := Real.exp (-(c * ε ^ 2 * K)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp : Real.exp (-(c * ε ^ 2 * (K + 1 : ℕ))) = E * Real.exp (-(c * ε ^ 2)) := by
      rw [hE, ← Real.exp_add]; congr 1; push_cast; ring
    -- error of the step, old error, and error of `1 - c ε²` against the exponential
    have e : (rot P ε q).1 - c * ε * (rot P ε q).2 - Real.exp (-(c * ε ^ 2 * (K + 1 : ℕ))) =
        (((rot P ε q).1 - c * ε * (rot P ε q).2) - (1 - c * ε ^ 2) * (q.1 - c * ε * q.2))
          + (1 - c * ε ^ 2) * (q.1 - c * ε * q.2 - E)
          + (-(E * (Real.exp (-(c * ε ^ 2)) - 1 + c * ε ^ 2))) := by
      rw [hexp]; ring
    have h2 : |(1 - c * ε ^ 2) * (q.1 - c * ε * q.2 - E)| ≤ K * (3 * |ε| ^ 3) := by
      rw [abs_mul]
      have h1 : |1 - c * ε ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * |q.1 - c * ε * q.2 - E| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact ih
    have h3 : |(-(E * (Real.exp (-(c * ε ^ 2)) - 1 + c * ε ^ 2)))| ≤ |ε| ^ 3 := by
      rw [abs_neg, abs_mul, abs_of_pos hE0]
      calc _ ≤ 1 * |Real.exp (-(c * ε ^ 2)) - 1 + c * ε ^ 2| := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hquad
    rw [e]
    calc _ ≤ _ + _ + _ := abs_add_three _ _ _
      _ ≤ 2 * |ε| ^ 3 + K * (3 * |ε| ^ 3) + |ε| ^ 3 := by gcongr
      _ = _ := by push_cast; ring

end SymbolAux

/-- Long waves decay as in the heat equation. After `K` slots both coefficients are `exp (-D ε² K)` with `D = σ/(2(1-σ))` (`Params.D_eq`),
up to an error of the order `|ε|`, which does not grow, and an error of the order `|ε|³` for every slot. -/
theorem symDown_limit : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 → ∀ K : ℕ,
    ‖(symDown P ε K (1, 1)).1 - Real.exp (-(P.σ / (2 * (1 - P.σ)) * ε ^ 2 * K))‖ ≤ C * (|ε| + K * |ε| ^ 3) ∧
    ‖(symDown P ε K (1, 1)).2 - Real.exp (-(P.σ / (2 * (1 - P.σ)) * ε ^ 2 * K))‖ ≤ C * (|ε| + K * |ε| ^ 3) := by
  have hσ := P.σ_pos
  have hσ1 := P.σ_lt_half
  have hσ' : 0 < 1 - P.σ := sub_pos.mpr P.σ_lt_one
  obtain ⟨c, hc0⟩ : ∃ c, c = P.σ / (2 * (1 - P.σ)) := ⟨_, rfl⟩
  have hc : 0 ≤ c := by rw [hc0]; positivity
  have hc1 : c ≤ 1 / 2 := by rw [hc0, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc' : 2 * c * (1 - P.σ) = P.σ := by rw [hc0]; field_simp
  rw [← hc0]
  refine ⟨3, by norm_num, fun ε hε K => ?_⟩
  have h0 := abs_nonneg ε
  have hz := rot_iter P hε hc hc1 hc' K
  have hy := abs_rot_snd_le P ε K
  rw [symDown_one]
  set q := (rot P ε)^[K] (1, 0) with hq
  set E := Real.exp (-(c * ε ^ 2 * K)) with hE
  have hu : |q.1 - E| + |q.2| ≤ 3 * (|ε| + K * |ε| ^ 3) := by
    have h1 : |q.1 - E| ≤ K * (3 * |ε| ^ 3) + 1 * |q.2| := by
      have e : q.1 - E = (q.1 - c * ε * q.2 - E) + c * ε * q.2 := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add hz ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      gcongr
      nlinarith
    linarith
  constructor
  · have e : ((q.1 : ℂ) + q.2 * Complex.I) - (E : ℂ) = ((q.1 - E : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I := by push_cast; ring
    show ‖((q.1 : ℂ) + q.2 * Complex.I) - (E : ℂ)‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans (le_trans (le_of_eq ?_) hu)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  · have e : ((q.1 : ℂ) - q.2 * Complex.I) - (E : ℂ) = ((q.1 - E : ℝ) : ℂ) - (q.2 : ℂ) * Complex.I := by push_cast; ring
    show ‖((q.1 : ℂ) - q.2 * Complex.I) - (E : ℂ)‖ ≤ _
    rw [e]
    refine (norm_sub_le _ _).trans (le_trans (le_of_eq ?_) hu)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

/-! ## Riemann sums -/

namespace SymbolAux

/-- A sum over the ring `ZMod ℓ` as a sum over `0, …, ℓ - 1`. -/
theorem sum_zmod_val (G : ℕ → ℂ) : ∑ x : ZMod ℓ, G x.val = ∑ i ∈ Finset.range ℓ, G i := by
  refine Finset.sum_nbij ZMod.val (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun x _ y _ h => ZMod.val_injective ℓ h) (fun i hi => ?_) (fun _ _ => rfl)
  have hi' : i < ℓ := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  exact ⟨(i : ZMod ℓ), Finset.mem_coe.mpr (Finset.mem_univ _), ZMod.val_natCast_of_lt hi'⟩

/-- Riemann sums with one point in every cell `[x/ℓ, (x+1)/ℓ]`. -/
theorem riemann_cells (f : ℝ → ℂ) (hf : Continuous f) (η : ℝ) (hη : 0 < η) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ, ∀ p : ZMod ℓ → ℝ,
      (∀ x : ZMod ℓ, (x.val : ℝ) / ℓ ≤ p x ∧ p x ≤ ((x.val : ℝ) + 1) / ℓ) →
      ‖(ℓ : ℂ)⁻¹ * ∑ x : ZMod ℓ, f (p x) - ∫ x in (0 : ℝ)..1, f x‖ ≤ η := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff_le.mp huc η hη
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨ℓ₀, fun ℓ hℓ _ p hp => ?_⟩
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  have hℓδ : 1 / (ℓ : ℝ) ≤ δ := by
    have h1 : 1 / δ < ℓ := hℓ₀.trans_le (Nat.cast_le.mpr hℓ)
    rw [div_le_iff₀ hℓpos]
    rw [div_lt_iff₀ hδ] at h1
    linarith
  -- the integral is the sum over the cells
  have hint : ∫ x in (0 : ℝ)..1, f x = ∑ x : ZMod ℓ, ∫ t in ((x.val : ℝ) / ℓ)..(((x.val : ℝ) + 1) / ℓ), f t := by
    rw [sum_zmod_val (fun i => ∫ t in ((i : ℝ) / ℓ)..(((i : ℝ) + 1) / ℓ), f t)]
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := fun i : ℕ => (i : ℝ) / ℓ) (n := ℓ)
      (fun k _ => hf.intervalIntegrable _ _)
    simp only [Nat.cast_zero, zero_div, div_self hℓpos.ne', Nat.cast_add, Nat.cast_one] at h
    exact h.symm
  -- in each cell `f` varies by at most `η`
  have hterm : ∀ x : ZMod ℓ, ‖(ℓ : ℂ)⁻¹ * f (p x) - ∫ t in ((x.val : ℝ) / ℓ)..(((x.val : ℝ) + 1) / ℓ), f t‖ ≤ η * (1 / ℓ) := by
    intro x
    have hlen : ((x.val : ℝ) + 1) / ℓ - (x.val : ℝ) / ℓ = 1 / ℓ := by ring
    have hle : (x.val : ℝ) / ℓ ≤ ((x.val : ℝ) + 1) / ℓ := by gcongr; linarith
    have hc : (ℓ : ℂ)⁻¹ * f (p x) = ∫ _ in ((x.val : ℝ) / ℓ)..(((x.val : ℝ) + 1) / ℓ), f (p x) := by
      rw [intervalIntegral.integral_const, hlen, Complex.real_smul]; push_cast; rw [one_div]
    have hval : (x.val : ℝ) + 1 ≤ ℓ := by exact_mod_cast ZMod.val_lt x
    have h0 : 0 ≤ (x.val : ℝ) / ℓ := by positivity
    have h1 : ((x.val : ℝ) + 1) / ℓ ≤ 1 := by rw [div_le_one hℓpos]; exact hval
    rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun t ht => ?_).trans (le_of_eq ?_)
    · rw [Set.uIoc_of_le hle] at ht
      obtain ⟨hp1, hp2⟩ := hp x
      rw [← dist_eq_norm]
      refine hfδ (p x) ⟨h0.trans hp1, hp2.trans h1⟩ t ⟨h0.trans ht.1.le, ht.2.trans h1⟩ ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [hlen, abs_of_pos (by positivity)]
  rw [hint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ x : ZMod ℓ, η * (1 / ℓ) := norm_sum_le_of_le _ fun x _ => hterm x
    _ = η := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp

end SymbolAux

/-- Riemann sums over the even sites converge to the integral. -/
theorem riemann_even (f : ℝ → ℂ) (hf : Continuous f) : ∀ η : ℝ, 0 < η → ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ,
    ‖(ℓ : ℂ)⁻¹ * ∑ x : ZMod ℓ, f (place (x, false)) - ∫ x in (0 : ℝ)..1, f x‖ ≤ η := by
  intro η hη
  obtain ⟨ℓ₀, h⟩ := riemann_cells f hf η hη
  refine ⟨ℓ₀, fun ℓ hℓ hN => h ℓ hℓ hN (fun x => place (x, false)) fun x => ?_⟩
  simp only [place_false]
  refine ⟨le_rfl, ?_⟩
  gcongr
  linarith

/-- Riemann sums over the odd sites converge to the integral. -/
theorem riemann_odd (f : ℝ → ℂ) (hf : Continuous f) : ∀ η : ℝ, 0 < η → ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ,
    ‖(ℓ : ℂ)⁻¹ * ∑ x : ZMod ℓ, f (place (x, true)) - ∫ x in (0 : ℝ)..1, f x‖ ≤ η := by
  intro η hη
  obtain ⟨ℓ₀, h⟩ := riemann_cells f hf η hη
  refine ⟨ℓ₀, fun ℓ hℓ hN => h ℓ hℓ hN (fun x => place (x, true)) fun x => ?_⟩
  simp only [place_true]
  constructor <;> gcongr
  · linarith
  · norm_num

/-! ## Fourier coefficients of the heat equation -/

namespace SymbolAux

theorem hasDerivAt_wave (j : ℤ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * j * x))
      (2 * Real.pi * Complex.I * j * Complex.exp (2 * Real.pi * Complex.I * j * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * j * (x : ℂ)) (2 * Real.pi * Complex.I * j) x := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I * j : ℂ)
    simpa using h
  have h2 := h1.cexp
  rwa [mul_comm (Complex.exp _)] at h2

theorem wave_one (j : ℤ) : Complex.exp (2 * Real.pi * Complex.I * j * (1 : ℝ)) = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I j
  rw [← h]; congr 1; push_cast; ring

/-- Two integrations by parts on the circle. -/
theorem integral_second_deriv {g g' g'' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hg'' : Continuous g'') (hper : ∀ x, g (x + 1) = g x) (j : ℤ) :
    ∫ x in (0 : ℝ)..1, (g'' x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) =
      -(4 * Real.pi ^ 2 * j ^ 2 : ℝ) * ∫ x in (0 : ℝ)..1, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have ce : Continuous fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * j * x) := by fun_prop
  have hper' : g' 1 = g' 0 := by
    have h1 : HasDerivAt (fun x => g (x + 1)) (g' (0 + 1)) 0 := (hg (0 + 1)).comp_add_const 0 1
    have h2 : (fun x => g (x + 1)) = g := funext hper
    rw [h2, zero_add] at h1
    exact h1.unique (hg 0)
  have hper0 : g 1 = g 0 := by have := hper 0; rwa [zero_add] at this
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (g' x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)
      - (g x : ℂ) * (2 * Real.pi * Complex.I * j * Complex.exp (2 * Real.pi * Complex.I * j * x)))
      ((g'' x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)
        + (4 * Real.pi ^ 2 * j ^ 2 : ℝ) * ((g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x))) x := by
    intro x
    have h1 := (hg' x).ofReal_comp.mul (hasDerivAt_wave j x)
    have h2 := (hg x).ofReal_comp.mul ((hasDerivAt_wave j x).const_mul (2 * Real.pi * Complex.I * j : ℂ))
    refine (h1.sub h2).congr_deriv ?_
    push_cast
    linear_combination (-(4 * (Real.pi : ℂ) ^ 2 * j ^ 2 * g x * Complex.exp (2 * Real.pi * Complex.I * j * x))) * Complex.I_sq
  have hint1 : Continuous fun x : ℝ => (g'' x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) := by fun_prop
  have hint2 : Continuous fun x : ℝ => (4 * Real.pi ^ 2 * j ^ 2 : ℝ) * ((g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)) := by
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => hd x)
    ((hint1.add hint2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hint1.intervalIntegrable _ _) (hint2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at h
  have hz : Complex.exp (2 * Real.pi * Complex.I * j * (0 : ℝ)) = 1 := by simp
  rw [wave_one, hz, hper', hper0, sub_self] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

/-- The Fourier coefficients solve a linear differential equation for `s > 0`. -/
theorem hasDerivAt_heat_coeff {D : ℝ} {T : ℝ → ℝ → ℝ} (h : HeatSolution D T) (j : ℤ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun r => ∫ x in (0 : ℝ)..1, (T r x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x))
      (-(4 * Real.pi ^ 2 * j ^ 2 * D : ℝ) * ∫ x in (0 : ℝ)..1, (T s x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)) s := by
  obtain ⟨T', T'', hT, hcont⟩ := h.eqn
  have cT : ∀ r, 0 < r → Continuous (T r) := fun r hr =>
    continuous_iff_continuousAt.mpr fun x => (hT r hr x).1.continuousAt
  have cT'' : ∀ r, 0 < r → Continuous (T'' r) := fun r hr =>
    hcont.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨hr, Set.mem_univ _⟩
  have ce : Continuous fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * j * x) := by fun_prop
  -- `T''` is bounded near the time `s`, so the derivative may be taken under the integral
  have hsub : Set.Icc (s / 2) (2 * s) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Set.Ioi 0 ×ˢ Set.univ := by
    rintro ⟨r, x⟩ ⟨hr, _⟩
    exact ⟨lt_of_lt_of_le (by linarith) hr.1, Set.mem_univ _⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hcont.mono hsub)
  have hnhds : Set.Icc (s / 2) (2 * s) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have main := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 1)
    (F := fun r (x : ℝ) => (T r x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x))
    (F' := fun r (x : ℝ) => ((D * T'' r x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x))
    (x₀ := s) (s := Set.Icc (s / 2) (2 * s)) (bound := fun _ => |D| * B) hnhds
    (by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      have := cT r hr
      exact (by fun_prop : Continuous fun x : ℝ => (T r x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)).aestronglyMeasurable)
    (by
      have := cT s hs
      exact (by fun_prop : Continuous fun x : ℝ => (T s x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)).intervalIntegrable _ _)
    (by
      have := cT'' s hs
      exact (by fun_prop : Continuous fun x : ℝ => ((D * T'' s x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x hx r hr => by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have h1 := hB (r, x) ⟨hr, hx.1.le, hx.2⟩
      rw [norm_mul, norm_exp_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      gcongr
      exact h1)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ r hr => by
      have hr0 : 0 < r := lt_of_lt_of_le (by linarith) hr.1
      exact ((hT r hr0 x).2.2.ofReal_comp).mul_const _)).2
  refine main.congr_deriv ?_
  have e : ∀ x : ℝ, ((D * T'' s x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) =
      (D : ℂ) * ((T'' s x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x)) := by
    intro x; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul,
    integral_second_deriv (fun x => (hT s hs x).1) (fun x => (hT s hs x).2.1) (cT'' s hs) (h.periodic s) j]
  push_cast
  ring

end SymbolAux

/-- Fourier coefficients of a classical solution of the heat equation. The coefficient with wave number `j` decays with the rate `4 π² j² D`. -/
theorem heat_coeff {D : ℝ} {T : ℝ → ℝ → ℝ} (h : HeatSolution D T) (j : ℤ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..1, (T s x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) =
      Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * D * s)) * ∫ x in (0 : ℝ)..1, (T 0 x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun r => ∫ x in (0 : ℝ)..1, (T r x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 4 * Real.pi ^ 2 * j ^ 2 * D := ⟨_, rfl⟩
  have hder : ∀ r, 0 < r → HasDerivAt F (-(κ : ℂ) * F r) r := by
    intro r hr
    have := hasDerivAt_heat_coeff h j r hr
    rw [← hκ] at this
    rw [hF]
    exact this
  -- continuity up to `s = 0`
  have hcF : ContinuousOn F (Set.Ici 0) := by
    have hc : Continuous fun z : ℝ × ℝ => T (max z.1 0) z.2 :=
      h.cont.comp_continuous (f := fun z : ℝ × ℝ => (max z.1 0, z.2)) (by fun_prop)
        fun z => ⟨Set.mem_Ici.mpr (le_max_right _ _), Set.mem_univ _⟩
    have hG : Continuous fun r => ∫ x in (0 : ℝ)..1, (T (max r 0) x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j * x) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact (Complex.continuous_ofReal.comp hc).mul
        (by fun_prop : Continuous fun z : ℝ × ℝ => Complex.exp (2 * Real.pi * Complex.I * j * z.2))
    refine hG.continuousOn.congr fun r hr => ?_
    rw [hF]
    simp only [max_eq_left (Set.mem_Ici.mp hr)]
  -- the function `exp (κ r) F r` is constant
  have hcg : ContinuousOn (fun r => (Real.exp (κ * r) : ℂ) * F r) (Set.Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hcF
  have hdg : ∀ r, 0 < r → HasDerivAt (fun r => (Real.exp (κ * r) : ℂ) * F r) 0 r := by
    intro r hr
    have h1 : HasDerivAt (fun r => Real.exp (κ * r)) (Real.exp (κ * r) * κ) r := by
      have := ((hasDerivAt_id r).const_mul κ).exp
      simpa using this
    refine (h1.ofReal_comp.mul (hder r hr)).congr_deriv ?_
    push_cast; ring
  have hconst : ∀ r, 0 < r → r ≤ s → (Real.exp (κ * s) : ℂ) * F s = (Real.exp (κ * r) : ℂ) * F r := by
    intro r hr hrs
    refine constant_of_has_deriv_right_zero (f := fun r => (Real.exp (κ * r) : ℂ) * F r) (a := r) (b := s)
      (hcg.mono fun x hx => hr.le.trans hx.1) (fun x hx => (hdg x (hr.trans_le hx.1)).hasDerivWithinAt) s ⟨hrs, le_rfl⟩
  have key : (Real.exp (κ * s) : ℂ) * F s = F 0 := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have t1 : Tendsto (fun r => (Real.exp (κ * r) : ℂ) * F r) (𝓝[>] 0) (𝓝 ((Real.exp (κ * 0) : ℂ) * F 0)) :=
        ((hcg 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
      have t2 : Tendsto (fun r => (Real.exp (κ * r) : ℂ) * F r) (𝓝[>] 0) (𝓝 ((Real.exp (κ * s) : ℂ) * F s)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioc_mem_nhdsGT h0] with r hr
        exact hconst r hr.1 hr.2
      have := tendsto_nhds_unique t2 t1
      rw [this]; simp
  have hgoal : F s = (Real.exp (-(κ * s)) : ℂ) * F 0 := by
    rw [← key, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [hF, hκ] at hgoal
  exact hgoal

end Osc
