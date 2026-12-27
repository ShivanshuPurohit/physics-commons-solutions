import Osc.Basic
import Osc.Moments

/-!
# The actions when the digits are independent and uniform

In a pair with the actions `i` (first atom) and `j` (second atom) a contact with the digit `c` gives the new actions
`i' = ((1 + c) i + c j) / N` and `j' = ((N - 1 - c) i + (N - c) j) / N`. All coefficients are nonnegative. The averages over `c = 0, ..., N - 1` show:

* second moments that are bounded by those of an equilibrium state stay so (`SM_law`);
* the mean of a tested energy is transported by the random walk `Pop`, and its mean square grows at most by the squared differences `grad` (`var_law`).

The file also treats the initial law of the actions (`actions_SM`, `actions_var`) and the mean energy of an atom (`energy_sq_le`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-- Second moments bounded by those of the equilibrium with mean action `B`. -/
def SM (B : ℝ) (ν : Measure (Field ℓ)) : Prop := ∀ a b, ∫⁻ J, ‖J a‖ₑ * ‖J b‖ₑ ∂ν ≤ ENNReal.ofReal ((if a = b then 2 else 1) * B ^ 2)

/-! ### Auxiliary lemmas -/
namespace StepAux

/-! #### Averages over one digit -/

/-- Sum of the digits. -/
theorem sum_digit (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sum of the squares of the digits. -/
theorem sum_digit_sq (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The average over a digit of a polynomial of degree two. -/
theorem mean_poly {F : ℝ → ℝ} (p q r : ℝ) (hF : ∀ c, F c = p + q * c + r * c ^ 2) :
    (P.N : ℝ)⁻¹ * ∑ j : Fin P.N, F (j : ℕ) = p + q * ((P.N - 1) / 2) + r * ((P.N - 1) * (2 * P.N - 1) / 6) := by
  have hN := P.N_pos.ne'
  simp_rw [hF]
  rw [Fin.sum_univ_eq_sum_range (fun j => p + q * (j : ℝ) + r * (j : ℝ) ^ 2) P.N, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_digit, sum_digit_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-! #### Averages over all digit vectors -/

/-- The average of a function of one digit. -/
theorem mean_one (x : ZMod ℓ) (f : Fin P.N → ℝ) : ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, f (c x) = (P.N : ℝ)⁻¹ * ∑ j, f j := by
  have hN := P.N_pos.ne'
  -- a product of sums is the sum of the products over all vectors
  have h := Finset.prod_univ_sum (fun _ : ZMod ℓ => (Finset.univ : Finset (Fin P.N))) (fun z j => if z = x then f j else 1)
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ c : ZMod ℓ → Fin P.N, ∏ z, (if z = x then f (c z) else 1) = f (c x) := fun c => by simp
  simp_rw [h1] at h
  have h2 : ∀ z : ZMod ℓ, (∑ j : Fin P.N, if z = x then f j else 1) * (if z = x then (P.N : ℝ) else 1) = P.N * (if z = x then ∑ j, f j else 1) := by
    intro z; split_ifs <;> simp [mul_comm]
  have h3 := Finset.prod_congr rfl fun z (_ : z ∈ (Finset.univ : Finset (ZMod ℓ))) => h2 z
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h, Finset.prod_ite_eq', Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ, ZMod.card] at h3
  simp only [Finset.mem_univ, if_true] at h3
  field_simp
  linarith

/-- Two different digits are independent. -/
theorem mean_two {x y : ZMod ℓ} (hxy : x ≠ y) (f g : Fin P.N → ℝ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, f (c x) * g (c y) = ((P.N : ℝ)⁻¹ * ∑ j, f j) * ((P.N : ℝ)⁻¹ * ∑ j, g j) := by
  have hN := P.N_pos.ne'
  have h := Finset.prod_univ_sum (fun _ : ZMod ℓ => (Finset.univ : Finset (Fin P.N)))
    (fun z j => (if z = x then f j else 1) * (if z = y then g j else 1))
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ c : ZMod ℓ → Fin P.N, ∏ z, ((if z = x then f (c z) else 1) * (if z = y then g (c z) else 1)) = f (c x) * g (c y) :=
    fun c => by rw [Finset.prod_mul_distrib]; simp
  simp_rw [h1] at h
  have h2 : ∀ z : ZMod ℓ, (∑ j : Fin P.N, (if z = x then f j else 1) * (if z = y then g j else 1)) *
      ((if z = x then (P.N : ℝ) else 1) * (if z = y then (P.N : ℝ) else 1)) = P.N * ((if z = x then ∑ j, f j else 1) * (if z = y then ∑ j, g j else 1)) := by
    intro z
    by_cases hx : z = x
    · have hy : z ≠ y := fun hy => hxy (hx.symm.trans hy)
      simp [hx, hxy, mul_comm]
    · by_cases hy : z = y
      · simp [hy, hxy.symm, mul_comm]
      · simp [hx, hy]
  have h3 := Finset.prod_congr rfl fun z (_ : z ∈ (Finset.univ : Finset (ZMod ℓ))) => h2 z
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, h, Finset.prod_ite_eq', Finset.prod_ite_eq',
    Finset.prod_ite_eq', Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ, ZMod.card] at h3
  simp only [Finset.mem_univ, if_true] at h3
  field_simp
  linarith

/-- Mean square of `A + ∑ u x * d (c x)` for a function `d` of the digit with mean zero and mean square `v`. -/
theorem mean_sq (A : ℂ) (u : ZMod ℓ → ℂ) (d : Fin P.N → ℝ) (v : ℝ) (h1 : (P.N : ℝ)⁻¹ * ∑ j, d j = 0) (h2 : (P.N : ℝ)⁻¹ * ∑ j, d j * d j = v) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, ‖A + ∑ x, u x * (d (c x) : ℂ)‖ ^ 2 = ‖A‖ ^ 2 + v * ∑ x, ‖u x‖ ^ 2 := by
  have hK : ((P.N : ℝ) ^ ℓ) ≠ 0 := pow_ne_zero _ P.N_pos.ne'
  -- the average of the product of two values of `d`
  have hd : ∀ x y : ZMod ℓ, ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, d (c x) * d (c y) = if x = y then v else 0 := by
    intro x y
    split_ifs with hxy
    · rw [hxy, mean_one P y (fun j => d j * d j), h2]
    · rw [mean_two P hxy, h1, zero_mul]
  -- the same identity for real coefficients; it is used for the real and for the imaginary part
  have hreal : ∀ (α : ℝ) (β : ZMod ℓ → ℝ),
      ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, (α + ∑ x, β x * d (c x)) ^ 2 = α ^ 2 + v * ∑ x, β x ^ 2 := by
    intro α β
    have e1 : ∀ c : ZMod ℓ → Fin P.N, (α + ∑ x, β x * d (c x)) ^ 2 =
        α ^ 2 + ∑ x, 2 * α * β x * d (c x) + ∑ x, ∑ y, β x * β y * (d (c x) * d (c y)) := by
      intro c
      rw [add_sq, sq (∑ x, β x * d (c x)), Finset.sum_mul_sum, Finset.mul_sum]
      congr 1
      · exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have e2 : ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, ∑ x, 2 * α * β x * d (c x) = 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_eq_zero fun x _ => by rw [← Finset.mul_sum, mul_left_comm, mean_one P x d, h1, mul_zero]
    have e3 : ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, ∑ x, ∑ y, β x * β y * (d (c x) * d (c y)) = v * ∑ x, β x ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      have : ∀ y, ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, β x * β y * (d (c x) * d (c y)) = if x = y then v * β x ^ 2 else 0 := by
        intro y
        rw [← Finset.mul_sum, mul_left_comm, hd]
        split_ifs with hxy
        · rw [hxy]; ring
        · ring
      simp [this]
    simp_rw [e1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, e2, e3, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hK, add_zero]
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e : ∀ c : ZMod ℓ → Fin P.N, ‖A + ∑ x, u x * (d (c x) : ℂ)‖ ^ 2 =
      (A.re + ∑ x, (u x).re * d (c x)) ^ 2 + (A.im + ∑ x, (u x).im * d (c x)) ^ 2 := by
    intro c
    rw [hn, Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum]
    simp
  simp_rw [e]
  rw [Finset.sum_add_distrib, mul_add, hreal, hreal, hn A]
  simp_rw [hn]
  rw [Finset.sum_add_distrib]
  ring

/-! #### Averages with values in `[0, ∞]` -/

/-- The average of nonnegative real numbers does not depend on whether it is taken in `ℝ` or in `[0, ∞]`. -/
theorem mean_ofReal {F : (ZMod ℓ → Fin P.N) → ℝ} (hF : ∀ c, 0 ≤ F c) :
    ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c, ENNReal.ofReal (F c) = ENNReal.ofReal (((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c, F c) := by
  have hN' : (0 : ℝ) < (P.N : ℝ) ^ ℓ := pow_pos P.N_pos _
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hN'.le), ENNReal.ofReal_inv_of_pos hN', ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun c _ => hF c]

/-- The average of a constant. -/
theorem mean_const (a : ℝ≥0∞) : ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ _c : ZMod ℓ → Fin P.N, a = a := by
  have hN := P.hN
  have h0 : ((P.N : ℝ≥0∞) ^ ℓ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : P.N ≠ 0))
  have h1 : ((P.N : ℝ≥0∞) ^ ℓ) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
    ENNReal.inv_mul_cancel h0 h1, one_mul]

/-- The integral against `avg` is the average of the integrals. -/
theorem lintegral_avg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {g : (ZMod ℓ → Fin P.N) → α → β} (hg : ∀ c, Measurable (g c))
    (ν : Measure α) {f : β → ℝ≥0∞} (hf : Measurable f) : ∫⁻ w, f w ∂(avg P g ν) = ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c, ∫⁻ w, f (g c w) ∂ν := by
  unfold avg
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => lintegral_map hf (hg c)

/-! #### One slot as a linear map with nonnegative coefficients -/

/-- Coefficient of the old action of the first atom in the new action of the first atom (`s = false`) or of the second atom (`s = true`). -/
def lo (s : Bool) (c : ℝ) : ℝ := if s then (P.N - 1 - c) / P.N else (1 + c) / P.N
/-- Coefficient of the old action of the second atom in the new action of the first atom (`s = false`) or of the second atom (`s = true`). -/
def hi (s : Bool) (c : ℝ) : ℝ := if s then (P.N - c) / P.N else c / P.N

/-- A digit is at most `N - 1`. -/
theorem digit_le (c : Fin P.N) : ((c : ℕ) : ℝ) ≤ P.N - 1 := by
  have h : ((c : ℕ) : ℝ) + 1 ≤ P.N := by exact_mod_cast c.2
  linarith

theorem lo_nonneg (s : Bool) (c : Fin P.N) : 0 ≤ lo P s (c : ℕ) := by
  have h1 := digit_le P c
  have h2 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
  have h3 := P.N_pos
  unfold lo; split_ifs <;> exact div_nonneg (by linarith) h3.le

theorem hi_nonneg (s : Bool) (c : Fin P.N) : 0 ≤ hi P s (c : ℕ) := by
  have h1 := digit_le P c
  have h2 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
  have h3 := P.N_pos
  unfold hi; split_ifs <;> exact div_nonneg (by linarith) h3.le

omit [NeZero ℓ] in
/-- The new action of the atom `s` of the pair `x` in terms of the old actions of the pair. -/
theorem slotJ_pair (k : ℕ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) (x : ZMod ℓ) (s : Bool) :
    slotJ P k c J (pairEquiv k (x, s)) = lo P s (c x : ℕ) * J (first k x) + hi P s (c x : ℕ) * J (second k x) := by
  have hN := P.N_pos.ne'
  cases s
  · simp only [pairEquiv, Equiv.coe_fn_mk, slotJ, isFirst_first, pairOf_first, share, lo, hi, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  · simp only [pairEquiv, Equiv.coe_fn_mk, slotJ, not_isFirst_second, pairOf_second, share, lo, hi, if_true, if_false]
    field_simp
    ring

omit [NeZero ℓ] in
theorem measurable_slotJ (k : ℕ) (c : ZMod ℓ → Fin P.N) : Measurable (slotJ P k c : Field ℓ → Field ℓ) := by
  refine measurable_pi_lambda _ fun a => ?_
  unfold slotJ share
  split_ifs <;> fun_prop

/-! #### Second moments after one slot -/

omit [NeZero ℓ] in
/-- The second moments of nonnegative combinations of two actions. -/
theorem lintegral_comb {B : ℝ} {ν : Measure (Field ℓ)} (h : SM B ν) (a₁ a₂ b₁ b₂ : Atom ℓ) {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    ∫⁻ J, ‖α₁ * J a₁ + α₂ * J a₂‖ₑ * ‖β₁ * J b₁ + β₂ * J b₂‖ₑ ∂ν ≤ ENNReal.ofReal ((α₁ * β₁ * (if a₁ = b₁ then 2 else 1) +
      α₁ * β₂ * (if a₁ = b₂ then 2 else 1) + α₂ * β₁ * (if a₂ = b₁ then 2 else 1) + α₂ * β₂ * (if a₂ = b₂ then 2 else 1)) * B ^ 2) := by
  have hen : ∀ {α : ℝ}, 0 ≤ α → ∀ x : ℝ, ‖α * x‖ₑ = ENNReal.ofReal α * ‖x‖ₑ := fun hα x => by rw [enorm_mul, Real.enorm_of_nonneg hα]
  have he : ∀ a b : Atom ℓ, (0 : ℝ) ≤ if a = b then 2 else 1 := fun a b => by split_ifs <;> norm_num
  -- one of the four products
  have hone : ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → ∀ a b : Atom ℓ, ∫⁻ J, ENNReal.ofReal (α * β) * (‖J a‖ₑ * ‖J b‖ₑ) ∂ν ≤
      ENNReal.ofReal (α * β * (if a = b then 2 else 1) * B ^ 2) := by
    intro α β hα hβ a b
    rw [lintegral_const_mul _ (by fun_prop), mul_assoc (α * β), ENNReal.ofReal_mul (mul_nonneg hα hβ)]
    gcongr
    exact h a b
  have hpt : ∀ J : Field ℓ, ‖α₁ * J a₁ + α₂ * J a₂‖ₑ * ‖β₁ * J b₁ + β₂ * J b₂‖ₑ ≤
      ENNReal.ofReal (α₁ * β₁) * (‖J a₁‖ₑ * ‖J b₁‖ₑ) + ENNReal.ofReal (α₁ * β₂) * (‖J a₁‖ₑ * ‖J b₂‖ₑ) +
        ENNReal.ofReal (α₂ * β₁) * (‖J a₂‖ₑ * ‖J b₁‖ₑ) + ENNReal.ofReal (α₂ * β₂) * (‖J a₂‖ₑ * ‖J b₂‖ₑ) := by
    intro J
    refine (mul_le_mul' (enorm_add_le _ _) (enorm_add_le _ _)).trans (le_of_eq ?_)
    rw [hen hα₁, hen hα₂, hen hβ₁, hen hβ₂, ENNReal.ofReal_mul hα₁, ENNReal.ofReal_mul hα₁, ENNReal.ofReal_mul hα₂, ENNReal.ofReal_mul hα₂]
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop), add_mul, add_mul, add_mul]
  have p1 := mul_nonneg (mul_nonneg (mul_nonneg hα₁ hβ₁) (he a₁ b₁)) (sq_nonneg B)
  have p2 := mul_nonneg (mul_nonneg (mul_nonneg hα₁ hβ₂) (he a₁ b₂)) (sq_nonneg B)
  have p3 := mul_nonneg (mul_nonneg (mul_nonneg hα₂ hβ₁) (he a₂ b₁)) (sq_nonneg B)
  have p4 := mul_nonneg (mul_nonneg (mul_nonneg hα₂ hβ₂) (he a₂ b₂)) (sq_nonneg B)
  rw [ENNReal.ofReal_add (by positivity) p4, ENNReal.ofReal_add (by positivity) p3, ENNReal.ofReal_add p1 p2]
  gcongr
  exacts [hone hα₁ hβ₁ a₁ b₁, hone hα₁ hβ₂ a₁ b₂, hone hα₂ hβ₁ a₂ b₁, hone hα₂ hβ₂ a₂ b₂]

/-- The two coefficients have the sum 1 on average. -/
theorem mean_lo_add_hi (s : Bool) : (P.N : ℝ)⁻¹ * ∑ j : Fin P.N, (lo P s (j : ℕ) + hi P s (j : ℕ)) = 1 := by
  have hN := P.N_pos.ne'
  cases s
  · refine (mean_poly P (F := fun c => lo P false c + hi P false c) (1 / P.N) (2 / P.N) 0 fun c => ?_).trans ?_
    · simp only [lo, hi, Bool.false_eq_true, if_false]; field_simp; ring
    · field_simp; ring
  · refine (mean_poly P (F := fun c => lo P true c + hi P true c) ((2 * P.N - 1) / P.N) (-2 / P.N) 0 fun c => ?_).trans ?_
    · simp only [lo, hi, if_true]; field_simp; ring
    · field_simp; ring

/-- Second moment of the new actions of the atoms `s` and `t` of a pair, if the old ones have the second moments 2 (equal atoms) and 1 (different atoms). -/
def pairMoment (s t : Bool) (c : ℝ) : ℝ := lo P s c * lo P t c * 2 + lo P s c * hi P t c * 1 + hi P s c * lo P t c * 1 + hi P s c * hi P t c * 2

/-- On average these second moments have the old values. -/
theorem mean_pairMoment (s t : Bool) : (P.N : ℝ)⁻¹ * ∑ j : Fin P.N, pairMoment P s t (j : ℕ) = if s = t then 2 else 1 := by
  have hN := P.N_pos.ne'
  have hmix : ∀ c, pairMoment P false true c = (3 * P.N - 2) / P.N ^ 2 + (6 * P.N - 6) / P.N ^ 2 * c + -6 / P.N ^ 2 * c ^ 2 := by
    intro c; simp only [pairMoment, lo, hi, Bool.false_eq_true, if_true, if_false]; field_simp; ring
  have hmix' : ∀ c, pairMoment P true false c = (3 * P.N - 2) / P.N ^ 2 + (6 * P.N - 6) / P.N ^ 2 * c + -6 / P.N ^ 2 * c ^ 2 := by
    intro c; rw [← hmix c]; unfold pairMoment; ring
  cases s <;> cases t
  · refine (mean_poly P (F := pairMoment P false false) (2 / P.N ^ 2) (6 / P.N ^ 2) (6 / P.N ^ 2) fun c => ?_).trans ?_
    · simp only [pairMoment, lo, hi, Bool.false_eq_true, if_false]; field_simp; ring
    · simp only [if_true]; field_simp; ring
  · refine (mean_poly P _ _ _ hmix).trans ?_
    simp only [Bool.false_eq_true, if_false]; field_simp; ring
  · refine (mean_poly P _ _ _ hmix').trans ?_
    simp only [Bool.true_eq_false, if_false]; field_simp; ring
  · refine (mean_poly P (F := pairMoment P true true) ((6 * P.N ^ 2 - 6 * P.N + 2) / P.N ^ 2) ((6 - 12 * P.N) / P.N ^ 2) (6 / P.N ^ 2) fun c => ?_).trans ?_
    · simp only [pairMoment, lo, hi, if_true]; field_simp; ring
    · simp only [if_true]; field_simp; ring

/-- One slot preserves the bound of the second moments. -/
theorem SM_avg {B : ℝ} {ν : Measure (Field ℓ)} (h : SM B ν) (k : ℕ) : SM B (avg P (slotJ P k) ν) := by
  intro a b
  -- `a` is the atom `s` of the pair `x`, and `b` is the atom `t` of the pair `y`
  obtain ⟨⟨x, s⟩, rfl⟩ := (pairEquiv k).surjective a
  obtain ⟨⟨y, t⟩, rfl⟩ := (pairEquiv k).surjective b
  rw [lintegral_avg P (measurable_slotJ P k) ν (f := fun J : Field ℓ => ‖J (pairEquiv k (x, s))‖ₑ * ‖J (pairEquiv k (y, t))‖ₑ) (by fun_prop)]
  simp_rw [slotJ_pair]
  have hc : ∀ c : ZMod ℓ → Fin P.N, _ := fun c => lintegral_comb h (first k x) (second k x) (first k y) (second k y)
    (lo_nonneg P s (c x)) (hi_nonneg P s (c x)) (lo_nonneg P t (c y)) (hi_nonneg P t (c y))
  have n1 := first_ne_second k x y
  have n2 := (first_ne_second k y x).symm
  by_cases hxy : x = y
  · -- both atoms belong to the same pair, only one digit matters
    subst hxy
    calc _ ≤ ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, ENNReal.ofReal (pairMoment P s t (c x : ℕ) * B ^ 2) := by
          gcongr with c
          refine (hc c).trans (le_of_eq ?_)
          rw [if_neg n1, if_neg n2, if_pos rfl, if_pos rfl, pairMoment]
      _ = ENNReal.ofReal ((if s = t then 2 else 1) * B ^ 2) := by
          rw [mean_ofReal P fun c => mul_nonneg ?_ (sq_nonneg B), ← Finset.sum_mul, ← mul_assoc, mean_one P x (fun j => pairMoment P s t (j : ℕ)),
            mean_pairMoment]
          have h1 := lo_nonneg P s (c x); have h2 := hi_nonneg P s (c x); have h3 := lo_nonneg P t (c x); have h4 := hi_nonneg P t (c x)
          unfold pairMoment; positivity
      _ = _ := by simp
  · -- the atoms belong to different pairs, and the two digits are independent
    have n3 : first k x ≠ first k y := fun e => hxy (by simpa using congrArg (pairOf k) e)
    have n4 : second k x ≠ second k y := fun e => hxy (by simpa using congrArg (pairOf k) e)
    calc _ ≤ ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N,
          ENNReal.ofReal ((lo P s (c x : ℕ) + hi P s (c x : ℕ)) * (lo P t (c y : ℕ) + hi P t (c y : ℕ)) * B ^ 2) := by
          gcongr with c
          refine (hc c).trans (le_of_eq ?_)
          rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4]
          congr 1; ring
      _ = ENNReal.ofReal (1 * B ^ 2) := by
          rw [mean_ofReal P fun c => mul_nonneg ?_ (sq_nonneg B), ← Finset.sum_mul, ← mul_assoc,
            mean_two P hxy (fun j => lo P s (j : ℕ) + hi P s (j : ℕ)) (fun j => lo P t (j : ℕ) + hi P t (j : ℕ)), mean_lo_add_hi, mean_lo_add_hi, one_mul]
          exact mul_nonneg (add_nonneg (lo_nonneg P s _) (hi_nonneg P s _)) (add_nonneg (lo_nonneg P t _) (hi_nonneg P t _))
      _ = _ := by simp [hxy]

/-! #### Mean square of a tested energy after one slot -/

/-- Deviation of the new action of the first atom from its mean, for the digit `j` and a pair with the total action 1. -/
def fluct (j : Fin P.N) : ℝ := ((j : ℕ) - (P.N - 1) / 2) / P.N

/-- The deviation has mean zero. -/
theorem mean_fluct : (P.N : ℝ)⁻¹ * ∑ j, fluct P j = 0 := by
  have hN := P.N_pos.ne'
  refine (mean_poly P (F := fun c => (c - (P.N - 1) / 2) / P.N) (-(P.N - 1) / (2 * P.N)) (1 / P.N) 0 fun c => ?_).trans ?_ <;> field_simp <;> ring

/-- Variance of the deviation. -/
theorem mean_fluct_sq : (P.N : ℝ)⁻¹ * ∑ j, fluct P j * fluct P j = (P.N ^ 2 - 1) / (12 * P.N ^ 2) := by
  have hN := P.N_pos.ne'
  refine (mean_poly P (F := fun c => (c - (P.N - 1) / 2) / P.N * ((c - (P.N - 1) / 2) / P.N)) ((P.N - 1) ^ 2 / (4 * P.N ^ 2)) (-(P.N - 1) / P.N ^ 2)
    (1 / P.N ^ 2) fun c => ?_).trans ?_ <;> field_simp <;> ring

/-- The tested energy after a slot: transported test function plus deviations of the pairs. -/
theorem Q_slotJ (k : ℕ) (c : ZMod ℓ → Fin P.N) (f : Obs ℓ) (J : Field ℓ) : Q f (slotJ P k c J) =
    Q (Pop P k f) J + ∑ x, (f (first k x) - f (second k x)) * ((J (first k x) + J (second k x) : ℝ) : ℂ) * (fluct P (c x) : ℂ) := by
  have hN : (P.N : ℂ) ≠ 0 := by exact_mod_cast P.N_pos.ne'
  unfold Q
  rw [sum_pairs k, sum_pairs k (fun a => Pop P k f a * (J a : ℂ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [slotJ, isFirst_first, not_isFirst_second, pairOf_first, pairOf_second, share, Pop, partner_first, partner_second, fluct, Params.σ, if_true,
    if_false]
  push_cast
  field_simp
  ring

/-- **The average over the digits of a slot.** The mean is transported by `Pop`, and every pair contributes the variance of its digit. -/
theorem mean_sq_slot (k : ℕ) (f : Obs ℓ) (m : ℂ) (J : Field ℓ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, ‖Q f (slotJ P k c J) - m‖ ^ 2 = ‖Q (Pop P k f) J - m‖ ^ 2 +
      (P.N ^ 2 - 1) / (12 * P.N ^ 2) * ∑ x, ‖(f (first k x) - f (second k x)) * ((J (first k x) + J (second k x) : ℝ) : ℂ)‖ ^ 2 := by
  rw [← mean_sq P (Q (Pop P k f) J - m) (fun x => (f (first k x) - f (second k x)) * ((J (first k x) + J (second k x) : ℝ) : ℂ)) (fluct P) _
    (mean_fluct P) (mean_fluct_sq P)]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Q_slotJ, add_sub_right_comm]

theorem ofReal_norm_sq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `mean_sq_slot` with values in `[0, ∞]`; the variance of the digit is at most `1/12`. -/
theorem mean_enorm_slot (k : ℕ) (f : Obs ℓ) (m : ℂ) (J : Field ℓ) :
    ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, ‖Q f (slotJ P k c J) - m‖ₑ ^ 2 ≤ ‖Q (Pop P k f) J - m‖ₑ ^ 2 +
      ENNReal.ofReal (1 / 12) * ∑ x, ‖f (first k x) - f (second k x)‖ₑ ^ 2 * (‖J (first k x) + J (second k x)‖ₑ * ‖J (first k x) + J (second k x)‖ₑ) := by
  have hv : ((P.N : ℝ) ^ 2 - 1) / (12 * P.N ^ 2) ≤ 1 / 12 := by
    have := P.N_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  simp_rw [← ofReal_norm_sq]
  rw [mean_ofReal P fun _ => by positivity, mean_sq_slot]
  refine (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun _ _ => by positivity)) _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul, mul_pow, ENNReal.ofReal_mul (by positivity), Complex.norm_real, sq ‖J (first k x) + J (second k x)‖, ENNReal.ofReal_mul (norm_nonneg _),
    ofReal_norm]

theorem measurable_Q (f : Obs ℓ) (m : ℂ) : Measurable fun J : Field ℓ => ‖Q f J - m‖ₑ ^ 2 := by
  unfold Q
  fun_prop

/-- One slot: the mean square grows at most by the squared differences of the test function over the pairs. -/
theorem var_step {B : ℝ} {ν : Measure (Field ℓ)} (hB : SM B ν) (k : ℕ) (f : Obs ℓ) (m : ℂ) : ∫⁻ J, ‖Q f J - m‖ₑ ^ 2 ∂(avg P (slotJ P k) ν) ≤
    ∫⁻ J, ‖Q (Pop P k f) J - m‖ₑ ^ 2 ∂ν + ENNReal.ofReal (B ^ 2) * grad k f := by
  have hm : ∀ c, Measurable fun J : Field ℓ => ‖Q f (slotJ P k c J) - m‖ₑ ^ 2 := fun c => (measurable_Q f m).comp (measurable_slotJ P k c)
  -- the second moment of the sum of the two actions of a pair is at most `6 B ^ 2`
  have h6 : ∀ x : ZMod ℓ, ∫⁻ J, ‖J (first k x) + J (second k x)‖ₑ * ‖J (first k x) + J (second k x)‖ₑ ∂ν ≤ ENNReal.ofReal (6 * B ^ 2) := by
    intro x
    have h := lintegral_comb hB (first k x) (second k x) (first k x) (second k x) zero_le_one zero_le_one zero_le_one zero_le_one
    rw [if_pos rfl, if_pos rfl, if_neg (first_ne_second k x x), if_neg (first_ne_second k x x).symm] at h
    simp only [one_mul] at h
    exact h.trans (le_of_eq (by norm_num))
  rw [lintegral_avg P (measurable_slotJ P k) ν (measurable_Q f m), ← lintegral_finsetSum _ fun c _ => hm c,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => hm c)]
  refine (lintegral_mono fun J => mean_enorm_slot P k f m J).trans ?_
  rw [lintegral_add_left (measurable_Q (Pop P k f) m), lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun x _ => by fun_prop]
  refine add_le_add le_rfl ?_
  calc _ ≤ ENNReal.ofReal (1 / 12) * ∑ x, ‖f (first k x) - f (second k x)‖ₑ ^ 2 * ENNReal.ofReal (6 * B ^ 2) := by
        gcongr with x
        rw [lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul' le_rfl (h6 x)
    _ = ENNReal.ofReal (1 / 12 * (6 * B ^ 2)) * grad k f := by
        rw [grad, ← Finset.sum_mul, ENNReal.ofReal_mul (p := 1 / 12) (q := 6 * B ^ 2) (by norm_num)]; ring
    _ ≤ ENNReal.ofReal (B ^ 2) * grad k f := mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg B])) le_rfl

/-! #### The initial law -/

/-- Covariances of the actions. -/
theorem actions_cov {t : Field ℓ} (ht : ∀ a, 0 < t a) (a b : Atom ℓ) :
    Integrable (fun J : Field ℓ => (J a - t a / P.ω) * (J b - t b / P.ω)) (actions P t) ∧
      ∫ J, (J a - t a / P.ω) * (J b - t b / P.ω) ∂(actions P t) = if a = b then (t a / P.ω) ^ 2 else 0 := by
  have := isProb_actions P ht
  obtain ⟨i1, m1⟩ := actions_mean P ht a
  obtain ⟨i2, m2⟩ := actions_mean P ht b
  obtain ⟨i3, m3⟩ := actions_mul P ht a b
  have e : (fun J : Field ℓ => (J a - t a / P.ω) * (J b - t b / P.ω)) =
      fun J => J a * J b - t b / P.ω * J a - t a / P.ω * J b + t a / P.ω * (t b / P.ω) := by
    funext J; ring
  have j1 : Integrable (fun J : Field ℓ => J a * J b - t b / P.ω * J a) (actions P t) := i3.sub (i1.const_mul _)
  have j2 : Integrable (fun J : Field ℓ => J a * J b - t b / P.ω * J a - t a / P.ω * J b) (actions P t) := j1.sub (i2.const_mul _)
  rw [e]
  refine ⟨j2.add (integrable_const _), ?_⟩
  rw [integral_add j2 (integrable_const _), integral_sub j1 (i2.const_mul _), integral_sub i3 (i1.const_mul _), integral_const_mul, integral_const_mul,
    m1, m2, m3]
  simp only [integral_const, probReal_univ, one_smul]
  split_ifs with hab
  · subst hab; ring
  · ring

/-- Mean square of a real combination of the centered actions. -/
theorem actions_sq {t : Field ℓ} (ht : ∀ a, 0 < t a) (β : Field ℓ) :
    Integrable (fun J : Field ℓ => (∑ a, β a * (J a - t a / P.ω)) ^ 2) (actions P t) ∧
      ∫ J, (∑ a, β a * (J a - t a / P.ω)) ^ 2 ∂(actions P t) = ∑ a, β a ^ 2 * (t a / P.ω) ^ 2 := by
  have e : (fun J : Field ℓ => (∑ a, β a * (J a - t a / P.ω)) ^ 2) =
      fun J => ∑ a, ∑ b, β a * β b * ((J a - t a / P.ω) * (J b - t b / P.ω)) := by
    funext J
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ a b, Integrable (fun J : Field ℓ => β a * β b * ((J a - t a / P.ω) * (J b - t b / P.ω))) (actions P t) :=
    fun a b => (actions_cov P ht a b).1.const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_const_mul, (actions_cov P ht a _).2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

end StepAux

/-! ### The statements -/

/-- The bound of the second moments holds after any number of slots. -/
theorem SM_law {B : ℝ} {ν : Measure (Field ℓ)} (h : SM B ν) (K : ℕ) : SM B (law P ν K) := by
  induction K with
  | zero => exact h
  | succ K ih => exact StepAux.SM_avg P ih (K + 1)

/-- After `K` slots the mean square of a tested energy is bounded by its value for the transported test function plus the sum of the squared differences
of the test functions over the pairs. -/
theorem var_law {B : ℝ} {ν : Measure (Field ℓ)} [IsFiniteMeasure ν] (hB : SM B ν) (K : ℕ) (f : Obs ℓ) (m : ℂ) :
    ∫⁻ J, ‖Q f J - m‖ₑ ^ 2 ∂(law P ν K) ≤ ∫⁻ J, ‖Q (down P K f) J - m‖ₑ ^ 2 ∂ν + ENNReal.ofReal (B ^ 2) * gradSum P K f := by
  induction K generalizing f with
  | zero => simp [law, down, gradSum]
  | succ K ih =>
    calc ∫⁻ J, ‖Q f J - m‖ₑ ^ 2 ∂(law P ν (K + 1))
        ≤ ∫⁻ J, ‖Q (Pop P (K + 1) f) J - m‖ₑ ^ 2 ∂(law P ν K) + ENNReal.ofReal (B ^ 2) * grad (K + 1) f :=
          StepAux.var_step P (SM_law P hB K) (K + 1) f m
      _ ≤ (∫⁻ J, ‖Q (down P K (Pop P (K + 1) f)) J - m‖ₑ ^ 2 ∂ν + ENNReal.ofReal (B ^ 2) * gradSum P K (Pop P (K + 1) f)) +
            ENNReal.ofReal (B ^ 2) * grad (K + 1) f := add_le_add (ih _) le_rfl
      _ = _ := by rw [down, gradSum]; ring

/-- The slots preserve the total mass. -/
theorem law_univ (ν : Measure (Field ℓ)) (K : ℕ) : law P ν K Set.univ = ν Set.univ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have h := StepAux.lintegral_avg P (StepAux.measurable_slotJ P (K + 1)) (law P ν K) (f := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at h
    rw [law, h, StepAux.mean_const, ih]

/-- The initial actions satisfy the bound of the second moments, if the temperature is at most `B`. -/
theorem actions_SM {t : Field ℓ} {B : ℝ} (ht : ∀ a, 0 < t a ∧ t a ≤ B) : SM (B / P.ω) (actions P t) := by
  intro a b
  have hω := P.hω
  obtain ⟨hi, hm⟩ := actions_mul P (fun a => (ht a).1) a b
  have hpos := actions_pos P fun a => (ht a).1
  calc ∫⁻ J, ‖J a‖ₑ * ‖J b‖ₑ ∂(actions P t) = ∫⁻ J, ENNReal.ofReal (J a * J b) ∂(actions P t) := by
        refine lintegral_congr_ae (hpos.mono fun J hJ => ?_)
        simp only
        rw [ENNReal.ofReal_mul (hJ a).le, Real.enorm_of_nonneg (hJ a).le, Real.enorm_of_nonneg (hJ b).le]
    _ = ENNReal.ofReal ((if a = b then 2 else 1) * (t a / P.ω) * (t b / P.ω)) := by
        rw [← hm, ofReal_integral_eq_lintegral_ofReal hi (hpos.mono fun J hJ => mul_nonneg (hJ a).le (hJ b).le)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h0 : (0 : ℝ) ≤ if a = b then 2 else 1 := by split_ifs <;> norm_num
        have h1 := (ht a).1; have h2 := (ht b).1; have h3 := (ht a).2; have h4 := (ht b).2
        have h5 := mul_nonneg h0 (div_nonneg (h1.le.trans h3) hω.le)
        rw [sq, ← mul_assoc]
        gcongr

/-- Variance of a tested energy in the initial law: the actions are independent, and the variance of the action of `a` is `(t a / ω) ^ 2`. -/
theorem actions_var {t : Field ℓ} (ht : ∀ a, 0 < t a) (f : Obs ℓ) :
    ∫⁻ J, ‖Q f J - ∑ a, f a * ((t a / P.ω : ℝ) : ℂ)‖ₑ ^ 2 ∂(actions P t) ≤ ENNReal.ofReal (∑ a, ‖f a‖ ^ 2 * (t a / P.ω) ^ 2) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨i1, m1⟩ := StepAux.actions_sq P ht fun a => (f a).re
  obtain ⟨i2, m2⟩ := StepAux.actions_sq P ht fun a => (f a).im
  -- real and imaginary part
  have e : ∀ J : Field ℓ, ‖Q f J - ∑ a, f a * ((t a / P.ω : ℝ) : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal ((∑ a, (f a).re * (J a - t a / P.ω)) ^ 2 + (∑ a, (f a).im * (J a - t a / P.ω)) ^ 2) := by
    intro J
    rw [← StepAux.ofReal_norm_sq, hn, Q, ← Finset.sum_sub_distrib, Complex.re_sum, Complex.im_sum]
    simp_rw [← mul_sub, ← Complex.ofReal_sub, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  have i3 : Integrable (fun J : Field ℓ => (∑ a, (f a).re * (J a - t a / P.ω)) ^ 2 + (∑ a, (f a).im * (J a - t a / P.ω)) ^ 2) (actions P t) := i1.add i2
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (Filter.Eventually.of_forall fun J => by positivity), integral_add i1 i2, m1, m2,
    ← Finset.sum_add_distrib]
  simp_rw [hn, add_mul]
  exact le_rfl

/-- The mean action of an atom has a bounded second moment. -/
theorem energy_sq_le {B : ℝ} {ν : Measure (Field ℓ)} (h : SM B ν) :
    ∫⁻ J, ENNReal.ofReal (((2 * (ℓ : ℝ))⁻¹ * ∑ a : Atom ℓ, |J a|) ^ 2) ∂ν ≤ ENNReal.ofReal (2 * B ^ 2) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  -- the square of the sum is a double sum
  have hpt : ∀ J : Field ℓ, ENNReal.ofReal (((2 * (ℓ : ℝ))⁻¹ * ∑ a : Atom ℓ, |J a|) ^ 2) =
      ENNReal.ofReal ((2 * (ℓ : ℝ))⁻¹ ^ 2) * ∑ a : Atom ℓ, ∑ b : Atom ℓ, ‖J a‖ₑ * ‖J b‖ₑ := by
    intro J
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), sq (∑ a : Atom ℓ, |J a|), Finset.sum_mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun b _ => by rw [ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  have hab : ∀ a b : Atom ℓ, ∫⁻ J, ‖J a‖ₑ * ‖J b‖ₑ ∂ν ≤ ENNReal.ofReal (2 * B ^ 2) := by
    intro a b
    refine (h a b).trans (ENNReal.ofReal_le_ofReal ?_)
    split_ifs <;> nlinarith [sq_nonneg B]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun a _ => by fun_prop]
  calc _ ≤ ENNReal.ofReal ((2 * (ℓ : ℝ))⁻¹ ^ 2) * ∑ _a : Atom ℓ, ∑ _b : Atom ℓ, ENNReal.ofReal (2 * B ^ 2) := by
        gcongr with a
        rw [lintegral_finsetSum _ fun b _ => by fun_prop]
        gcongr with b
        exact hab a b
    _ = ENNReal.ofReal (2 * B ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool, nsmul_eq_mul, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp

end Osc
