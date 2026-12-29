import Osc.LMoments
import Osc.Step

/-!
# The actions in the chain with local clocks, when the digits are independent and uniform

In a contact of the bond `x` the atoms `x` and `x + 1` with the actions `i` and `j` get the new actions `i' = ((1 + c) i + c j) / N` and
`j' = ((N - 1 - c) i + (N - c) j) / N`, where `c` is the digit. All coefficients are nonnegative, and all other atoms keep their actions. The averages over
`c = 0, ..., N - 1` show:

* second moments that are bounded by those of an equilibrium state stay so (`SML_lawL`);
* the mean of a tested energy is transported by `popL`, and its mean square grows at most by the squared difference of the test function between the two atoms
  (`var_lawL`).

The file also treats the initial law of the actions (`actionsL_SML`, `actionsL_var`) and the mean energy of an atom (`energyL_sq_le`). It follows `Step`, where
all atoms meet at once, and uses the averages over one digit from there.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc.Loc

variable (P : Params) {L : ℕ} [NeZero L]

/-- The integral against `avgL` is the average of the integrals. -/
theorem lintegral_avgL {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {G : Fin P.N → α → β} (hG : ∀ c, Measurable (G c)) (ν : Measure α)
    {f : β → ℝ≥0∞} (hf : Measurable f) : ∫⁻ w, f w ∂(avgL P G ν) = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ w, f (G c w) ∂ν := by
  unfold avgL
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => lintegral_map hf (hG c)

/-! ### Auxiliary lemmas -/
namespace LStepAux
open StepAux

/-! #### Averages over one digit with values in `[0, ∞]` -/

/-- The average of nonnegative real numbers does not depend on whether it is taken in `ℝ` or in `[0, ∞]`. -/
theorem avg_ofReal {F : Fin P.N → ℝ} (hF : ∀ c, 0 ≤ F c) :
    (P.N : ℝ≥0∞)⁻¹ * ∑ c, ENNReal.ofReal (F c) = ENNReal.ofReal ((P.N : ℝ)⁻¹ * ∑ c, F c) := by
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr P.N_pos.le), ENNReal.ofReal_inv_of_pos P.N_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun c _ => hF c]

/-- The average of a constant. -/
theorem avg_const (a : ℝ≥0∞) : (P.N : ℝ≥0∞)⁻¹ * ∑ _c : Fin P.N, a = a := by
  have hN := P.hN
  have h0 : (P.N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : P.N ≠ 0)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.inv_mul_cancel_left h0 (ENNReal.natCast_ne_top _)]

/-- If the numbers `g c` are bounded by `F c * b`, and `F` has the average `K`, then the average of `g` is at most `K * b`. -/
theorem avg_le {F : Fin P.N → ℝ} (hF : ∀ c, 0 ≤ F c) {K b : ℝ} (hb : 0 ≤ b) (hK : (P.N : ℝ)⁻¹ * ∑ c, F c = K) {g : Fin P.N → ℝ≥0∞}
    (hg : ∀ c, g c ≤ ENNReal.ofReal (F c * b)) : (P.N : ℝ≥0∞)⁻¹ * ∑ c, g c ≤ ENNReal.ofReal (K * b) := by
  rw [← hK, mul_assoc, Finset.sum_mul, ← avg_ofReal P fun c => mul_nonneg (hF c) hb]
  gcongr with c
  exact hg c

/-! #### One contact as a linear map with nonnegative coefficients -/

omit [NeZero L] in
/-- A contact with a given digit is a measurable map. -/
theorem measurable_bondJ (x : ZMod L) (c : Fin P.N) : Measurable (bondJ P x c : LField L → LField L) := by
  refine measurable_pi_lambda _ fun a => ?_
  simp only [bondJ, share, Function.update_apply]
  split_ifs <;> fun_prop

/-- The two atoms of the bond `x`: `x` for `s = false` and `x + 1` for `s = true`. -/
def atom (x : ZMod L) (s : Bool) : ZMod L := if s then x + 1 else x

omit [NeZero L] in
/-- An atom belongs to the bond `x` or not. -/
theorem atom_or (x a : ZMod L) : (∃ s, a = atom x s) ∨ a ≠ x ∧ a ≠ x + 1 := by
  by_cases h : a = x
  · exact Or.inl ⟨false, h⟩
  · by_cases h' : a = x + 1
    · exact Or.inl ⟨true, h'⟩
    · exact Or.inr ⟨h, h'⟩

omit [NeZero L] in
/-- The two atoms of a bond are different. -/
theorem atom_eq_iff (h2 : 2 ≤ L) (x : ZMod L) (s t : Bool) : atom x s = atom x t ↔ s = t := by
  have hne := succ_ne h2 x
  cases s <;> cases t <;> simp [atom, hne, hne.symm]

omit [NeZero L] in
/-- The new action of the atom `s` of the bond `x` in terms of the old actions of the two atoms. -/
theorem bondJ_atom (h2 : 2 ≤ L) (x : ZMod L) (c : Fin P.N) (J : LField L) (s : Bool) :
    bondJ P x c J (atom x s) = lo P s (c : ℕ) * J x + hi P s (c : ℕ) * J (x + 1) := by
  have hN := P.N_pos.ne'
  have hne := succ_ne h2 x
  cases s
  · simp only [atom, bondJ, share, lo, hi, Bool.false_eq_true, if_false, Function.update_of_ne hne.symm, Function.update_self]
    field_simp
    ring
  · simp only [atom, bondJ, share, lo, hi, if_true, Function.update_self]
    field_simp
    ring

omit [NeZero L] in
/-- The other atoms keep their actions. -/
theorem bondJ_other {x a : ZMod L} (h : a ≠ x ∧ a ≠ x + 1) (c : Fin P.N) (J : LField L) : bondJ P x c J a = J a := by
  simp only [bondJ, Function.update_of_ne h.1, Function.update_of_ne h.2]

/-! #### Second moments after one contact -/

omit [NeZero L] in
/-- The second moments of nonnegative combinations of two actions. -/
theorem lintegral_combL {B : ℝ} {ν : Measure (LField L)} (h : SML B ν) (a₁ a₂ b₁ b₂ : ZMod L) {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    ∫⁻ J, ‖α₁ * J a₁ + α₂ * J a₂‖ₑ * ‖β₁ * J b₁ + β₂ * J b₂‖ₑ ∂ν ≤ ENNReal.ofReal ((α₁ * β₁ * (if a₁ = b₁ then 2 else 1) +
      α₁ * β₂ * (if a₁ = b₂ then 2 else 1) + α₂ * β₁ * (if a₂ = b₁ then 2 else 1) + α₂ * β₂ * (if a₂ = b₂ then 2 else 1)) * B ^ 2) := by
  have hen : ∀ {α : ℝ}, 0 ≤ α → ∀ x : ℝ, ‖α * x‖ₑ = ENNReal.ofReal α * ‖x‖ₑ := fun hα x => by rw [enorm_mul, Real.enorm_of_nonneg hα]
  have he : ∀ a b : ZMod L, (0 : ℝ) ≤ if a = b then 2 else 1 := fun a b => by split_ifs <;> norm_num
  -- one of the four products
  have hone : ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → ∀ a b : ZMod L, ∫⁻ J, ENNReal.ofReal (α * β) * (‖J a‖ₑ * ‖J b‖ₑ) ∂ν ≤
      ENNReal.ofReal (α * β * (if a = b then 2 else 1) * B ^ 2) := by
    intro α β hα hβ a b
    rw [lintegral_const_mul _ (by fun_prop), mul_assoc (α * β), ENNReal.ofReal_mul (mul_nonneg hα hβ)]
    gcongr
    exact h a b
  have hpt : ∀ J : LField L, ‖α₁ * J a₁ + α₂ * J a₂‖ₑ * ‖β₁ * J b₁ + β₂ * J b₂‖ₑ ≤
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

omit [NeZero L] in
/-- One contact preserves the bound of the second moments. -/
theorem SML_avgL (h2 : 2 ≤ L) {B : ℝ} {ν : Measure (LField L)} (h : SML B ν) (x : ZMod L) : SML B (avgL P (bondJ P x) ν) := by
  have hne := succ_ne h2 x
  have hB := sq_nonneg B
  -- an atom `s` of the bond and another atom `b`
  have hmix : ∀ (s : Bool) (b : ZMod L), b ≠ x ∧ b ≠ x + 1 →
      (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ J, ‖bondJ P x c J (atom x s)‖ₑ * ‖bondJ P x c J b‖ₑ ∂ν ≤ ENNReal.ofReal (1 * B ^ 2) := by
    intro s b hb
    refine avg_le P (fun c => add_nonneg (lo_nonneg P s c) (hi_nonneg P s c)) hB (mean_lo_add_hi P s) fun c => ?_
    simp_rw [bondJ_atom P h2, bondJ_other P hb]
    have hc := lintegral_combL h x (x + 1) b b (lo_nonneg P s c) (hi_nonneg P s c) zero_le_one le_rfl
    rw [if_neg hb.1.symm, if_neg hb.2.symm] at hc
    simpa using hc
  intro a b
  rw [lintegral_avgL P (measurable_bondJ P x) ν (f := fun J : LField L => ‖J a‖ₑ * ‖J b‖ₑ) (by fun_prop)]
  rcases atom_or x a with ⟨s, rfl⟩ | ha <;> rcases atom_or x b with ⟨t, rfl⟩ | hb
  · -- both atoms belong to the bond
    rw [show (if atom x s = atom x t then (2 : ℝ) else 1) = if s = t then 2 else 1 by simp only [atom_eq_iff h2]]
    refine avg_le P (F := fun c => pairMoment P s t (c : ℕ)) (fun c => ?_) hB (mean_pairMoment P s t) fun c => ?_
    · have h1 := lo_nonneg P s c; have h2 := hi_nonneg P s c; have h3 := lo_nonneg P t c; have h4 := hi_nonneg P t c
      unfold pairMoment; positivity
    · simp_rw [bondJ_atom P h2]
      have hc := lintegral_combL h x (x + 1) x (x + 1) (lo_nonneg P s c) (hi_nonneg P s c) (lo_nonneg P t c) (hi_nonneg P t c)
      rwa [if_pos rfl, if_pos rfl, if_neg hne, if_neg hne.symm] at hc
  · -- only the first atom belongs to the bond
    rw [if_neg fun e : atom x s = b => ?_]
    · exact hmix s b hb
    · subst e; cases s <;> simp [atom] at hb
  · -- only the second atom belongs to the bond
    rw [if_neg fun e : a = atom x t => ?_]
    · simpa only [mul_comm] using hmix t a ha
    · subst e; cases t <;> simp [atom] at ha
  · -- the two actions do not change
    simp_rw [bondJ_other P ha, bondJ_other P hb]
    rw [avg_const]
    exact h a b

/-! #### Mean square of a tested energy after one contact -/

/-- The tested energy after a contact: transported test function plus the deviation of the digit. -/
theorem QL_bondJ (h2 : 2 ≤ L) (x : ZMod L) (c : Fin P.N) (f : ZMod L → ℂ) (J : LField L) : QL f (bondJ P x c J) =
    QL (popL P x f) J + (f x - f (x + 1)) * ((J x + J (x + 1) : ℝ) : ℂ) * (fluct P c : ℂ) := by
  have hN : (P.N : ℂ) ≠ 0 := by exact_mod_cast P.N_pos.ne'
  have hne := succ_ne h2 x
  -- only the two atoms of the bond contribute to the difference
  rw [← sub_eq_iff_eq_add', QL, QL, ← Finset.sum_sub_distrib, Fintype.sum_eq_add x (x + 1) hne.symm fun a ha => ?_]
  · simp only [bondJ, popL, share, fluct, Params.σ, Function.update_self, Function.update_of_ne hne.symm]
    push_cast
    field_simp
    ring
  · simp only [bondJ, popL, Function.update_of_ne ha.1, Function.update_of_ne ha.2, sub_self]

/-- Mean square of `A + u * fluct` over the digit. -/
theorem mean_sq_fluct (A u : ℂ) : (P.N : ℝ)⁻¹ * ∑ c, ‖A + u * (fluct P c : ℂ)‖ ^ 2 = ‖A‖ ^ 2 + (P.N ^ 2 - 1) / (12 * P.N ^ 2) * ‖u‖ ^ 2 := by
  have hN := P.N_pos.ne'
  have e : ∀ c, ‖A + u * (fluct P c : ℂ)‖ ^ 2 = ‖A‖ ^ 2 + 2 * (A.re * u.re + A.im * u.im) * fluct P c + ‖u‖ ^ 2 * (fluct P c * fluct P c) := by
    intro c
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_add, mul_left_comm _ (2 * _), mean_fluct,
    mul_left_comm _ (‖u‖ ^ 2), mean_fluct_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN]
  ring

/-- **The average over the digit of a contact.** The mean is transported by `popL`, and the variance of the digit is at most `1/12`. -/
theorem mean_enorm_bond (h2 : 2 ≤ L) (x : ZMod L) (f : ZMod L → ℂ) (m : ℂ) (J : LField L) :
    (P.N : ℝ≥0∞)⁻¹ * ∑ c, ‖QL f (bondJ P x c J) - m‖ₑ ^ 2 ≤ ‖QL (popL P x f) J - m‖ₑ ^ 2 +
      ENNReal.ofReal (1 / 12) * (‖f x - f (x + 1)‖ₑ ^ 2 * (‖J x + J (x + 1)‖ₑ * ‖J x + J (x + 1)‖ₑ)) := by
  have hv : ((P.N : ℝ) ^ 2 - 1) / (12 * P.N ^ 2) ≤ 1 / 12 := by
    have := P.N_pos
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  simp_rw [← ofReal_norm_sq, QL_bondJ P h2, add_sub_right_comm]
  rw [avg_ofReal P fun _ => by positivity, mean_sq_fluct]
  refine (ENNReal.ofReal_le_ofReal (add_le_add_right (mul_le_mul_of_nonneg_right hv (by positivity)) _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), norm_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
    Complex.norm_real, sq ‖J x + J (x + 1)‖, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]

/-- The squared deviation of a tested energy is a measurable function. -/
theorem measurable_QL (f : ZMod L → ℂ) (m : ℂ) : Measurable fun J : LField L => ‖QL f J - m‖ₑ ^ 2 := by
  unfold QL
  fun_prop

/-- One contact: the mean square grows at most by the squared difference of the test function between the two atoms. -/
theorem var_avgL (h2 : 2 ≤ L) {B : ℝ} {ν : Measure (LField L)} (hB : SML B ν) (x : ZMod L) (f : ZMod L → ℂ) (m : ℂ) :
    ∫⁻ J, ‖QL f J - m‖ₑ ^ 2 ∂(avgL P (bondJ P x) ν) ≤ ∫⁻ J, ‖QL (popL P x f) J - m‖ₑ ^ 2 ∂ν + ENNReal.ofReal (B ^ 2) * ‖f x - f (x + 1)‖ₑ ^ 2 := by
  have hne := succ_ne h2 x
  have hm : ∀ c, Measurable fun J : LField L => ‖QL f (bondJ P x c J) - m‖ₑ ^ 2 := fun c => (measurable_QL f m).comp (measurable_bondJ P x c)
  -- the second moment of the sum of the two actions is at most `6 B ^ 2`
  have h6 : ∫⁻ J, ‖J x + J (x + 1)‖ₑ * ‖J x + J (x + 1)‖ₑ ∂ν ≤ ENNReal.ofReal (6 * B ^ 2) := by
    have h := lintegral_combL hB x (x + 1) x (x + 1) zero_le_one zero_le_one zero_le_one zero_le_one
    rw [if_pos rfl, if_pos rfl, if_neg hne, if_neg hne.symm] at h
    simp only [one_mul] at h
    exact h.trans (le_of_eq (by norm_num))
  rw [lintegral_avgL P (measurable_bondJ P x) ν (measurable_QL f m), ← lintegral_finsetSum _ fun c _ => hm c,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => hm c)]
  refine (lintegral_mono fun J => mean_enorm_bond P h2 x f m J).trans ?_
  rw [lintegral_add_left (measurable_QL (popL P x f) m), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  refine add_le_add le_rfl ?_
  calc _ ≤ ENNReal.ofReal (1 / 12) * (‖f x - f (x + 1)‖ₑ ^ 2 * ENNReal.ofReal (6 * B ^ 2)) := by gcongr
    _ = ENNReal.ofReal (1 / 12 * (6 * B ^ 2)) * ‖f x - f (x + 1)‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (p := 1 / 12) (q := 6 * B ^ 2) (by norm_num)]; ring
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg B])) le_rfl

/-! #### The initial law -/

/-- Covariances of the actions. -/
theorem actionsL_cov {t : LField L} (ht : ∀ a, 0 < t a) (a b : ZMod L) :
    Integrable (fun J : LField L => (J a - t a / P.ω) * (J b - t b / P.ω)) (actionsL P t) ∧
      ∫ J, (J a - t a / P.ω) * (J b - t b / P.ω) ∂(actionsL P t) = if a = b then (t a / P.ω) ^ 2 else 0 := by
  have := isProb_actionsL P ht
  obtain ⟨i1, m1⟩ := actionsL_mean P ht a
  obtain ⟨i2, m2⟩ := actionsL_mean P ht b
  obtain ⟨i3, m3⟩ := actionsL_mul P ht a b
  have e : (fun J : LField L => (J a - t a / P.ω) * (J b - t b / P.ω)) =
      fun J => J a * J b - t b / P.ω * J a - t a / P.ω * J b + t a / P.ω * (t b / P.ω) := by
    funext J; ring
  have j1 : Integrable (fun J : LField L => J a * J b - t b / P.ω * J a) (actionsL P t) := i3.sub (i1.const_mul _)
  have j2 : Integrable (fun J : LField L => J a * J b - t b / P.ω * J a - t a / P.ω * J b) (actionsL P t) := j1.sub (i2.const_mul _)
  rw [e]
  refine ⟨j2.add (integrable_const _), ?_⟩
  rw [integral_add j2 (integrable_const _), integral_sub j1 (i2.const_mul _), integral_sub i3 (i1.const_mul _), integral_const_mul, integral_const_mul,
    m1, m2, m3]
  simp only [integral_const, probReal_univ, one_smul]
  split_ifs with hab
  · subst hab; ring
  · ring

/-- Mean square of a real combination of the centered actions. -/
theorem actionsL_sq {t : LField L} (ht : ∀ a, 0 < t a) (β : LField L) :
    Integrable (fun J : LField L => (∑ a, β a * (J a - t a / P.ω)) ^ 2) (actionsL P t) ∧
      ∫ J, (∑ a, β a * (J a - t a / P.ω)) ^ 2 ∂(actionsL P t) = ∑ a, β a ^ 2 * (t a / P.ω) ^ 2 := by
  have e : (fun J : LField L => (∑ a, β a * (J a - t a / P.ω)) ^ 2) =
      fun J => ∑ a, ∑ b, β a * β b * ((J a - t a / P.ω) * (J b - t b / P.ω)) := by
    funext J
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ a b, Integrable (fun J : LField L => β a * β b * ((J a - t a / P.ω) * (J b - t b / P.ω))) (actionsL P t) :=
    fun a b => (actionsL_cov P ht a b).1.const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_const_mul, (actionsL_cov P ht a _).2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

end LStepAux

/-! ### The statements

The hypothesis `[NeZero L]` belongs to all of them, also to those whose proof does not need it. -/

set_option linter.unusedSectionVars false in
/-- The contacts preserve the total mass. -/
theorem lawL_univ (ν : Measure (LField L)) (l : List (ZMod L)) : lawL P ν l Set.univ = ν Set.univ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h := lintegral_avgL P (LStepAux.measurable_bondJ P x) (lawL P ν l) (f := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at h
    rw [lawL, h, LStepAux.avg_const, ih]

set_option linter.unusedSectionVars false in
/-- The bound of the second moments holds after any number of contacts. -/
theorem SML_lawL (h2 : 2 ≤ L) {B : ℝ} {ν : Measure (LField L)} (h : SML B ν) (l : List (ZMod L)) : SML B (lawL P ν l) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact LStepAux.SML_avgL P h2 ih x

/-- After the contacts of the list `l` the mean square of a tested energy is bounded by its value for the transported test function plus the sum of the squared
differences of the test functions between the two atoms of every contact. -/
theorem var_lawL (h2 : 2 ≤ L) {B : ℝ} {ν : Measure (LField L)} (hB : SML B ν) (l : List (ZMod L)) (f : ZMod L → ℂ) (m : ℂ) :
    ∫⁻ J, ‖QL f J - m‖ₑ ^ 2 ∂(lawL P ν l) ≤ ∫⁻ J, ‖QL (downL P l f) J - m‖ₑ ^ 2 ∂ν + ENNReal.ofReal (B ^ 2) * gradL P l f := by
  induction l generalizing f with
  | nil => simp [lawL, downL, gradL]
  | cons x l ih =>
    calc ∫⁻ J, ‖QL f J - m‖ₑ ^ 2 ∂(lawL P ν (x :: l))
        ≤ ∫⁻ J, ‖QL (popL P x f) J - m‖ₑ ^ 2 ∂(lawL P ν l) + ENNReal.ofReal (B ^ 2) * ‖f x - f (x + 1)‖ₑ ^ 2 :=
          LStepAux.var_avgL P h2 (SML_lawL P h2 hB l) x f m
      _ ≤ (∫⁻ J, ‖QL (downL P l (popL P x f)) J - m‖ₑ ^ 2 ∂ν + ENNReal.ofReal (B ^ 2) * gradL P l (popL P x f)) +
            ENNReal.ofReal (B ^ 2) * ‖f x - f (x + 1)‖ₑ ^ 2 := add_le_add (ih _) le_rfl
      _ = _ := by rw [downL, gradL]; ring

/-- The initial actions satisfy the bound of the second moments, if the temperature is at most `B`. -/
theorem actionsL_SML {t : LField L} {B : ℝ} (ht : ∀ x, 0 < t x ∧ t x ≤ B) : SML (B / P.ω) (actionsL P t) := by
  intro a b
  have hω := P.hω
  obtain ⟨hi, hm⟩ := actionsL_mul P (fun a => (ht a).1) a b
  have hpos := actionsL_pos P fun a => (ht a).1
  calc ∫⁻ J, ‖J a‖ₑ * ‖J b‖ₑ ∂(actionsL P t) = ∫⁻ J, ENNReal.ofReal (J a * J b) ∂(actionsL P t) := by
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

/-- Variance of a tested energy in the initial law: the actions are independent, and the variance of the action of the atom `x` is `(t x / ω) ^ 2`. -/
theorem actionsL_var {t : LField L} (ht : ∀ x, 0 < t x) (f : ZMod L → ℂ) :
    ∫⁻ J, ‖QL f J - ∑ x, f x * ((t x / P.ω : ℝ) : ℂ)‖ₑ ^ 2 ∂(actionsL P t) ≤ ENNReal.ofReal (∑ x, ‖f x‖ ^ 2 * (t x / P.ω) ^ 2) := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨i1, m1⟩ := LStepAux.actionsL_sq P ht fun a => (f a).re
  obtain ⟨i2, m2⟩ := LStepAux.actionsL_sq P ht fun a => (f a).im
  -- real and imaginary part
  have e : ∀ J : LField L, ‖QL f J - ∑ a, f a * ((t a / P.ω : ℝ) : ℂ)‖ₑ ^ 2 =
      ENNReal.ofReal ((∑ a, (f a).re * (J a - t a / P.ω)) ^ 2 + (∑ a, (f a).im * (J a - t a / P.ω)) ^ 2) := by
    intro J
    rw [← StepAux.ofReal_norm_sq, hn, QL, ← Finset.sum_sub_distrib, Complex.re_sum, Complex.im_sum]
    simp_rw [← mul_sub, ← Complex.ofReal_sub, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  have i3 : Integrable (fun J : LField L => (∑ a, (f a).re * (J a - t a / P.ω)) ^ 2 + (∑ a, (f a).im * (J a - t a / P.ω)) ^ 2) (actionsL P t) := i1.add i2
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (Filter.Eventually.of_forall fun J => by positivity), integral_add i1 i2, m1, m2,
    ← Finset.sum_add_distrib]
  simp_rw [hn, add_mul]
  exact le_rfl

/-- The mean action of an atom has a bounded second moment. -/
theorem energyL_sq_le {B : ℝ} {ν : Measure (LField L)} (h : SML B ν) :
    ∫⁻ J, ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, |J x|) ^ 2) ∂ν ≤ ENNReal.ofReal (2 * B ^ 2) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  -- the square of the sum is a double sum
  have hpt : ∀ J : LField L, ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ a : ZMod L, |J a|) ^ 2) =
      ENNReal.ofReal ((L : ℝ)⁻¹ ^ 2) * ∑ a : ZMod L, ∑ b : ZMod L, ‖J a‖ₑ * ‖J b‖ₑ := by
    intro J
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), sq (∑ a : ZMod L, |J a|), Finset.sum_mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun b _ => by rw [ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  have hab : ∀ a b : ZMod L, ∫⁻ J, ‖J a‖ₑ * ‖J b‖ₑ ∂ν ≤ ENNReal.ofReal (2 * B ^ 2) := by
    intro a b
    refine (h a b).trans (ENNReal.ofReal_le_ofReal ?_)
    split_ifs <;> nlinarith [sq_nonneg B]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun a _ => by fun_prop]
  calc _ ≤ ENNReal.ofReal ((L : ℝ)⁻¹ ^ 2) * ∑ _a : ZMod L, ∑ _b : ZMod L, ENNReal.ofReal (2 * B ^ 2) := by
        gcongr with a
        rw [lintegral_finsetSum _ fun b _ => by fun_prop]
        gcongr with b
        exact hab a b
    _ = ENNReal.ofReal (2 * B ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end Osc.Loc
