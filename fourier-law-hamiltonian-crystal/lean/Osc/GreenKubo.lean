import Osc.Basic
import Osc.Moments

/-!
# The Green–Kubo formula for the crystal of oscillators

Let `J_k` be the actions after `k` slots and `d_k = ∑ ± J_k a` with the sign `+` on the odd and `-` on the even sites (`tst alt`). A pair keeps its energy, and
in every slot all first atoms carry the same sign and all second atoms the other one. Hence for every state (`current_succ`)

  `current (k+1) = ω/2 (-1)^(k+1) (d_k - d_{k+1})`.

The digits of a slot are uniform and independent of the past (`FreshDigits`, used in `Fresh.step` and `Fresh.integral`). The mean over the digits of slot `k+1`
replaces `∑ f J_{k+1}` by `∑ (pop f) J_k`, where `pop` is one step of the random walk of the energy (`mean_tst`), and `pop alt = alt/N`. This gives
`E d_j d_{j+m} = N^(-m) E d_j²` (`corr`). The mean square of `∑ f J_k` does not depend on `k` (`second_moment`), so `E d_j² = 2 ℓ (T/ω)²`.

The covariances of the currents follow by expanding products of two differences (`var_current`, `cov_current`). Summation over the slots gives for every `K`

  `E (∑_{k ≤ K} current k)² = 4 ℓ T² (K D - D² (1 - (-1/N)^K))`    (`mean_sq_sum`).

The auxiliary lemmas live in the namespace `Osc.GreenKuboAux`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace Osc
namespace GreenKuboAux

/-! ### Averages over the digit vectors -/

/-- Sum over all vectors `c` of a function of one entry. -/
theorem sum_pi_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (x : ι) (f : κ → ℝ) :
    (Fintype.card κ : ℝ) * ∑ c : ι → κ, f (c x) = (Fintype.card κ : ℝ) ^ Fintype.card ι * ∑ j, f j := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset κ)) (fun y j => if y = x then f j else 1)
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ c : ι → κ, ∏ y, (if y = x then f (c y) else 1) = f (c x) := fun c => by simp
  simp_rw [h1] at h
  rw [← h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  have h2 : ∏ y ∈ Finset.univ.erase x, ∑ j : κ, (if y = x then f j else 1) = (Fintype.card κ : ℝ) ^ (Fintype.card ι - 1) := by
    rw [Finset.prod_congr rfl (g := fun _ => (Fintype.card κ : ℝ))]
    · simp [Finset.card_erase_of_mem]
    · intro y hy
      simp [Finset.ne_of_mem_erase hy]
  rw [h2]
  have h3 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h3).symm⟩
  rw [hn]; simp; ring

/-- Sums of products of functions of two different entries vanish if one of the functions has mean zero. -/
theorem sum_pi_two {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {x x' : ι} (hx : x ≠ x') (f g : κ → ℝ)
    (hf : ∑ j, f j = 0) : ∑ c : ι → κ, f (c x) * g (c x') = 0 := by
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset κ))
    (fun y j => (if y = x then f j else 1) * (if y = x' then g j else 1))
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ c : ι → κ, ∏ y, ((if y = x then f (c y) else 1) * (if y = x' then g (c y) else 1)) = f (c x) * g (c x') :=
    fun c => by rw [Finset.prod_mul_distrib]; simp
  simp_rw [h1] at h
  rw [← h]
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  simp [hx, hf]

section mean
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]

theorem sum_lin (a : ι → ℝ) {r : κ → ℝ} (h1 : ∑ j, r j = 0) : ∑ c : ι → κ, ∑ x, a x * r (c x) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := sum_pi_one (ι := ι) x r
  rw [h1, mul_zero] at h
  rw [← Finset.mul_sum, (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero), mul_zero]

/-- Mean of `A + ∑ a x * r (c x)` over all vectors `c` if `r` has mean zero. -/
theorem mean_lin (A : ℝ) (a : ι → ℝ) {r : κ → ℝ} (h1 : ∑ j, r j = 0) :
    ((Fintype.card κ : ℝ) ^ Fintype.card ι)⁻¹ * ∑ c : ι → κ, (A + ∑ x, a x * r (c x)) = A := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, sum_lin a h1, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ hK)]

/-- Mean square of `A + ∑ a x * r (c x)` over all vectors `c` if `r` has mean zero and mean square `v`. -/
theorem mean_sq (A : ℝ) (a : ι → ℝ) {r : κ → ℝ} {v : ℝ} (h1 : ∑ j, r j = 0) (h2 : ∑ j, r j ^ 2 = Fintype.card κ * v) :
    ((Fintype.card κ : ℝ) ^ Fintype.card ι)⁻¹ * ∑ c : ι → κ, (A + ∑ x, a x * r (c x)) ^ 2 = A ^ 2 + v * ∑ x, a x ^ 2 := by
  have hK : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsq : ∀ x : ι, ∑ c : ι → κ, r (c x) * r (c x) = (Fintype.card κ : ℝ) ^ Fintype.card ι * v := fun x => by
    have h := sum_pi_one (ι := ι) x (fun j => r j ^ 2)
    rw [h2] at h
    apply mul_left_cancel₀ hK
    simp_rw [← sq]
    rw [h]; ring
  have e1 : ∀ c : ι → κ, (A + ∑ x, a x * r (c x)) ^ 2 =
      A ^ 2 + 2 * A * ∑ x, a x * r (c x) + ∑ x, ∑ x', a x * a x' * (r (c x) * r (c x')) := by
    intro c
    rw [add_sq, sq (∑ x, a x * r (c x)), Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  -- only the diagonal of the double sum survives
  have e2 : ∑ c : ι → κ, ∑ x, ∑ x', a x * a x' * (r (c x) * r (c x')) =
      ∑ x, a x ^ 2 * ((Fintype.card κ : ℝ) ^ Fintype.card ι * v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, hsq]; ring
    · intro x' _ hx'
      rw [← Finset.mul_sum, sum_pi_two (Ne.symm hx') _ _ h1, mul_zero]
    · simp
  simp_rw [e1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lin a h1, e2, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow, ← Finset.sum_mul]
  field_simp

end mean

/-! ### A uniform digit -/

/-- A digit minus its mean. -/
def dev (N : ℕ) (c : Fin N) : ℝ := (c : ℕ) - ((N : ℝ) - 1) / 2

theorem sum_dev (N : ℕ) : ∑ c, dev N c = 0 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) = n * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  unfold dev
  rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) N, h]
  simp; ring

theorem sum_dev_sq (N : ℕ) : ∑ c, dev N c ^ 2 = N * (((N : ℝ) ^ 2 - 1) / 12) := by
  have h : ∀ (a : ℝ) (n : ℕ), ∑ j ∈ Finset.range n, ((j : ℝ) - a) ^ 2 =
      ((n : ℝ) - 1) * n * (2 * n - 1) / 6 - a * (n * (n - 1)) + n * a ^ 2 := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  unfold dev
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) N, h]
  ring

/-! ### One slot, acting on tested actions -/

variable (P : Params) {ℓ : ℕ}

theorem slotJ_first (k : ℕ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) (x : ZMod ℓ) :
    slotJ P k c J (first k x) = share P (c x) (J (first k x)) (J (second k x)) := by simp [slotJ]

theorem slotJ_second (k : ℕ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) (x : ZMod ℓ) :
    slotJ P k c J (second k x) = J (first k x) + J (second k x) - share P (c x) (J (first k x)) (J (second k x)) := by simp [slotJ]

/-- The new action of the first atom is its mean plus a multiple of the deviation of the digit. -/
theorem share_eq (c : Fin P.N) (i j : ℝ) : share P c i j = (1 - P.σ) * i + P.σ * j + (i + j) / P.N * dev P.N c := by
  have h := P.N_pos.ne'
  unfold share dev Params.σ
  field_simp
  ring

/-- One step of the random walk of the energy, acting on real test functions. -/
def pop (k : ℕ) (f : Atom ℓ → ℝ) : Atom ℓ → ℝ := fun a => (1 - P.σ) * f a + P.σ * f (partner k a)

/-- The sign `+1` on the odd and `-1` on the even sites. -/
def alt (a : Atom ℓ) : ℝ := if a.2 then 1 else -1

/-- All first atoms of a slot carry the same sign. -/
theorem alt_first (k : ℕ) (x : ZMod ℓ) : alt (first k x) = (-1) ^ k := by
  unfold alt first
  by_cases h : Even k
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- All second atoms of a slot carry the other sign. -/
theorem alt_second (k : ℕ) (x : ZMod ℓ) : alt (second k x) = -(-1) ^ k := by
  unfold alt second
  by_cases h : Even k
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

theorem alt_partner (k : ℕ) (a : Atom ℓ) : alt (partner k a) = -alt a := by
  by_cases h : isFirst k a
  · have h' : a = first k (pairOf k a) := h
    rw [h', partner_first, alt_first, alt_second]
  · rw [eq_second_of_not_isFirst k h, partner_second, alt_first, alt_second, neg_neg]

/-- The new actions are at most as large as the sum of the old actions of the pair. -/
theorem abs_slotJ_le (k : ℕ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) (a : Atom ℓ) :
    |slotJ P k c J a| ≤ |J (first k (pairOf k a))| + |J (second k (pairOf k a))| := by
  have hN := P.N_pos
  unfold slotJ
  generalize J (first k (pairOf k a)) = i
  generalize J (second k (pairOf k a)) = j
  have hd : ((c (pairOf k a) : ℕ) : ℝ) + 1 ≤ P.N := by exact_mod_cast (c (pairOf k a)).isLt
  generalize (c (pairOf k a) : ℕ) = d at hd
  have bound : ∀ α β : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 → |α * i + β * j| ≤ |i| + |j| := by
    intro α β h1 h2 h3 h4
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h2) (mul_le_of_le_one_left (abs_nonneg _) h4)
  have h1 : 0 ≤ ((d : ℝ) + 1) / P.N := by positivity
  have h2 : ((d : ℝ) + 1) / P.N ≤ 1 := by rw [div_le_one hN]; exact hd
  have h3 : 0 ≤ (d : ℝ) / P.N := by positivity
  have h4 : (d : ℝ) / P.N ≤ 1 := by rw [div_le_one hN]; linarith
  have e : share P d i j = ((d : ℝ) + 1) / P.N * i + (d : ℝ) / P.N * j := by unfold share; field_simp; ring
  split_ifs
  · rw [e]; exact bound _ _ h1 h2 h3 h4
  · rw [e, show i + j - (((d : ℝ) + 1) / P.N * i + (d : ℝ) / P.N * j) = (1 - ((d : ℝ) + 1) / P.N) * i + (1 - (d : ℝ) / P.N) * j by ring]
    exact bound _ _ (by linarith) (by linarith) (by linarith) (by linarith)

/-- The actions after one more slot. -/
theorem run_succ_snd (k : ℕ) (z : State ℓ) :
    (run P (k + 1) z).2 = slotJ P (k + 1) (digits P (k + 1) (run P k z).1) (run P k z).2 := slotMap_snd P (k + 1) (run P k z)

variable [NeZero ℓ]

/-- Actions tested with a real function. -/
def tst (f : Atom ℓ → ℝ) (J : Field ℓ) : ℝ := ∑ a, f a * J a

theorem tst_slotJ (k : ℕ) (f : Atom ℓ → ℝ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) :
    tst f (slotJ P k c J) = tst (pop P k f) J +
      ∑ x : ZMod ℓ, (f (first k x) - f (second k x)) * ((J (first k x) + J (second k x)) / P.N) * dev P.N (c x) := by
  unfold tst
  rw [sum_pairs k, sum_pairs k, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slotJ_first, slotJ_second, share_eq]
  simp only [pop, partner_first, partner_second]
  ring

/-- Mean of a tested action over the digits of a slot. -/
theorem mean_tst (k : ℕ) (f : Atom ℓ → ℝ) (J : Field ℓ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, tst f (slotJ P k c J) = tst (pop P k f) J := by
  have : Nonempty (Fin P.N) := ⟨⟨0, by have := P.hN; omega⟩⟩
  simp_rw [tst_slotJ]
  have h := mean_lin (ι := ZMod ℓ) (tst (pop P k f) J)
    (fun x => (f (first k x) - f (second k x)) * ((J (first k x) + J (second k x)) / P.N)) (sum_dev P.N)
  rwa [Fintype.card_fin, ZMod.card] at h

/-- Mean square of a tested action over the digits of a slot. -/
theorem mean_tst_sq (k : ℕ) (f : Atom ℓ → ℝ) (J : Field ℓ) :
    ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, tst f (slotJ P k c J) ^ 2 = tst (pop P k f) J ^ 2 +
      P.σ * (1 - P.σ) / 3 * ∑ x : ZMod ℓ, (f (first k x) - f (second k x)) ^ 2 * (J (first k x) + J (second k x)) ^ 2 := by
  have : Nonempty (Fin P.N) := ⟨⟨0, by have := P.hN; omega⟩⟩
  simp_rw [tst_slotJ]
  have h := mean_sq (ι := ZMod ℓ) (tst (pop P k f) J)
    (fun x => (f (first k x) - f (second k x)) * ((J (first k x) + J (second k x)) / P.N))
    (sum_dev P.N) (by rw [Fintype.card_fin]; exact sum_dev_sq P.N)
  rw [Fintype.card_fin, ZMod.card] at h
  rw [h, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have := P.N_pos.ne'
  unfold Params.σ
  field_simp
  ring

/-- The walk multiplies the alternating sign by `1/N`. -/
theorem tst_pop_alt (k : ℕ) (J : Field ℓ) : tst (pop P k alt) J = 1 / P.N * tst alt J := by
  unfold tst
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := P.two_σ_sub_one
  unfold pop
  rw [alt_partner]
  linear_combination -(alt a * J a) * h

theorem sum_pop (k : ℕ) (f : Atom ℓ → ℝ) : ∑ a, pop P k f a = ∑ a, f a := by
  rw [sum_pairs k, sum_pairs k f]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pop, partner_first, partner_second]
  ring

theorem sum_pop_sq (k : ℕ) (f : Atom ℓ → ℝ) :
    ∑ a, pop P k f a ^ 2 + 2 * P.σ * (1 - P.σ) * ∑ x : ZMod ℓ, (f (first k x) - f (second k x)) ^ 2 = ∑ a, f a ^ 2 := by
  rw [sum_pairs k, sum_pairs k (fun a => f a ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pop, partner_first, partner_second]
  ring

/-- The current is a difference of the alternating sums before and after the slot. -/
theorem current_succ (k : ℕ) (z : State ℓ) :
    current P (k + 1) z = P.ω / 2 * (-1) ^ (k + 1) * (tst alt (run P k z).2 - tst alt (run P (k + 1) z).2) := by
  have h : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  unfold current tst
  rw [Nat.add_sub_cancel, sum_pairs (k + 1), sum_pairs (k + 1), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [run_succ_snd, slotJ_second, slotJ_first, alt_first, alt_second]
  generalize share P _ _ _ = i'
  linear_combination -(P.ω * ((run P k z).2 (first (k + 1) x) - i')) * h

/-! ### Measurability, and integrals over an average of images -/

theorem isProb_phases : IsProbabilityMeasure (phases ℓ) := by
  have : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
  unfold phases; infer_instance

omit [NeZero ℓ] in
theorem measurable_slotJ (k : ℕ) (c : ZMod ℓ → Fin P.N) : Measurable (slotJ P k c : Field ℓ → Field ℓ) := by
  refine measurable_pi_iff.mpr fun a => ?_
  unfold slotJ share
  split_ifs <;> fun_prop

theorem measurable_tst (f : Atom ℓ → ℝ) : Measurable (tst f : Field ℓ → ℝ) := by
  unfold tst; fun_prop

theorem measurable_slotMap (hF : FreshDigits P) (k : ℕ) : Measurable (slotMap P k : State ℓ → State ℓ) :=
  (hF ℓ inferInstance Unit inferInstance k 0 inferInstance).1

theorem measurable_run (hF : FreshDigits P) (k : ℕ) : Measurable (run P k : State ℓ → State ℓ) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact (measurable_slotMap P hF (k + 1)).comp ih

section average
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

omit [NeZero ℓ] in
theorem inv_pow_ne_top : ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ ≠ ⊤ := by
  have := P.hN
  exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))

theorem isFiniteMeasure_avg (g : (ZMod ℓ → Fin P.N) → α → β) (ν : Measure α) [IsFiniteMeasure ν] : IsFiniteMeasure (avg P g ν) := by
  unfold avg
  exact Measure.smul_finite _ (inv_pow_ne_top P)

/-- Integral with respect to an average over the digits. -/
theorem integral_avg (ν : Measure α) {g : (ZMod ℓ → Fin P.N) → α → β} (hg : ∀ c, Measurable (g c)) {F : β → ℝ} (hF : Measurable F)
    (hi : Integrable F (avg P g ν)) : ∫ b, F b ∂(avg P g ν) = ∫ a, ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, F (g c a) ∂ν := by
  have h0 : ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  unfold avg at hi ⊢
  have h2 : ∀ c ∈ (Finset.univ : Finset (ZMod ℓ → Fin P.N)), Integrable F (Measure.map (g c) ν) :=
    integrable_finsetSum_measure.mp ((integrable_smul_measure h0 (inv_pow_ne_top P)).mp hi)
  have h3 : ∀ c ∈ (Finset.univ : Finset (ZMod ℓ → Fin P.N)), Integrable (fun a => F (g c a)) ν := fun c hc =>
    (integrable_map_measure hF.aestronglyMeasurable (hg c).aemeasurable).mp (h2 c hc)
  rw [integral_smul_measure, integral_finsetSum_measure h2, integral_const_mul, integral_finsetSum _ h3]
  have h4 : (((P.N : ℝ≥0∞) ^ ℓ)⁻¹).toReal = ((P.N : ℝ) ^ ℓ)⁻¹ := by simp
  rw [h4, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun c _ => integral_map (hg c).aemeasurable hF.aestronglyMeasurable

end average

/-! ### The phases stay fresh -/

section fresh
variable {β : Type} [MeasurableSpace β]

/-- After `k` slots the phases are uniform and independent of `b` and of the actions. -/
def Fresh (μ : Measure (State ℓ)) (b : State ℓ → β) (k : ℕ) : Prop :=
  Measure.map (fun z => ((run P k z).1, (b z, (run P k z).2))) μ = (phases ℓ).prod (Measure.map (fun z => (b z, (run P k z).2)) μ)

variable {P} {μ : Measure (State ℓ)} [IsFiniteMeasure μ] {b : State ℓ → β} {k : ℕ}

/-- One slot: the phases stay fresh, and the digits that produce the new actions are uniform and independent of `b` and of the old actions. -/
theorem Fresh.step (hF : FreshDigits P) (hb : Measurable b) (h : Fresh P μ b k) :
    Fresh P μ b (k + 1) ∧ Measure.map (fun z => (b z, (run P (k + 1) z).2)) μ =
      avg P (fun c v => (v.1, slotJ P (k + 1) c v.2)) (Measure.map (fun z => (b z, (run P k z).2)) μ) := by
  have hR := measurable_run P hF (ℓ := ℓ) k
  have hR' := measurable_run P hF (ℓ := ℓ) (k + 1)
  have hp := isProb_phases (ℓ := ℓ)
  have hm : Measurable fun z => ((run P k z).1, (b z, (run P k z).2)) := hR.fst.prodMk (hb.prodMk hR.snd)
  have hm' : Measurable fun z => ((run P (k + 1) z).1, (b z, (run P (k + 1) z).2)) := hR'.fst.prodMk (hb.prodMk hR'.snd)
  have hν : IsFiniteMeasure (Measure.map (fun z => (b z, (run P k z).2)) μ) := inferInstance
  unfold Fresh at h ⊢
  generalize Measure.map (fun z => (b z, (run P k z).2)) μ = ν at h hν ⊢
  obtain ⟨h1, h2⟩ := hF ℓ inferInstance β inferInstance (k + 1) ν hν
  have hν' := isFiniteMeasure_avg P (ℓ := ℓ) (fun c (v : β × Field ℓ) => (v.1, slotJ P (k + 1) c v.2)) ν
  have hs : Measurable fun w : Field ℓ × (β × Field ℓ) => slotMap P (k + 1) (w.1, w.2.2) :=
    h1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hΦ : Measurable fun w : Field ℓ × (β × Field ℓ) =>
      ((slotMap P (k + 1) (w.1, w.2.2)).1, (w.2.1, (slotMap P (k + 1) (w.1, w.2.2)).2)) :=
    hs.fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hs.snd)
  -- the joint law after the slot
  have key : Measure.map (fun z => ((run P (k + 1) z).1, (b z, (run P (k + 1) z).2))) μ =
      (phases ℓ).prod (avg P (fun c v => (v.1, slotJ P (k + 1) c v.2)) ν) := by
    rw [← h2, ← h, Measure.map_map hΦ hm]
    rfl
  -- its second marginal
  have e : Measure.map (fun z => (b z, (run P (k + 1) z).2)) μ = avg P (fun c v => (v.1, slotJ P (k + 1) c v.2)) ν := by
    have h3 := congrArg (Measure.map Prod.snd) key
    rw [Measure.map_map measurable_snd hm', Measure.map_snd_prod, measure_univ, one_smul] at h3
    exact h3
  exact ⟨by rw [key, e], e⟩

/-- The random variable `b` may be replaced by a function of `b` and of the present actions. -/
theorem Fresh.extend (hF : FreshDigits P) {γ : Type} [MeasurableSpace γ] {g : β × Field ℓ → γ} (hg : Measurable g) (hb : Measurable b)
    (h : Fresh P μ b k) : Fresh P μ (fun z => g (b z, (run P k z).2)) k := by
  have hR := measurable_run P hF (ℓ := ℓ) k
  have hp := isProb_phases (ℓ := ℓ)
  have hH : Measurable fun v : β × Field ℓ => (g v, v.2) := hg.prodMk measurable_snd
  have hm : Measurable fun z => ((run P k z).1, (b z, (run P k z).2)) := hR.fst.prodMk (hb.prodMk hR.snd)
  have hm2 : Measurable fun z => (b z, (run P k z).2) := hb.prodMk hR.snd
  unfold Fresh at h ⊢
  have e1 : Measure.map (fun z => ((run P k z).1, (g (b z, (run P k z).2), (run P k z).2))) μ =
      Measure.map (Prod.map id fun v : β × Field ℓ => (g v, v.2)) (Measure.map (fun z => ((run P k z).1, (b z, (run P k z).2))) μ) := by
    rw [Measure.map_map (measurable_id.prodMap hH) hm]; rfl
  rw [e1, h, ← Measure.map_prod_map _ _ measurable_id hH, Measure.map_id, Measure.map_map hH hm2]
  rfl

/-- The integral of a function of `b` and of the actions after a slot is the integral of its mean over the digits of the slot. -/
theorem Fresh.integral (hF : FreshDigits P) (hb : Measurable b) (h : Fresh P μ b k) {F : β × Field ℓ → ℝ} (hFm : Measurable F)
    (hi : Integrable (fun z => F (b z, (run P (k + 1) z).2)) μ) :
    ∫ z, F (b z, (run P (k + 1) z).2) ∂μ =
      ∫ z, ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, F (b z, slotJ P (k + 1) c (run P k z).2) ∂μ := by
  have hm := hb.prodMk (measurable_run P hF (ℓ := ℓ) k).snd
  have hm' := hb.prodMk (measurable_run P hF (ℓ := ℓ) (k + 1)).snd
  have hg : ∀ c : ZMod ℓ → Fin P.N, Measurable fun v : β × Field ℓ => (v.1, slotJ P (k + 1) c v.2) := fun c =>
    measurable_fst.prodMk ((measurable_slotJ P (k + 1) c).comp measurable_snd)
  have hi' := (integrable_map_measure hFm.aestronglyMeasurable hm'.aemeasurable).mpr hi
  have h2 : Measurable fun v : β × Field ℓ => ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, F (v.1, slotJ P (k + 1) c v.2) :=
    (Finset.measurable_sum _ fun c _ => hFm.comp (hg c)).const_mul _
  rw [← integral_map hm'.aemeasurable (f := F) hFm.aestronglyMeasurable]
  rw [(h.step hF hb).2] at hi' ⊢
  rw [integral_avg P _ hg hFm hi', integral_map hm.aemeasurable h2.aestronglyMeasurable]

end fresh

/-! ### The equilibrium state -/

/-- The equilibrium state at temperature `T`. -/
abbrev eqS (ℓ : ℕ) [NeZero ℓ] (T : ℝ) : Measure (State ℓ) := localGibbs P fun _ => T

variable {T : ℝ}

theorem isProb_eqS (hT : 0 < T) : IsProbabilityMeasure (eqS P ℓ T) := by
  have := isProb_phases (ℓ := ℓ)
  have := isProb_actions P (t := fun _ : Atom ℓ => T) fun _ => hT
  unfold eqS localGibbs; infer_instance

theorem fresh_zero (hT : 0 < T) : Fresh P (eqS P ℓ T) (fun _ => ()) 0 := by
  have := isProb_phases (ℓ := ℓ)
  have := isProb_actions P (t := fun _ : Atom ℓ => T) fun _ => hT
  have hJ : Measurable fun J : Field ℓ => ((), J) := measurable_const.prodMk measurable_id
  have e1 : Measure.map (fun z : State ℓ => ((), z.2)) ((phases ℓ).prod (actions P fun _ => T)) =
      Measure.map (fun J : Field ℓ => ((), J)) (actions P fun _ => T) := by
    rw [show (fun z : State ℓ => ((), z.2)) = (fun J : Field ℓ => ((), J)) ∘ Prod.snd from rfl, ← Measure.map_map hJ measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  show Measure.map (Prod.map id fun J : Field ℓ => ((), J)) ((phases ℓ).prod (actions P fun _ => T)) =
    (phases ℓ).prod (Measure.map (fun z : State ℓ => ((), z.2)) ((phases ℓ).prod (actions P fun _ => T)))
  rw [e1, ← Measure.map_prod_map _ _ measurable_id hJ, Measure.map_id]

theorem fresh_unit (hF : FreshDigits P) (hT : 0 < T) (k : ℕ) : Fresh P (eqS P ℓ T) (fun _ => ()) k := by
  have := isProb_eqS P (ℓ := ℓ) hT
  induction k with
  | zero => exact fresh_zero P hT
  | succ k ih => exact (ih.step hF measurable_const).1

/-- The phases after slot `j + m` are independent of every function of the actions after slot `j`. -/
theorem fresh_past (hF : FreshDigits P) (hT : 0 < T) {g : Field ℓ → ℝ} (hg : Measurable g) (j m : ℕ) :
    Fresh P (eqS P ℓ T) (fun z => g (run P j z).2) (j + m) := by
  have := isProb_eqS P (ℓ := ℓ) hT
  induction m with
  | zero => exact (fresh_unit P hF hT j).extend hF (g := fun v : Unit × Field ℓ => g v.2) (hg.comp measurable_snd) measurable_const
  | succ m ih => exact (ih.step hF (hg.comp (measurable_run P hF j).snd)).1

/-! ### Second moments in equilibrium -/

/-- All actions are square integrable at all times. -/
theorem memLp_act (hF : FreshDigits P) (hT : 0 < T) (k : ℕ) (a : Atom ℓ) : MemLp (fun z : State ℓ => (run P k z).2 a) 2 (eqS P ℓ T) := by
  have := isProb_phases (ℓ := ℓ)
  have := isProb_actions P (t := fun _ : Atom ℓ => T) fun _ => hT
  induction k generalizing a with
  | zero =>
    have h : MemLp (fun J : Field ℓ => J a) 2 (actions P fun _ => T) := by
      rw [memLp_two_iff_integrable_sq (measurable_pi_apply a).aestronglyMeasurable]
      simpa only [sq] using (actions_mul P (fun _ => hT) a a).1
    exact h.comp_measurePreserving measurePreserving_snd
  | succ k ih =>
    refine ((ih (first (k + 1) (pairOf (k + 1) a))).norm.add (ih (second (k + 1) (pairOf (k + 1) a))).norm).mono
      ((measurable_pi_apply a).comp (measurable_run P hF (k + 1)).snd).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [run_succ_snd]
    exact (abs_slotJ_le P (k + 1) _ _ a).trans (le_abs_self _)

theorem memLp_tst (hF : FreshDigits P) (hT : 0 < T) (k : ℕ) (f : Atom ℓ → ℝ) :
    MemLp (fun z : State ℓ => tst f (run P k z).2) 2 (eqS P ℓ T) :=
  memLp_finsetSum _ fun a _ => (memLp_act P hF hT k a).const_mul (f a)

/-- The second moments of the actions are the same after every slot. Since `f` is arbitrary, this says `E J_a J_b = (T/ω)² (1 + δ_ab)`. -/
theorem second_moment (hF : FreshDigits P) (hT : 0 < T) (k : ℕ) (f : Atom ℓ → ℝ) :
    ∫ z : State ℓ, tst f (run P k z).2 ^ 2 ∂(eqS P ℓ T) = (T / P.ω) ^ 2 * ((∑ a, f a) ^ 2 + ∑ a, f a ^ 2) := by
  have hp := isProb_phases (ℓ := ℓ)
  have ha := isProb_actions P (t := fun _ : Atom ℓ => T) fun _ => hT
  have hμ := isProb_eqS P (ℓ := ℓ) hT
  induction k generalizing f with
  | zero =>
    -- the initial actions are independent and exponential
    show ∫ z : State ℓ, tst f z.2 ^ 2 ∂((phases ℓ).prod (actions P fun _ => T)) = _
    rw [integral_fun_snd (fun J : Field ℓ => tst f J ^ 2)]
    have hab := fun a b : Atom ℓ => actions_mul P (t := fun _ => T) (fun _ => hT) a b
    have e : ∀ J : Field ℓ, tst f J ^ 2 = ∑ a, ∑ b, f a * f b * (J a * J b) := by
      intro J
      unfold tst
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hab a b).1.const_mul _]
    simp_rw [integral_finsetSum _ fun b _ => (hab _ b).1.const_mul _, integral_const_mul, (hab _ _).2]
    have e2 : ∀ a b : Atom ℓ, f a * f b * ((if a = b then 2 else 1) * (T / P.ω) * (T / P.ω)) =
        (T / P.ω) ^ 2 * (f a * f b) + if a = b then (T / P.ω) ^ 2 * f a ^ 2 else 0 := by
      intro a b
      split_ifs with h
      · rw [← h]; ring
      · ring
    simp_rw [e2, Finset.sum_add_distrib]
    simp only [probReal_univ, one_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [mul_add, sq (∑ a, f a), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  | succ k ih =>
    -- the energy of a pair before the slot: the induction hypothesis for the indicator function of the pair
    have pair : ∀ x : ZMod ℓ,
        Integrable (fun z : State ℓ => ((run P k z).2 (first (k + 1) x) + (run P k z).2 (second (k + 1) x)) ^ 2) (eqS P ℓ T) ∧
        ∫ z : State ℓ, ((run P k z).2 (first (k + 1) x) + (run P k z).2 (second (k + 1) x)) ^ 2 ∂(eqS P ℓ T) = 6 * (T / P.ω) ^ 2 := by
      intro x
      refine ⟨((memLp_act P hF hT k _).add (memLp_act P hF hT k _)).integrable_sq, ?_⟩
      have h := ih fun a => if pairOf (k + 1) a = x then 1 else 0
      have e : ∀ J : Field ℓ, tst (fun a => if pairOf (k + 1) a = x then 1 else 0) J = J (first (k + 1) x) + J (second (k + 1) x) := by
        intro J
        unfold tst
        rw [sum_pairs (k + 1)]
        simp [Finset.sum_add_distrib]
      simp_rw [e] at h
      rw [h, sum_pairs (k + 1), sum_pairs (k + 1)]
      simp [Finset.sum_add_distrib]
      ring
    -- average over the digits of the slot, then the induction hypothesis for `pop f`
    have h := (fresh_unit P (ℓ := ℓ) hF hT k).integral hF measurable_const (F := fun v => tst f v.2 ^ 2)
      (((measurable_tst f).comp measurable_snd).pow_const 2) (memLp_tst P hF hT (k + 1) f).integrable_sq
    simp only [mean_tst_sq] at h
    rw [h, integral_add (memLp_tst P hF hT k _).integrable_sq
      ((integrable_finsetSum _ fun x _ => (pair x).1.const_mul _).const_mul _), ih, integral_const_mul,
      integral_finsetSum _ fun x _ => (pair x).1.const_mul _]
    simp_rw [integral_const_mul, (pair _).2]
    rw [← Finset.sum_mul, sum_pop, ← sum_pop_sq P (k + 1) f]
    ring

theorem sum_alt : ∑ a : Atom ℓ, alt a = 0 := by
  rw [sum_pairs 0]; simp [alt_first, alt_second]

theorem sum_alt_sq : ∑ a : Atom ℓ, alt a ^ 2 = 2 * ℓ := by
  have h : ∀ a : Atom ℓ, alt a ^ 2 = 1 := fun a => by unfold alt; split_ifs <;> norm_num
  simp_rw [h]
  simp [ZMod.card, mul_comm]

/-- In every slot the correlation of the alternating sum with its earlier value loses the factor `N`. -/
theorem corr (hF : FreshDigits P) (hT : 0 < T) (j m : ℕ) :
    ∫ z : State ℓ, tst alt (run P j z).2 * tst alt (run P (j + m) z).2 ∂(eqS P ℓ T) = (1 / (P.N : ℝ)) ^ m * (2 * ℓ * (T / P.ω) ^ 2) := by
  have hμ := isProb_eqS P (ℓ := ℓ) hT
  induction m with
  | zero =>
    have h := second_moment P (ℓ := ℓ) hF hT j alt
    rw [sum_alt, sum_alt_sq] at h
    simp only [add_zero, ← sq]
    rw [h]; ring
  | succ m ih =>
    have hb : Measurable fun z : State ℓ => tst alt (run P j z).2 := (measurable_tst alt).comp (measurable_run P hF j).snd
    have h := (fresh_past P (ℓ := ℓ) hF hT (measurable_tst alt) j m).integral hF hb
      (F := fun v => v.1 * tst alt v.2) (measurable_fst.mul ((measurable_tst alt).comp measurable_snd))
      ((memLp_tst P hF hT j alt).integrable_mul (memLp_tst P hF hT (j + m + 1) alt))
    have e : ∀ z : State ℓ,
        ((P.N : ℝ) ^ ℓ)⁻¹ * ∑ c : ZMod ℓ → Fin P.N, tst alt (run P j z).2 * tst alt (slotJ P (j + m + 1) c (run P (j + m) z).2) =
          1 / P.N * (tst alt (run P j z).2 * tst alt (run P (j + m) z).2) := by
      intro z
      rw [← Finset.mul_sum, mul_left_comm, mean_tst, tst_pop_alt]; ring
    simp only [e] at h
    rw [show j + (m + 1) = j + m + 1 from rfl, h, integral_const_mul, ih]
    ring

/-! ### Correlations of the currents -/

theorem integral_sub_mul_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c d : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hc : MemLp c 2 μ) (hd : MemLp d 2 μ) : ∫ z, (a z - b z) * (c z - d z) ∂μ =
      ∫ z, a z * c z ∂μ - ∫ z, a z * d z ∂μ - ∫ z, b z * c z ∂μ + ∫ z, b z * d z ∂μ := by
  have h1 : Integrable (fun z => a z * c z) μ := ha.integrable_mul hc
  have h2 : Integrable (fun z => a z * d z) μ := ha.integrable_mul hd
  have h3 : Integrable (fun z => b z * c z) μ := hb.integrable_mul hc
  have h4 : Integrable (fun z => b z * d z) μ := hb.integrable_mul hd
  have h12 : Integrable (fun z => a z * c z - a z * d z) μ := h1.sub h2
  have h123 : Integrable (fun z => a z * c z - a z * d z - b z * c z) μ := h12.sub h3
  rw [← integral_sub h1 h2, ← integral_sub h12 h3, ← integral_add h123 h4]
  congr 1
  funext z
  ring

theorem memLp_current (hF : FreshDigits P) (hT : 0 < T) (k : ℕ) : MemLp (current P k : State ℓ → ℝ) 2 (eqS P ℓ T) := by
  cases k with
  | zero =>
    have h : (current P 0 : State ℓ → ℝ) = fun _ => 0 := by funext z; simp [current]
    rw [h]; exact MemLp.zero
  | succ k =>
    rw [show (current P (k + 1) : State ℓ → ℝ) = _ from funext (current_succ P k)]
    exact ((memLp_tst P hF hT k alt).sub (memLp_tst P hF hT (k + 1) alt)).const_mul _

/-- Variance of the energy that passes in one slot. -/
theorem var_current (hF : FreshDigits P) (hT : 0 < T) (j : ℕ) :
    ∫ z : State ℓ, current P (j + 1) z ^ 2 ∂(eqS P ℓ T) = 2 * ℓ * T ^ 2 * P.σ := by
  have hs : ((-1 : ℝ) ^ (j + 1)) * (-1) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
  have e : ∀ z : State ℓ, current P (j + 1) z ^ 2 = P.ω ^ 2 / 4 *
      ((tst alt (run P j z).2 - tst alt (run P (j + 1) z).2) * (tst alt (run P j z).2 - tst alt (run P (j + 1) z).2)) := by
    intro z
    rw [current_succ]
    linear_combination P.ω ^ 2 / 4 * (tst alt (run P j z).2 - tst alt (run P (j + 1) z).2) ^ 2 * hs
  have L := fun k => memLp_tst P (ℓ := ℓ) hF hT k alt
  have h0 := corr P (ℓ := ℓ) hF hT j 0
  have h1 := corr P (ℓ := ℓ) hF hT j 1
  have h2 := corr P (ℓ := ℓ) hF hT (j + 1) 0
  have h3 : ∫ z : State ℓ, tst alt (run P (j + 1) z).2 * tst alt (run P j z).2 ∂(eqS P ℓ T) =
      ∫ z : State ℓ, tst alt (run P j z).2 * tst alt (run P (j + 1) z).2 ∂(eqS P ℓ T) := by
    congr 1; funext z; ring
  simp only [add_zero] at h0 h2
  simp_rw [e]
  rw [integral_const_mul, integral_sub_mul_sub (L j) (L (j + 1)) (L j) (L (j + 1)), h3, h0, h1, h2]
  have hω := P.hω.ne'
  have hN := P.N_pos.ne'
  unfold Params.σ
  field_simp
  ring

/-- Covariance of the energies that pass in two different slots. -/
theorem cov_current (hF : FreshDigits P) (hT : 0 < T) (j n : ℕ) :
    ∫ z : State ℓ, current P (j + 1) z * current P (j + 1 + 1 + n) z ∂(eqS P ℓ T) = 2 * ℓ * T ^ 2 * P.σ ^ 2 * (-1 / (P.N : ℝ)) ^ n := by
  have hs : ((-1 : ℝ) ^ (j + 1)) * (-1) ^ (j + 1) = 1 := by rw [← mul_pow]; norm_num
  have e : ∀ z : State ℓ, current P (j + 1) z * current P (j + 1 + 1 + n) z = -(-1) ^ n * (P.ω ^ 2 / 4) *
      ((tst alt (run P j z).2 - tst alt (run P (j + 1) z).2) * (tst alt (run P (j + (1 + n)) z).2 - tst alt (run P (j + (2 + n)) z).2)) := by
    intro z
    rw [show j + 1 + 1 + n = j + (1 + n) + 1 by ring, current_succ, current_succ, show j + (1 + n) + 1 = j + (2 + n) by ring]
    have h1 : (-1 : ℝ) ^ (j + (2 + n)) = -(-1) ^ (j + 1) * (-1) ^ n := by ring
    rw [h1]
    linear_combination -(-1) ^ n * (P.ω ^ 2 / 4) * (tst alt (run P j z).2 - tst alt (run P (j + 1) z).2) *
      (tst alt (run P (j + (1 + n)) z).2 - tst alt (run P (j + (2 + n)) z).2) * hs
  have L := fun k => memLp_tst P (ℓ := ℓ) hF hT k alt
  have h1 := corr P (ℓ := ℓ) hF hT j (1 + n)
  have h2 := corr P (ℓ := ℓ) hF hT j (2 + n)
  have h3 := corr P (ℓ := ℓ) hF hT (j + 1) n
  have h4 := corr P (ℓ := ℓ) hF hT (j + 1) (1 + n)
  rw [show j + 1 + n = j + (1 + n) by ring] at h3
  rw [show j + 1 + (1 + n) = j + (2 + n) by ring] at h4
  simp_rw [e]
  rw [integral_const_mul, integral_sub_mul_sub (L j) (L (j + 1)) (L _) (L _), h1, h2, h3, h4]
  have hω := P.hω.ne'
  have hN := P.N_pos.ne'
  rw [show -1 / (P.N : ℝ) = -1 * (1 / P.N) by ring, mul_pow, pow_add, pow_add]
  generalize (1 / (P.N : ℝ)) ^ n = u
  unfold Params.σ
  field_simp
  ring

/-! ### The integrated current -/

theorem D_mul_one_sub : P.D * (1 - P.σ) = P.σ / 2 := by
  have h1 : 1 - P.σ ≠ 0 := by have := P.σ_lt_one; linarith
  rw [P.D_eq]; field_simp

theorem D_mul_one_add : P.D * (1 - -1 / (P.N : ℝ)) = P.σ := by
  have h := P.two_σ_sub_one
  rw [← h]; linear_combination 2 * D_mul_one_sub P

/-- Correlation of the sum of the first `K` currents with a later current. -/
theorem corr_sum (hF : FreshDigits P) (hT : 0 < T) (K n : ℕ) :
    ∫ z : State ℓ, (∑ k ∈ Finset.Icc 1 K, current P k z) * current P (K + 1 + n) z ∂(eqS P ℓ T) =
      2 * ℓ * T ^ 2 * (P.σ * P.D) * ((-1 / (P.N : ℝ)) ^ n * (1 - (-1 / (P.N : ℝ)) ^ K)) := by
  induction K generalizing n with
  | zero => simp
  | succ K ih =>
    have L := fun k => memLp_current P (ℓ := ℓ) hF hT k
    have h1 : Integrable (fun z : State ℓ => (∑ k ∈ Finset.Icc 1 K, current P k z) * current P (K + 1 + (n + 1)) z) (eqS P ℓ T) :=
      (memLp_finsetSum _ fun k _ => L k).integrable_mul (L _)
    have h2 : Integrable (fun z : State ℓ => current P (K + 1) z * current P (K + 1 + 1 + n) z) (eqS P ℓ T) := (L _).integrable_mul (L _)
    have e : ∀ z : State ℓ, (∑ k ∈ Finset.Icc 1 (K + 1), current P k z) * current P (K + 1 + 1 + n) z =
        (∑ k ∈ Finset.Icc 1 K, current P k z) * current P (K + 1 + (n + 1)) z + current P (K + 1) z * current P (K + 1 + 1 + n) z := by
      intro z
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, show K + 1 + (n + 1) = K + 1 + 1 + n by ring]
    simp_rw [e]
    rw [integral_add h1 h2, ih, cov_current P hF hT]
    have h := D_mul_one_add P
    generalize -1 / (P.N : ℝ) = ρ at h ⊢
    linear_combination -(2 * ℓ * T ^ 2 * P.σ * ρ ^ n) * h

/-- Mean square of the energy that passes in the first `K` slots. The formula is exact for every `K` and every size of the ring. -/
theorem mean_sq_sum (hF : FreshDigits P) (hT : 0 < T) (K : ℕ) :
    ∫ z : State ℓ, (∑ k ∈ Finset.Icc 1 K, current P k z) ^ 2 ∂(eqS P ℓ T) =
      4 * ℓ * T ^ 2 * (K * P.D - P.D ^ 2 * (1 - (-1 / (P.N : ℝ)) ^ K)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have L := fun k => memLp_current P (ℓ := ℓ) hF hT k
    have hS : MemLp (fun z : State ℓ => ∑ k ∈ Finset.Icc 1 K, current P k z) 2 (eqS P ℓ T) := memLp_finsetSum _ fun k _ => L k
    have h1 := hS.integrable_sq
    have h2 : Integrable (fun z : State ℓ => (∑ k ∈ Finset.Icc 1 K, current P k z) * current P (K + 1 + 0) z) (eqS P ℓ T) :=
      hS.integrable_mul (L _)
    have h3 := (L (K + 1)).integrable_sq
    have h12 : Integrable (fun z : State ℓ => (∑ k ∈ Finset.Icc 1 K, current P k z) ^ 2 +
        2 * ((∑ k ∈ Finset.Icc 1 K, current P k z) * current P (K + 1 + 0) z)) (eqS P ℓ T) := h1.add (h2.const_mul 2)
    have e : ∀ z : State ℓ, (∑ k ∈ Finset.Icc 1 (K + 1), current P k z) ^ 2 = (∑ k ∈ Finset.Icc 1 K, current P k z) ^ 2 +
        2 * ((∑ k ∈ Finset.Icc 1 K, current P k z) * current P (K + 1 + 0) z) + current P (K + 1) z ^ 2 := by
      intro z
      rw [Finset.sum_Icc_succ_top (by omega), add_zero]; ring
    simp_rw [e]
    rw [integral_add h12 h3, integral_add h1 (h2.const_mul 2), integral_const_mul, ih, corr_sum P hF hT, var_current P hF hT]
    have h := D_mul_one_add P
    have h' := D_mul_one_sub P
    push_cast
    generalize -1 / (P.N : ℝ) = ρ at h ⊢
    linear_combination 4 * ℓ * T ^ 2 * P.D * ρ ^ K * h - 4 * ℓ * T ^ 2 * h'

end GreenKuboAux

variable (P : Params)

/-- **Green–Kubo formula, correlations.** In equilibrium at temperature `T` the energy that passes in one slot has the variance `2 ℓ T² σ`, and the energies
that pass in the slots `j < k` have the covariance `2 ℓ T² σ² (-1/N)^(k-j-1)`. -/
theorem correlation (hF : FreshDigits P) : CorrelationStatement P := by
  intro T hT ℓ _ j hj
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact ⟨GreenKuboAux.var_current P hF hT j, GreenKuboAux.cov_current P hF hT j⟩

/-- **Green–Kubo formula.** For every size of the ring, the sum of the correlations of the current over all later slots, with half of the term of the same slot,
is `2 ℓ T² D`, and the mean square of the integrated current of `K` slots divided by `2 K (2ℓ) T²` tends to `D`. -/
theorem greenKubo (hF : FreshDigits P) : GreenKuboStatement P := by
  intro T hT ℓ _
  have hN := P.two_le_N
  have hρ : |(-1 / (P.N : ℝ))| < 1 := by
    rw [abs_div, abs_neg, abs_one, Nat.abs_cast, div_lt_one (by linarith)]; linarith
  constructor
  · -- the geometric series has the sum `1 / (1 + 1/N)`, and `σ² / (1 + 1/N) = D - σ/2`
    intro j hj
    obtain ⟨h1, h2⟩ := correlation P hF T hT ℓ inferInstance j hj
    rw [h1]
    simp_rw [h2]
    have h3 : 0 < 1 - -1 / (P.N : ℝ) := by have := (abs_lt.mp hρ).2; linarith
    have e : 2 * ℓ * T ^ 2 * P.D - 2 * ℓ * T ^ 2 * P.σ / 2 = 2 * ℓ * T ^ 2 * P.σ ^ 2 * (1 - -1 / (P.N : ℝ))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ h3.ne']
      linear_combination 2 * ℓ * T ^ 2 * ((1 - -1 / (P.N : ℝ)) * GreenKuboAux.D_mul_one_sub P + P.σ * GreenKuboAux.D_mul_one_add P)
    rw [e]
    exact (hasSum_geometric_of_abs_lt_one hρ).mul_left _
  · -- the quotient is `D - D² (1 - (-1/N)^K) / K`
    have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
    have hlim : Tendsto (fun K : ℕ => P.D - P.D ^ 2 * ((1 - (-1 / (P.N : ℝ)) ^ K) * (K : ℝ)⁻¹)) atTop (𝓝 P.D) := by
      have h := (((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ).const_sub 1).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul
        (P.D ^ 2)
      simpa using h.const_sub P.D
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [GreenKuboAux.mean_sq_sum P hF hT K]
    field_simp
    ring

end Osc
