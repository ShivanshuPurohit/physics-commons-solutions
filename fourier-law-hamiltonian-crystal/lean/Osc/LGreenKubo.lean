import Osc.LMoments
import Osc.Digits
import Osc.GreenKubo

/-!
# The Green–Kubo formula for the chain with local clocks

Let `S` be the energy that has passed to the right in the contacts of a list, and `e_y = ω J_y` the energy of the atom `y` after these contacts. The digits
of the contacts are independent and uniform (`FreshL`). So `(S, J)` has the law `lawS` (`map_passed`), and every contact is an average over its digit
(`integral_avgL`).

In equilibrium at temperature `T` the second moments `E e_y e_z = T² (1 + δ_yz)` never change. A contact of the bond `x` changes `U = E S²` and
`c y = E S e_y` to

  `U' = U + 2 σ T² + 2 σ (c x - c (x + 1))`,
  `c' x = (1 - σ) c x + σ c (x + 1) - σ T²`,   `c' (x + 1) = σ c x + (1 - σ) c (x + 1) + σ T²`

(`Second.step`). All these moments are treated at once, as the mean square of a general linear function `a S + ∑ f y e_y`.

Let `sgn y` be `1` if the last contact of the atom `y` was with its right neighbour and `-1` if it was with its left neighbour. An atom meets its neighbours in
turn. So `sgn x = -1` and `sgn (x + 1) = 1` before a contact of the bond `x`, and the contact changes both signs (`sgn_next`). Hence `c y = r y - D T² sgn y`,
where a contact only averages the remainder `r` over its two atoms, because `2 D (1 - σ) = σ`, and

  `U' = U + 4 D T² + 2 σ (r x - r (x + 1))`.

At the beginning `S = 0`, so `r y = D T² sgn y` and `∑ r² = L D² T⁴`. A contact lowers `∑ r²` by `2 σ (1 - σ) (r x - r (x + 1))²`. By the Cauchy–Schwarz
inequality the sum of the terms `2 σ (r x - r (x + 1))` over `M` contacts is at most `2 D^(3/2) T² √(L M)` (`second_reach`).

The auxiliary lemmas live in the namespace `Osc.Loc.LGreenKuboAux`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc.Loc
namespace LGreenKuboAux

open Osc.DigitsAux Osc.GreenKuboAux

variable (P : Params) {L : ℕ}

/-! ### New values at the two atoms of a bond -/

/-- The field `f` with the new values `u` at `x` and `v` at `x + 1`. -/
def put (x : ZMod L) (u v : ℝ) (f : LField L) : LField L := Function.update (Function.update f x u) (x + 1) v

theorem put_left {x : ZMod L} (hx : x + 1 ≠ x) (u v : ℝ) (f : LField L) : put x u v f x = u := by simp [put, hx.symm]

theorem eq_put {x : ZMod L} {u v : ℝ} {f g : LField L} (h1 : g x = u) (h2 : g (x + 1) = v) (h3 : ∀ y, y ≠ x → y ≠ x + 1 → g y = f y) : g = put x u v f := by
  funext y
  unfold put
  by_cases e1 : y = x + 1
  · rw [e1, Function.update_self, h2]
  · rw [Function.update_of_ne e1]
    by_cases e2 : y = x
    · rw [e2, Function.update_self, h1]
    · rw [Function.update_of_ne e2, h3 y e2 e1]

/-- A sum over all atoms after a change of the values at `x` and `x + 1`. -/
theorem sum_put [NeZero L] {x : ZMod L} (hx : x + 1 ≠ x) (u v : ℝ) (f : LField L) (F : ZMod L → ℝ → ℝ) :
    ∑ y, F y (put x u v f y) = ∑ y, F y (f y) + (F x u - F x (f x)) + (F (x + 1) v - F (x + 1) (f (x + 1))) := by
  have e : ∀ y, F y (put x u v f y) =
      F y (f y) + (if y = x then F x u - F x (f x) else 0) + (if y = x + 1 then F (x + 1) v - F (x + 1) (f (x + 1)) else 0) := by
    intro y
    unfold put
    by_cases h1 : y = x + 1
    · subst h1; simp [hx]
    · by_cases h2 : y = x
      · subst h2; simp [hx.symm]
      · simp [h1, h2]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### Measurability -/

section measurability
variable {α : Type*} [MeasurableSpace α]

theorem measurable_put (x : ZMod L) {u v : α → ℝ} {f : α → LField L} (hu : Measurable u) (hv : Measurable v) (hf : Measurable f) :
    Measurable fun a => put x (u a) (v a) (f a) := by
  refine measurable_pi_lambda _ fun y => ?_
  simp only [put, Function.update_apply]
  split_ifs <;> fun_prop

/-- The result of a contact is a measurable function of phases and actions. -/
theorem measurable_meetL {p i q j : α → ℝ} (hp : Measurable p) (hi : Measurable i) (hq : Measurable q) (hj : Measurable j) :
    Measurable fun a => meetL P (p a) (i a) (q a) (j a) := by
  have hr : Measurable fun a => lead (p a) (q a) := measurable_lead hp hq
  have hd : Measurable fun a => digit P (p a) (q a) := Nat.measurable_floor.comp (hr.const_mul _)
  have hc : Measurable fun a => ((digit P (p a) (q a) : ℕ) : ℝ) := measurable_from_top.comp hd
  have hm : Measurable fun a => ((P.m (digit P (p a) (q a)) : ℕ) : ℝ) := (measurable_from_top (f := fun c : ℕ => (P.m c : ℝ))).comp hd
  unfold meetL share
  fun_prop

theorem measurable_bondMap (x : ZMod L) : Measurable (bondMap P x : LState L → LState L) := by
  have h : Measurable fun z : LState L => meetL P (z.1 x) (z.2 x) (z.1 (x + 1)) (z.2 (x + 1)) :=
    measurable_meetL P (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (measurable_put x h.fst.fst h.snd.fst measurable_fst).prodMk (measurable_put x h.fst.snd h.snd.snd measurable_snd)

theorem measurable_runL (l : List (ZMod L)) : Measurable (runL P l : LState L → LState L) := by
  induction l with
  | nil => exact measurable_id
  | cons x l ih => exact (measurable_bondMap P x).comp ih

theorem measurable_passedL (l : List (ZMod L)) : Measurable (passedL P l : LState L → ℝ) := by
  induction l with
  | nil => exact measurable_const
  | cons x l ih =>
    have h1 := (measurable_runL P l).snd
    have h2 := (measurable_runL P (x :: l)).snd
    show Measurable fun z => passedL P l z + P.ω * ((runL P l z).2 x - (runL P (x :: l) z).2 x)
    fun_prop

/-- Passed energy and actions after a contact of the bond `x` with the digit `c`. This is the map in the definition of `lawS`. -/
def stepS (x : ZMod L) (c : Fin P.N) (w : ℝ × LField L) : ℝ × LField L := (w.1 + P.ω * (w.2 x - bondJ P x c w.2 x), bondJ P x c w.2)

theorem measurable_stepS (x : ZMod L) (c : Fin P.N) : Measurable (stepS P x c) := by
  have h : Measurable fun w : ℝ × LField L => bondJ P x c w.2 := by
    unfold bondJ share
    exact measurable_put x (by fun_prop) (by fun_prop) measurable_snd
  unfold stepS
  fun_prop

/-- The map in the statement `FreshL` is measurable. -/
theorem measurable_fresh {γ : Type*} [MeasurableSpace γ] (x : ZMod L) {i j : α → ℝ} (hi : Measurable i) (hj : Measurable j) {G : Fin P.N → α → γ}
    (hG : ∀ c, Measurable (G c)) : Measurable fun w : LField L × α =>
      (Function.update (Function.update w.1 x (meetL P (w.1 x) (i w.2) (w.1 (x + 1)) (j w.2)).1.1) (x + 1) (meetL P (w.1 x) (i w.2) (w.1 (x + 1)) (j w.2)).2.1,
        G ⟨digit P (w.1 x) (w.1 (x + 1)), digit_lt P _ _⟩ w.2) := by
  have hG' : Measurable (Function.uncurry G) := measurable_from_prod_countable_right hG
  have h1 : Measurable fun w : LField L × α => meetL P (w.1 x) (i w.2) (w.1 (x + 1)) (j w.2) :=
    measurable_meetL P (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 : Measurable fun w : LField L × α => G (dig P (w.1 x, w.1 (x + 1))) w.2 :=
    hG'.comp (show Measurable fun w : LField L × α => (dig P (w.1 x, w.1 (x + 1)), w.2) by fun_prop)
  exact (measurable_put x h1.fst.fst h1.snd.fst measurable_fst).prodMk h2

end measurability

/-! ### Averages over a digit -/

section average
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem inv_N_ne_top : (P.N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (DigitsAux.N_pos P).ne')

theorem isFiniteMeasure_avgL (G : Fin P.N → α → β) (ν : Measure α) [IsFiniteMeasure ν] : IsFiniteMeasure (avgL P G ν) := Measure.smul_finite _ (inv_N_ne_top P)

/-- Integral with respect to an average over the digits. -/
theorem integral_avgL {ν : Measure α} {G : Fin P.N → α → β} (hG : ∀ c, Measurable (G c)) {F : β → ℝ} (hF : Measurable F)
    (hi : ∀ c, Integrable (fun a => F (G c a)) ν) :
    Integrable F (avgL P G ν) ∧ ∫ b, F b ∂(avgL P G ν) = ∫ a, (P.N : ℝ)⁻¹ * ∑ c, F (G c a) ∂ν := by
  have h1 : ∀ c ∈ (Finset.univ : Finset (Fin P.N)), Integrable F (Measure.map (G c) ν) := fun c _ =>
    (integrable_map_measure hF.aestronglyMeasurable (hG c).aemeasurable).mpr (hi c)
  unfold avgL
  refine ⟨(integrable_finsetSum_measure.mpr h1).smul_measure (inv_N_ne_top P), ?_⟩
  rw [integral_smul_measure, integral_finsetSum_measure h1, integral_const_mul, integral_finsetSum _ fun c _ => hi c, smul_eq_mul]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun c _ => integral_map (hG c).aemeasurable hF.aestronglyMeasurable

end average

/-- Mean square over a uniform digit, whose deviation from its mean is `dev`. -/
theorem mean_sq_dev (A B : ℝ) : (P.N : ℝ)⁻¹ * ∑ c, (A + dev P.N c * B) ^ 2 = A ^ 2 + ((P.N : ℝ) ^ 2 - 1) / 12 * B ^ 2 := by
  have e : ∀ c : Fin P.N, (A + dev P.N c * B) ^ 2 = A ^ 2 + dev P.N c * (2 * A * B) + dev P.N c ^ 2 * B ^ 2 := fun c => by ring
  have hN := P.N_pos.ne'
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_dev, sum_dev_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-! ### The order of the contacts -/

/-- `1` if the last contact of the atom `x` was with its right neighbour `x + 1`, and `-1` if it was with its left neighbour. -/
def sgn (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : ℝ := if t (x - 1) + n (x - 1) < t x + n x then 1 else -1

theorem sgn_sq (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : sgn t n x ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num

/-- Before a contact of the bond `x` the last contacts of both atoms were with their other neighbours. The contact changes these two signs and no other sign. -/
theorem sgn_next {t : LField L} {n : ZMod L → ℕ} {x : ZMod L} (hx : x + 1 ≠ x) (h : Next t n x) :
    sgn t n x = -1 ∧ sgn t n (x + 1) = 1 ∧ sgn t (Function.update n x (n x + 1)) = put x 1 (-1) (sgn t n) := by
  have hx' : x - 1 ≠ x := fun e => hx (by nth_rewrite 1 [← e]; ring)
  obtain ⟨r1, r2⟩ := h (x + 1) (Or.inl rfl)
  obtain ⟨l1, l2⟩ := h (x - 1) (Or.inr rfl)
  refine ⟨?_, ?_, eq_put ?_ ?_ fun y h1 h2 => ?_⟩ <;> unfold sgn
  · rw [if_neg (by linarith)]
  · rw [add_sub_cancel_right, if_pos r2]
  · rw [Function.update_self, Function.update_of_ne hx', if_pos (by push_cast; linarith)]
  · rw [add_sub_cancel_right, Function.update_self, Function.update_of_ne hx, if_neg (by push_cast; linarith)]
  · rw [Function.update_of_ne h1, Function.update_of_ne fun e => h2 (by rw [← e]; ring)]

/-- One more term in the Cauchy–Schwarz inequality `(∑ d)² ≤ m ∑ d²` for sums of `m` terms. -/
theorem cauchy_step {E V m d : ℝ} (hV : 0 ≤ V) (hm : 0 ≤ m) (h : E ^ 2 ≤ m * V) : (E + d) ^ 2 ≤ (m + 1) * (V + d ^ 2) := by
  have h1 : 2 * (E * d) ≤ V + m * d ^ 2 := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg d), sq_nonneg (V - m * d ^ 2)]
  nlinarith

/-! ### The law of passed energy and actions -/

theorem isFiniteMeasure_lawS (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) : IsFiniteMeasure (lawS P ν l) := by
  induction l with
  | nil => exact inferInstanceAs (IsFiniteMeasure (Measure.map _ ν))
  | cons x l ih => exact isFiniteMeasure_avgL P _ _

variable [NeZero L]

theorem isProb_phasesL : IsProbabilityMeasure (phasesL L) := by unfold phasesL; infer_instance

/-- The phases stay independent and uniform, and they stay independent of passed energy and actions, whose law is `lawS`. -/
theorem map_all {P : Params} (hF : FreshL P) (h2 : 2 ≤ L) (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) :
    Measure.map (fun z : LState L => ((runL P l z).1, (passedL P l z, (runL P l z).2))) ((phasesL L).prod ν) = (phasesL L).prod (lawS P ν l) := by
  have := isProb_phasesL (L := L)
  induction l with
  | nil =>
    have h := Measure.map_prod_map (phasesL L) ν measurable_id (show Measurable fun J : LField L => ((0 : ℝ), J) by fun_prop)
    rw [Measure.map_id] at h
    exact h.symm
  | cons x l ih =>
    have := isFiniteMeasure_lawS P ν l
    have hm : Measurable fun z : LState L => ((runL P l z).1, (passedL P l z, (runL P l z).2)) :=
      (measurable_runL P l).fst.prodMk ((measurable_passedL P l).prodMk (measurable_runL P l).snd)
    have hi : ∀ y, Measurable fun w : ℝ × LField L => w.2 y := fun y => by fun_prop
    have h := hF L inferInstance h2 (ℝ × LField L) (ℝ × LField L) inferInstance inferInstance x (lawS P ν l) inferInstance _ _ (hi x) (hi (x + 1))
      (stepS P x) (measurable_stepS P x)
    rwa [← ih, Measure.map_map (measurable_fresh P x (hi x) (hi (x + 1)) (measurable_stepS P x)) hm] at h

/-- The law of passed energy and actions. -/
theorem map_passed {P : Params} (hF : FreshL P) (h2 : 2 ≤ L) (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) :
    Measure.map (fun z : LState L => (passedL P l z, (runL P l z).2)) ((phasesL L).prod ν) = lawS P ν l := by
  have := isProb_phasesL (L := L)
  have := isFiniteMeasure_lawS P ν l
  have h := congrArg (Measure.map Prod.snd) (map_all hF h2 ν l)
  rwa [Measure.map_map measurable_snd ((measurable_runL P l).fst.prodMk ((measurable_passedL P l).prodMk (measurable_runL P l).snd)),
    Measure.map_snd_prod, measure_univ, one_smul] at h

/-! ### Second moments -/

/-- A linear function of the passed energy and of the energies of the atoms. -/
def lin (a : ℝ) (f : LField L) (w : ℝ × LField L) : ℝ := a * w.1 + ∑ y, f y * (P.ω * w.2 y)

theorem measurable_lin (a : ℝ) (f : LField L) : Measurable (lin P a f) := by unfold lin; fun_prop

theorem lin_add_mul (a s : ℝ) (f g : LField L) (w : ℝ × LField L) : lin P a f w + s * lin P 0 g w = lin P a (fun y => f y + s * g y) w := by
  unfold lin
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, zero_mul, zero_add, mul_assoc, add_assoc]

/-- A linear function after a contact of the bond `x` with the digit `c`: its mean over the digits, and a multiple of the deviation of the digit. Both are
linear functions of the state before the contact. -/
theorem lin_stepS {x : ZMod L} (hx : x + 1 ≠ x) (a : ℝ) (f : LField L) (c : Fin P.N) (w : ℝ × LField L) : lin P a f (stepS P x c w) =
    lin P a (put x (f x - P.σ * (f x - f (x + 1) - a)) (f (x + 1) + P.σ * (f x - f (x + 1) - a)) f) w +
      dev P.N c * lin P 0 (put x ((f x - f (x + 1) - a) / P.N) ((f x - f (x + 1) - a) / P.N) 0) w := by
  have h : bondJ P x c w.2 = put x (share P c (w.2 x) (w.2 (x + 1))) (w.2 x + w.2 (x + 1) - share P c (w.2 x) (w.2 (x + 1))) w.2 := rfl
  unfold lin stepS
  simp only [h, put_left hx]
  rw [sum_put hx _ _ _ fun y s => f y * (P.ω * s), sum_put hx _ _ _ fun y s => s * (P.ω * w.2 y), sum_put hx _ _ _ fun y s => s * (P.ω * w.2 y), share_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  ring

/-- All second moments under the law `μ`, with `S` the passed energy and `e_y` the energies: `U = E S²`, `c y = E S e_y` and `E e_y e_z = T² (1 + δ_yz)`. -/
def Second (μ : Measure (ℝ × LField L)) (T U : ℝ) (c : LField L) : Prop :=
  ∀ (a : ℝ) (f : LField L), Integrable (fun w => lin P a f w ^ 2) μ ∧
    ∫ w, lin P a f w ^ 2 ∂μ = a ^ 2 * U + 2 * a * ∑ y, f y * c y + T ^ 2 * ((∑ y, f y) ^ 2 + ∑ y, f y ^ 2)

/-- The second moments at the beginning: no energy has passed, and the energies are independent and exponential. -/
theorem second_nil {T : ℝ} (hT : 0 < T) : Second P (lawS P (actionsL P fun _ : ZMod L => T) []) T 0 0 := by
  intro a f
  have hω := P.hω.ne'
  have hab := fun y z : ZMod L => actionsL_mul P (t := fun _ => T) (fun _ => hT) y z
  have hm : Measurable fun J : LField L => ((0 : ℝ), J) := by fun_prop
  have hl : Measurable fun w => lin P a f w ^ 2 := (measurable_lin P a f).pow_const 2
  have e : ∀ J : LField L, lin P a f (0, J) ^ 2 = ∑ y, ∑ z, P.ω ^ 2 * (f y * f z) * (J y * J z) := by
    intro J
    unfold lin
    rw [mul_zero, zero_add, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have hi : Integrable (fun J => lin P a f (0, J) ^ 2) (actionsL P fun _ : ZMod L => T) := by
    simp_rw [e]
    exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (hab y z).1.const_mul _
  refine ⟨(integrable_map_measure hl.aestronglyMeasurable hm.aemeasurable).mpr hi, ?_⟩
  refine (integral_map hm.aemeasurable hl.aestronglyMeasurable).trans ?_
  simp_rw [e]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (hab y z).1.const_mul _]
  simp_rw [integral_finsetSum _ fun z _ => (hab _ z).1.const_mul _, integral_const_mul, (hab _ _).2]
  have e2 : ∀ y z : ZMod L, P.ω ^ 2 * (f y * f z) * ((if y = z then 2 else 1) * (T / P.ω) * (T / P.ω)) =
      T ^ 2 * (f y * f z) + if y = z then T ^ 2 * f y ^ 2 else 0 := by
    intro y z
    split_ifs with h
    · subst h; field_simp; ring
    · field_simp; ring
  simp_rw [e2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp
  ring

/-- **The second moments after one more contact.** -/
theorem Second.step {P : Params} {μ : Measure (ℝ × LField L)} {T U : ℝ} {c : LField L} (h : Second P μ T U c) {x : ZMod L} (hx : x + 1 ≠ x) :
    Second P (avgL P (stepS P x) μ) T (U + 2 * P.σ * T ^ 2 + 2 * P.σ * (c x - c (x + 1)))
      (put x ((1 - P.σ) * c x + P.σ * c (x + 1) - P.σ * T ^ 2) (P.σ * c x + (1 - P.σ) * c (x + 1) + P.σ * T ^ 2) c) := by
  intro a f
  obtain ⟨h1, h2⟩ := integral_avgL P (ν := μ) (measurable_stepS P x) (F := fun w => lin P a f w ^ 2) ((measurable_lin P a f).pow_const 2) fun d => by
    simp only [lin_stepS P hx, lin_add_mul]; exact (h _ _).1
  refine ⟨h1, ?_⟩
  -- average over the digit, then use the second moments before the contact
  simp only [h2, lin_stepS P hx, mean_sq_dev]
  rw [integral_add (h _ _).1 ((h _ _).1.const_mul _), integral_const_mul, (h _ _).2, (h _ _).2]
  -- all sums are sums with `f` and `c`, up to the terms of the atoms `x` and `x + 1`
  rw [sum_put hx _ _ f fun y s => s * c y, sum_put hx _ _ f fun _ s => s, sum_put hx _ _ f fun _ s => s ^ 2, sum_put hx _ _ 0 fun _ s => s,
    sum_put hx _ _ 0 fun _ s => s ^ 2, sum_put hx _ _ c fun y s => f y * s]
  have hN := P.N_pos.ne'
  simp only [Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero]
  unfold Params.σ
  field_simp
  ring

/-- **The second moments after the contacts of a list.** The covariance of the passed energy with the energy of an atom is `-D T²` times the sign of the atom,
up to a remainder `r` that a contact only averages. The error `U - 4 D T² M` of the mean square after `M` contacts is the sum of the numbers
`2 σ (r x - r (x + 1))` over the contacts, and `V` is the sum of their squares. The last equation says that `V` is paid for by the decrease of `4 D ∑ r²`. -/
theorem second_reach {T : ℝ} (hT : 0 < T) (h2 : 2 ≤ L) {t : LField L} {n : ZMod L → ℕ} {l : List (ZMod L)} (h : Reach t n l) :
    ∃ (U V : ℝ) (r : LField L), Second P (lawS P (actionsL P fun _ => T) l) T U (fun y => r y - P.D * T ^ 2 * sgn t n y) ∧ 0 ≤ V ∧
      (U - 4 * P.D * T ^ 2 * l.length) ^ 2 ≤ l.length * V ∧ V + 4 * P.D * ∑ y, r y ^ 2 = 4 * P.D * (L * (P.D * T ^ 2) ^ 2) := by
  induction h with
  | nil =>
    refine ⟨0, 0, fun y => P.D * T ^ 2 * sgn t 0 y, ?_, le_rfl, by simp, by simp [mul_pow, sgn_sq, ZMod.card]⟩
    simp only [sub_self]
    exact second_nil P hT
  | @cons n l x _ hn ih =>
    obtain ⟨U, V, r, hS, hV, hU, hr⟩ := ih
    have hx := succ_ne h2 x
    obtain ⟨s1, s2, s3⟩ := sgn_next hx hn
    have hσ : 1 - P.σ ≠ 0 := by have := P.σ_lt_one; linarith
    have hD : 2 * P.D * (1 - P.σ) = P.σ := by rw [P.D_eq]; field_simp
    refine ⟨U + 4 * P.D * T ^ 2 + 2 * P.σ * (r x - r (x + 1)), V + (2 * P.σ * (r x - r (x + 1))) ^ 2,
      put x ((1 - P.σ) * r x + P.σ * r (x + 1)) (P.σ * r x + (1 - P.σ) * r (x + 1)) r, ?_, by positivity, ?_, ?_⟩
    · -- the recursion of the covariances: the signs change, and the remainder is averaged
      have h : Second P (lawS P (actionsL P fun _ => T) (x :: l)) T _ _ := hS.step hx
      rw [s1, s2] at h
      convert h using 1
      · linear_combination 2 * T ^ 2 * hD
      · rw [s3]
        refine eq_put ?_ ?_ fun y h1 h2 => ?_
        · rw [put_left hx, put_left hx]; linear_combination -T ^ 2 * hD
        · simp only [put, Function.update_self]; linear_combination T ^ 2 * hD
        · simp only [put, Function.update_of_ne h1, Function.update_of_ne h2]
    · -- the error grows by one term
      have e : U + 4 * P.D * T ^ 2 + 2 * P.σ * (r x - r (x + 1)) - 4 * P.D * T ^ 2 * ((x :: l).length : ℝ) =
          U - 4 * P.D * T ^ 2 * l.length + 2 * P.σ * (r x - r (x + 1)) := by
        rw [List.length_cons]; push_cast; ring
      rw [e, List.length_cons, Nat.cast_succ]
      exact cauchy_step hV (Nat.cast_nonneg _) hU
    · -- the contact lowers `∑ r²` by `2 σ (1 - σ) (r x - r (x + 1))²`
      rw [sum_put hx _ _ r fun _ s => s ^ 2, ← hr]
      linear_combination -4 * P.σ * (r x - r (x + 1)) ^ 2 * hD

end LGreenKuboAux

open LGreenKuboAux

variable (P : Params)

/-- **Green–Kubo formula for the contact process.** In equilibrium at temperature `T` the mean square of the energy that has passed to the right in `M` contacts
is `4 D T² M` up to an error of at most `2 D^(3/2) T² √(L M)`, uniformly in the size of the ring, in the strike times and in the order of the contacts. -/
theorem localGreenKubo (hF : FreshL P) : LocalGreenKuboStatement P := by
  have hD := P.D_pos
  refine ⟨2 * P.D * √P.D, by positivity, fun T hT L _ t ht n l hl => ?_⟩
  have h2 := two_le_of_strikes ht
  have := isProb_actionsL P (t := fun _ : ZMod L => T) fun _ => hT
  obtain ⟨U, V, r, hS, -, hU, hr⟩ := second_reach P hT h2 hl
  -- the mean square of the passed energy is `U`
  have hm : Measurable fun z : LState L => (passedL P l z, (runL P l z).2) := (measurable_passedL P l).prodMk (measurable_runL P l).snd
  have hq : Measurable fun w : ℝ × LField L => w.1 ^ 2 := measurable_fst.pow_const 2
  obtain ⟨h1, h3⟩ := hS 1 0
  simp only [lin, one_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_zero, one_pow, zero_pow two_ne_zero] at h1 h3
  rw [← map_passed hF h2 (actionsL P fun _ : ZMod L => T) l] at h1 h3
  rw [integral_map hm.aemeasurable hq.aestronglyMeasurable] at h3
  refine ⟨(integrable_map_measure hq.aestronglyMeasurable hm.aemeasurable).mp h1, ?_⟩
  rw [show ∫ z : LState L, passedL P l z ^ 2 ∂(localGibbsL P fun _ => T) = U from h3]
  -- the square of the error is at most `M V ≤ 4 D³ T⁴ L M`
  have hr0 : 0 ≤ ∑ y, r y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  have hV : V ≤ 4 * P.D * (L * (P.D * T ^ 2) ^ 2) := by nlinarith [mul_nonneg hD.le hr0]
  refine abs_le_of_sq_le_sq ((hU.trans (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _))).trans_eq ?_) (by positivity)
  simp only [mul_pow]
  rw [Real.sq_sqrt hD.le, Real.sq_sqrt (by positivity)]
  ring

end Osc.Loc
