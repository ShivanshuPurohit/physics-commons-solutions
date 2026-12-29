import Osc.Defs2
import Osc.Digits
import Osc.Step

/-!
# The current between two reservoirs

The proof has two parts.

*The mean energies.* In a slot of `leadMap` every pair of atoms either has a contact or exchanges its states. In both cases the new phases of the pair are again
independent and uniform, and independent of the digit and of the actions (`map_act`). So the phases stay independent, uniform and independent of the actions
(`map_leadRun`), and the mean energies satisfy a linear recursion (`mean_succ`): in the conductor `m' a = (1 - σ) m a + σ m (partner a)`, everywhere else
`m' a = m (partner a)`.

*The recursion.* Outside the conductor a mean value moves by one site in every slot, always in the same direction. Therefore the mean values that enter the
conductor are `Tl` on the left and `Tr` on the right (`Rec.left`, `Rec.right`). Let `Y` be the position of an atom in the conductor, shifted by `D` towards its
last partner. Read backwards in time, `Y` is a martingale of the random walk of the energy, and in a contact `Y²` grows by `2 D` in the mean. Hence a linear
function of `Y` is a stationary profile (`prof_step`), and the concave function `bar` of `Y` drops by `2 D` in every contact (`bar_step`). The distance to the
stationary profile is therefore at most `C * rate ^ k * bar`, where `rate < 1` depends only on `N` and `L` (`Rec.conductor`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ}

/-! ### Auxiliary lemmas -/
namespace ReservoirsAux
open DigitsAux

/-! #### One pair -/

/-- Do both atoms of the pair `x` of slot `k` belong to the conductor? -/
def inner (A L k : ℕ) (x : ZMod ℓ) : Prop := inside A L (first k x) ∧ inside A L (second k x)

instance (A L k : ℕ) (x : ZMod ℓ) : Decidable (inner A L k x) := inferInstanceAs (Decidable (_ ∧ _))

/-- What a pair does in a slot: a contact if `u` holds, otherwise an exchange. The result is the digit (zero for an exchange) and the new phases. -/
def act (u : Prop) [Decidable u] (κ : ℝ) (w : ℝ × ℝ) : Fin P.N × (ℝ × ℝ) := if u then (dig P w, turn P κ w) else (⟨0, N_pos P⟩, w.swap)

/-- The law of the digit of a pair: uniform if `u` holds, otherwise the digit is zero. -/
def digitLaw (u : Prop) [Decidable u] : Measure (Fin P.N) := if u then unifDigit P else Measure.dirac ⟨0, N_pos P⟩

instance isProb_digitLaw (u : Prop) [Decidable u] : IsProbabilityMeasure (digitLaw P u) := by
  unfold digitLaw
  split_ifs
  · have h0 : (P.N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (N_pos P).ne'
    exact ⟨by simp [unifDigit, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _)]⟩
  · infer_instance

theorem measurable_act (u : Prop) [Decidable u] (κ : ℝ) : Measurable (act P u κ) := by
  unfold act
  split_ifs <;> fun_prop

/-- One pair: after the slot the phases are independent and uniform, and independent of the digit. -/
theorem map_act (u : Prop) [Decidable u] (κ : ℝ) : Measure.map (act P u κ) (unif.prod unif) = (digitLaw P u).prod (unif.prod unif) := by
  unfold act digitLaw
  split_ifs
  · exact map_turn P κ
  · have h : (fun w : ℝ × ℝ => ((⟨0, N_pos P⟩ : Fin P.N), w.swap)) = Prod.mk (⟨0, N_pos P⟩ : Fin P.N) ∘ Prod.swap := rfl
    rw [h, ← Measure.map_map measurable_prodMk_left measurable_swap, Measure.prod_swap, Measure.dirac_prod]

/-- All pairs: the new phases are independent and uniform, and independent of the digits. -/
theorem map_acts [NeZero ℓ] (I : ZMod ℓ → Prop) [DecidablePred I] (κ : ZMod ℓ → ℝ) :
    Measure.map (fun g : ZMod ℓ → ℝ × ℝ => (fun x => (act P (I x) (κ x) (g x)).1, fun x => (act P (I x) (κ x) (g x)).2)) (Measure.pi fun _ => unif.prod unif) =
      (Measure.pi fun x => digitLaw P (I x)).prod (Measure.pi fun _ => unif.prod unif) := by
  have hm : Measurable fun (g : ZMod ℓ → ℝ × ℝ) x => act P (I x) (κ x) (g x) :=
    measurable_pi_lambda _ fun x => (measurable_act P (I x) (κ x)).comp (measurable_pi_apply x)
  -- the pairs are independent, so that `map_act` can be used for each of them
  have h1 : Measure.map (fun (g : ZMod ℓ → ℝ × ℝ) x => act P (I x) (κ x) (g x)) (Measure.pi fun _ => unif.prod unif) =
      Measure.pi fun x : ZMod ℓ => (digitLaw P (I x)).prod (unif.prod unif) := by
    have : ∀ x : ZMod ℓ, SigmaFinite (Measure.map (act P (I x) (κ x)) (unif.prod unif)) := fun x => by rw [map_act]; infer_instance
    rw [Measure.pi_map_pi (f := fun x => act P (I x) (κ x)) fun x => (measurable_act P (I x) (κ x)).aemeasurable]
    simp only [map_act]
  -- a vector of pairs is a pair of vectors
  have h2 : (fun g : ZMod ℓ → ℝ × ℝ => ((fun x => (act P (I x) (κ x) (g x)).1, fun x => (act P (I x) (κ x) (g x)).2) :
      (ZMod ℓ → Fin P.N) × (ZMod ℓ → ℝ × ℝ))) =
      MeasurableEquiv.arrowProdEquivProdArrow (Fin P.N) (ℝ × ℝ) (ZMod ℓ) ∘ fun g x => act P (I x) (κ x) (g x) := rfl
  rw [h2, ← Measure.map_map (MeasurableEquiv.measurable _) hm, h1,
    (measurePreserving_arrowProdEquivProdArrow (Fin P.N) (ℝ × ℝ) (ZMod ℓ) _ _).map_eq]

/-! #### One slot of the ring -/

/-- Actions after slot `k` of the ring with the conductor, if the digits of the pairs are `c`. -/
def leadJ (A L k : ℕ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) : Field ℓ := fun a =>
  if inner A L k (pairOf k a) then slotJ P k c J a else J (partner k a)

/-- `leadMap` written with `inner`. -/
theorem leadMap_eq (A L k : ℕ) (z : State ℓ) : leadMap P A L k z =
    (fun a => if inner A L k (pairOf k a) then (slotMap P k z).1 a else z.1 (partner k a),
     fun a => if inner A L k (pairOf k a) then (slotMap P k z).2 a else z.2 (partner k a)) := rfl

/-- One slot of the ring in terms of the pairs. -/
theorem leadMap_join (A L k : ℕ) (g : ZMod ℓ → ℝ × ℝ) (J : Field ℓ) : leadMap P A L k (join k g, J) =
    (join k fun x => (act P (inner A L k x) (push P k J x) (g x)).2, leadJ P A L k (fun x => (act P (inner A L k x) (push P k J x) (g x)).1) J) := by
  rw [leadMap_eq]
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
  · simp only [slotMap_eq, turns, split_join, join, act]
    by_cases h : inner A L k (pairOf k a)
    · simp only [if_pos h]
    · simp only [if_neg h]
      by_cases ha : isFirst k a <;> simp [partner, ha]
  · simp only [leadJ, slotMap_snd]
    by_cases h : inner A L k (pairOf k a)
    · have h1 : digits P k (join k g) (pairOf k a) = (act P (inner A L k (pairOf k a)) (push P k J (pairOf k a)) (g (pairOf k a))).1 := by
        rw [act, if_pos h]
        show dig P (split k (join k g) (pairOf k a)) = _
        rw [split_join]
      simp only [if_pos h, slotJ, h1]
    · simp only [if_neg h]

section law
variable [NeZero ℓ]

theorem measurable_leadMap (A L k : ℕ) : Measurable (leadMap P A L k : State ℓ → State ℓ) := by
  have h := measurable_slotMap (ℓ := ℓ) P k
  refine Measurable.prodMk (measurable_pi_lambda _ fun a => ?_) (measurable_pi_lambda _ fun a => ?_)
  · split_ifs
    · exact (measurable_pi_apply a).comp (measurable_fst.comp h)
    · fun_prop
  · split_ifs
    · exact (measurable_pi_apply a).comp (measurable_snd.comp h)
    · fun_prop

theorem measurable_leadJ (A L k : ℕ) : Measurable fun v : (ZMod ℓ → Fin P.N) × Field ℓ => leadJ P A L k v.1 v.2 := by
  refine measurable_from_prod_countable_right fun c => measurable_pi_lambda _ fun a => ?_
  simp only [leadJ]
  split_ifs
  · exact (measurable_pi_apply a).comp (Osc.measurable_slotJ P k c)
  · fun_prop

/-- Law of the actions after slot `k` if `ν` is the law before it. -/
def next (A L k : ℕ) (ν : Measure (Field ℓ)) : Measure (Field ℓ) :=
  Measure.map (fun v : (ZMod ℓ → Fin P.N) × Field ℓ => leadJ P A L k v.1 v.2) ((Measure.pi fun x => digitLaw P (inner A L k x)).prod ν)

instance isProb_next (A L k : ℕ) (ν : Measure (Field ℓ)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (next P A L k ν) :=
  Measure.isProbabilityMeasure_map (measurable_leadJ P A L k).aemeasurable

/-- **One slot.** The phases stay independent, uniform, and independent of the actions. -/
theorem map_leadMap (A L k : ℕ) (ν : Measure (Field ℓ)) [IsProbabilityMeasure ν] :
    Measure.map (leadMap P A L k) ((phases ℓ).prod ν) = (phases ℓ).prod (next P A L k ν) := by
  have := isProb_phases (ℓ := ℓ)
  have hL := measurable_leadMap (ℓ := ℓ) P A L k
  have hJ := measurable_leadJ (ℓ := ℓ) P A L k
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfL : Measurable fun z => f (leadMap P A L k z) := hf.comp hL
  have h1 : Measurable fun J : Field ℓ => ∫⁻ φ, f (φ, J) ∂(phases ℓ) := hf.lintegral_prod_left'
  have h2 : Measurable fun v : (ZMod ℓ → Fin P.N) × Field ℓ => ∫⁻ φ, f (φ, leadJ P A L k v.1 v.2) ∂(phases ℓ) := h1.comp hJ
  -- integrate over the phases first, for given actions `J`
  rw [lintegral_map hf hL, lintegral_prod_symm' _ hfL, lintegral_prod_symm' _ hf, next, lintegral_map h1 hJ, lintegral_prod_symm' _ h2]
  refine lintegral_congr fun J => ?_
  -- then the claim is `map_acts`, tested with a function of the digits and the phases of the pairs
  have hj : Measurable fun y : (ZMod ℓ → Fin P.N) × (ZMod ℓ → ℝ × ℝ) => f (join k y.2, leadJ P A L k y.1 J) :=
    hf.comp (((measurable_join k).comp measurable_snd).prodMk (hJ.comp (measurable_fst.prodMk measurable_const)))
  have h3 : ∀ x : ZMod ℓ, Measurable fun g : ZMod ℓ → ℝ × ℝ => act P (inner A L k x) (push P k J x) (g x) := fun x =>
    (measurable_act P _ _).comp (measurable_pi_apply x)
  have h := lintegral_map (μ := Measure.pi fun _ : ZMod ℓ => unif.prod unif) hj
    ((measurable_pi_lambda _ fun x => (h3 x).fst).prodMk (measurable_pi_lambda _ fun x => (h3 x).snd))
  rw [map_acts, lintegral_prod _ hj.aemeasurable] at h
  have hfJ : Measurable fun φ : Field ℓ => f (leadMap P A L k (φ, J)) := hfL.comp measurable_prodMk_right
  rw [← map_join k, lintegral_map hfJ (measurable_join k)]
  simp only [leadMap_join]
  rw [← h]
  refine lintegral_congr fun c => ?_
  have hc : Measurable fun φ : Field ℓ => f (φ, leadJ P A L k c J) := hf.comp measurable_prodMk_right
  exact (lintegral_map hc (measurable_join k)).symm

/-! #### Mean energies -/

/-- The average of a function of the digit of an inner pair. -/
theorem integral_digit {A L k : ℕ} {x : ZMod ℓ} (hx : inner A L k x) (f : Fin P.N → ℝ) :
    ∫ c : ZMod ℓ → Fin P.N, f (c x) ∂(Measure.pi fun x => digitLaw P (inner A L k x)) = (P.N : ℝ)⁻¹ * ∑ j, f j := by
  have h := measurePreserving_eval (fun x : ZMod ℓ => digitLaw P (inner A L k x)) x
  have hf : AEStronglyMeasurable f (Measure.map (Function.eval x) (Measure.pi fun x : ZMod ℓ => digitLaw P (inner A L k x))) :=
    (measurable_of_countable f).aestronglyMeasurable
  have h1 := integral_map h.measurable.aemeasurable hf
  rw [h.map_eq, digitLaw, if_pos hx, unifDigit, integral_smul_measure, integral_count] at h1
  exact h1.symm.trans (by simp)

omit [NeZero ℓ] in
/-- Mean coefficient of the old action of the first atom in the new action of the first (`s = false`) or the second atom (`s = true`). -/
theorem mean_lo (s : Bool) : (P.N : ℝ)⁻¹ * ∑ j : Fin P.N, StepAux.lo P s (j : ℕ) = if s then P.σ else 1 - P.σ := by
  have hN := P.N_pos.ne'
  cases s
  · refine (StepAux.mean_poly P (F := StepAux.lo P false) (1 / P.N) (1 / P.N) 0 fun c => ?_).trans ?_
    · simp only [StepAux.lo, Bool.false_eq_true, if_false]; field_simp; ring
    · simp only [Params.σ, Bool.false_eq_true, if_false]; field_simp; ring
  · refine (StepAux.mean_poly P (F := StepAux.lo P true) ((P.N - 1) / P.N) (-1 / P.N) 0 fun c => ?_).trans ?_
    · simp only [StepAux.lo, if_true]; field_simp; ring
    · simp only [Params.σ, if_true]; field_simp; ring

omit [NeZero ℓ] in
/-- The same for the old action of the second atom. -/
theorem mean_hi (s : Bool) : (P.N : ℝ)⁻¹ * ∑ j : Fin P.N, StepAux.hi P s (j : ℕ) = if s then 1 - P.σ else P.σ := by
  have h := StepAux.mean_lo_add_hi P s
  rw [Finset.sum_add_distrib, mul_add, mean_lo] at h
  cases s <;> simp at h ⊢ <;> linarith

/-- **Mean actions after a slot.** In the conductor the mean actions of a pair are mixed, everywhere else they are exchanged. -/
theorem next_mean (A L k : ℕ) (ν : Measure (Field ℓ)) [IsProbabilityMeasure ν] (hi : ∀ a, Integrable (fun J : Field ℓ => J a) ν) (a : Atom ℓ) :
    Integrable (fun J : Field ℓ => J a) (next P A L k ν) ∧ ∫ J, J a ∂(next P A L k ν) =
      if inner A L k (pairOf k a) then (1 - P.σ) * ∫ J, J a ∂ν + P.σ * ∫ J, J (partner k a) ∂ν else ∫ J, J (partner k a) ∂ν := by
  have hJ := measurable_leadJ (ℓ := ℓ) P A L k
  have hm : AEStronglyMeasurable (fun J : Field ℓ => J a) (next P A L k ν) := (measurable_pi_apply a).aestronglyMeasurable
  unfold next at hm ⊢
  rw [integrable_map_measure hm hJ.aemeasurable, integral_map hJ.aemeasurable hm]
  by_cases h : inner A L k (pairOf k a)
  · rw [if_pos h]
    obtain ⟨⟨x, s⟩, rfl⟩ := (pairEquiv k).surjective a
    have hx : pairOf k (pairEquiv k (x, s)) = x := by cases s <;> simp [pairEquiv]
    rw [hx] at h
    -- the new action is a combination of the old ones with coefficients that depend on the digit
    have e : ((fun J : Field ℓ => J (pairEquiv k (x, s))) ∘ fun v : (ZMod ℓ → Fin P.N) × Field ℓ => leadJ P A L k v.1 v.2) =
        fun v => StepAux.lo P s (v.1 x : ℕ) * v.2 (first k x) + StepAux.hi P s (v.1 x : ℕ) * v.2 (second k x) := by
      funext v
      simp only [Function.comp, leadJ, hx, if_pos h, StepAux.slotJ_pair]
    have e' : ∀ v : (ZMod ℓ → Fin P.N) × Field ℓ, leadJ P A L k v.1 v.2 (pairEquiv k (x, s)) =
        StepAux.lo P s (v.1 x : ℕ) * v.2 (first k x) + StepAux.hi P s (v.1 x : ℕ) * v.2 (second k x) := congrFun e
    have i1 : Integrable (fun v : (ZMod ℓ → Fin P.N) × Field ℓ => StepAux.lo P s (v.1 x : ℕ) * v.2 (first k x))
        ((Measure.pi fun x => digitLaw P (inner A L k x)).prod ν) :=
      Integrable.mul_prod (f := fun c : ZMod ℓ → Fin P.N => StepAux.lo P s (c x : ℕ)) (g := fun J : Field ℓ => J (first k x)) Integrable.of_finite (hi _)
    have i2 : Integrable (fun v : (ZMod ℓ → Fin P.N) × Field ℓ => StepAux.hi P s (v.1 x : ℕ) * v.2 (second k x))
        ((Measure.pi fun x => digitLaw P (inner A L k x)).prod ν) :=
      Integrable.mul_prod (f := fun c : ZMod ℓ → Fin P.N => StepAux.hi P s (c x : ℕ)) (g := fun J : Field ℓ => J (second k x)) Integrable.of_finite (hi _)
    refine ⟨e ▸ i1.add i2, ?_⟩
    simp only [e']
    -- the digit is independent of the old actions
    rw [integral_add i1 i2, integral_prod_mul (fun c : ZMod ℓ → Fin P.N => StepAux.lo P s (c x : ℕ)) (fun J : Field ℓ => J (first k x)),
      integral_prod_mul (fun c : ZMod ℓ → Fin P.N => StepAux.hi P s (c x : ℕ)) (fun J : Field ℓ => J (second k x)),
      integral_digit P h (fun j => StepAux.lo P s (j : ℕ)), integral_digit P h (fun j => StepAux.hi P s (j : ℕ)), mean_lo, mean_hi]
    cases s
    · simp [pairEquiv]
    · simp [pairEquiv, add_comm]
  · rw [if_neg h]
    have e : ((fun J : Field ℓ => J a) ∘ fun v : (ZMod ℓ → Fin P.N) × Field ℓ => leadJ P A L k v.1 v.2) = fun v => v.2 (partner k a) := by
      funext v
      simp only [Function.comp, leadJ, if_neg h]
    have e' : ∀ v : (ZMod ℓ → Fin P.N) × Field ℓ, leadJ P A L k v.1 v.2 a = v.2 (partner k a) := congrFun e
    refine ⟨e ▸ (hi _).comp_snd _, ?_⟩
    simp only [e']
    rw [integral_fun_snd (f := fun J : Field ℓ => J (partner k a))]
    simp

/-! #### The first `k` slots -/

/-- Law of the actions after `k` slots. -/
def leadLaw (A L : ℕ) (ν : Measure (Field ℓ)) : ℕ → Measure (Field ℓ)
  | 0 => ν
  | k + 1 => next P A L (k + 1) (leadLaw A L ν k)

/-- Mean energy of the atom `a` after `k` slots. -/
def mean (A L : ℕ) (ν : Measure (Field ℓ)) (k : ℕ) (a : Atom ℓ) : ℝ := ∫ J, P.ω * J a ∂(leadLaw P A L ν k)

theorem measurable_leadRun (A L k : ℕ) : Measurable (leadRun P A L k : State ℓ → State ℓ) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact (measurable_leadMap P A L (k + 1)).comp ih

variable (A L : ℕ) (ν : Measure (Field ℓ)) [IsProbabilityMeasure ν]

theorem isProb_leadLaw (k : ℕ) : IsProbabilityMeasure (leadLaw P A L ν k) := by
  induction k with
  | zero => assumption
  | succ k ih => exact isProb_next P A L (k + 1) _

/-- After `k` slots the phases are independent, uniform, and independent of the actions. -/
theorem map_leadRun (k : ℕ) : Measure.map (leadRun P A L k) ((phases ℓ).prod ν) = (phases ℓ).prod (leadLaw P A L ν k) := by
  induction k with
  | zero => exact Measure.map_id
  | succ k ih =>
    have := isProb_leadLaw P A L ν k
    have h : (leadRun P A L (k + 1) : State ℓ → State ℓ) = leadMap P A L (k + 1) ∘ leadRun P A L k := rfl
    rw [h, ← Measure.map_map (measurable_leadMap P A L (k + 1)) (measurable_leadRun P A L k), ih, map_leadMap]
    rfl

variable (hi : ∀ a, Integrable (fun J : Field ℓ => J a) ν)
include hi

theorem integrable_leadLaw (k : ℕ) : ∀ a, Integrable (fun J : Field ℓ => J a) (leadLaw P A L ν k) := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    have := isProb_leadLaw P A L ν k
    exact fun a => (next_mean P A L (k + 1) (leadLaw P A L ν k) ih a).1

/-- **The mean energies** of a pair are mixed in the conductor and exchanged everywhere else. -/
theorem mean_succ (k : ℕ) (a : Atom ℓ) : mean P A L ν (k + 1) a =
    if inner A L (k + 1) (pairOf (k + 1) a) then (1 - P.σ) * mean P A L ν k a + P.σ * mean P A L ν k (partner (k + 1) a)
      else mean P A L ν k (partner (k + 1) a) := by
  have := isProb_leadLaw P A L ν k
  unfold mean
  simp only [integral_const_mul]
  rw [leadLaw, (next_mean P A L (k + 1) (leadLaw P A L ν k) (integrable_leadLaw P A L ν hi k) a).2]
  split_ifs <;> ring

/-- `mean` is the mean energy in the crystal. -/
theorem integral_leadRun (k : ℕ) (a : Atom ℓ) : Integrable (fun z : State ℓ => P.ω * (leadRun P A L k z).2 a) ((phases ℓ).prod ν) ∧
    ∫ z, P.ω * (leadRun P A L k z).2 a ∂((phases ℓ).prod ν) = mean P A L ν k a := by
  have := isProb_phases (ℓ := ℓ)
  have := isProb_leadLaw P A L ν k
  have hR := measurable_leadRun (ℓ := ℓ) P A L k
  have hm : AEStronglyMeasurable (fun z : State ℓ => P.ω * z.2 a) (Measure.map (leadRun P A L k) ((phases ℓ).prod ν)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h1 := integrable_map_measure hm hR.aemeasurable
  have h2 := integral_map hR.aemeasurable hm
  rw [map_leadRun] at h1 h2
  refine ⟨h1.mp (((integrable_leadLaw P A L ν hi k a).const_mul P.ω).comp_snd _), h2.symm.trans ?_⟩
  rw [integral_fun_snd (f := fun J : Field ℓ => P.ω * J a)]
  simp [mean]

/-- The mean energy that passes from an atom to its partner. -/
theorem integral_leadCurrent (k : ℕ) (a : Atom ℓ) :
    ∫ z, leadCurrent P A L (k + 1) z a ∂((phases ℓ).prod ν) = mean P A L ν k a - mean P A L ν (k + 1) a := by
  obtain ⟨i1, m1⟩ := integral_leadRun P A L ν hi k a
  obtain ⟨i2, m2⟩ := integral_leadRun P A L ν hi (k + 1) a
  rw [← m1, ← m2, ← integral_sub i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [leadCurrent, Nat.add_sub_cancel, mul_sub]

end law

/-! #### Sites and partners -/

theorem isFirst_iff (k : ℕ) (a : Atom ℓ) : isFirst k a ↔ (a.2 = true ↔ Even k) := by
  obtain ⟨x, t⟩ := a
  unfold isFirst first pairOf
  by_cases h : Even k <;> cases t <;> simp [h]

/-- In the next slot an atom has its other neighbour as partner. -/
theorem isFirst_succ (k : ℕ) (a : Atom ℓ) : isFirst (k + 1) a ↔ ¬ isFirst k a := by
  rw [isFirst_iff, isFirst_iff, Nat.even_add_one]
  tauto

theorem isFirst_partner (k : ℕ) (a : Atom ℓ) : isFirst k (partner k a) ↔ ¬ isFirst k a := by
  by_cases h : isFirst k a <;> simp [partner, h]

theorem inner_iff (A L k : ℕ) (a : Atom ℓ) : inner A L k (pairOf k a) ↔ inside A L a ∧ inside A L (partner k a) := by
  by_cases h : isFirst k a
  · have e : a = first k (pairOf k a) := h
    have e' : partner k a = second k (pairOf k a) := by simp [partner, h]
    rw [e', inner, ← e]
  · have e := eq_second_of_not_isFirst k h
    have e' : partner k a = first k (pairOf k a) := by simp [partner, h]
    rw [e', inner, ← e, and_comm]

theorem val_succ {x : ZMod ℓ} (h : x.val + 1 < ℓ) : (x + 1).val = x.val + 1 := by
  have h1 : (1 : ZMod ℓ).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add_of_lt (by omega), h1]

theorem val_pred [NeZero ℓ] {x : ZMod ℓ} (h : 0 < x.val) : (x - 1).val + 1 = x.val := by
  have hx := ZMod.val_lt x
  have h1 : (1 : ZMod ℓ).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_sub (by omega), h1]; omega

/-- The partner of the first atom of a pair is its right neighbour, except at the end of the ring. -/
theorem site_partner_of_isFirst {k : ℕ} {a : Atom ℓ} (h : isFirst k a) (ha : site a + 1 < 2 * ℓ) : site (partner k a) = site a + 1 := by
  obtain ⟨x, t⟩ := a
  have h' := (isFirst_iff k _).mp h
  unfold partner
  rw [if_pos h]
  by_cases hk : Even k
  · obtain rfl : t = true := h'.mpr hk
    simp only [site, if_true] at ha
    have := val_succ (x := x) (by omega)
    simp only [site, second, pairOf, hk, if_true, this, Bool.false_eq_true, if_false]
    ring
  · obtain rfl : t = false := by simpa [hk] using h'
    simp [site, second, pairOf, hk]

/-- The partner of the second atom of a pair is its left neighbour, except at the beginning of the ring. -/
theorem site_partner_of_not_isFirst [NeZero ℓ] {k : ℕ} {a : Atom ℓ} (h : ¬ isFirst k a) (ha : 0 < site a) : site (partner k a) + 1 = site a := by
  obtain ⟨x, t⟩ := a
  have h' := (not_congr (isFirst_iff k _)).mp h
  unfold partner
  rw [if_neg h]
  by_cases hk : Even k
  · obtain rfl : t = false := by simpa [hk] using h'
    simp only [site, Bool.false_eq_true, if_false, add_zero] at ha
    have := val_pred (x := x) (by omega)
    simp only [site, first, pairOf, hk, if_true, Bool.false_eq_true, if_false]
    omega
  · obtain rfl : t = true := by simpa [hk] using h'
    simp [site, first, pairOf, hk]

/-! #### The stationary profile and a supersolution -/

/-- `1` if the partner of the atom in slot `k` is its right neighbour, `-1` if it is the left one. -/
def dir (k : ℕ) (a : Atom ℓ) : ℝ := if isFirst k a then 1 else -1

/-- The position of an atom in the conductor, shifted by `D` towards its partner in slot `k`. -/
def Y (A k : ℕ) (a : Atom ℓ) : ℝ := (site a : ℝ) - A + P.D * dir k a

/-- The stationary profile of the mean energies after slot `k`. -/
def prof (Tl Tr : ℝ) (A L k : ℕ) (a : Atom ℓ) : ℝ := Tl + (Tr - Tl) * ((Y P A k a - 1 + P.D) / (L - 1 + 2 * P.D))

/-- Bound of `(Y - (L+1)/2)² + 1` in the conductor. -/
def top (L : ℕ) : ℝ := ((L - 1) / 2 + P.D) ^ 2 + 1

/-- A concave function of `Y` that is at least 1 in the conductor. -/
def bar (A L k : ℕ) (a : Atom ℓ) : ℝ := top P L - (Y P A k a - (L + 1) / 2) ^ 2

/-- Factor by which a slot reduces the distance to the stationary profile. -/
def rate (L : ℕ) : ℝ := 1 - 2 * P.D / top P L

theorem D_mul : 2 * P.D * (1 - P.σ) = P.σ := by
  have h : 1 - P.σ ≠ 0 := by have := P.σ_lt_one; linarith
  rw [P.D_eq]; field_simp

theorem D_lt_half : P.D < 1 / 2 := by
  have h1 := D_mul P; have h2 := P.σ_lt_half; have h3 := P.D_pos; nlinarith

theorem one_le_top (L : ℕ) : 1 ≤ top P L := by unfold top; nlinarith [sq_nonneg (((L : ℝ) - 1) / 2 + P.D)]

theorem rate_nonneg (L : ℕ) : 0 ≤ rate P L := by
  have h1 := one_le_top P L; have h2 := D_lt_half P
  unfold rate
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

theorem rate_lt_one (L : ℕ) : rate P L < 1 := by
  have h1 := one_le_top P L; have h2 := P.D_pos
  have : 0 < 2 * P.D / top P L := by positivity
  unfold rate; linarith

theorem dir_succ (k : ℕ) (a : Atom ℓ) : dir (k + 1) a = - dir k a := by
  unfold dir
  by_cases h : isFirst k a <;> simp [h, isFirst_succ]

theorem dir_partner (k : ℕ) (a : Atom ℓ) : dir k (partner k a) = - dir k a := by
  unfold dir
  by_cases h : isFirst k a <;> simp [h, isFirst_partner]

theorem dir_sq (k : ℕ) (a : Atom ℓ) : dir k a ^ 2 = 1 := by unfold dir; split_ifs <;> norm_num

/-- In the conductor `Y` lies between `1 - D` and `L + D`. -/
theorem Y_mem {A L : ℕ} (k : ℕ) {a : Atom ℓ} (ha : inside A L a) : 1 - P.D ≤ Y P A k a ∧ Y P A k a ≤ L + P.D := by
  have h1 : (A : ℝ) + 1 ≤ site a := by exact_mod_cast ha.1
  have h2 : (site a : ℝ) ≤ A + L := by exact_mod_cast ha.2
  have hD := P.D_pos
  unfold Y dir
  split_ifs <;> constructor <;> linarith

theorem bar_mem {A L : ℕ} (k : ℕ) {a : Atom ℓ} (ha : inside A L a) : 1 ≤ bar P A L k a ∧ bar P A L k a ≤ top P L := by
  obtain ⟨h1, h2⟩ := Y_mem P k ha
  have h3 : (Y P A k a - (L + 1) / 2) ^ 2 ≤ ((L - 1) / 2 + P.D) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h4 := sq_nonneg (Y P A k a - (L + 1) / 2)
  unfold bar
  exact ⟨by unfold top; linarith, by linarith⟩

theorem prof_mem {Tl Tr : ℝ} (hTl : 0 ≤ Tl) (hTr : 0 ≤ Tr) {A L : ℕ} (hL : 2 ≤ L) (k : ℕ) {a : Atom ℓ} (ha : inside A L a) :
    0 ≤ prof P Tl Tr A L k a ∧ prof P Tl Tr A L k a ≤ Tl + Tr := by
  obtain ⟨h1, h2⟩ := Y_mem P k ha
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hD := P.D_pos
  have h0 : 0 < (L : ℝ) - 1 + 2 * P.D := by linarith
  have h3 : 0 ≤ (Y P A k a - 1 + P.D) / (L - 1 + 2 * P.D) := div_nonneg (by linarith) h0.le
  have h4 : (Y P A k a - 1 + P.D) / (L - 1 + 2 * P.D) ≤ 1 := by rw [div_le_one h0]; linarith
  unfold prof
  constructor <;> nlinarith [mul_nonneg hTl h3, mul_nonneg hTr h3, mul_nonneg hTl (sub_nonneg.mpr h4), mul_nonneg hTr (sub_nonneg.mpr h4)]

/-- Read backwards in time: if the energy stays at its atom, `Y` changes by `-2 D dir`. -/
theorem Y_stay (A k : ℕ) (a : Atom ℓ) : Y P A k a = Y P A (k + 1) a - 2 * P.D * dir (k + 1) a := by unfold Y; rw [dir_succ]; ring

/-- Read backwards in time: if the energy moves to the partner, `Y` changes by `dir`. -/
theorem Y_move [NeZero ℓ] (A : ℕ) {k : ℕ} {a : Atom ℓ} (h1 : 0 < site a) (h2 : site a + 1 < 2 * ℓ) :
    Y P A k (partner (k + 1) a) = Y P A (k + 1) a + dir (k + 1) a := by
  have h := dir_succ k (partner (k + 1) a)
  rw [dir_partner, neg_inj] at h
  have h3 : (site (partner (k + 1) a) : ℝ) = site a + dir (k + 1) a := by
    unfold dir
    split_ifs with hf
    · rw [site_partner_of_isFirst hf h2]; push_cast; ring
    · rw [← site_partner_of_not_isFirst hf h1]; push_cast; ring
  unfold Y
  rw [h3, ← h]
  ring

/-- `Y` is a martingale, so the profile is stationary. -/
theorem prof_step [NeZero ℓ] (Tl Tr : ℝ) (A L : ℕ) {k : ℕ} {a : Atom ℓ} (h1 : 0 < site a) (h2 : site a + 1 < 2 * ℓ) :
    (1 - P.σ) * prof P Tl Tr A L k a + P.σ * prof P Tl Tr A L k (partner (k + 1) a) = prof P Tl Tr A L (k + 1) a := by
  unfold prof
  rw [Y_move P A h1 h2, Y_stay P A k a]
  linear_combination (Tr - Tl) / (L - 1 + 2 * P.D) * -dir (k + 1) a * D_mul P

/-- The mean of `Y²` grows by `2 D`, so the mean of `bar` drops by `2 D`. -/
theorem bar_step [NeZero ℓ] (A L : ℕ) {k : ℕ} {a : Atom ℓ} (h1 : 0 < site a) (h2 : site a + 1 < 2 * ℓ) :
    (1 - P.σ) * bar P A L k a + P.σ * bar P A L k (partner (k + 1) a) = bar P A L (k + 1) a - 2 * P.D := by
  unfold bar
  rw [Y_move P A h1 h2, Y_stay P A k a]
  linear_combination (2 * (Y P A (k + 1) a - (L + 1) / 2) * dir (k + 1) a - 2 * P.D + 1) * D_mul P -
    (4 * P.D ^ 2 * (1 - P.σ) + P.σ) * dir_sq (k + 1) a

/-- `σ` times the difference of the profile between the two atoms of a pair before their contact. -/
theorem flux {L : ℕ} (hL : 2 ≤ L) : P.σ * ((1 + 2 * P.D) / (L - 1 + 2 * P.D)) = (P.N - 1) / ((P.N + 1) * L - 2) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hN := P.two_le_N
  have hD := P.D_pos
  have h0 : (L : ℝ) - 1 + 2 * P.D ≠ 0 := by linarith
  have h1 : ((P.N : ℝ) + 1) * L - 2 ≠ 0 := by nlinarith
  have h2 : 2 * P.D * (P.N + 1) = P.N - 1 := by unfold Params.D; field_simp
  rw [← mul_div_assoc, div_eq_div_iff h0 h1]
  linear_combination (-((P.N + 1) * (L : ℝ) - 2)) * D_mul P + (L - 1) * h2

/-! #### The recursion of the mean energies -/

/-- The mean energies `m k a` after slot `k` are mixed in the conductor and exchanged everywhere else. -/
def Rec (A L : ℕ) (m : ℕ → Atom ℓ → ℝ) : Prop := ∀ k a, m (k + 1) a =
  if inner A L (k + 1) (pairOf (k + 1) a) then (1 - P.σ) * m k a + P.σ * m k (partner (k + 1) a) else m k (partner (k + 1) a)

variable {P} {A L : ℕ} {m : ℕ → Atom ℓ → ℝ}

theorem Rec.contact (h : Rec P A L m) {k : ℕ} {a : Atom ℓ} (ha : inside A L a) (hb : inside A L (partner (k + 1) a)) :
    m (k + 1) a = (1 - P.σ) * m k a + P.σ * m k (partner (k + 1) a) := by
  rw [h, if_pos ((inner_iff A L (k + 1) a).mpr ⟨ha, hb⟩)]

theorem Rec.exchange (h : Rec P A L m) {k : ℕ} {a : Atom ℓ} (ha : ¬ (inside A L a ∧ inside A L (partner (k + 1) a))) :
    m (k + 1) a = m k (partner (k + 1) a) := by
  rw [h, if_neg (mt (inner_iff A L (k + 1) a).mp ha)]

/-- On the left of the conductor the states that move to the right have the mean energy `Tl`. -/
theorem Rec.left [NeZero ℓ] (h : Rec P A L m) {Tl : ℝ} (h0 : ∀ a, site a ≤ A → m 0 a = Tl) (j : ℕ) :
    ∀ a, j ≤ site a → site a ≤ A → isFirst (j + 1) a → m j a = Tl := by
  induction j with
  | zero => exact fun a _ h2 _ => h0 a h2
  | succ j ih =>
    intro a h1 h2 h3
    rw [isFirst_succ] at h3
    have h4 := site_partner_of_not_isFirst h3 (by omega)
    rw [h.exchange fun h5 => absurd h5.1.1 (by omega)]
    exact ih _ (by omega) (by omega) ((isFirst_partner _ _).mpr h3)

/-- On the right of the conductor the states that move to the left have the mean energy `Tr`. -/
theorem Rec.right (h : Rec P A L m) {Tr : ℝ} (h0 : ∀ a, A + L < site a → m 0 a = Tr) (j : ℕ) :
    ∀ a, A + L < site a → site a + j < 2 * ℓ → ¬ isFirst (j + 1) a → m j a = Tr := by
  induction j with
  | zero => exact fun a h1 _ _ => h0 a h1
  | succ j ih =>
    intro a h1 h2 h3
    rw [isFirst_succ, not_not] at h3
    have h4 := site_partner_of_isFirst h3 (by omega)
    rw [h.exchange fun h5 => absurd h5.1.2 (by omega)]
    exact ih _ (by omega) (by omega) fun h5 => (isFirst_partner _ _).mp h5 h3

/-- **Convergence to the stationary profile**, at a rate that depends only on `N` and `L`. -/
theorem Rec.conductor [NeZero ℓ] (h : Rec P A L m) (hL : 2 ≤ L) {Tl Tr C : ℝ} (hC : 0 ≤ C) (hl : ∀ a, site a ≤ A → m 0 a = Tl)
    (hr : ∀ a, A + L < site a → m 0 a = Tr) (hc : ∀ a, inside A L a → |m 0 a - prof P Tl Tr A L 0 a| ≤ C) (j : ℕ) :
    j ≤ A + 1 → A + L + j < 2 * ℓ → ∀ a, inside A L a → |m j a - prof P Tl Tr A L j a| ≤ C * rate P L ^ j * bar P A L j a := by
  have hq := rate_nonneg P L
  have hD := P.D_pos
  have hσ := P.σ_pos
  have hσ' := P.σ_lt_one
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (L : ℝ) - 1 + 2 * P.D ≠ 0 := by linarith
  induction j with
  | zero =>
    intro _ _ a ha
    rw [pow_zero, mul_one]
    exact (hc a ha).trans (le_mul_of_one_le_right hC (bar_mem P 0 ha).1)
  | succ j ih =>
    intro hj1 hj2 a ha
    have h1 : 0 < site a := lt_of_le_of_lt (Nat.zero_le _) ha.1
    have h2 : site a + 1 < 2 * ℓ := by have := ha.2; omega
    obtain ⟨hb1, hb2⟩ := bar_mem P (j + 1) ha
    by_cases hb : inside A L (partner (j + 1) a)
    · -- a contact: the distance to the profile satisfies the same recursion, and `bar` drops by `2 D`
      have e : m (j + 1) a - prof P Tl Tr A L (j + 1) a = (1 - P.σ) * (m j a - prof P Tl Tr A L j a) +
          P.σ * (m j (partner (j + 1) a) - prof P Tl Tr A L j (partner (j + 1) a)) := by
        rw [h.contact ha hb, ← prof_step P Tl Tr A L h1 h2]; ring
      have hdrop : bar P A L (j + 1) a - 2 * P.D ≤ rate P L * bar P A L (j + 1) a := by
        have : 2 * P.D / top P L * bar P A L (j + 1) a ≤ 2 * P.D := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le one_pos (one_le_top P L))]
          exact mul_le_mul_of_nonneg_left hb2 (by linarith)
        unfold rate; linarith
      calc |m (j + 1) a - prof P Tl Tr A L (j + 1) a|
          ≤ (1 - P.σ) * |m j a - prof P Tl Tr A L j a| + P.σ * |m j (partner (j + 1) a) - prof P Tl Tr A L j (partner (j + 1) a)| := by
            rw [e]
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_pos (sub_pos.mpr hσ')]
        _ ≤ (1 - P.σ) * (C * rate P L ^ j * bar P A L j a) + P.σ * (C * rate P L ^ j * bar P A L j (partner (j + 1) a)) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (by omega) (by omega) a ha) (sub_nonneg.mpr hσ'.le))
              (mul_le_mul_of_nonneg_left (ih (by omega) (by omega) _ hb) hσ.le)
        _ = C * rate P L ^ j * (bar P A L (j + 1) a - 2 * P.D) := by rw [← bar_step P A L h1 h2]; ring
        _ ≤ C * rate P L ^ j * (rate P L * bar P A L (j + 1) a) := mul_le_mul_of_nonneg_left hdrop (by positivity)
        _ = C * rate P L ^ (j + 1) * bar P A L (j + 1) a := by ring
    · -- a state enters from one of the reservoirs, and its mean energy is the value of the profile
      have hz : m (j + 1) a = prof P Tl Tr A L (j + 1) a := by
        rw [h.exchange fun h5 => hb h5.2]
        unfold inside at hb ha
        by_cases hf : isFirst (j + 1) a
        · have h4 := site_partner_of_isFirst hf h2
          have h5 : (site a : ℝ) = A + L := by exact_mod_cast (by omega : site a = A + L)
          rw [h.right hr j _ (by omega) (by omega) fun h6 => (isFirst_partner _ _).mp h6 hf]
          unfold prof Y dir
          rw [if_pos hf, h5, show (A : ℝ) + L - A + P.D * 1 - 1 + P.D = L - 1 + 2 * P.D by ring, div_self h0]; ring
        · have h4 := site_partner_of_not_isFirst hf h1
          have h5 : (site a : ℝ) = A + 1 := by exact_mod_cast (by omega : site a = A + 1)
          rw [h.left hl j _ (by omega) (by omega) ((isFirst_partner _ _).mpr hf)]
          unfold prof Y dir
          rw [if_neg hf, h5, show (A : ℝ) + 1 - A + P.D * -1 - 1 + P.D = 0 by ring, zero_div]; ring
      rw [hz, sub_self, abs_zero]
      positivity

/-- The difference of the mean energies of a pair in the conductor before its contact. -/
theorem Rec.difference [NeZero ℓ] (h : Rec P A L m) (hL : 2 ≤ L) {Tl Tr C : ℝ} (hC : 0 ≤ C) (hl : ∀ a, site a ≤ A → m 0 a = Tl)
    (hr : ∀ a, A + L < site a → m 0 a = Tr) (hc : ∀ a, inside A L a → |m 0 a - prof P Tl Tr A L 0 a| ≤ C) {j : ℕ}
    (hj1 : j ≤ A + 1) (hj2 : A + L + j + 1 < 2 * ℓ) {a : Atom ℓ} (hf : isFirst (j + 1) a) (ha : inside A L a) (hb : inside A L (partner (j + 1) a)) :
    |m j a - m (j + 1) a - (Tl - Tr) * ((P.N - 1) / ((P.N + 1) * L - 2))| ≤ C * top P L * rate P L ^ j := by
  have h1 : 0 < site a := lt_of_le_of_lt (Nat.zero_le _) ha.1
  have h2 : site a + 1 < 2 * ℓ := by have := ha.2; omega
  have hσ := P.σ_pos
  have hq := pow_nonneg (rate_nonneg P L) j
  have i1 := (h.conductor hL hC hl hr hc j hj1 (by omega) a ha).trans (mul_le_mul_of_nonneg_left (bar_mem P j ha).2 (by positivity))
  have i2 := (h.conductor hL hC hl hr hc j hj1 (by omega) _ hb).trans (mul_le_mul_of_nonneg_left (bar_mem P j hb).2 (by positivity))
  -- the current is `σ` times the difference, and the profile gives the main term
  have e : m j a - m (j + 1) a - (Tl - Tr) * ((P.N - 1) / ((P.N + 1) * L - 2)) =
      P.σ * ((m j a - prof P Tl Tr A L j a) - (m j (partner (j + 1) a) - prof P Tl Tr A L j (partner (j + 1) a))) := by
    have hd : dir (j + 1) a = 1 := if_pos hf
    rw [h.contact ha hb, ← flux P hL]
    unfold prof
    rw [Y_move P A h1 h2, Y_stay P A j a, hd]
    ring
  rw [e, abs_mul, abs_of_pos hσ]
  have h3 := abs_sub (m j a - prof P Tl Tr A L j a) (m j (partner (j + 1) a) - prof P Tl Tr A L j (partner (j + 1) a))
  have h4 : 0 ≤ C * rate P L ^ j * top P L := by have := one_le_top P L; positivity
  nlinarith [P.σ_lt_half]

end ReservoirsAux

open ReservoirsAux

/-! ### The statement -/

/-- **Current between two reservoirs.** For every length `L ≥ 2` of the conductor the mean energy that passes a bond in one turn converges to
`(Tl - Tr) (N - 1) / ((N + 1) L - 2)`, uniformly in the size of the reservoirs and in the initial mean energies between `0` and `B` in the conductor. -/
theorem reservoirs : ReservoirStatement P := by
  intro Tl Tr B hTl hTr L hL ε hε
  have ht := one_le_top P L
  have hC : 0 < |B| + Tl + Tr + 1 := by positivity
  -- the distance to the stationary current is at most `C * top * rate ^ k`
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / ((|B| + Tl + Tr + 1) * top P L) by positivity) (rate_lt_one P L)
  rw [lt_div_iff₀ (by positivity)] at hn
  refine ⟨n + 1, fun k hk ℓ _ A hA1 hA2 ν _ hi hl hr hc x h1 h2 => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hrec : Rec P A L (mean P A L ν) := mean_succ P A L ν hi
  have h0 : ∀ a, inside A L a → |mean P A L ν 0 a - prof P Tl Tr A L 0 a| ≤ |B| + Tl + Tr + 1 := fun a ha => by
    obtain ⟨b1, b2⟩ := hc a ha
    obtain ⟨b3, b4⟩ := prof_mem P hTl hTr hL 0 ha
    have b5 := le_abs_self B
    have b6 : mean P A L ν 0 a = ∫ J, P.ω * J a ∂ν := rfl
    rw [b6, abs_le]
    constructor <;> linarith
  rw [integral_leadCurrent P A L ν hi j]
  refine (hrec.difference hL hC.le hl hr h0 (by omega) (by omega) (isFirst_first _ x) h1 (by rwa [partner_first])).trans ?_
  have hq : rate P L ^ j ≤ rate P L ^ n := pow_le_pow_of_le_one (rate_nonneg P L) (rate_lt_one P L).le (by omega)
  calc (|B| + Tl + Tr + 1) * top P L * rate P L ^ j ≤ (|B| + Tl + Tr + 1) * top P L * rate P L ^ n := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ ε := by linarith

end Osc
