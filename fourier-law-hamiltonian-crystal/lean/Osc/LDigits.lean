import Osc.LMoments
import Osc.Digits

/-! Fresh digits for the chain in which every bond has its own clock. If the phases of all atoms are independent and uniform, then the digit of a contact is
uniform, and afterwards the phases are again independent and uniform, and independent of the digit and of everything that was independent of the old phases.
So the law of the actions after the contacts of a list is the law of the chain with independent uniform digits.

For the two atoms of the bond this is `DigitsAux.lintegral_turn` in `Digits`. New here is that a contact changes two coordinates of a product measure and leaves
the others alone. A product of uniform laws does not change if one coordinate is replaced by a fresh uniform number. So the two phases that take part in the
contact can be integrated first. -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc.Loc

variable (P : Params) {L : ℕ} [NeZero L]

/-! ### Auxiliary lemmas -/
namespace LDigitsAux
open Osc.DigitsAux

/-! #### Two coordinates of a product measure -/

section coordinates
variable {ι : Type*} [DecidableEq ι]

@[fun_prop] theorem measurable_updateAt {α : Type*} [MeasurableSpace α] (x : ι) {φ : α → ι → ℝ} {p : α → ℝ} (hφ : Measurable φ)
    (hp : Measurable p) : Measurable fun a => Function.update (φ a) x (p a) := measurable_update'.comp (hφ.prodMk hp)

variable [Fintype ι]

/-- Independent uniform phases do not change their law if the phase at `x` is replaced by a fresh one. -/
theorem map_update (x : ι) :
    Measure.map (fun w : (ι → ℝ) × ℝ => Function.update w.1 x w.2) ((Measure.pi fun _ : ι => unif).prod unif) = Measure.pi fun _ : ι => unif := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  -- the preimage of a box is a box without a condition for the old phase at `x`
  have h : (fun w : (ι → ℝ) × ℝ => Function.update w.1 x w.2) ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s x Set.univ)) ×ˢ s x := by
    ext ⟨φ, p⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨fun i => ?_, by simpa using h x⟩, fun h i => ?_⟩
    · by_cases hi : i = x
      · subst hi; simp
      · simpa [hi] using h i
    · by_cases hi : i = x
      · subst hi; simpa using h.2
      · simpa [hi] using h.1 i
  have h1 : ∀ i, unif (Function.update s x Set.univ i) = Function.update (fun i => unif (s i)) x 1 i := fun i => by
    by_cases hi : i = x
    · subst hi; simp
    · simp [hi]
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), h, Measure.prod_prod, Measure.pi_pi]
  simp only [h1]
  rw [Finset.prod_update_of_mem (Finset.mem_univ x), one_mul, Finset.sdiff_singleton_eq_erase, Finset.prod_erase_mul _ _ (Finset.mem_univ x)]

/-- The phase at `x` can be integrated first. -/
theorem lintegral_update (x : ι) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ, f φ ∂(Measure.pi fun _ : ι => unif) = ∫⁻ φ, ∫⁻ p, f (Function.update φ x p) ∂unif ∂(Measure.pi fun _ : ι => unif) := by
  have h : Measurable fun w : (ι → ℝ) × ℝ => f (Function.update w.1 x w.2) := hf.comp (by fun_prop)
  conv_lhs => rw [← map_update x]
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ h.aemeasurable]

/-- The phases at `x` and `y` can be integrated first. -/
theorem lintegral_update₂ (x y : ι) {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ, f φ ∂(Measure.pi fun _ : ι => unif) =
      ∫⁻ φ, ∫⁻ w, f (Function.update (Function.update φ x w.1) y w.2) ∂(unif.prod unif) ∂(Measure.pi fun _ : ι => unif) := by
  have h1 : Measurable fun w : (ι → ℝ) × ℝ => f (Function.update w.1 y w.2) := hf.comp (by fun_prop)
  have h2 : ∀ φ, Measurable fun w : ℝ × ℝ => f (Function.update (Function.update φ x w.1) y w.2) := fun φ => hf.comp (by fun_prop)
  rw [lintegral_update y hf, lintegral_update x h1.lintegral_prod_right']
  exact lintegral_congr fun φ => (lintegral_prod _ (h2 φ).aemeasurable).symm

/-- The phases of all atoms after a contact of the atoms `x` and `y`. The actions enter through the number `κ`, by which both phases are shifted. -/
def turnAt (x y : ι) (κ : ℝ) (φ : ι → ℝ) : ι → ℝ :=
  Function.update (Function.update φ x (turn P κ (φ x, φ y)).1) y (turn P κ (φ x, φ y)).2

omit [Fintype ι] in
@[fun_prop] theorem measurable_turnAt {α : Type*} [MeasurableSpace α] (x y : ι) {κ : α → ℝ} {φ : α → ι → ℝ} (hκ : Measurable κ)
    (hφ : Measurable φ) : Measurable fun a => turnAt P x y (κ a) (φ a) := by unfold turnAt; fun_prop

/-- One contact, tested with `F`: the digit and the new phases of all atoms are independent and uniform. -/
theorem lintegral_turnAt {x y : ι} (hxy : x ≠ y) (κ : ℝ) (F : Fin P.N → (ι → ℝ) → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    ∫⁻ φ, F (dig P (φ x, φ y)) (turnAt P x y κ φ) ∂(Measure.pi fun _ : ι => unif) =
      (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ φ, F c φ ∂(Measure.pi fun _ : ι => unif) := by
  have hF' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  have hm : Measurable fun φ : ι → ℝ => F (dig P (φ x, φ y)) (turnAt P x y κ φ) :=
    hF'.comp (show Measurable fun φ : ι → ℝ => (dig P (φ x, φ y), turnAt P x y κ φ) by fun_prop)
  -- the old phases of the two atoms are forgotten in the contact
  have h1 : ∀ (φ : ι → ℝ) (w : ℝ × ℝ), F (dig P (Function.update (Function.update φ x w.1) y w.2 x, Function.update (Function.update φ x w.1) y w.2 y))
      (turnAt P x y κ (Function.update (Function.update φ x w.1) y w.2)) =
        F (dig P w) (Function.update (Function.update φ x (turn P κ w).1) y (turn P κ w).2) := fun φ w => by
    have e1 : Function.update (Function.update φ x w.1) y w.2 x = w.1 := by simp [hxy]
    have e2 : Function.update (Function.update φ x w.1) y w.2 y = w.2 := by simp
    have e3 : ∀ a b : ℝ, Function.update (Function.update (Function.update (Function.update φ x w.1) y w.2) x a) y b =
        Function.update (Function.update φ x a) y b := fun a b => by
      rw [Function.update_comm hxy.symm, Function.update_idem, Function.update_idem]
    rw [turnAt, e1, e2, e3]
  have h2 : ∀ c, Measurable fun w : (ι → ℝ) × (ℝ × ℝ) => F c (Function.update (Function.update w.1 x w.2.1) y w.2.2) := fun c =>
    (hF c).comp (by fun_prop)
  rw [lintegral_update₂ x y hm]
  calc ∫⁻ φ, ∫⁻ w, F (dig P (Function.update (Function.update φ x w.1) y w.2 x, Function.update (Function.update φ x w.1) y w.2 y))
          (turnAt P x y κ (Function.update (Function.update φ x w.1) y w.2)) ∂(unif.prod unif) ∂(Measure.pi fun _ : ι => unif)
      = ∫⁻ φ, (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ w, F c (Function.update (Function.update φ x w.1) y w.2) ∂(unif.prod unif) ∂(Measure.pi fun _ : ι => unif) := by
        refine lintegral_congr fun φ => ?_
        simp only [h1]
        exact lintegral_turn P κ (fun c w => F c (Function.update (Function.update φ x w.1) y w.2)) fun c => (h2 c).comp measurable_prodMk_left
    _ = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ φ, F c φ ∂(Measure.pi fun _ : ι => unif) := by
        have h3 : ∀ c, Measurable fun φ : ι → ℝ => ∫⁻ w, F c (Function.update (Function.update φ x w.1) y w.2) ∂(unif.prod unif) := fun c =>
          (h2 c).lintegral_prod_right'
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => h3 c), lintegral_finsetSum _ fun c _ => h3 c]
        simp only [← lintegral_update₂ x y (hF _)]

end coordinates

/-! #### One contact of the chain -/

/-- The number `κ` in `turn`, by which the actions `i`, `j` of a pair shift its phases. The term `ω/2π` cancels the rotation of a free atom, which belongs to
`shift` but not to `meetL`. -/
def drift (i j : ℝ) : ℝ := P.b * (i + j) + P.ω / (2 * Real.pi)

@[fun_prop] theorem measurable_drift {α : Type*} [MeasurableSpace α] {i j : α → ℝ} (hi : Measurable i) (hj : Measurable j) :
    Measurable fun a => drift P (i a) (j a) := by
  unfold drift; fun_prop

/-- The phases of the pair after a contact are those of `turn`. -/
theorem meetL_phases (p i q j : ℝ) : ((meetL P p i q j).1.1, (meetL P p i q j).2.1) = turn P (drift P i j) (p, q) := by
  have h : q - digit P p q * lead p q + ((2 * (digit P p q : ℝ) + 1) ^ 2 - P.m (digit P p q)) / (4 * P.N) - P.b * (i + j) =
      q - digit P p q * lead p q + shift P (digit P p q) - drift P i j := by unfold shift drift; ring
  simp only [meetL, turn, h]

omit [NeZero L] in
/-- A contact of the bond `x` in terms of `turnAt` and `bondJ`. -/
theorem bondMap_eq (x : ZMod L) (z : LState L) :
    bondMap P x z = (turnAt P x (x + 1) (drift P (z.2 x) (z.2 (x + 1))) z.1, bondJ P x (dig P (z.1 x, z.1 (x + 1))) z.2) := by
  unfold bondMap turnAt
  rw [← meetL_phases]
  rfl

theorem isFiniteMeasure_avgL {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (G : Fin P.N → α → γ) (ν : Measure α) [IsFiniteMeasure ν] :
    IsFiniteMeasure (avgL P G ν) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (N_pos P).ne'))

omit [NeZero L] in
/-- The digit, applied to `v`, and the new phases are measurable. -/
theorem measurable_contact {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (x : ZMod L) {κ : α → ℝ} (hκ : Measurable κ) {G : Fin P.N → α → γ}
    (hG : ∀ c, Measurable (G c)) :
    Measurable fun w : LField L × α => (turnAt P x (x + 1) (κ w.2) w.1, G (dig P (w.1 x, w.1 (x + 1))) w.2) := by
  have hG' : Measurable (Function.uncurry G) := measurable_from_prod_countable_right hG
  have h : Measurable fun w : LField L × α => G (dig P (w.1 x, w.1 (x + 1))) w.2 :=
    hG'.comp (show Measurable fun w : LField L × α => (dig P (w.1 x, w.1 (x + 1)), w.2) by fun_prop)
  fun_prop

end LDigitsAux

open LDigitsAux Osc.DigitsAux

/-! ### Results -/

/-- The law of the phases is a probability law. -/
theorem isProb_phasesL : IsProbabilityMeasure (phasesL L) := by unfold phasesL; infer_instance

/-- General form of `FreshL`. A random element `v` of any space, independent of the uniform phases, decides how far the two phases are shifted (`κ v`).
The digit is then uniform and independent of `v`, and the new phases of all atoms are uniform and independent of `v` and the digit. -/
theorem LDigitsAux.map_contact (h2 : 2 ≤ L) {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (x : ZMod L) (ν : Measure α) [IsFiniteMeasure ν]
    {κ : α → ℝ} (hκ : Measurable κ) {G : Fin P.N → α → γ} (hG : ∀ c, Measurable (G c)) :
    Measure.map (fun w : LField L × α => (turnAt P x (x + 1) (κ w.2) w.1, G (dig P (w.1 x, w.1 (x + 1))) w.2)) ((phasesL L).prod ν) =
      (phasesL L).prod (avgL P G ν) := by
  have := isProb_phasesL (L := L)
  have := isFiniteMeasure_avgL P G ν
  have hm := measurable_contact P x hκ hG
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun w : LField L × α => f (turnAt P x (x + 1) (κ w.2) w.1, G (dig P (w.1 x, w.1 (x + 1))) w.2) := hf.comp hm
  have h1 : Measurable fun v : γ => ∫⁻ φ, f (φ, v) ∂(phasesL L) := hf.lintegral_prod_left'
  have h3 : ∀ c, Measurable fun v : α => ∫⁻ φ, f (φ, G c v) ∂(phasesL L) := fun c => h1.comp (hG c)
  -- integrate over the phases first, for a given `v`
  rw [lintegral_map hf hm, lintegral_prod_symm' _ hfm, lintegral_prod_symm' _ hf]
  calc ∫⁻ v, ∫⁻ φ, f (turnAt P x (x + 1) (κ v) φ, G (dig P (φ x, φ (x + 1))) v) ∂(phasesL L) ∂ν
      = ∫⁻ v, (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ φ, f (φ, G c v) ∂(phasesL L) ∂ν :=
        lintegral_congr fun v => lintegral_turnAt P (succ_ne h2 x).symm (κ v) (fun c φ => f (φ, G c v)) fun c => hf.comp measurable_prodMk_right
    _ = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ v, ∫⁻ φ, f (φ, G c v) ∂(phasesL L) ∂ν := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => h3 c), lintegral_finsetSum _ fun c _ => h3 c]
    _ = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ v, ∫⁻ φ, f (φ, v) ∂(phasesL L) ∂(Measure.map (G c) ν) := by
        simp only [lintegral_map h1 (hG _)]
    _ = ∫⁻ v, ∫⁻ φ, f (φ, v) ∂(phasesL L) ∂(avgL P G ν) := by
        rw [avgL, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]

/-- **The digit of a contact is fresh.** Let `w` be independent of the uniform phases (actions, past). The digit of a contact is uniform and independent of `w`.
After the contact the phases of all atoms are again independent and uniform, and independent of `w` and the digit together. -/
theorem freshL : FreshL P := by
  intro L _ h2 α γ _ _ x ν _ i j hi hj G hG
  rw [← map_contact P h2 x ν (κ := fun a => drift P (i a) (j a)) (by fun_prop) hG]
  congr 1
  funext w
  rw [turnAt, ← meetL_phases]
  rfl

set_option linter.unusedSectionVars false in
/-- For a given digit the new actions are a measurable function of the old ones. -/
theorem measurable_bondJ (x : ZMod L) (c : Fin P.N) : Measurable (bondJ P x c) := by
  unfold bondJ share; fun_prop

set_option linter.unusedSectionVars false in
/-- One contact is a measurable map. -/
theorem measurable_bondMap (x : ZMod L) : Measurable (bondMap P x : LState L → LState L) := by
  rw [show (bondMap P x : LState L → LState L) = _ from funext (bondMap_eq P x)]
  exact measurable_contact P x (κ := fun J : LField L => drift P (J x) (J (x + 1))) (by fun_prop) (measurable_bondJ P x)

/-- The contacts of a list are a measurable map. -/
theorem measurable_runL (l : List (ZMod L)) : Measurable (runL P l : LState L → LState L) := by
  induction l with
  | nil => exact measurable_id
  | cons x l ih => exact (measurable_bondMap P x).comp ih

/-- The energy that passes in the contacts of a list is a measurable function of the initial state. -/
theorem measurable_passedL (l : List (ZMod L)) : Measurable (passedL P l : LState L → ℝ) := by
  induction l with
  | nil => exact measurable_const
  | cons x l ih =>
    have h1 : Measurable fun z : LState L => (runL P l z).2 x := (measurable_pi_apply x).comp (measurable_runL P l).snd
    have h2 : Measurable fun z : LState L => (runL P (x :: l) z).2 x := (measurable_pi_apply x).comp (measurable_runL P (x :: l)).snd
    exact ih.add ((h1.sub h2).const_mul P.ω)

set_option linter.unusedSectionVars false in
/-- The law of the actions after the contacts of a list is finite. -/
theorem isFiniteMeasure_lawL (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) : IsFiniteMeasure (lawL P ν l) := by
  induction l with
  | nil => assumption
  | cons x l ih => exact isFiniteMeasure_avgL P _ _

/-- **The contact process and the chain with independent digits.** If the phases are independent and uniform and independent of the actions, then after the
contacts of the list `l` the phases are again independent and uniform and independent of the actions, and the actions have the law of the chain with
independent uniform digits. -/
theorem map_runL (h2 : 2 ≤ L) (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) :
    Measure.map (runL P l) ((phasesL L).prod ν) = (phasesL L).prod (lawL P ν l) := by
  induction l with
  | nil => exact Measure.map_id
  | cons x l ih =>
    have := isFiniteMeasure_lawL P ν l
    rw [show (runL P (x :: l) : LState L → LState L) = bondMap P x ∘ runL P l from rfl, ← Measure.map_map (measurable_bondMap P x) (measurable_runL P l), ih,
      show (bondMap P x : LState L → LState L) = _ from funext (bondMap_eq P x)]
    exact map_contact P h2 x (lawL P ν l) (κ := fun J : LField L => drift P (J x) (J (x + 1))) (by fun_prop) (measurable_bondJ P x)

/-- Expectations of functions of the actions after the contacts of a list. -/
theorem lintegral_runL (h2 : 2 ≤ L) (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) (F : LField L → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (runL P l z).2 ∂((phasesL L).prod ν) = ∫⁻ J, F J ∂(lawL P ν l) := by
  have := isProb_phasesL (L := L)
  have := isFiniteMeasure_lawL P ν l
  have hF1 : Measurable fun y : LState L => F y.2 := hF.comp measurable_snd
  have h := lintegral_map (μ := (phasesL L).prod ν) hF1 (measurable_runL P l)
  rw [map_runL P h2, lintegral_prod_symm' _ hF1] at h
  rw [← h]
  simp

/-- One more contact, for the passed energy `v.1` and the actions `v.2` together, when the digit is `c`. -/
def LDigitsAux.stepS (x : ZMod L) (c : Fin P.N) (v : ℝ × LField L) : ℝ × LField L := (v.1 + P.ω * (v.2 x - bondJ P x c v.2 x), bondJ P x c v.2)

theorem LDigitsAux.measurable_stepS (x : ZMod L) (c : Fin P.N) : Measurable (stepS P x c) := by
  have h : Measurable fun v : ℝ × LField L => bondJ P x c v.2 := (measurable_bondJ P x c).comp measurable_snd
  unfold stepS
  fun_prop

omit [NeZero L] in
theorem LDigitsAux.isFiniteMeasure_lawS (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) : IsFiniteMeasure (lawS P ν l) := by
  induction l with
  | nil => unfold lawS; infer_instance
  | cons x l ih => exact isFiniteMeasure_avgL P _ _

/-- The phases after the contacts of a list are independent and uniform, and independent of the passed energy and of the actions together. -/
theorem LDigitsAux.map_joint (h2 : 2 ≤ L) (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) :
    Measure.map (fun z : LState L => ((runL P l z).1, (passedL P l z, (runL P l z).2))) ((phasesL L).prod ν) = (phasesL L).prod (lawS P ν l) := by
  have := isProb_phasesL (L := L)
  induction l with
  | nil =>
    have h := Measure.map_prod_map (phasesL L) ν measurable_id (measurable_const.prodMk measurable_id : Measurable fun J : LField L => ((0 : ℝ), J))
    rw [Measure.map_id] at h
    exact h.symm
  | cons x l ih =>
    have := isFiniteMeasure_lawS P ν l
    have hκ : Measurable fun v : ℝ × LField L => drift P (v.2 x) (v.2 (x + 1)) := by fun_prop
    have hm : Measurable fun z : LState L => ((runL P l z).1, (passedL P l z, (runL P l z).2)) :=
      (measurable_runL P l).fst.prodMk ((measurable_passedL P l).prodMk (measurable_runL P l).snd)
    -- one more contact, where passed energy and actions together are the variable that is independent of the phases
    have h := map_contact P h2 x (lawS P ν l) hκ (measurable_stepS P x)
    rw [← ih, Measure.map_map (measurable_contact P x hκ (measurable_stepS P x)) hm] at h
    refine Eq.trans ?_ h
    congr 1
    funext z
    have e : runL P (x :: l) z = bondMap P x (runL P l z) := rfl
    simp only [passedL, e, bondMap_eq, Function.comp, stepS]

/-- Joint law of the passed energy and of the actions after the contacts of a list. -/
theorem map_passedL (h2 : 2 ≤ L) (ν : Measure (LField L)) [IsFiniteMeasure ν] (l : List (ZMod L)) :
    Measure.map (fun z : LState L => (passedL P l z, (runL P l z).2)) ((phasesL L).prod ν) = lawS P ν l := by
  have := isProb_phasesL (L := L)
  have := isFiniteMeasure_lawS P ν l
  have hm : Measurable fun z : LState L => ((runL P l z).1, (passedL P l z, (runL P l z).2)) :=
    (measurable_runL P l).fst.prodMk ((measurable_passedL P l).prodMk (measurable_runL P l).snd)
  -- forget the phases in `map_joint`
  have h := congrArg (Measure.map Prod.snd) (map_joint P h2 ν l)
  rw [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-! ### Almost every state is regular -/

/-- The difference of the phases of two different atoms is almost surely different from a given number. -/
theorem LDigitsAux.ae_sub_ne {x y : ZMod L} (hxy : x ≠ y) (r : ℝ) : ∀ᵐ φ ∂(phasesL L), φ x - φ y ≠ r := by
  have := isProb_phasesL (L := L)
  -- the pair of the two phases has the law `unif.prod unif`
  have hind : ProbabilityTheory.IndepFun (fun φ : LField L => φ x) (fun φ : LField L => φ y) (phasesL L) :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ZMod L => unif) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hxy
  have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply x).aemeasurable (measurable_pi_apply y).aemeasurable).mp hind
  have he : ∀ x : ZMod L, Measure.map (fun φ : LField L => φ x) (phasesL L) = unif := fun x => (measurePreserving_eval (fun _ : ZMod L => unif) x).map_eq
  rw [he, he] at hmap
  have hms : MeasurableSet {w : ℝ × ℝ | w.1 - w.2 = r} := measurableSet_eq_fun (by fun_prop) measurable_const
  have h0 : ∀ᵐ w ∂(unif.prod unif), w.1 - w.2 ≠ r := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.measure_prod_null hms]
    refine Filter.Eventually.of_forall fun p => ?_
    have h1 : Prod.mk p ⁻¹' {w : ℝ × ℝ | w.1 - w.2 = r} = {p - r} := by
      ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
    change unif _ = 0
    rw [h1]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  rw [← hmap] at h0
  exact ae_of_ae_map (f := fun φ : LField L => (φ x, φ y)) (by fun_prop) h0

/-- The lead of one atom over another one is almost surely not on the boundary of an arc. -/
theorem LDigitsAux.ae_lead {x y : ZMod L} (hxy : x ≠ y) : ∀ᵐ φ ∂(phasesL L), ∀ i : ℤ, (P.N : ℝ) * lead (φ x) (φ y) ≠ i := by
  have h : ∀ᵐ φ ∂(phasesL L), ∀ i m : ℤ, φ x - φ y ≠ (i : ℝ) / P.N + (m : ℝ) := ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ae_sub_ne hxy _
  filter_upwards [h] with φ hφ i hi
  apply hφ i ⌊φ x - φ y⌋
  have hN := P.N_pos.ne'
  rw [← hi, lead, Int.fract]; field_simp; ring

/-- **Almost every initial state is regular.** The actions are positive almost surely, and after the contacts of every list the phases are independent and
uniform, so that the lead in a contact is on the boundary of an arc with probability zero. There are countably many lists. -/
theorem ae_regularL (h2 : 2 ≤ L) {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) : ∀ᵐ z ∂(localGibbsL P T₀ : Measure (LState L)), RegularL P z := by
  have := isProb_phasesL (L := L)
  have hpos : ∀ x : ZMod L, 0 < T₀ (placeL x) := fun x => h _
  have := isProb_actionsL P hpos
  have h1 : ∀ᵐ φ ∂(phasesL L), ∀ x, φ x ∈ Set.Ico (0 : ℝ) 1 := ae_all_iff.mpr fun x =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ZMod L => unif) x).ae (ae_restrict_mem measurableSet_Ico)
  have h3 : ∀ᵐ z ∂(localGibbsL P T₀ : Measure (LState L)), ∀ x, z.1 x ∈ Set.Ico (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae h1
  have h4 : ∀ᵐ z ∂(localGibbsL P T₀ : Measure (LState L)), ∀ x, 0 < z.2 x := Measure.quasiMeasurePreserving_snd.ae (actionsL_pos P hpos)
  -- one list and one bond at a time: the phases after the contacts of `l` have the law `phasesL L`
  have h5 : ∀ᵐ z ∂(localGibbsL P T₀ : Measure (LState L)), ∀ (l : List (ZMod L)) (x : ZMod L) (i : ℤ),
      (P.N : ℝ) * lead ((runL P l z).1 x) ((runL P l z).1 (x + 1)) ≠ i := by
    refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun x => ?_
    have := isFiniteMeasure_lawL P (actionsL P fun x : ZMod L => T₀ (placeL x)) l
    have h6 : ∀ᵐ w ∂((phasesL L).prod (lawL P (actionsL P fun x : ZMod L => T₀ (placeL x)) l)), ∀ i : ℤ, (P.N : ℝ) * lead (w.1 x) (w.1 (x + 1)) ≠ i :=
      Measure.quasiMeasurePreserving_fst.ae (ae_lead P (succ_ne h2 x).symm)
    rw [← map_runL P h2] at h6
    exact ae_of_ae_map (measurable_runL P l).aemeasurable h6
  filter_upwards [h3, h4, h5] with z k1 k2 k3
  exact ⟨k1, k2, k3⟩

end Osc.Loc
