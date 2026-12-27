import Osc.Main
import Osc.LMain
import Osc.Reservoirs

/-!
# The hypotheses of the main theorems can be met

The chain with three arcs, clock angles for which no contact is in progress at the time zero, angles for which one is, and a solution of the heat equation that is not constant. The main
theorems are applied to them.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Osc.Examples
open Osc Osc.Loc

/-! ### 1. Parameters -/

/-- three arcs: `N = 3`, `m = (1,5,1)`, any `b` -/
def threeArcs (b ω : ℝ) (hω : 0 < ω) : Params := ⟨3, fun c => if c = 1 then 5 else 1, b, ω, by norm_num, fun c => by split_ifs <;> rfl, hω⟩

theorem threeArcs_D (b ω : ℝ) (hω : 0 < ω) : (threeArcs b ω hω).D = 1 / 4 := by simp only [Params.D, threeArcs]; norm_num
theorem simplest_ok : (simplest 1 one_pos).N = 2 ∧ (∀ c, (simplest 1 one_pos).m c = 1) ∧ (simplest 1 one_pos).b = 0 := ⟨rfl, fun _ => rfl, rfl⟩

/-! ### 2. Admissible angles -/

/-- angles in the upper half of the circle -/
def ang (L : ℕ) : LField L := fun x => 1 / 2 + (x.val : ℝ) / (2 * L)

theorem succ_ne' {L : ℕ} (hL : 2 ≤ L) (x : ZMod L) : x ≠ x + 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro h
  exact one_ne_zero (α := ZMod L) (by simp at h)

theorem admissible_ang {L : ℕ} [NeZero L] (hL : 2 ≤ L) : Admissible (ang L) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hv : ∀ x : ZMod L, (x.val : ℝ) < L := fun x => by exact_mod_cast ZMod.val_lt x
  have h0 : ∀ x : ZMod L, 0 ≤ (x.val : ℝ) / (2 * L) := fun x => by positivity
  have h1 : ∀ x : ZMod L, (x.val : ℝ) / (2 * L) < 1 / 2 := fun x => by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hv x]
  intro x
  refine ⟨⟨by unfold ang; linarith [h0 x], by unfold ang; linarith [h1 x]⟩, fun h => ?_, ?_⟩
  · unfold ang at h
    have h2 : (x.val : ℝ) = ((x + 1).val : ℝ) := by
      have := add_left_cancel h
      field_simp at this
      linarith
    exact succ_ne' hL x (ZMod.val_injective L (by exact_mod_cast h2))
  · have a1 := Int.fract_nonneg (ang L x - ang L (x - 1))
    have a2 := Int.fract_lt_one (ang L x - ang L (x - 1))
    have b1 := Int.fract_nonneg (ang L x - ang L (x + 1))
    have b2 := Int.fract_lt_one (ang L x - ang L (x + 1))
    have h2 : dur (ang L) x ≤ 1 / 2 := by unfold dur; nlinarith
    have h3 : 1 / 2 ≤ ang L x := by unfold ang; linarith [h0 x]
    linarith

/-- All angles in the second half of the turn are admissible, if neighbouring clocks have different ones. -/
theorem admissible_of_half {L : ℕ} {a : LField L} (h1 : ∀ x, a x ∈ Ico (1 / 2 : ℝ) 1) (h2 : ∀ x, a x ≠ a (x + 1)) : Admissible a := by
  intro x
  have a1 := Int.fract_nonneg (a x - a (x - 1))
  have a2 := Int.fract_lt_one (a x - a (x - 1))
  have b1 := Int.fract_nonneg (a x - a (x + 1))
  have b2 := Int.fract_lt_one (a x - a (x + 1))
  have h3 : dur a x ≤ 1 / 2 := by unfold dur; nlinarith
  exact ⟨⟨by linarith [(h1 x).1], (h1 x).2⟩, h2 x, h3.trans (h1 x).1⟩

/-- For every `L ≥ 3` there are angles between 0 and 1, different for neighbouring clocks, that are not admissible: the contact of the bond `0` is in progress at time zero. -/
def bad (L : ℕ) : LField L := fun x => if x = 0 then 1 / 100 else 1 / 2 + (x.val : ℝ) / (8 * L)

theorem bad_not_admissible {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    (∀ x, bad L x ∈ Ioo (0 : ℝ) 1 ∧ bad L x ≠ bad L (x + 1)) ∧ bad L 0 < dur (bad L) 0 ∧ ¬ Admissible (bad L) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hv : ∀ x : ZMod L, (x.val : ℝ) < L := fun x => by exact_mod_cast ZMod.val_lt x
  have h0 : ∀ x : ZMod L, 0 ≤ (x.val : ℝ) / (8 * L) := fun x => by positivity
  have h1 : ∀ x : ZMod L, (x.val : ℝ) / (8 * L) < 1 / 8 := fun x => by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hv x]
  have hne : ∀ x : ZMod L, x ≠ 0 → 1 / 2 ≤ bad L x ∧ bad L x < 5 / 8 := fun x hx => by
    unfold bad; rw [if_neg hx]; exact ⟨by linarith [h0 x], by linarith [h1 x]⟩
  have h00 : bad L 0 = 1 / 100 := by unfold bad; rw [if_pos rfl]
  have hdur : bad L 0 < dur (bad L) 0 := by
    have e1 : (0 : ZMod L) - 1 ≠ 0 := by
      intro h; apply succ_ne' (by omega : 2 ≤ L) (0 - 1); rw [sub_add_cancel]; exact h
    have e2 : (0 : ZMod L) + 1 ≠ 0 := fun h => succ_ne' (by omega : 2 ≤ L) 0 h.symm
    obtain ⟨p1, p2⟩ := hne _ e1
    obtain ⟨q1, q2⟩ := hne _ e2
    have f1 : Int.fract (bad L 0 - bad L (0 - 1)) = bad L 0 - bad L (0 - 1) + 1 := by
      rw [Int.fract_eq_iff]; exact ⟨by rw [h00]; linarith, by rw [h00]; linarith, -1, by push_cast; ring⟩
    have f2 : Int.fract (bad L 0 - bad L (0 + 1)) = bad L 0 - bad L (0 + 1) + 1 := by
      rw [Int.fract_eq_iff]; exact ⟨by rw [h00]; linarith, by rw [h00]; linarith, -1, by push_cast; ring⟩
    unfold dur
    rw [f1, f2, h00]
    nlinarith
  refine ⟨fun x => ⟨?_, fun h => ?_⟩, hdur, fun h => absurd (h 0).2.2 (not_le.mpr hdur)⟩
  · by_cases hx : x = 0
    · rw [hx, h00]; norm_num
    · obtain ⟨p1, p2⟩ := hne x hx; exact ⟨by linarith, by linarith⟩
  · by_cases hx : x = 0
    · subst hx
      have := (hne _ (fun h => succ_ne' (by omega : 2 ≤ L) (0 : ZMod L) h.symm)).1
      rw [← h, h00] at this; norm_num at this
    · by_cases hx1 : x + 1 = 0
      · have := (hne _ hx).1
        rw [h, hx1, h00] at this; norm_num at this
      · unfold bad at h
        rw [if_neg hx, if_neg hx1] at h
        have h2 : (x.val : ℝ) = ((x + 1).val : ℝ) := by
          have := add_left_cancel h
          field_simp at this
          linarith
        exact succ_ne' (by omega) x (ZMod.val_injective L (by exact_mod_cast h2))

/-! ### 3. A solution of the heat equation that is not constant -/

/-- `T(s,x) = 1 + exp(-4 π² D s) cos(2 π x) / 2` -/
def Tw (D s x : ℝ) : ℝ := 1 + Real.exp (-(4 * Real.pi ^ 2 * D * s)) * Real.cos (2 * Real.pi * x) / 2

theorem Tw_pos (D x : ℝ) : 0 < Tw D 0 x := by
  unfold Tw; rw [mul_zero, neg_zero, Real.exp_zero, one_mul]; linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
theorem Tw_not_const (D : ℝ) : Tw D 0 0 ≠ Tw D 0 (1 / 2) := by
  unfold Tw
  rw [mul_zero, neg_zero, Real.exp_zero, show 2 * Real.pi * (1 / 2) = Real.pi by ring, mul_zero, Real.cos_zero, Real.cos_pi]; norm_num
theorem Tw_periodic (D s x : ℝ) : Tw D s (x + 1) = Tw D s x := by
  unfold Tw; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- derivatives in space of `c cos(2 π x)` and `c sin (2 π x)` -/
theorem dcos (c x : ℝ) : HasDerivAt (fun x => c * Real.cos (2 * Real.pi * x)) (-(2 * Real.pi) * c * Real.sin (2 * Real.pi * x)) x := by
  have h : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact ((h.cos).const_mul c).congr_deriv (by ring)
theorem dsin (c x : ℝ) : HasDerivAt (fun x => c * Real.sin (2 * Real.pi * x)) (2 * Real.pi * c * Real.cos (2 * Real.pi * x)) x := by
  have h : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact ((h.sin).const_mul c).congr_deriv (by ring)
/-- derivative in time of the exponential factor -/
theorem dexp (D s : ℝ) : HasDerivAt (fun s => Real.exp (-(4 * Real.pi ^ 2 * D * s))) (-(4 * Real.pi ^ 2 * D) * Real.exp (-(4 * Real.pi ^ 2 * D * s))) s := by
  have h : HasDerivAt (fun s : ℝ => -(4 * Real.pi ^ 2 * D * s)) (-(4 * Real.pi ^ 2 * D)) s := by
    exact ((hasDerivAt_id' s).const_mul (4 * Real.pi ^ 2 * D)).fun_neg.congr_deriv (by ring)
  exact h.exp.congr_deriv (by ring)

theorem Tw_x (D s x : ℝ) : HasDerivAt (Tw D s) (-(Real.pi * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.sin (2 * Real.pi * x)) x := by
  have h := (dcos (Real.exp (-(4 * Real.pi ^ 2 * D * s)) / 2) x).const_add 1
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  unfold Tw; ring
theorem Tw_s (D s x : ℝ) : HasDerivAt (fun r => Tw D r x) (D * (-(2 * Real.pi ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.cos (2 * Real.pi * x))) s := by
  have h := ((dexp D s).mul_const (Real.cos (2 * Real.pi * x) / 2)).const_add 1
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  unfold Tw; ring

theorem heatSolution_Tw (D : ℝ) : HeatSolution D (Tw D) where
  periodic := Tw_periodic D
  cont := by unfold Tw; fun_prop
  eqn := by
    refine ⟨fun s x => -(Real.pi * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.sin (2 * Real.pi * x),
      fun s x => -(2 * Real.pi ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.cos (2 * Real.pi * x), fun s _ x => ⟨Tw_x D s x, ?_, Tw_s D s x⟩, by fun_prop⟩
    exact (dsin _ x).congr_deriv (by ring)

theorem smoothSolution_Tw {D : ℝ} (hD : 0 ≤ D) : SmoothSolution D (Tw D) where
  periodic := Tw_periodic D
  smooth := by
    refine ⟨fun s x => -(Real.pi * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.sin (2 * Real.pi * x),
      fun s x => -(2 * Real.pi ^ 2 * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.cos (2 * Real.pi * x),
      fun s x => (4 * Real.pi ^ 3 * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.sin (2 * Real.pi * x),
      fun s x => (8 * Real.pi ^ 4 * Real.exp (-(4 * Real.pi ^ 2 * D * s))) * Real.cos (2 * Real.pi * x),
      2 + Real.pi + 2 * Real.pi ^ 2 + 4 * Real.pi ^ 3 + 8 * Real.pi ^ 4, fun s hs x => ?_⟩
    have hπ := Real.pi_pos
    have he0 := (Real.exp_pos (-(4 * Real.pi ^ 2 * D * s))).le
    have he2 : 0 ≤ 4 * Real.pi ^ 2 * D * s := by positivity
    have he1 : Real.exp (-(4 * Real.pi ^ 2 * D * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hc := Real.abs_cos_le_one (2 * Real.pi * x)
    have hs1 := Real.abs_sin_le_one (2 * Real.pi * x)
    have key : ∀ c t : ℝ, 0 ≤ c → |t| ≤ 1 → |c * Real.exp (-(4 * Real.pi ^ 2 * D * s)) * t| ≤ c := fun c t hc ht => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc he0)]
      calc _ ≤ c * 1 * 1 := by gcongr
        _ = c := by ring
    have p2 : 0 ≤ Real.pi ^ 2 := by positivity
    have p3 : 0 ≤ Real.pi ^ 3 := by positivity
    have p4 : 0 ≤ Real.pi ^ 4 := by positivity
    refine ⟨Tw_x D s x, (dsin _ x).congr_deriv (by ring), (dcos _ x).congr_deriv (by ring), (dsin _ x).congr_deriv (by ring), (Tw_s D s x).hasDerivWithinAt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := ((dexp D s).const_mul (-(2 * Real.pi ^ 2))).mul_const (Real.cos (2 * Real.pi * x))
      refine ((h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).hasDerivWithinAt
      ring
    · have h := key (1 / 2) _ (by norm_num) hc
      unfold Tw
      have e : Real.exp (-(4 * Real.pi ^ 2 * D * s)) * Real.cos (2 * Real.pi * x) / 2 = 1 / 2 * Real.exp (-(4 * Real.pi ^ 2 * D * s)) * Real.cos (2 * Real.pi * x) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; linarith
    · have h := key Real.pi _ hπ.le hs1
      dsimp only; rw [neg_mul, abs_neg]; linarith
    · have h := key (2 * Real.pi ^ 2) _ (by positivity) hc
      dsimp only; rw [neg_mul, abs_neg]; linarith
    · have h := key (4 * Real.pi ^ 3) _ (by positivity) hs1
      linarith
    · have h := key (8 * Real.pi ^ 4) _ (by positivity) hc
      linarith

/-! ### 4. The final theorems applied to this solution: nothing is vacuous -/

/-- local clocks, tested with `cos 2πx`: on every long ring there are admissible angles and a flow, and every such flow follows the solution -/
theorem local_not_vacuous (P : Params) {S ε : ℝ} (hε : 0 < ε) : ∃ g : LPulses, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ∃ a : LField L, Admissible a ∧
    (∃ X : LState L → ℝ → LFull L, IsFlowL P g a (localGibbsL P (Tw P.D 0)) X) ∧
    ∀ X : LState L → ℝ → LFull L, IsFlowL P g a (localGibbsL P (Tw P.D 0)) X → ∀ s : ℝ, 0 ≤ s → 2 * s ≤ S * L ^ 2 →
      ∫⁻ z : LState L, ENNReal.ofReal ((profileL P (fun x => Real.cos (2 * Real.pi * x)) (X z s).J
        - ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Tw P.D (2 * s / L ^ 2) x) ^ 2) ∂(localGibbsL P (Tw P.D 0)) ≤ ENNReal.ofReal ε := by
  obtain ⟨g⟩ := exists_LPulses
  obtain ⟨L₀, h⟩ := local_heatEquation g (heatSolution_Tw P.D) (Tw_pos P.D) (f := fun x => Real.cos (2 * Real.pi * x)) (by fun_prop)
    (fun x => by rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]) S hε
  refine ⟨g, max L₀ 3, fun L hL _ => ?_⟩
  have h3 : 3 ≤ L := (le_max_right _ _).trans hL
  have ha := admissible_ang (L := L) (by omega)
  exact ⟨ang L, ha, exists_isFlowL g h3 ha (Tw_pos P.D), fun X hX s hs hsS => h L ((le_max_left _ _).trans hL) inferInstance _ ha X hX s hs hsS⟩

/-- the number to which the profile converges: it determines the diffusion constant -/
theorem limit_value (D s : ℝ) : ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) * Tw D s x = Real.exp (-(4 * Real.pi ^ 2 * D * s)) / 4 := by
  set e := Real.exp (-(4 * Real.pi ^ 2 * D * s))
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => 1 / (2 * Real.pi) * Real.sin (2 * Real.pi * x) + e / 4 * x + e / (16 * Real.pi) * Real.sin (2 * Real.pi * x) * (2 * Real.cos (2 * Real.pi * x)))
      (Real.cos (2 * Real.pi * x) * Tw D s x) x := fun x _ => by
    have hπ := Real.pi_ne_zero
    have h1 := dsin (1 / (2 * Real.pi)) x
    have h2 := (hasDerivAt_id x).const_mul (e / 4)
    have h3 := (dsin (e / (16 * Real.pi)) x).mul (dcos 2 x)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    unfold Tw
    change _ = Real.cos (2 * Real.pi * x) * (1 + e * Real.cos (2 * Real.pi * x) / 2)
    field_simp
    linear_combination (-(32 : ℝ) * e) * hsc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by unfold Tw; apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_one, mul_zero, Real.sin_zero, Real.sin_two_pi, zero_mul, add_zero]
  ring

/-- one clock -/
theorem crystal_not_vacuous (P : Params) (S : ℝ) : ∃ g : Pulses, ∃ C : ℝ, ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∃ X : State ℓ → ℝ → Full ℓ, IsFlow P g (localGibbs P (Tw P.D 0)) X ∧
    ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 → ∃ Z : State ℓ → Field ℓ,
      Measure.map (fun z : State ℓ => ((fun a => Int.fract ((X z k).φ a), Z z) : Field ℓ × Field ℓ)) (localGibbs P (Tw P.D 0))
        = (phases ℓ).prod (Measure.pi fun _ => ProbabilityTheory.expMeasure 1) ∧
      ∀ a : Atom ℓ, ∫⁻ z : State ℓ, ENNReal.ofReal ((energy P (X z k) a - Tw P.D (k / (2 * ℓ) ^ 2) (place a) * Z z a) ^ 2) ∂(localGibbs P (Tw P.D 0))
        ≤ ENNReal.ofReal (C / ℓ) := by
  obtain ⟨g⟩ := exists_pulses
  obtain ⟨C, h⟩ := hamiltonian_localEquilibrium g (smoothSolution_Tw P.D_pos.le) (Tw_pos P.D) S
  refine ⟨g, C, fun ℓ _ => ?_⟩
  obtain ⟨X, hX⟩ := exists_isFlow (P := P) (ℓ := ℓ) g (Tw_pos P.D)
  exact ⟨X, hX, fun k hk => h ℓ inferInstance X hX k hk⟩

/-- the hypotheses of the reservoir statement can be met: `ν` with the prescribed means -/
theorem reservoir_not_vacuous (P : Params) {Tl Tr B : ℝ} (hl : 0 < Tl) (hr : 0 < Tr) (hB : max Tl Tr ≤ B) {ℓ : ℕ} [NeZero ℓ] (A L : ℕ) :
    ∃ ν : Measure (Field ℓ), IsProbabilityMeasure ν ∧ (∀ a, Integrable (fun J : Field ℓ => J a) ν) ∧ (∀ a, site a ≤ A → ∫ J, P.ω * J a ∂ν = Tl) ∧
      (∀ a, A + L < site a → ∫ J, P.ω * J a ∂ν = Tr) ∧ (∀ a, inside A L a → 0 ≤ ∫ J, P.ω * J a ∂ν ∧ ∫ J, P.ω * J a ∂ν ≤ B) := by
  have hω := P.hω.ne'
  set t : Field ℓ := fun a => if site a ≤ A then Tl else Tr
  have ht : ∀ a, 0 < t a := fun a => by dsimp only [t]; split_ifs <;> assumption
  have hm : ∀ a, ∫ J, P.ω * J a ∂(actions P t) = t a := fun a => by
    rw [integral_const_mul, (actions_mean P ht a).2]; field_simp
  refine ⟨actions P t, isProb_actions P ht, fun a => (actions_mean P ht a).1, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [hm]; exact if_pos ha
  · rw [hm]; exact if_neg (by omega)
  · rw [hm]; dsimp only [t]; split_ifs
    · exact ⟨hl.le, (le_max_left _ _).trans hB⟩
    · exact ⟨hr.le, (le_max_right _ _).trans hB⟩

end Osc.Examples
