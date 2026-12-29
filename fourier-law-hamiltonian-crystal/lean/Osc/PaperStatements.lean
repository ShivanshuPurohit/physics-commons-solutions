import Osc.LMain
import Osc.Main

/-!
# Theorem 2 in full, and three complements

`theorem2_full` is Theorem 2 of the paper for `d = 1`: the phases are independent of the pair (energies, exponential variables). `greenKubo_ratio` says that the mean square of the
energy that has passed, divided by the number of atoms and by the square of the temperature, is the same number for all lengths and temperatures, so that its limit is uniform.
`local_heatEquation_upper` shows that the lower integral in `local_heatEquation` hides nothing, and `motion_follows` says that a motion with local clocks follows the contact rule also in
the phases.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Osc.Loc
variable {P : Params}
/-- **The lower integral in `local_heatEquation` hides nothing**: a measurable function above the integrand has an integral of at most `ε`. -/
theorem local_heatEquation_upper (g : LPulses) {T : ℝ → ℝ → ℝ} (hsol : HeatSolution P.D T) (hpos : ∀ x, 0 < T 0 x)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ∀ a : LField L, Admissible a → ∀ X : LState L → ℝ → LFull L, IsFlowL P g a (localGibbsL P (T 0)) X →
      ∀ s : ℝ, 0 ≤ s → 2 * s ≤ S * L ^ 2 →
      ∃ G : LState L → ℝ≥0∞, Measurable G ∧
        (∀ᵐ z ∂(localGibbsL P (T 0) : Measure (LState L)), ENNReal.ofReal ((profileL P f (X z s).J - ∫ x in (0 : ℝ)..1, f x * T (2 * s / L ^ 2) x) ^ 2) ≤ G z) ∧
        ∫⁻ z : LState L, G z ∂(localGibbsL P (T 0)) ≤ ENNReal.ofReal ε := by
  obtain ⟨B, hB0, hB⟩ := HeatEquationAux.exists_bound hsol 0
  have hB' : ∀ x, 0 < T 0 x ∧ T 0 x ≤ B := fun x => ⟨hpos x, (le_abs_self _).trans (hB 0 le_rfl le_rfl x)⟩
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 16 * (δ * B) ^ 2 = ε / 2 :=
    ⟨Real.sqrt (ε / 32) / B, by positivity, by rw [div_mul_cancel₀ _ hB0.ne', Real.sq_sqrt (by positivity)]; ring⟩
  obtain ⟨L₁, h₁⟩ := localHeat P T hsol hpos f hf hper S (ε / 4) (by positivity)
  obtain ⟨L₂, h₂⟩ := exists_close hf hper hδ0
  refine ⟨max (max L₁ L₂) 3, fun L hL _ a ha X hX s hs hsS => ?_⟩
  have h3 : 3 ≤ L := (le_max_right _ _).trans hL
  have hω := P.hω
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  obtain ⟨l, hl⟩ := exists_reach ha.strikes hs
  have hn : (fun x : ZMod L => ⌊s + 1 - strike a x⌋₊) = fun x => ⌊a x + s⌋₊ := funext fun x => by congr 1; unfold strike; ring
  have hcount : ∀ x : ZMod L, |((⌊s + 1 - strike a x⌋₊ : ℕ) : ℝ) - s| ≤ 1 := fun x => by
    have hx := (ha x).1
    have e : s + 1 - strike a x = a x + s := by unfold strike; ring
    rw [e, abs_le]
    exact ⟨by linarith [Nat.lt_floor_add_one (a x + s), hx.1], by linarith [Nat.floor_le (add_nonneg hx.1.le hs), hx.2]⟩
  have hheat := h₁ L ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) inferInstance (strike a) ha.strikes _ l hl s hs hsS hcount
  have henergy := localEnergy P hB' (L := L) (by omega) l
  set I := ∫ x in (0 : ℝ)..1, f x * T (2 * s / L ^ 2) x
  -- the difference between the state during a contact and the state after the last complete contacts
  have hclose : ∀ᵐ z ∂(localGibbsL P (T 0) : Measure (LState L)),
      ENNReal.ofReal ((profileL P f (X z s).J - I) ^ 2) ≤ 2 * ENNReal.ofReal ((profileL P f (runL P l z).2 - I) ^ 2) +
        ENNReal.ofReal (8 * δ ^ 2) * ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |(runL P l z).2 x|) ^ 2) := by
    filter_upwards [hX, ae_regularL P (by omega) hpos] with z hz hr
    obtain ⟨d, hd, hd'⟩ := (motion_eq_runL P pulseUnique h3 g ha hr hz.1 hz.2).1 s hs l (hn ▸ hl)
    set J := (runL P l z).2
    set A := (L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |J x|
    have hshift : ∀ u : ZMod L → ℝ, ∑ x, u (x + 1) = ∑ x, u x := fun u => Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) u
    have e1 : profileL P f (X z s).J - profileL P f J = (L : ℝ)⁻¹ * ∑ x : ZMod L, (f (placeL x) - f (placeL (x + 1))) * (P.ω * d x) := by
      unfold profileL
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      have e2 : ∑ x : ZMod L, f (placeL (x + 1)) * (P.ω * d x) = ∑ x : ZMod L, f (placeL x) * (P.ω * d (x - 1)) := by
        rw [← hshift fun x => f (placeL x) * (P.ω * d (x - 1))]
        exact Finset.sum_congr rfl fun x _ => by rw [add_sub_cancel_right]
      simp only [sub_mul, Finset.sum_sub_distrib, e2]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hd x]; ring
    have e3 : |profileL P f (X z s).J - profileL P f J| ≤ 2 * δ * A := by
      rw [e1, abs_mul, abs_of_pos (inv_pos.mpr hL0)]
      have : |∑ x : ZMod L, (f (placeL x) - f (placeL (x + 1))) * (P.ω * d x)| ≤ ∑ x : ZMod L, δ * (P.ω * (|J x| + |J (x + 1)|)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_mul, abs_of_pos hω]
          exact mul_le_mul (h₂ L ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) inferInstance x)
            (mul_le_mul_of_nonneg_left ((hd' x).trans (add_le_add (le_abs_self _) (le_abs_self _))) hω.le) (by positivity) hδ0.le)
      refine (mul_le_mul_of_nonneg_left this (inv_pos.mpr hL0).le).trans (le_of_eq ?_)
      simp only [A, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hshift fun x => |J x|]
      ring
    have hA : 0 ≤ A := by positivity
    have e4 : (profileL P f (X z s).J - I) ^ 2 ≤ 2 * (profileL P f J - I) ^ 2 + 8 * δ ^ 2 * A ^ 2 := by
      have h := abs_le.mp e3
      have h' : (profileL P f (X z s).J - profileL P f J) ^ 2 ≤ (2 * δ * A) ^ 2 := sq_le_sq' h.1 h.2
      nlinarith [sq_nonneg ((profileL P f (X z s).J - profileL P f J) - (profileL P f J - I))]
    refine (ENNReal.ofReal_le_ofReal e4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (by positivity)]
  have hm1 : Measurable fun z : LState L => profileL P f (runL P l z).2 := by
    unfold profileL
    exact (Finset.measurable_sum _ fun x _ => (((measurable_pi_apply x).comp (measurable_runL P l).snd).const_mul _).const_mul _).const_mul _
  have hm2 : Measurable fun z : LState L => (L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |(runL P l z).2 x| := by
    refine (Finset.measurable_sum _ fun x _ => ?_).const_mul _
    have h := ((measurable_pi_apply x).comp (measurable_runL P l).snd)
    exact (measurable_norm.comp h).const_mul _
  refine ⟨_, ?_, hclose, ?_⟩
  · exact ((((hm1.sub_const I).pow_const 2).ennreal_ofReal).const_mul 2).add (((hm2.pow_const 2).ennreal_ofReal).const_mul _)
  calc
    _ ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (8 * δ ^ 2) * ENNReal.ofReal (2 * B ^ 2) := by
      rw [lintegral_add_left, lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      · gcongr
      · have hm : Measurable fun z : LState L => profileL P f (runL P l z).2 := by
          unfold profileL
          exact (Finset.measurable_sum _ fun x _ => (((measurable_pi_apply x).comp (measurable_runL P l).snd).const_mul _).const_mul _).const_mul _
        exact (((hm.sub_const I).pow_const 2).ennreal_ofReal).const_mul 2
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; linarith [show 8 * δ ^ 2 * (2 * B ^ 2) = 16 * (δ * B) ^ 2 by ring]


end Osc.Loc

namespace Osc
open LocalEquilibriumAux
variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-- One clock: the state after `k` slots is almost surely a measurable function of the initial state, so the lower integrals are integrals. -/
theorem aemeasurable_J {g : Pulses} {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) {X : State ℓ → ℝ → Full ℓ} (hX : IsFlow P g (localGibbs P T₀) X) (k : ℕ) :
    AEMeasurable (fun z => (X z k).J) (localGibbs P T₀) := by
  refine ⟨fun z => (run P k z).2, (measurable_run P k).snd, ?_⟩
  filter_upwards [hX.J_eq h] with z hz using hz k

/-- **The part of Theorem 2 that `hamiltonian_localEquilibrium` does not state**: after `k` slots the phases are independent, uniform, and independent of the pair
(actions, `Z`), where `Z` is the shadow, the family used in the proof of `hamiltonian_localEquilibrium`. -/
theorem phases_independent {g : Pulses} {T₀ : ℝ → ℝ} (hpos : ∀ x, 0 < T₀ x) {X : State ℓ → ℝ → Full ℓ} (hX : IsFlow P g (localGibbs P T₀) X) (k : ℕ) :
    ∃ ρ : Measure (Field ℓ × Field ℓ), IsFiniteMeasure ρ ∧
      Measure.map (fun z : State ℓ => ((fun a => Int.fract ((X z k).φ a)), ((X z k).J, shadow P T₀ z k))) (localGibbs P T₀) = (phases ℓ).prod ρ := by
  have ht : ∀ a : Atom ℓ, 0 < T₀ (place a) := fun a => hpos _
  have hprob := isProb_actions P ht
  have hp := isProb_phases (ℓ := ℓ)
  set ν := actions P fun a : Atom ℓ => T₀ (place a)
  set u : Field ℓ → Field ℓ := fun J a => P.ω * J a / T₀ (place a) with hu'
  have hu : Measurable u := measurable_pi_lambda _ fun a => by fun_prop
  have hJ : ∀ k, Measurable fun z : State ℓ => ((run P k z).1, ((run P k z).2, chain P u z k)) := fun k =>
    (measurable_run P k).fst.prodMk ((measurable_run P k).snd.prodMk (measurable_chain P hu k))
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ : Measure (Field ℓ × Field ℓ), IsFiniteMeasure ρ ∧
      Measure.map (fun z : State ℓ => ((run P k z).1, ((run P k z).2, chain P u z k))) ((phases ℓ).prod ν) = (phases ℓ).prod ρ := by
    induction k with
    | zero =>
      have hg : Measurable fun J : Field ℓ => (J, u J) := measurable_id.prodMk hu
      refine ⟨Measure.map (fun J => (J, u J)) ν, inferInstance, ?_⟩
      have h := Measure.map_prod_map (phases ℓ) ν measurable_id hg
      rw [Measure.map_id] at h
      rw [h]; rfl
    | succ k ih =>
      obtain ⟨ρ, hρ, h1⟩ := ih
      have hG : ∀ c, Measurable fun v : Field ℓ × Field ℓ => (slotJ P (k + 1) c v.1, slotJ P (k + 1) c v.2) := fun c =>
        ((measurable_slotJ P (k + 1) c).comp measurable_fst).prodMk ((measurable_slotJ P (k + 1) c).comp measurable_snd)
      have hκ : Measurable fun v : Field ℓ × Field ℓ => DigitsAux.push P (k + 1) v.1 := (DigitsAux.measurable_push P (k + 1)).comp measurable_fst
      refine ⟨avg P (fun c v => (slotJ P (k + 1) c v.1, slotJ P (k + 1) c v.2)) ρ, DigitsAux.isFiniteMeasure_avg P _ ρ, ?_⟩
      rw [← DigitsAux.map_fresh P (k + 1) ρ _ hκ _ hG, ← h1, Measure.map_map (DigitsAux.measurable_fresh P (k + 1) hκ hG) (hJ k)]
      congr 1
  refine ⟨ρ, hρ, ?_⟩
  rw [← h1]
  refine Measure.map_congr ?_
  filter_upwards [hX, ae_regular P (freshDigits P) hpos] with z hz hr
  obtain ⟨-, m1, m2⟩ := motion_eq_run P pulseUnique g hr hz.1 hz.2 k
  exact Prod.ext (funext m1) (Prod.ext m2 (shadow_eq_chain P T₀ z k))

end Osc

namespace Osc
open LocalEquilibriumAux
variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-- **Theorem 2 of the paper in full** (one clock, ends of the slots): one family `Z` such that the phases are independent, uniform and independent of (energies, `Z`), the `Z a` are
independent and exponential with mean one, and the mean square error is at most `C/ℓ`. -/
theorem theorem2_full (g : Pulses) {T : ℝ → ℝ → ℝ} (hsol : SmoothSolution P.D T) (hpos : ∀ x, 0 < T 0 x) (S : ℝ) :
    ∃ C : ℝ, ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ X : State ℓ → ℝ → Full ℓ, IsFlow P g (localGibbs P (T 0)) X → ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
      ∃ (Z : State ℓ → Field ℓ) (ρ : Measure (Field ℓ × Field ℓ)), Measure.map Prod.snd ρ = (Measure.pi fun _ => ProbabilityTheory.expMeasure 1) ∧
        Measure.map (fun z : State ℓ => ((fun a => Int.fract ((X z k).φ a)), ((X z k).J, Z z))) (localGibbs P (T 0)) = (phases ℓ).prod ρ ∧
        ∀ a : Atom ℓ, ∫⁻ z : State ℓ, ENNReal.ofReal ((energy P (X z k) a - T (k / (2 * ℓ) ^ 2) (place a) * Z z a) ^ 2) ∂(localGibbs P (T 0))
          ≤ ENNReal.ofReal (C / ℓ) := by
  obtain ⟨C, hC⟩ := localEquilibrium P T hsol hpos S
  refine ⟨C, fun ℓ _ X hX k hk => ?_⟩
  obtain ⟨ρ, hρ, h1⟩ := phases_independent P hpos hX k
  have hp := isProb_phases (ℓ := ℓ)
  have ht : ∀ a : Atom ℓ, 0 < T 0 (place a) := fun a => hpos _
  have hprob := isProb_actions P ht
  have hu : Measurable (fun (J : Field ℓ) a => P.ω * J a / T 0 (place a)) := measurable_pi_lambda _ fun a => by fun_prop
  -- the flow and the contact rule agree almost surely
  have hae : (fun z : State ℓ => ((fun a => Int.fract ((X z k).φ a)), ((X z k).J, shadow P (T 0) z k))) =ᵐ[localGibbs P (T 0)]
      fun z => ((run P k z).1, ((run P k z).2, shadow P (T 0) z k)) := by
    filter_upwards [hX, ae_regular P (freshDigits P) hpos] with z hz hr
    obtain ⟨-, m1, m2⟩ := motion_eq_run P pulseUnique g hr hz.1 hz.2 k
    exact Prod.ext (funext m1) (Prod.ext m2 rfl)
  have hm : Measurable fun z : State ℓ => ((run P k z).1, ((run P k z).2, shadow P (T 0) z k)) := by
    simp_rw [shadow_eq_chain]
    exact (measurable_run P k).fst.prodMk ((measurable_run P k).snd.prodMk (measurable_chain P hu k))
  refine ⟨fun z => shadow P (T 0) z k, ρ, ?_, h1, fun a => ?_⟩
  · -- the law of `Z` alone
    have e1 := (hC ℓ inferInstance k hk).1
    have e2 : Measure.map (Prod.snd ∘ Prod.snd) (Measure.map (fun z : State ℓ => ((run P k z).1, ((run P k z).2, shadow P (T 0) z k))) (localGibbs P (T 0))) =
        Measure.map (Prod.snd ∘ Prod.snd) ((phases ℓ).prod ρ) := by rw [← h1, Measure.map_congr hae]
    rw [Measure.map_map (measurable_snd.comp measurable_snd) hm, ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul] at e2
    have hm2 : Measurable fun z : State ℓ => ((run P k z).1, shadow P (T 0) z k) := by
      simp_rw [shadow_eq_chain]; exact (measurable_run P k).fst.prodMk (measurable_chain P hu k)
    have e3 := congrArg (Measure.map Prod.snd) e1
    rw [Measure.map_map measurable_snd hm2, Measure.map_snd_prod, measure_univ, one_smul] at e3
    rw [← e2, ← e3]; rfl
  · refine le_of_eq_of_le (lintegral_congr_ae ?_) ((hC ℓ inferInstance k hk).2 a)
    filter_upwards [hX.J_eq hpos] with z hz
    simp only [energy, hz k]

end Osc

namespace Osc.Loc
open LUniqueAux
variable (P : Params) {L : ℕ} [NeZero L]

/-- **Every motion follows the contact rule, phases included** (local clocks): whenever neither bond of the atom `c` is in contact, `c` is in the state given by `runL`. -/
theorem motion_follows (h3 : 3 ≤ L) (g : LPulses) {a : LField L} (ha : Admissible a) {z : LState L} (hz : RegularL P z) {X : ℝ → LFull L} (hX : IsMotionL P g X)
    (h0 : StartsL X a z) {n : ZMod L → ℕ} {l : List (ZMod L)} (hl : Reach (strike a) n l) : Follows P a X n (runL P l z) := by
  have hang := fun s (hs : 0 ≤ s) => clock_angleL hX h0.1 hs
  obtain ⟨hc, E, hE, hH⟩ := hX
  have hM : Moves P g a z X E := ⟨by omega, ha, hz, h0.2.1, h0.2.2, fun x => (hc x).2.2.1, fun x => (hc x).2.2.2, hE, hang, hH⟩
  exact hM.follows pulseUnique hl

end Osc.Loc

namespace Osc
/-- the ratio in the Green–Kubo formula for one clock is the same for all lengths of the ring and all temperatures, so its limit is uniform -/
theorem greenKubo_ratio (P : Params) : ∃ r : ℕ → ℝ, ∀ (g : Pulses) (T : ℝ), 0 < T → ∀ (ℓ : ℕ) (_ : NeZero ℓ) (X : State ℓ → ℝ → Full ℓ),
    IsFlow P g (localGibbs P fun _ => T) X → ∀ K : ℕ,
      Integrable (fun z => (∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2) (localGibbs P fun _ => T) ∧
      ∫ z : State ℓ, (∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2 ∂(localGibbs P fun _ => T) = 2 * ℓ * T ^ 2 * r K := by
  -- `r (K+1) = r K + 2 ∑_{j=1}^{K} σ² (-1/N)^(K-j) + σ`
  refine ⟨fun K => Nat.rec 0 (fun K x => x + 2 * ∑ j ∈ Finset.Icc 1 K, P.σ ^ 2 * (-1 / (P.N : ℝ)) ^ (K - j) + P.σ) K, fun g T hT ℓ _ X hX K => ?_⟩
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hN := P.N_pos
  have hσ := P.σ_pos
  -- integrability from the values of the integrals, which are not zero
  have i2 : ∀ j, 1 ≤ j → Integrable (fun z => passed P (X z) j ^ 2) (localGibbs P fun _ => T) := fun j hj => by
    refine not_imp_comm.1 integral_undef ?_
    rw [(hamiltonian_correlation hT hX hj).1]; positivity
  have i1 : ∀ j n, 1 ≤ j → Integrable (fun z => passed P (X z) j * passed P (X z) (j + 1 + n)) (localGibbs P fun _ => T) := fun j n hj => by
    refine not_imp_comm.1 integral_undef ?_
    rw [(hamiltonian_correlation hT hX hj).2 n]
    have : (-1 / (P.N : ℝ)) ^ n ≠ 0 := pow_ne_zero _ (div_ne_zero (by norm_num) hN.ne')
    positivity
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : ∀ z, (∑ k ∈ Finset.Icc 1 (K + 1), passed P (X z) k) ^ 2 =
        (∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 K, passed P (X z) j * passed P (X z) (K + 1) + passed P (X z) (K + 1) ^ 2 := fun z => by
      rw [Finset.sum_Icc_succ_top (by omega), ← Finset.sum_mul]; ring
    have hc : ∀ j ∈ Finset.Icc 1 K, Integrable (fun z => passed P (X z) j * passed P (X z) (K + 1)) (localGibbs P fun _ => T) ∧
        ∫ z, passed P (X z) j * passed P (X z) (K + 1) ∂(localGibbs P fun _ => T) = 2 * ℓ * T ^ 2 * (P.σ ^ 2 * (-1 / (P.N : ℝ)) ^ (K - j)) := fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hk : K + 1 = j + 1 + (K - j) := by omega
      have a1 := i1 j (K - j) h1
      have a2 := (hamiltonian_correlation hT hX h1).2 (K - j)
      rw [← hk] at a1 a2
      exact ⟨a1, by rw [a2]; ring⟩
    have hs : Integrable (fun z => 2 * ∑ j ∈ Finset.Icc 1 K, passed P (X z) j * passed P (X z) (K + 1)) (localGibbs P fun _ => T) :=
      (integrable_finsetSum _ fun j hj => (hc j hj).1).const_mul 2
    simp only [e]
    have i3 := i2 (K + 1) (by omega)
    refine ⟨(ih1.add hs).add i3, ?_⟩
    have e1 : ∫ z, ((∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 K, passed P (X z) j * passed P (X z) (K + 1) + passed P (X z) (K + 1) ^ 2) ∂(localGibbs P fun _ => T) =
        ∫ z, (∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2 ∂(localGibbs P fun _ => T) +
        ∫ z, 2 * ∑ j ∈ Finset.Icc 1 K, passed P (X z) j * passed P (X z) (K + 1) ∂(localGibbs P fun _ => T) + ∫ z, passed P (X z) (K + 1) ^ 2 ∂(localGibbs P fun _ => T) := by
      have h1 : Integrable (fun z => (∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 K, passed P (X z) j * passed P (X z) (K + 1)) (localGibbs P fun _ => T) := ih1.add hs
      rw [integral_add h1 i3, integral_add ih1 hs]
    rw [e1, ih2, integral_const_mul, integral_finsetSum _ fun j hj => (hc j hj).1,
      Finset.sum_congr rfl fun j hj => (hc j hj).2, (hamiltonian_correlation hT hX (j := K + 1) (by omega)).1, ← Finset.mul_sum]
    ring

end Osc
