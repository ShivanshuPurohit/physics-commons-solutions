import Osc.Pulse
import Osc.HeatEquation
import Osc.LHeat
import Osc.LGreenKubo
import Osc.LUnique
import Osc.LExists
import Osc.LOrder

/-!
# Fourier's law for the Hamiltonian of the chain with local clocks

`LHeat` and `LGreenKubo` speak about the contact process `runL`. `LUnique` and `LExists` prove that Hamilton's equations of the Hamiltonian `HL` in `LDefs` have a motion
from almost every initial state and that every motion follows this process. Here both are put together. Every bond has its own clock, the clocks need not strike together,
and all statements hold for all lengths `L ≥ 3`, even or odd, uniformly in the initial angles of the clocks, provided that no contact is in progress at the time zero. This is the
condition `Admissible` in `LDefs`. It holds for instance if all angles lie in the second half of the turn (`admissible_of_half` in `Examples`).
Time is measured in periods of the clocks. In this unit the diffusion constant and the conductivity are `2 D`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Osc.Loc

variable (P : Params) {L : ℕ} [NeZero L]

/-- `X z` is, for almost every initial state `z` of the atoms, a motion of atoms and clocks that starts at `z` with the angles `a` of the clocks and satisfies Hamilton's
equations of `HL`. -/
def IsFlowL (g : LPulses) (a : LField L) (μ : Measure (LState L)) (X : LState L → ℝ → LFull L) : Prop := ∀ᵐ z ∂μ, IsMotionL P g (X z) ∧ StartsL (X z) a z

/-- Energy that passes one bond to the right in the first `K` contacts of every bond. The contact number `n` of the bond `x` begins at the time `n + strike a x` and lasts for the
time `dur a x`. What the atom `x` loses during this contact has passed to the atom `x + 1`. -/
def passedEnergy (a : LField L) (K : ℕ) (X : ℝ → LFull L) : ℝ :=
  P.ω * ∑ x : ZMod L, ∑ n ∈ Finset.range K, ((X (n + strike a x)).J x - (X (n + strike a x + dur a x)).J x)

variable {P}

/-- The Hamiltonian has a motion from almost every initial state, for all admissible angles of the clocks. -/
theorem exists_isFlowL (g : LPulses) (h3 : 3 ≤ L) {a : LField L} (ha : Admissible a) {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) :
    ∃ X : LState L → ℝ → LFull L, IsFlowL P g a (localGibbsL P T₀) X := by
  classical
  have key : ∀ z : LState L, ∃ X : ℝ → LFull L, RegularL P z → IsMotionL P g X ∧ StartsL X a z := fun z => by
    by_cases hz : RegularL P z
    · obtain ⟨X, h1, h2, -⟩ := exists_motionL P pulseUnique pulseExists h3 g ha hz 0
      exact ⟨X, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => ⟨0, 0, 0, 0⟩, fun h => absurd h hz⟩
  choose X hX using key
  exact ⟨X, (ae_regularL P (by omega) h).mono fun z hz => hX z hz⟩

/-- The values of a continuous periodic function at neighbouring atoms differ little on a long ring. -/
theorem exists_close {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ∀ x : ZMod L, |f (placeL x) - f (placeL (x + 1))| ≤ δ := by
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff_le.mp (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn (s := Icc (0 : ℝ) 1))) δ hδ
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge η⁻¹
  refine ⟨max L₀ 1, fun L hL _ x => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : (L : ℝ)⁻¹ ≤ η := inv_le_of_inv_le₀ hη (hL₀.trans (by exact_mod_cast (le_max_left _ _).trans hL))
  have hv := ZMod.val_lt x
  have hx : (x.val : ℝ) + 1 ≤ L := by exact_mod_cast hv
  -- the place of the next atom, up to a full turn
  have h2 : f (placeL (x + 1)) = f (((x.val : ℝ) + 1) / L) := by
    unfold placeL
    rcases Nat.lt_or_ge (x.val + 1) L with h | h
    · have e : (x + 1).val = x.val + 1 := by
        have hL2 : Fact (1 < L) := ⟨by omega⟩
        rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact h), ZMod.val_one]
      rw [e]; push_cast; rfl
    · have e : x.val + 1 = L := by omega
      have h0 : x + 1 = 0 := by
        have := ZMod.natCast_zmod_val x
        rw [← this, ← Nat.cast_succ, Nat.succ_eq_add_one, e, ZMod.natCast_self]
      have e' : (x.val : ℝ) + 1 = L := by exact_mod_cast e
      rw [h0, ZMod.val_zero, Nat.cast_zero, zero_div, e', div_self hL0.ne', ← hper 0, zero_add]
  rw [h2, ← Real.dist_eq]
  refine hη' _ ⟨by unfold placeL; positivity, ?_⟩ _ ⟨by positivity, ?_⟩ ?_
  · unfold placeL; rw [div_le_one hL0]; linarith
  · rw [div_le_one hL0]; exact hx
  · rw [Real.dist_eq, show placeL x - ((x.val : ℝ) + 1) / L = -(L : ℝ)⁻¹ by unfold placeL; field_simp; ring, abs_neg, abs_of_pos (inv_pos.mpr hL0)]
    exact h1

/-- **Heat equation for the Hamiltonian chain with local clocks.** Let `T` be a classical solution of `∂T/∂s = D ∂²T/∂x²` on the circle of length 1 with positive initial values. Let the
ring of `L` atoms start in the local Gibbs state with the temperature profile `T 0` and move by Hamilton's equations. Then after `s` periods, `2 s ≤ S L²`, the energy profile, tested
with a continuous function `f`, is `∫ f T(2 s / L², ·)` up to an error whose mean square is as small as we like if the ring is long enough. This holds at every time `s`, also
while contacts are in progress, and uniformly in the initial angles of the clocks for which no contact is in progress at the time zero. -/
theorem local_heatEquation (g : LPulses) {T : ℝ → ℝ → ℝ} (hsol : HeatSolution P.D T) (hpos : ∀ x, 0 < T 0 x)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ∀ a : LField L, Admissible a → ∀ X : LState L → ℝ → LFull L, IsFlowL P g a (localGibbsL P (T 0)) X →
      ∀ s : ℝ, 0 ≤ s → 2 * s ≤ S * L ^ 2 →
      ∫⁻ z : LState L, ENNReal.ofReal ((profileL P f (X z s).J - ∫ x in (0 : ℝ)..1, f x * T (2 * s / L ^ 2) x) ^ 2) ∂(localGibbsL P (T 0)) ≤ ENNReal.ofReal ε := by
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
  calc _ ≤ ∫⁻ z, (2 * ENNReal.ofReal ((profileL P f (runL P l z).2 - I) ^ 2) +
        ENNReal.ofReal (8 * δ ^ 2) * ENNReal.ofReal (((L : ℝ)⁻¹ * ∑ x : ZMod L, P.ω * |(runL P l z).2 x|) ^ 2)) ∂(localGibbsL P (T 0)) := lintegral_mono_ae hclose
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

/-- **Green–Kubo formula for the Hamiltonian chain with local clocks.** In equilibrium at temperature `T` let `E` be the mean square of the energy that has passed to the right in
`K` periods. Then `E / (2 T² L K)` differs by at most `C/√K` from `2 D`, the diffusion constant of the heat equation per period (the heat capacity per atom is 1). The constant `C` does not
depend on the length of the ring and on the admissible angles of the clocks. -/
theorem local_greenKubo (g : LPulses) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ L : ℕ, 3 ≤ L → ∀ _ : NeZero L, ∀ a : LField L, Admissible a →
      ∀ X : LState L → ℝ → LFull L, IsFlowL P g a (localGibbsL P fun _ => T) X → ∀ K : ℕ, 1 ≤ K →
      |(2 * T ^ 2 * L * K)⁻¹ * ∫ z : LState L, passedEnergy P a K (X z) ^ 2 ∂(localGibbsL P fun _ => T) - 2 * P.D| ≤ C / Real.sqrt K := by
  obtain ⟨C, hC0, hC⟩ := localGreenKubo P (freshL P)
  refine ⟨C / 2, by positivity, fun T hT L h3 _ a ha X hX K hK => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨l, hl⟩ := exists_reach_const ha.strikes K
  have hlen : (l.length : ℝ) = L * K := by
    rw [hl.length_eq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; push_cast; rfl
  have h := (hC T hT L inferInstance (strike a) ha.strikes _ l hl).2
  have e : ∫ z : LState L, passedEnergy P a K (X z) ^ 2 ∂(localGibbsL P fun _ => T) = ∫ z : LState L, passedL P l z ^ 2 ∂(localGibbsL P fun _ => T) := by
    refine integral_congr_ae ?_
    filter_upwards [hX, ae_regularL P (by omega) fun _ => hT] with z hz hr
    simp only [passedEnergy, (motion_eq_runL P pulseUnique h3 g ha hr hz.1 hz.2).2 K l hl]
  rw [e]
  set E := ∫ z : LState L, passedL P l z ^ 2 ∂(localGibbsL P fun _ => T)
  rw [hlen] at h
  have hs : Real.sqrt (L * (L * K)) = L * Real.sqrt K := by rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL0.le]
  rw [hs] at h
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  have e1 : (2 * T ^ 2 * L * K)⁻¹ * E - 2 * P.D = (2 * T ^ 2 * L * K)⁻¹ * (E - 4 * P.D * T ^ 2 * (L * K)) := by field_simp; ring
  rw [e1, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  have hKs : (K : ℝ) = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt hK0.le).symm
  field_simp
  nlinarith [hKs]

end Osc.Loc
