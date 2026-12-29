import Osc.Main
import Osc.LMain

/-!
# The Hamiltonians in the form and in the units of the paper

The formulas (V), (H) for `d = 1`, (window) and (Hloc) are typed here as they stand in the paper. `H_eq_paper` and `HL_eq_paper` say that the functions `Osc.H` and `Osc.Loc.HL`,
from which the files derive the motion, are these functions.
-/

open MeasureTheory Set
noncomputable section
namespace Osc.Paper
open Osc Osc.Loc

/-- (V): `r` is `φ_x - φ_y` modulo one -/
def paperV (n : ℕ) (φx Jx φy Jy : ℝ) : ℝ :=
  let r := Int.fract (φx - φy)
  min (Jx * Jy / (Jx + Jy)) ((Jx + Jy) * Int.fract (n * r) * (1 - Int.fract (n * r)))

theorem fract_mul_fract (n : ℕ) (z : ℝ) : Int.fract (n * Int.fract z) = Int.fract (n * z) := by
  rw [Int.fract_eq_fract]; exact ⟨-(n * ⌊z⌋), by rw [Int.fract]; push_cast; ring⟩

theorem V_eq_paper (n : ℕ) (p i q j : ℝ) : V n p i q j = paperV n p i q j := by
  simp only [V, paperV, fract_mul_fract]; congr 1; ring

/-- (H) for `d = 1`, sites `x ∈ ℤ/L`, `L = 2ℓ`, slot length `τ`, clock angle `θ ∈ ℝ/2πℤ`, frequency `Ω = π/τ`; `m` depends on the arc `⌊N r⌋`; the pairs of slot 1 begin at
even sites, those of slot 2 at odd sites -/
def paperH (N : ℕ) (m : ℕ → ℕ) (b ω τ : ℝ) (γ γ' γ'' : ℕ → ℝ → ℝ) {ℓ : ℕ} [NeZero (2 * ℓ)] (θ I : ℝ) (φ J : ZMod (2 * ℓ) → ℝ) : ℝ :=
  Real.pi / τ * I + ω * ∑ x, J x - ∑ k ∈ Finset.Icc 1 2, ∑ x : ZMod (2 * ℓ) with x.val % 2 = (k + 1) % 2,
    (2 * Real.pi / N * m ⌊(N : ℝ) * Int.fract (φ x - φ (x + 1))⌋₊ * γ k θ * paperV N (φ x) (J x) (φ (x + 1)) (J (x + 1))
      + 6 * Real.pi * γ' k θ * paperV 1 (φ x) (J x) (φ (x + 1)) (J (x + 1)) + Real.pi * b * γ'' k θ * (J x + J (x + 1)) ^ 2)

/-- the site of an atom as an element of `ℤ/2ℓ` -/
def st {ℓ : ℕ} (a : Atom ℓ) : ZMod (2 * ℓ) := ((site a : ℕ) : ZMod (2 * ℓ))

variable {ℓ : ℕ} [NeZero ℓ]

theorem site_lt (a : Atom ℓ) : site a < 2 * ℓ := by
  have := ZMod.val_lt a.1; unfold site; split_ifs <;> omega

instance : NeZero (2 * ℓ) := ⟨by have := NeZero.ne ℓ; omega⟩

theorem st_val (a : Atom ℓ) : (st a).val = site a := ZMod.val_natCast_of_lt (site_lt a)

theorem st_bij : Function.Bijective (st : Atom ℓ → ZMod (2 * ℓ)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    have h1 : site (x, s) = site (y, t) := by rw [← st_val, ← st_val, h]
    unfold site at h1
    have h2 : s = t := by cases s <;> cases t <;> simp at h1 ⊢ <;> omega
    subst h2
    have h3 : x.val = y.val := by dsimp only at h1; omega
    rw [ZMod.val_injective ℓ h3]
  · simp [Fintype.card_prod, ZMod.card, mul_comm]

omit [NeZero ℓ] in
theorem site_true (x : ZMod ℓ) : site ((x, true) : Atom ℓ) = 2 * x.val + 1 := rfl
omit [NeZero ℓ] in
theorem site_false (x : ZMod ℓ) : site ((x, false) : Atom ℓ) = 2 * x.val := rfl

/-- the second atom of a pair is the right neighbour of the first one, in both slots, also across the end of the ring -/
theorem st_second (k : ℕ) (x : ZMod ℓ) : st (second k x : Atom ℓ) = st (first k x) + 1 := by
  by_cases h : Even k
  · have e1 : (first k x : Atom ℓ) = (x, true) := if_pos h
    have e2 : (second k x : Atom ℓ) = (x + 1, false) := if_pos h
    rw [e1, e2]
    unfold st
    rw [site_true, site_false]
    have hx := ZMod.val_lt x
    rcases Nat.lt_or_ge (x.val + 1) ℓ with h1 | h1
    · have : Fact (1 < ℓ) := ⟨by omega⟩
      have e : (x + 1).val = x.val + 1 := by rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; exact h1), ZMod.val_one]
      rw [e]; push_cast; ring
    · have e1 : x.val + 1 = ℓ := by omega
      have e2 : x + 1 = 0 := by
        have h2 := ZMod.natCast_zmod_val x
        rw [← h2, ← Nat.cast_succ, Nat.succ_eq_add_one, e1, ZMod.natCast_self]
      have e3 : 2 * x.val + 1 + 1 = 2 * ℓ := by omega
      have e4 : ((2 * x.val + 1 : ℕ) : ZMod (2 * ℓ)) + 1 = ((2 * x.val + 1 + 1 : ℕ) : ZMod (2 * ℓ)) := by push_cast; ring
      rw [e2, ZMod.val_zero, e4, e3, ZMod.natCast_self]; simp
  · have e1 : (first k x : Atom ℓ) = (x, false) := if_neg h
    have e2 : (second k x : Atom ℓ) = (x, true) := if_neg h
    rw [e1, e2]
    unfold st
    rw [site_true, site_false]; push_cast; ring

theorem st_first (k : ℕ) (x : ZMod ℓ) : (st (first k x : Atom ℓ)).val = 2 * x.val + if Even k then 1 else 0 := by
  rw [st_val]; unfold first site; split_ifs <;> simp_all

/-- the pairs of slot `k` -/
theorem sum_slot {k : ℕ} (hk : k = 1 ∨ k = 2) (G : ZMod (2 * ℓ) → ℝ) :
    ∑ y : ZMod (2 * ℓ) with y.val % 2 = (k + 1) % 2, G y = ∑ x : ZMod ℓ, G (st (first k x : Atom ℓ)) := by
  rw [Finset.sum_filter, ← (st_bij (ℓ := ℓ)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool, st_val]
  rcases hk with rfl | rfl <;> simp [site, first, Nat.add_mod]

/-- **`Osc.H` is the function (H) of the paper** for `d = 1`, `τ = 1`, with `θ_Lean = θ/π`, `I_Lean = π I` (a canonical change of variables) and with pulses that have the same shape
in both slots, `γ_k(θ) = g(θ/π - (k-1))`. -/
theorem H_eq_paper (P : Params) (g : Pulses) (θ I : ℝ) (φ J : ZMod (2 * ℓ) → ℝ) :
    Osc.H P g (⟨θ / Real.pi, Real.pi * I, fun a => φ (st a), fun a => J (st a)⟩ : Full ℓ) =
      paperH P.N P.m P.b P.ω 1 (fun k θ => g.g₁ (θ / Real.pi - (k - 1 : ℕ))) (fun k θ => g.g₂ (θ / Real.pi - (k - 1 : ℕ))) (fun k θ => g.g₃ (θ / Real.pi - (k - 1 : ℕ))) θ I φ J := by
  unfold paperH
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by norm_num), sum_slot (Or.inl rfl), sum_slot (Or.inr rfl), ← (st_bij (ℓ := ℓ)).sum_comp J]
  simp only [Osc.H, pairEnergy, V_eq_paper, st_second, digit, lead]
  norm_num
  ring

/-- the pulses in time: over slot `k` the integral of each is one (`θ = π t`) -/
theorem pulse_time (g : Pulses) (k : ℕ) (hk : 1 ≤ k) : ∫ t in ((k - 1 : ℕ) : ℝ)..k, g.g₁ (Real.pi * t / Real.pi - (k - 1 : ℕ)) = 1 := by
  have : ∀ t : ℝ, Real.pi * t / Real.pi = t := fun t => by field_simp
  simp only [this]
  rw [intervalIntegral.integral_comp_sub_right (fun t => g.g₁ t), sub_self]
  have : (k : ℝ) - (k - 1 : ℕ) = 1 := by rw [Nat.cast_sub hk]; push_cast; ring
  rw [this]; exact g.int₁

/-- (window) and (Hloc), sites `x ∈ ℤ/L`, clock angles `θ_x ∈ ℝ/2πℤ`, `Ω = π/τ` -/
def paperHloc (N : ℕ) (m : ℕ → ℕ) (b ω τ : ℝ) (g g' g'' : ℝ → ℝ) {L : ℕ} [NeZero L] (θ I φ J : ZMod L → ℝ) : ℝ :=
  let Ω := Real.pi / τ
  let l := fun x : ZMod L => 1 / 2 * Int.fract ((θ x - θ (x - 1)) / (2 * Real.pi)) * Int.fract ((θ x - θ (x + 1)) / (2 * Real.pi))
  let ζ := fun x : ZMod L => 1 / l x * Int.fract (θ x / (2 * Real.pi))
  ∑ x, (Ω * I x + ω * J x) - ∑ x, Ω / (2 * Real.pi * l x) *
    (2 * Real.pi / N * m ⌊(N : ℝ) * Int.fract (φ x - φ (x + 1))⌋₊ * g (ζ x) * paperV N (φ x) (J x) (φ (x + 1)) (J (x + 1))
      + 6 * Real.pi * g' (ζ x) * paperV 1 (φ x) (J x) (φ (x + 1)) (J (x + 1)) + Real.pi * b * g'' (ζ x) * (J x + J (x + 1)) ^ 2)

/-- **`Osc.Loc.HL` is the function (Hloc) of the paper** for `2 τ = 1`, with `θ_Lean = θ/2π`, `I_Lean = 2π I`. -/
theorem HL_eq_paper (P : Params) (g : LPulses) {L : ℕ} [NeZero L] (θ I φ J : ZMod L → ℝ) :
    HL P g (⟨fun x => θ x / (2 * Real.pi), fun x => 2 * Real.pi * I x, φ, J⟩ : LFull L) = paperHloc P.N P.m P.b P.ω (1 / 2) g.g₁ g.g₂ g.g₃ θ I φ J := by
  have hπ := Real.pi_ne_zero
  have hd : ∀ x : ZMod L, dur (fun x => θ x / (2 * Real.pi)) x =
      1 / 2 * Int.fract ((θ x - θ (x - 1)) / (2 * Real.pi)) * Int.fract ((θ x - θ (x + 1)) / (2 * Real.pi)) := fun x => by
    unfold dur; rw [← sub_div, ← sub_div]; ring
  have he : ∀ x : ZMod L, elapsed (fun x => θ x / (2 * Real.pi)) x =
      1 / (1 / 2 * Int.fract ((θ x - θ (x - 1)) / (2 * Real.pi)) * Int.fract ((θ x - θ (x + 1)) / (2 * Real.pi))) * Int.fract (θ x / (2 * Real.pi)) := fun x => by
    unfold elapsed; rw [hd]; ring
  unfold paperHloc HL
  simp only [hd, he, pairEnergyL, V_eq_paper, digit, lead]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    have h0 : (2 * Real.pi) ≠ 0 := by positivity
    have key : ∀ l : ℝ, Real.pi / (1 / 2) / (2 * Real.pi * l) = l⁻¹ := fun l => by
      rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring, ← div_div, div_self h0, one_div]
    rw [key]

end Osc.Paper
