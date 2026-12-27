import Osc.LClock
import Osc.Ring

/-!
# Every motion of the chain with local clocks follows the contact process

`LDefs` contains the Hamiltonian `HL` and, independently of it, the contact process `runL`. This file shows that every motion from a regular state is described
by `runL`, for every number of contacts and in every order that is possible for the strike times. What a pulse does to a single pair is used in the form of the
statement `PulseUnique` of `PulseDefs`.

* `quarter_meetL`: the quarter turns of the first two pulses of a contact and the shift of the phases by the third pulse make the contact rule `meetL`.
* `pair_contact`: a single pair of atoms during one contact.
* Hamilton's equations. The angle of the clock `x` at the time `s` is `a x + s` (`clock_angleL`). An atom is free as long as neither of its two bonds is in
  contact (`free_atom`). During a contact of the bond `x` the neighbouring bonds are not in contact, and the atoms `x` and `x + 1` move like a single pair
  (`pair_at`).
* `Moves.free`, `Moves.contact`: the atoms of the chain between two contacts and during a contact.
* `Moves.follows`: from the end of its last contact to the beginning of its next one every atom is in the state that `runL` prescribes. This is proved by
  induction over the list of contacts.
* `motion_eq_runL`: the theorem. Its first part compares the actions at any time, when some contacts may be in progress (`Moves.between`). Its second part is
  the energy that has passed to the right (`Moves.passed`).
-/

open MeasureTheory Set

noncomputable section
namespace Osc.Loc
namespace LUniqueAux
open RingAux

/-! ## The contact rule in the frame that rotates with the free atoms -/

/-- The contact rule depends on the phases only modulo one. -/
theorem meetL_fract (P : Params) (p i q j : ℝ) : meetL P (Int.fract p) i (Int.fract q) j = meetL P p i q j := by
  have hd : digit P (Int.fract p) (Int.fract q) = digit P p q := by unfold digit; rw [lead_fract]
  simp only [meetL, hd, lead_fract]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · dsimp only; rw [Int.fract_eq_fract]; exact ⟨-⌊q⌋, by rw [Int.fract]; push_cast; ring⟩
  · dsimp only; rw [Int.fract_eq_fract]; exact ⟨-⌊q⌋, by rw [Int.fract]; push_cast; ring⟩

/-- **The pulses of a contact make the contact rule** `meetL`, if the phases are measured in the frame that rotates with the free atoms. This frame has turned
by `A` before the contact and turns by `C` during the contact. -/
theorem quarter_meetL (P : Params) {p i q j : ℝ} (A C : ℝ) (h : Inside P.N ((p, i), (q, j))) :
    let y := ((quarter 1)^[3] ((quarter P.N)^[P.m (digit P p q)] ((p, i), (q, j)))).rotate (C - P.b * (i + j))
    (Int.fract (y.1.1 - (A + C)), y.1.2) = (meetL P (p - A) i (q - A) j).1 ∧
      (Int.fract (y.2.1 - (A + C)), y.2.2) = (meetL P (p - A) i (q - A) j).2 := by
  have hl : lead (p - A) (q - A) = lead p q := by unfold lead; congr 1; ring
  have hd : digit P (p - A) (q - A) = digit P p q := by unfold digit; rw [hl]
  obtain ⟨h1, h2⟩ := quarter_contact P h
  simp only [Pair.rotate, contact, shift, Prod.mk.injEq] at h1 h2
  obtain ⟨h1, h1'⟩ := h1
  obtain ⟨h2, h2'⟩ := h2
  rw [Int.fract_eq_fract] at h1 h2
  obtain ⟨z₁, h1⟩ := h1
  obtain ⟨z₂, h2⟩ := h2
  simp only [Pair.rotate, meetL, hl, hd]
  exact ⟨Prod.ext (Int.fract_eq_fract.mpr ⟨z₁, by linarith⟩) h1', Prod.ext (Int.fract_eq_fract.mpr ⟨z₂, by linarith⟩) h2'⟩

/-! ## The energy of a pair -/

section pair
variable (P : Params) (g : LPulses)

/-- `pairEnergyL` as a function on pairs. -/
def peL (u : ℝ) (y : Pair) : ℝ := pairEnergyL P g u y.1.1 y.1.2 y.2.1 y.2.2

/-- After the contact there is no pair energy. -/
theorem peL_out {u : ℝ} (h : 1 ≤ u) (y : Pair) : peL P g u y = 0 := by
  simp only [peL, pairEnergyL, g.supp₁ u (Or.inr (by linarith)), g.supp₂ u (Or.inr (by linarith)), g.supp₃ u (Or.inr h)]
  ring

/-- In the first third of a contact of the duration `d` the pair energy is that of a pulse with `n = P.N` and the strengths `P.m`. -/
theorem peL_first {d u : ℝ} (h : u ≤ 1 / 3) (y : Pair) :
    d⁻¹ * peL P g u y = 2 * Real.pi / P.N * (g.g₁ u / d * W P.N P.m y.1.1 y.1.2 y.2.1 y.2.2) := by
  simp only [peL, pairEnergyL, g.supp₂ u (Or.inl h), g.supp₃ u (Or.inl (by linarith)), W, digit]
  ring

/-- In the second third it is that of a pulse with `n = 1` and the strength `3`. -/
theorem peL_second {d u : ℝ} (h1 : 1 / 3 ≤ u) (h2 : u ≤ 2 / 3) (y : Pair) :
    d⁻¹ * peL P g u y = 2 * Real.pi / (1 : ℕ) * (g.g₂ u / d * W 1 (fun _ => 3) y.1.1 y.1.2 y.2.1 y.2.2) := by
  simp only [peL, pairEnergyL, g.supp₁ u (Or.inr h1), g.supp₃ u (Or.inl h2), W]
  push_cast; ring

/-- In the last third it depends only on the total action. -/
theorem peL_third {d u : ℝ} (h : 2 / 3 ≤ u) (y : Pair) : d⁻¹ * peL P g u y = Real.pi * P.b * (g.g₃ u / d) * (y.1.2 + y.2.2) ^ 2 := by
  simp only [peL, pairEnergyL, g.supp₁ u (Or.inr (by linarith)), g.supp₂ u (Or.inr h)]
  ring

/-- A pulse that vanishes outside of `[u, v]` has the integral one over the corresponding part of a contact that begins at the time `r` and has the
duration `d`. -/
theorem integral_pulse {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h1 : ∫ w in (0 : ℝ)..1, f w = 1)
    (h0 : ∀ w, w ≤ u ∨ v ≤ w → f w = 0) (r : ℝ) {d : ℝ} (hd : 0 < d) : ∫ t in (r + u * d)..(r + v * d), f ((t - r) / d) / d = 1 := by
  have h := integral_part hf hu hv h1 (fun w _ => h0 w) 0
  simp only [zero_add, sub_zero] at h
  have e : ∀ t, f ((t - r) / d) / d = d⁻¹ * f (t / d - r / d) := fun t => by rw [sub_div]; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.inv_mul_integral_comp_div_sub]
  have hd' := hd.ne'
  rw [show (r + u * d) / d - r / d = u by field_simp; ring, show (r + v * d) / d - r / d = v by field_simp; ring, h]

/-- **A single pair during a contact** that begins at the time `r` and has the duration `d`. If the pair is inside of an arc at the beginning, Hamilton's
equations lead to the state of `quarter_meetL`. During the contact both actions are positive, and their sum is constant. -/
theorem pair_contact (hU : PulseUnique) {r d : ℝ} (hd : 0 < d) {Y : ℝ → Pair} {E : Set ℝ} (hE : E.Countable) (hc : ContinuousOn Y (Icc r (r + d)))
    (hY : ∀ t ∈ Ioo r (r + d), t ∉ E → PairAt P.ω (fun y => d⁻¹ * peL P g ((t - r) / d) y) Y t) (h0 : Inside P.N (Y r)) :
    Y (r + d) = ((quarter 1)^[3] ((quarter P.N)^[P.m (digit P (Y r).1.1 (Y r).2.1)] (Y r))).rotate
      (P.ω / (2 * Real.pi) * d - P.b * ((Y r).1.2 + (Y r).2.2)) ∧
    ∀ t ∈ Icc r (r + d), 0 < (Y t).1.2 ∧ 0 < (Y t).2.2 ∧ (Y t).1.2 + (Y t).2.2 = (Y r).1.2 + (Y r).2.2 := by
  set κ := P.ω / (2 * Real.pi) with hκ
  -- the pulses as functions of time
  have c1 : Continuous fun t : ℝ => g.g₁ ((t - r) / d) / d := (g.diff₁.continuous.comp ((continuous_id.sub continuous_const).div_const d)).div_const d
  have c2 : Continuous fun t : ℝ => g.g₂ ((t - r) / d) / d := (g.diff₂.continuous.comp ((continuous_id.sub continuous_const).div_const d)).div_const d
  have c3 : Continuous fun t : ℝ => g.g₃ ((t - r) / d) / d := (g.diff₃.continuous.comp ((continuous_id.sub continuous_const).div_const d)).div_const d
  have n1 : ∀ t : ℝ, 0 ≤ g.g₁ ((t - r) / d) / d := fun t => div_nonneg (g.nonneg _).1 hd.le
  have n2 : ∀ t : ℝ, 0 ≤ g.g₂ ((t - r) / d) / d := fun t => div_nonneg (g.nonneg _).2.1 hd.le
  have t1 := integral_pulse g.diff₁.continuous (u := 0) (v := 1 / 3) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ g.int₁ g.supp₁ r hd
  have t2 := integral_pulse g.diff₂.continuous (u := 1 / 3) (v := 2 / 3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ g.int₂ g.supp₂ r hd
  have t3 := integral_pulse g.diff₃.continuous (u := 2 / 3) (v := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ g.int₃ g.supp₃ r hd
  rw [zero_mul, add_zero] at t1
  rw [one_mul] at t3
  -- first third
  have hc1 : ContinuousOn Y (Icc r (r + 1 / 3 * d)) := hc.mono (Icc_subset_Icc le_rfl (by linarith))
  have hY1 : ∀ t ∈ Ioo r (r + 1 / 3 * d), t ∉ E → PairODE P.N P.m κ (g.g₁ ((t - r) / d) / d) Y t := fun t ht htE =>
    (pairAt_iff_ode (N_pos P) P.m P.ω _ (peL_first P g (by rw [div_le_iff₀ hd]; linarith [ht.2])) Y t).mp (hY t ⟨ht.1, by linarith [ht.2]⟩ htE)
  obtain ⟨h1, i1⟩ := hU P.N P.m κ r (r + 1 / 3 * d) _ Y E (N_pos P) (m_pos P) (by linarith) c1 n1 t1 hc1 hE hY1 h0
  -- second third
  have hc2 : ContinuousOn Y (Icc (r + 1 / 3 * d) (r + 2 / 3 * d)) := hc.mono (Icc_subset_Icc (by linarith) (by linarith))
  have hY2 : ∀ t ∈ Ioo (r + 1 / 3 * d) (r + 2 / 3 * d), t ∉ E → PairODE 1 (fun _ => 3) κ (g.g₂ ((t - r) / d) / d) Y t := fun t ht htE =>
    (pairAt_iff_ode one_pos (fun _ => 3) P.ω _ (peL_second P g (by rw [le_div_iff₀ hd]; linarith [ht.1]) (by rw [div_le_iff₀ hd]; linarith [ht.2])) Y t).mp
      (hY t ⟨by linarith [ht.1], by linarith [ht.2]⟩ htE)
  obtain ⟨h2, i2⟩ := hU 1 (fun _ => 3) κ (r + 1 / 3 * d) (r + 2 / 3 * d) _ Y E one_pos (fun _ => by norm_num) (by linarith) c2 n2 t2 hc2 hE hY2 (inside_one i1)
  -- last third: the actions are constant, and both phases have the speed `κ - b g₃ (i + j)`
  have hle : r + 2 / 3 * d ≤ r + d := by linarith
  have hcl : ContinuousOn Y (Icc (r + 2 / 3 * d) (r + d)) := hc.mono (Icc_subset_Icc (by linarith) le_rfl)
  have hdl : ∀ t ∈ Ioo (r + 2 / 3 * d) (r + d), t ∉ E → _ := fun t ht htE => last_third (b := P.b) (γ := g.g₃ ((t - r) / d) / d)
    ((funext (peL_third P g (d := d) (u := (t - r) / d) (by rw [le_div_iff₀ hd]; linarith [ht.1])) :
      (fun y => d⁻¹ * peL P g ((t - r) / d) y) = _) ▸ hY t ⟨by linarith [ht.1], ht.2⟩ htE)
  have j1 : ∀ t ∈ Icc (r + 2 / 3 * d) (r + d), (Y t).1.2 = (Y (r + 2 / 3 * d)).1.2 := fun t ht =>
    const_of_deriv (f := fun t => (Y t).1.2) ht.1 hE (hcl.mono (Icc_subset_Icc le_rfl ht.2)).fst.snd
      fun s hs hsE => (hdl s ⟨hs.1, by linarith [hs.2, ht.2]⟩ hsE).2.1
  have j2 : ∀ t ∈ Icc (r + 2 / 3 * d) (r + d), (Y t).2.2 = (Y (r + 2 / 3 * d)).2.2 := fun t ht =>
    const_of_deriv (f := fun t => (Y t).2.2) ht.1 hE (hcl.mono (Icc_subset_Icc le_rfl ht.2)).snd.snd
      fun s hs hsE => (hdl s ⟨hs.1, by linarith [hs.2, ht.2]⟩ hsE).2.2.2
  set S := (Y (r + 2 / 3 * d)).1.2 + (Y (r + 2 / 3 * d)).2.2 with hS
  have p1 := increment (f := fun t => (Y t).1.1) (c := κ) (d := -(P.b * S)) hle hE hcl.fst.fst c3
    (fun t ht htE => (hdl t ht htE).1.congr_deriv (by rw [j1 t ⟨ht.1.le, ht.2.le⟩, j2 t ⟨ht.1.le, ht.2.le⟩]; ring))
  have p2 := increment (f := fun t => (Y t).2.1) (c := κ) (d := -(P.b * S)) hle hE hcl.snd.fst c3
    (fun t ht htE => (hdl t ht htE).2.2.1.congr_deriv (by rw [j1 t ⟨ht.1.le, ht.2.le⟩, j2 t ⟨ht.1.le, ht.2.le⟩]; ring))
  rw [t3] at p1 p2
  have h3 : Y (r + d) = (Y (r + 2 / 3 * d)).rotate (κ * (1 / 3 * d) - P.b * S) := by
    refine Prod.ext (Prod.ext ?_ (j1 _ ⟨hle, le_rfl⟩)) (Prod.ext ?_ (j2 _ ⟨hle, le_rfl⟩))
    · simp only [Pair.rotate]; rw [p1]; ring
    · simp only [Pair.rotate]; rw [p2]; ring
  have hS1 : (Y (r + 1 / 3 * d)).1.2 + (Y (r + 1 / 3 * d)).2.2 = (Y r).1.2 + (Y r).2.2 := by rw [h1]; simp only [Pair.rotate, quarter_sum]
  have hS0 : S = (Y r).1.2 + (Y r).2.2 := by rw [hS, h2, ← hS1]; simp only [Pair.rotate, quarter_sum]
  constructor
  · -- all together
    rw [h3, h2, h1, quarter_rotate, rotate_rotate, rotate_rotate, hS0]
    congr 1; ring
  · -- the conservation laws in the three thirds
    intro t ht
    rcases le_total t (r + 1 / 3 * d) with k1 | k1
    · obtain ⟨⟨q1, q2, -⟩, q3, -⟩ := conserved (N_pos P) n1 hc1 hE hY1 h0 ⟨ht.1, k1⟩
      exact ⟨q1, q2, q3⟩
    rcases le_total t (r + 2 / 3 * d) with k2 | k2
    · obtain ⟨⟨q1, q2, -⟩, q3, -⟩ := conserved one_pos n2 hc2 hE hY2 (inside_one i1) ⟨k1, k2⟩
      exact ⟨q1, q2, q3.trans hS1⟩
    · rw [j1 t ⟨k2, ht.2⟩, j2 t ⟨k2, ht.2⟩]
      exact ⟨i2.1, i2.2.1, hS0⟩

end pair

/-! ## Hamilton's equations of the atoms -/

section hamilton
variable (P : Params) (g : LPulses) {L : ℕ}

/-- The two atoms of the bond `x` in the state with the phases `φ` and the actions `J`. -/
def pr (x : ZMod L) (φ J : LField L) : Pair := ((φ x, J x), (φ (x + 1), J (x + 1)))

variable [NeZero L]

/-- The sum of all pair energies when the clocks have the angles `θ`. -/
def energyL (θ φ J : LField L) : ℝ := ∑ x : ZMod L, (dur θ x)⁻¹ * peL P g (elapsed θ x) (pr x φ J)

theorem HL_eq (s : LFull L) : HL P g s = ∑ x, s.I x + P.ω * ∑ x, s.J x - energyL P g s.θ s.φ s.J := by
  simp only [HL, energyL, peL, pr, Finset.sum_add_distrib, Finset.mul_sum]

/-- If neither of the two bonds of the atom `c` is in contact, the pair energies do not depend on this atom. -/
theorem energy_free {θ φ J φ' J' : LField L} {c : ZMod L} (h1 : 1 ≤ elapsed θ c) (h2 : 1 ≤ elapsed θ (c - 1)) (h : ∀ y, y ≠ c → φ' y = φ y ∧ J' y = J y) :
    energyL P g θ φ' J' = energyL P g θ φ J := by
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = c
  · rw [hy, peL_out P g h1, peL_out P g h1]
  by_cases hy' : y = c - 1
  · rw [hy', peL_out P g h2, peL_out P g h2]
  · obtain ⟨e1, e2⟩ := h y hy
    obtain ⟨e3, e4⟩ := h (y + 1) fun e => hy' (by rw [← e, add_sub_cancel_right])
    simp only [pr, e1, e2, e3, e4]

/-- If the two neighbours of the bond `x` are not in contact, only the pair energy of the bond `x` depends on the atoms `x` and `x + 1`. -/
theorem energy_pair {θ φ J φ' J' : LField L} {x : ZMod L} (h1 : 1 ≤ elapsed θ (x + 1)) (h2 : 1 ≤ elapsed θ (x - 1))
    (h : ∀ y, y ≠ x → y ≠ x + 1 → φ' y = φ y ∧ J' y = J y) :
    energyL P g θ φ' J' =
      (dur θ x)⁻¹ * peL P g (elapsed θ x) (pr x φ' J') + ∑ y ∈ Finset.univ.erase x, (dur θ y)⁻¹ * peL P g (elapsed θ y) (pr y φ J) := by
  unfold energyL
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy0 := Finset.ne_of_mem_erase hy
  by_cases hy1 : y = x + 1
  · rw [hy1, peL_out P g h1, peL_out P g h1]
  by_cases hy2 : y = x - 1
  · rw [hy2, peL_out P g h2, peL_out P g h2]
  · obtain ⟨e1, e2⟩ := h y hy0 hy1
    obtain ⟨e3, e4⟩ := h (y + 1) (fun e => hy2 (by rw [← e, add_sub_cancel_right])) fun e => hy0 (add_right_cancel e)
    simp only [pr, e1, e2, e3, e4]

variable {P g} {X : ℝ → LFull L} {s : ℝ}

/-- The equation of a phase, if the sum of the pair energies depends on the action `v` of the atom `c` as `e v + C`. -/
theorem phase_eq {c : ZMod L} {e : ℝ → ℝ} {C : ℝ} (he : ∀ v, energyL P g (X s).θ (X s).φ (Function.update (X s).J c v) = e v + C)
    (h : ∃ a, HasDerivAt (fun v => HL P g { X s with J := Function.update (X s).J c v }) a ((X s).J c) ∧
      HasDerivAt (fun r => (X r).φ c) (a / (2 * Real.pi)) s) :
    ∃ a, HasDerivAt e a ((X s).J c) ∧ HasDerivAt (fun r => (X r).φ c) ((P.ω - a) / (2 * Real.pi)) s := by
  obtain ⟨a, h1, h2⟩ := h
  have hl : HasDerivAt (fun v => P.ω * v) P.ω ((X s).J c) := ((hasDerivAt_id _).const_mul P.ω).congr_deriv (mul_one _)
  refine ⟨P.ω - a, hasDerivAt_eq ((hl.sub h1).add_const (∑ x, (X s).I x + P.ω * ∑ x ∈ Finset.univ \ {c}, (X s).J x - C)) (fun v => ?_) rfl,
    h2.congr_deriv (by ring)⟩
  simp only [Pi.sub_apply]
  rw [HL_eq]
  dsimp only
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ c)]; ring

/-- The equation of an action, if the sum of the pair energies depends on the phase `v` of the atom `c` as `e v + C`. -/
theorem action_eq {c : ZMod L} {e : ℝ → ℝ} {C : ℝ} (he : ∀ v, energyL P g (X s).θ (Function.update (X s).φ c v) (X s).J = e v + C)
    (h : ∃ a, HasDerivAt (fun v => HL P g { X s with φ := Function.update (X s).φ c v }) a ((X s).φ c) ∧
      HasDerivAt (fun r => (X r).J c) (-a / (2 * Real.pi)) s) :
    ∃ a, HasDerivAt e a ((X s).φ c) ∧ HasDerivAt (fun r => (X r).J c) (a / (2 * Real.pi)) s := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨-a, hasDerivAt_eq (h1.const_sub (∑ x, (X s).I x + P.ω * ∑ x, (X s).J x - C)) (fun v => ?_) rfl, h2⟩
  rw [HL_eq]
  dsimp only
  rw [he]; ring

/-- **An atom is free if neither of its two bonds is in contact.** -/
theorem free_atom (hH : HamiltonAtL (HL P g) X s) {c : ZMod L} (h1 : 1 ≤ elapsed (X s).θ c) (h2 : 1 ≤ elapsed (X s).θ (c - 1)) :
    HasDerivAt (fun r => (X r).φ c) (P.ω / (2 * Real.pi)) s ∧ HasDerivAt (fun r => (X r).J c) 0 s := by
  obtain ⟨-, -, hJ, hφ⟩ := hH c
  obtain ⟨a, k1, k2⟩ := phase_eq (e := fun _ => 0) (C := energyL P g (X s).θ (X s).φ (X s).J)
    (fun v => by rw [zero_add]; exact energy_free P g h1 h2 fun y hy => ⟨rfl, Function.update_of_ne hy _ _⟩) hJ
  obtain ⟨a', k1', k2'⟩ := action_eq (e := fun _ => 0) (C := energyL P g (X s).θ (X s).φ (X s).J)
    (fun v => by rw [zero_add]; exact energy_free P g h1 h2 fun y hy => ⟨Function.update_of_ne hy _ _, rfl⟩) hφ
  obtain rfl : a = 0 := k1.unique (hasDerivAt_const _ _)
  obtain rfl : a' = 0 := k1'.unique (hasDerivAt_const _ _)
  exact ⟨k2.congr_deriv (by rw [sub_zero]), k2'.congr_deriv (by rw [zero_div])⟩

/-- **The equations of the atoms `x` and `x + 1` are those of a single pair**, if the two neighbours of the bond `x` are not in contact. -/
theorem pair_at (hL : 2 ≤ L) (hH : HamiltonAtL (HL P g) X s) {x : ZMod L} (h1 : 1 ≤ elapsed (X s).θ (x + 1)) (h2 : 1 ≤ elapsed (X s).θ (x - 1)) :
    PairAt P.ω (fun y => (dur (X s).θ x)⁻¹ * peL P g (elapsed (X s).θ x) y) (fun r => pr x (X r).φ (X r).J) s := by
  have hne := succ_ne hL x
  obtain ⟨-, -, hJ, hφ⟩ := hH x
  obtain ⟨-, -, hJ', hφ'⟩ := hH (x + 1)
  -- the energies of the other bonds do not change
  let C : ℝ := ∑ y ∈ Finset.univ.erase x, (dur (X s).θ y)⁻¹ * peL P g (elapsed (X s).θ y) (pr y (X s).φ (X s).J)
  have key : ∀ φ' J' : LField L, (∀ y, y ≠ x → y ≠ x + 1 → φ' y = (X s).φ y ∧ J' y = (X s).J y) →
    energyL P g (X s).θ φ' J' = (dur (X s).θ x)⁻¹ * peL P g (elapsed (X s).θ x) (pr x φ' J') + C := fun φ' J' h => energy_pair P g h1 h2 h
  refine ⟨phase_eq (C := C) (fun v => ?_) hJ, action_eq (C := C) (fun v => ?_) hφ, phase_eq (C := C) (fun v => ?_) hJ', action_eq (C := C) (fun v => ?_) hφ'⟩
  · rw [key _ _ fun y hy _ => ⟨rfl, Function.update_of_ne hy _ _⟩]
    simp only [pr, Function.update_self, Function.update_of_ne hne]
  · rw [key _ _ fun y hy _ => ⟨Function.update_of_ne hy _ _, rfl⟩]
    simp only [pr, Function.update_self, Function.update_of_ne hne]
  · rw [key _ _ fun y _ hy => ⟨rfl, Function.update_of_ne hy _ _⟩]
    simp only [pr, Function.update_self, Function.update_of_ne hne.symm]
  · rw [key _ _ fun y _ hy => ⟨Function.update_of_ne hy _ _, rfl⟩]
    simp only [pr, Function.update_self, Function.update_of_ne hne.symm]

/-- **The angle of the clock `x` at the time `s` is `a x + s`.** -/
theorem clock_angleL {a : LField L} (hX : IsMotionL P g X) (h0 : (X 0).θ = a) (hs : 0 ≤ s) : (X s).θ = fun x => a x + s := by
  funext x
  obtain ⟨hc, E, hE, hH⟩ := hX
  have h := increment (f := fun s => (X s).θ x) (γ := fun _ => 0) (c := 1) (d := 0) hs hE ((hc x).1.mono fun r hr => hr.1) continuous_const
    fun r hr hrE => by
      obtain ⟨⟨b, h1, h2⟩, -⟩ := hH r hr.1 hrE x
      have h3 : b = 1 := h1.unique (hasDerivAt_eq (((hasDerivAt_id ((X r).I x)).add_const (∑ y ∈ Finset.univ \ {x}, (X r).I y + P.ω * ∑ y, (X r).J y)).sub_const
        (energyL P g (X r).θ (X r).φ (X r).J))
        (fun v => by rw [HL_eq]; dsimp only; rw [Finset.sum_update_of_mem (Finset.mem_univ x)]; simp only [id]; ring) rfl)
      exact h2.congr_deriv (by rw [h3]; ring)
  simp only [h0] at h
  rw [h]; ring

end hamilton

/-! ## The contact process -/

section process
variable {P : Params} {L : ℕ}

/-- The atom `x` after a contact of the bond `x`. -/
theorem bondMap_left (hL : 2 ≤ L) (x : ZMod L) (w : LState L) :
    ((bondMap P x w).1 x, (bondMap P x w).2 x) = (meetL P (w.1 x) (w.2 x) (w.1 (x + 1)) (w.2 (x + 1))).1 := by
  have hne := (succ_ne hL x).symm
  simp only [bondMap, Function.update_of_ne hne, Function.update_self]

/-- The atom `x + 1` after a contact of the bond `x`. -/
theorem bondMap_right (x : ZMod L) (w : LState L) :
    ((bondMap P x w).1 (x + 1), (bondMap P x w).2 (x + 1)) = (meetL P (w.1 x) (w.2 x) (w.1 (x + 1)) (w.2 (x + 1))).2 := by
  simp only [bondMap, Function.update_self]

/-- All other atoms after a contact of the bond `x`. -/
theorem bondMap_other {x c : ZMod L} (w : LState L) (h1 : c ≠ x) (h2 : c ≠ x + 1) : (bondMap P x w).1 c = w.1 c ∧ (bondMap P x w).2 c = w.2 c := by
  simp only [bondMap, Function.update_of_ne h1, Function.update_of_ne h2, and_self]

/-- Actions stay positive. -/
theorem runL_pos {z : LState L} (hz : ∀ x, 0 < z.2 x) (l : List (ZMod L)) (c : ZMod L) : 0 < (runL P l z).2 c := by
  induction l generalizing c with
  | nil => exact hz c
  | cons x l ih =>
    have h := share_pos P (digit_lt P ((runL P l z).1 x) ((runL P l z).1 (x + 1))) (ih x) (ih (x + 1))
    simp only [runL, Function.comp_apply, bondMap, meetL]
    by_cases h2 : c = x + 1
    · rw [h2, Function.update_self]; exact h.2
    rw [Function.update_of_ne h2]
    by_cases h1 : c = x
    · rw [h1, Function.update_self]; exact h.1
    · rw [Function.update_of_ne h1]; exact ih c

/-- The bonds of the two atoms of the bond `x` are `x` and its two neighbours. -/
theorem bonds_of_pair {x c y : ZMod L} (hc : c = x ∨ c = x + 1) (hy : y = c ∨ y = c - 1) : y = x ∨ (y = x + 1 ∨ y = x - 1) := by
  rcases hc with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (add_sub_cancel_right _ _)

/-- Neighbouring bonds are different. -/
theorem neighbour_ne (hL : 2 ≤ L) {x y : ZMod L} (hy : y = x + 1 ∨ y = x - 1) : y ≠ x := by
  rcases hy with rfl | rfl
  · exact succ_ne hL x
  · exact fun e => succ_ne hL (x - 1) (by rw [sub_add_cancel]; exact e.symm)

/-- If the next contact is that of the bond `x`, the last contact of a neighbouring bond `y` is over when it begins, and the next contact of `y` does not begin
before it is over. -/
theorem ready {a : LField L} (ha : Admissible a) {n : ZMod L → ℕ} {x y : ZMod L} (h : Next (strike a) n x) (hy : y = x + 1 ∨ y = x - 1) :
    (n y : ℝ) - 1 + strike a y + dur a y ≤ n x + strike a x ∧ n x + strike a x + dur a x ≤ n y + strike a y := by
  have h1 := h y hy
  have h2 := window_order ha hy (m := n x) (k := (n y : ℤ) - 1) (s := n x + strike a x) (by push_cast; linarith)
    (by push_cast; linarith [ha.dur_pos x]) (by push_cast; linarith [h1.1]) (by push_cast; linarith [h1.2])
  push_cast at h2
  exact ⟨h2.1, by linarith [h2.2]⟩

end process

/-! ## The atoms of the chain between two contacts and during a contact -/

section chain
variable {P : Params} {g : LPulses} {L : ℕ} {a : LField L} {z : LState L} {X : ℝ → LFull L} {E : Set ℝ}

/-- The hypotheses of the theorem in the form in which they are used: a motion that starts from the regular state `z` with the admissible angles `a` of the
clocks. Hamilton's equations hold outside of the countable set `E`, and the clocks have the angles `a x + s`. -/
structure Moves [NeZero L] (P : Params) (g : LPulses) (a : LField L) (z : LState L) (X : ℝ → LFull L) (E : Set ℝ) : Prop where
  two : 2 ≤ L
  adm : Admissible a
  reg : RegularL P z
  φ₀ : (X 0).φ = z.1
  J₀ : (X 0).J = z.2
  cφ : ∀ x, ContinuousOn (fun s => (X s).φ x) (Ici 0)
  cJ : ∀ x, ContinuousOn (fun s => (X s).J x) (Ici 0)
  count : E.Countable
  angle : ∀ s, 0 ≤ s → (X s).θ = fun x => a x + s
  ham : ∀ s, 0 < s → s ∉ E → HamiltonAtL (HL P g) X s

/-- The phase of the atom `c` at the time `s` in the frame that rotates with the free atoms. -/
def ph (P : Params) (X : ℝ → LFull L) (c : ZMod L) (s : ℝ) : ℝ := (X s).φ c - P.ω / (2 * Real.pi) * s

/-- The bond `y` has had `n y` contacts. From the end of its last contact to the beginning of its next contact every atom is in the state that `w` prescribes:
the phase in the rotating frame agrees modulo one, and the actions are equal. -/
def Follows (P : Params) (a : LField L) (X : ℝ → LFull L) (n : ZMod L → ℕ) (w : LState L) : Prop :=
  ∀ (c : ZMod L) (s : ℝ), 0 ≤ s → (∀ y, y = c ∨ y = c - 1 → (n y : ℝ) - 1 + strike a y + dur a y ≤ s ∧ s ≤ n y + strike a y) →
    Int.fract (ph P X c s) = w.1 c ∧ (X s).J c = w.2 c

/-- The states of the two atoms at the beginning of the next contact. -/
theorem Follows.start (ha : Admissible a) {n : ZMod L → ℕ} {w : LState L} (hF : Follows P a X n w) {x : ZMod L} (hN : Next (strike a) n x) {c : ZMod L}
    (hc : c = x ∨ c = x + 1) : Int.fract (ph P X c (n x + strike a x)) = w.1 c ∧ (X (n x + strike a x)).J c = w.2 c := by
  refine hF c _ (by have := (ha.strikes x).1.1; positivity) fun y hy => ?_
  have hx := ha.dur_pos x
  rcases bonds_of_pair hc hy with rfl | hy'
  · exact ⟨by linarith [dur_lt_half a y], le_rfl⟩
  · have h := ready ha hN hy'
    exact ⟨h.1, by linarith [h.2]⟩

/-- At the beginning of the next contact the pair is inside of an arc. -/
theorem Follows.inside (ha : Admissible a) (hz : RegularL P z) {n : ZMod L → ℕ} {l : List (ZMod L)} (hF : Follows P a X n (runL P l z)) {x : ZMod L}
    (hN : Next (strike a) n x) : Inside P.N (pr x (X (n x + strike a x)).φ (X (n x + strike a x)).J) := by
  obtain ⟨f1, j1⟩ := hF.start ha hN (Or.inl rfl)
  obtain ⟨f2, j2⟩ := hF.start ha hN (Or.inr rfl)
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · simp only [pr, j1]; exact runL_pos hz.2.1 l x
  · simp only [pr, j2]; exact runL_pos hz.2.1 l (x + 1)
  · set r := n x + strike a x
    apply hz.2.2 l x (i - P.N * ⌊(X r).φ x - (X r).φ (x + 1)⌋)
    rw [← f1, ← f2, lead_fract]
    simp only [pr] at hi
    have e : ph P X x r - ph P X (x + 1) r = (X r).φ x - (X r).φ (x + 1) := by unfold ph; ring
    rw [lead, e, Int.fract]; push_cast; linarith

variable [NeZero L]

/-- Outside of its window a bond is not in contact. -/
theorem Moves.out (hM : Moves P g a z X E) {y : ZMod L} {s : ℝ} (hs : 0 ≤ s) (h : dur a y ≤ Int.fract (a y + s)) : 1 ≤ elapsed (X s).θ y := by
  rw [hM.angle s hs, elapsed_add, one_le_div (hM.adm.dur_pos y)]; exact h

/-- **Between two contacts** an atom keeps its action, and its phase rests in the rotating frame. Each of the two bonds `y` of the atom has finished a contact,
with the number `m`, before the time `r`, and its next one does not begin before the time `s`. -/
theorem Moves.free (hM : Moves P g a z X E) {c : ZMod L} {r s : ℝ} (h0 : 0 ≤ r) (hrs : r ≤ s)
    (h : ∀ y, y = c ∨ y = c - 1 → ∃ m : ℤ, m + strike a y + dur a y ≤ r ∧ s ≤ m + 1 + strike a y) :
    ph P X c s = ph P X c r ∧ (X s).J c = (X r).J c := by
  have hsub : Icc r s ⊆ Ici 0 := fun t ht => h0.trans ht.1
  have key : ∀ t ∈ Ioo r s, t ∉ E → HasDerivAt (fun r => (X r).φ c) (P.ω / (2 * Real.pi)) t ∧ HasDerivAt (fun r => (X r).J c) 0 t := by
    intro t ht htE
    have h1 : ∀ y, y = c ∨ y = c - 1 → 1 ≤ elapsed (X t).θ y := fun y hy => by
      obtain ⟨m, m1, m2⟩ := h y hy
      exact hM.out (h0.trans ht.1.le) (window_not_mem a (m := m) (by linarith [ht.1]) (by linarith [ht.2]))
    exact free_atom (hM.ham t (h0.trans_lt ht.1) htE) (h1 c (Or.inl rfl)) (h1 (c - 1) (Or.inr rfl))
  constructor
  · refine const_of_deriv (f := ph P X c) hrs hM.count (((hM.cφ c).mono hsub).sub (by fun_prop)) fun t ht htE => ?_
    exact ((key t ht htE).1.sub ((hasDerivAt_id t).const_mul _)).congr_deriv (by ring)
  · exact const_of_deriv (f := fun t => (X t).J c) hrs hM.count ((hM.cJ c).mono hsub) fun t ht htE => (key t ht htE).2

/-- **A contact of the bond `x`** with the number `m`, which begins at the time `r`. In the rotating frame the result is that of the contact rule `meetL`.
During the contact both actions are positive, and their sum is constant. -/
theorem Moves.contact (hU : PulseUnique) (hM : Moves P g a z X E) {x : ZMod L} {m : ℕ} {r : ℝ} (hr : r = m + strike a x)
    (hI : Inside P.N (pr x (X r).φ (X r).J)) :
    ((Int.fract (ph P X x (r + dur a x)), (X (r + dur a x)).J x) = (meetL P (ph P X x r) ((X r).J x) (ph P X (x + 1) r) ((X r).J (x + 1))).1 ∧
      (Int.fract (ph P X (x + 1) (r + dur a x)), (X (r + dur a x)).J (x + 1)) =
        (meetL P (ph P X x r) ((X r).J x) (ph P X (x + 1) r) ((X r).J (x + 1))).2) ∧
    ∀ t ∈ Icc r (r + dur a x), 0 < (X t).J x ∧ 0 < (X t).J (x + 1) ∧ (X t).J x + (X t).J (x + 1) = (X r).J x + (X r).J (x + 1) := by
  have h0 : 0 ≤ r := by rw [hr]; have := (hM.adm.strikes x).1.1; positivity
  have hsub : Icc r (r + dur a x) ⊆ Ici 0 := fun t ht => h0.trans ht.1
  -- the pair moves by the equations of a single pair, because the neighbouring bonds are not in contact
  have hY : ∀ t ∈ Ioo r (r + dur a x), t ∉ E →
      PairAt P.ω (fun y => (dur a x)⁻¹ * peL P g ((t - r) / dur a x) y) (fun r => pr x (X r).φ (X r).J) t := by
    intro t ht htE
    have ht0 : 0 ≤ t := h0.trans ht.1.le
    have hw : Int.fract (a x + t) = t - r := by
      rw [fract_clock a (m := m) (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2, dur_lt_half a x]), hr]; push_cast; ring
    have hlt : Int.fract (a x + t) < dur a x := by rw [hw]; linarith [ht.2]
    have h3 := pair_at hM.two (hM.ham t (h0.trans_lt ht.1) htE) (hM.out ht0 (window_right a hlt)) (hM.out ht0 (window_left a hlt))
    rwa [hM.angle t ht0, dur_add, elapsed_add, hw] at h3
  obtain ⟨h1, h2⟩ := pair_contact P g hU (hM.adm.dur_pos x) hM.count
    ((((hM.cφ x).mono hsub).prodMk ((hM.cJ x).mono hsub)).prodMk (((hM.cφ (x + 1)).mono hsub).prodMk ((hM.cJ (x + 1)).mono hsub))) hY hI
  refine ⟨?_, h2⟩
  have h3 := quarter_meetL P (P.ω / (2 * Real.pi) * r) (P.ω / (2 * Real.pi) * dur a x) hI
  simp only at h1 h3
  rw [← h1, ← mul_add] at h3
  exact h3

/-! ## The motion follows the contact process -/

/-- The states of the two atoms at the end of the next contact. -/
theorem Moves.finish (hU : PulseUnique) (hM : Moves P g a z X E) {n : ZMod L → ℕ} {l : List (ZMod L)} (hF : Follows P a X n (runL P l z)) {x : ZMod L}
    (hN : Next (strike a) n x) {c : ZMod L} (hc : c = x ∨ c = x + 1) :
    Int.fract (ph P X c (n x + strike a x + dur a x)) = (runL P (x :: l) z).1 c ∧ (X (n x + strike a x + dur a x)).J c = (runL P (x :: l) z).2 c := by
  obtain ⟨f1, j1⟩ := hF.start hM.adm hN (Or.inl rfl)
  obtain ⟨f2, j2⟩ := hF.start hM.adm hN (Or.inr rfl)
  obtain ⟨⟨e1, e2⟩, -⟩ := hM.contact hU rfl (hF.inside hM.adm hM.reg hN)
  rw [← meetL_fract, f1, f2, j1, j2] at e1 e2
  rcases hc with rfl | rfl
  · exact Prod.ext_iff.mp (e1.trans (bondMap_left hM.two c (runL P l z)).symm)
  · exact Prod.ext_iff.mp (e2.trans (bondMap_right x (runL P l z)).symm)

/-- One contact more. -/
theorem Moves.step (hU : PulseUnique) (hM : Moves P g a z X E) {n : ZMod L → ℕ} {l : List (ZMod L)} (hF : Follows P a X n (runL P l z)) {x : ZMod L}
    (hN : Next (strike a) n x) : Follows P a X (Function.update n x (n x + 1)) (runL P (x :: l) z) := by
  intro c s hs h
  by_cases hc : c = x ∨ c = x + 1
  · -- the atom takes part in the contact, and afterwards it is free until the time `s`
    have h1 := h x (by rcases hc with rfl | rfl; exacts [Or.inl rfl, Or.inr (add_sub_cancel_right _ _).symm])
    rw [Function.update_self] at h1
    push_cast at h1
    have hd := hM.adm.dur_pos x
    obtain ⟨p1, p2⟩ := hM.free (r := n x + strike a x + dur a x) (s := s) (c := c) (by have := (hM.adm.strikes x).1.1; positivity)
      (by linarith [h1.1]) fun y hy => by
        rcases bonds_of_pair hc hy with rfl | hy'
        · exact ⟨n y, by push_cast; linarith, by push_cast; linarith [h1.2]⟩
        · have h2 := h y hy
          rw [Function.update_of_ne (neighbour_ne hM.two hy')] at h2
          exact ⟨(n y : ℤ) - 1, by push_cast; linarith [(ready hM.adm hN hy').1], by push_cast; linarith [h2.2]⟩
    rw [p1, p2]
    exact hM.finish hU hF hN hc
  · -- the contact does not touch the atom
    push Not at hc
    obtain ⟨e1, e2⟩ := bondMap_other (P := P) (runL P l z) hc.1 hc.2
    simp only [runL, Function.comp_apply]
    rw [e1, e2]
    refine hF c s hs fun y hy => ?_
    have hne : y ≠ x := by
      rcases hy with rfl | rfl
      · exact hc.1
      · exact fun e => hc.2 (by rw [← e, sub_add_cancel])
    have h2 := h y hy
    rwa [Function.update_of_ne hne] at h2

/-- **For every possible order of the contacts the motion follows the contact process.** -/
theorem Moves.follows (hU : PulseUnique) (hM : Moves P g a z X E) {n : ZMod L → ℕ} {l : List (ZMod L)} (h : Reach (strike a) n l) :
    Follows P a X n (runL P l z) := by
  induction h with
  | nil =>
    -- until its first contact an atom is free
    intro c s hs h
    obtain ⟨p1, p2⟩ := hM.free (c := c) le_rfl hs fun y hy => by
      have h1 := (h y hy).2
      simp only [Pi.zero_apply, Nat.cast_zero] at h1
      exact ⟨-1, by push_cast; linarith [hM.adm.strike_add_dur_le y], by push_cast; linarith⟩
    rw [p1, p2, hM.J₀, ph, hM.φ₀, mul_zero, sub_zero]
    exact ⟨Int.fract_eq_self.mpr (hM.reg.1 c), rfl⟩
  | cons _ hN ih => exact hM.step hU ih hN

/-- During every contact of the list the actions of both atoms are positive, and their sum is constant. -/
theorem Moves.past (hU : PulseUnique) (hM : Moves P g a z X E) {n : ZMod L → ℕ} {l : List (ZMod L)} (h : Reach (strike a) n l) (x : ZMod L) (m : ℕ)
    (hm : m < n x) (s : ℝ) (hs : s ∈ Icc (m + strike a x) (m + strike a x + dur a x)) :
    0 < (X s).J x ∧ 0 < (X s).J (x + 1) ∧
      (X s).J x + (X s).J (x + 1) = (X (m + strike a x + dur a x)).J x + (X (m + strike a x + dur a x)).J (x + 1) := by
  induction h with
  | nil => exact absurd hm (Nat.not_lt_zero m)
  | @cons n l x₀ hR hN ih =>
    by_cases hx : m < n x
    · exact ih hx
    -- the contact is the latest one of the list
    have e : x = x₀ := by
      by_contra hne
      rw [Function.update_of_ne hne] at hm
      exact hx hm
    subst e
    rw [Function.update_self] at hm
    obtain rfl : m = n x := by omega
    have h1 := (hM.contact hU rfl ((hM.follows hU hR).inside hM.adm hM.reg hN)).2
    obtain ⟨q1, q2, q3⟩ := h1 s hs
    exact ⟨q1, q2, q3.trans (h1 _ ⟨by linarith [hM.adm.dur_pos x], le_rfl⟩).2.2.symm⟩

/-- **The actions at any time.** Only contacts in progress make a difference between the motion and the contact process. -/
theorem Moves.between (hU : PulseUnique) (hM : Moves P g a z X E) {s : ℝ} (hs : 0 ≤ s) {l : List (ZMod L)}
    (h : Reach (strike a) (fun x => ⌊a x + s⌋₊) l) :
    ∃ d : LField L, (∀ x, (X s).J x = (runL P l z).2 x + d x - d (x - 1)) ∧ ∀ x, |d x| ≤ (runL P l z).2 x + (runL P l z).2 (x + 1) := by
  classical
  have ha := hM.adm
  have hF := hM.follows hU h
  have hpos := runL_pos (P := P) hM.reg.2.1 l
  -- `n y` strikes of the bond `y` lie before or at `s`
  set n : ZMod L → ℕ := fun x => ⌊a x + s⌋₊ with hn
  have hn1 : ∀ y, ((n y : ℤ) - 1 : ℤ) + strike a y ≤ s := fun y => by
    have := Nat.floor_le (show 0 ≤ a y + s by linarith [(ha y).1.1])
    simp only [hn, strike]; push_cast; linarith
  have hn2 : ∀ y, s < ((n y : ℤ) - 1 : ℤ) + 1 + strike a y := fun y => by
    have := Nat.lt_floor_add_one (a y + s)
    simp only [hn, strike]; push_cast; linarith
  -- a contact in progress at the time `s`: the sum of the two actions is the same as at the end of the contact, and then both actions are those of `runL`
  have key : ∀ x, Int.fract (a x + s) < dur a x →
      0 < (X s).J x ∧ 0 < (X s).J (x + 1) ∧ (X s).J x + (X s).J (x + 1) = (runL P l z).2 x + (runL P l z).2 (x + 1) := by
    intro x hx
    rw [fract_clock a (hn1 x) (hn2 x)] at hx
    -- there was a strike before `s`, because no contact is in progress at the time zero
    have hn0 : n x ≠ 0 := fun h0 => by
      rw [h0] at hx
      simp only [strike] at hx
      push_cast at hx
      linarith [(ha x).2.2]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm' : (((n x : ℤ) - 1 : ℤ) : ℝ) = m := by rw [hm]; push_cast; ring
    have h1 := hn1 x
    rw [hm'] at hx h1
    have hd := ha.dur_pos x
    obtain ⟨q1, q2, q3⟩ := hM.past hU h x m (by omega) s ⟨h1, by linarith⟩
    have hend : ∀ c, c = x ∨ c = x + 1 → (X (m + strike a x + dur a x)).J c = (runL P l z).2 c := fun c hc => by
      refine (hF c _ (by have := (ha.strikes x).1.1; positivity) fun y hy => ?_).2
      rcases bonds_of_pair hc hy with rfl | hy'
      · rw [hm]; push_cast; exact ⟨by linarith, by linarith [dur_lt_half a y]⟩
      · have h2 := window_order ha hy' (m := m) (k := (n y : ℤ) - 1) (s := s) (by push_cast; linarith) (by push_cast; linarith) (hn1 y) (hn2 y)
        push_cast at h2
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    exact ⟨q1, q2, by rw [q3, hend x (Or.inl rfl), hend (x + 1) (Or.inr rfl)]⟩
  refine ⟨fun x => if Int.fract (a x + s) < dur a x then (X s).J x - (runL P l z).2 x else 0, fun x => ?_, fun x => ?_⟩
  · dsimp only
    by_cases h1 : Int.fract (a x + s) < dur a x
    · rw [if_pos h1, if_neg (not_lt.mpr (window_left a h1))]; ring
    rw [if_neg h1]
    by_cases h2 : Int.fract (a (x - 1) + s) < dur a (x - 1)
    · obtain ⟨-, -, h3⟩ := key (x - 1) h2
      rw [sub_add_cancel] at h3
      rw [if_pos h2]; linarith
    · -- the atom is free at the time `s`
      rw [if_neg h2, add_zero, sub_zero]
      refine (hF x s hs fun y hy => ?_).2
      have h3 : dur a y ≤ Int.fract (a y + s) := by rcases hy with rfl | rfl; exacts [not_lt.mp h1, not_lt.mp h2]
      have h4 := hn2 y
      rw [fract_clock a (hn1 y) h4] at h3
      push_cast at h3 h4
      exact ⟨by linarith, by linarith⟩
  · dsimp only
    by_cases h1 : Int.fract (a x + s) < dur a x
    · obtain ⟨q1, q2, q3⟩ := key x h1
      rw [if_pos h1, abs_le]
      exact ⟨by linarith [hpos (x + 1)], by linarith [hpos x]⟩
    · rw [if_neg h1, abs_zero]
      exact (add_pos (hpos x) (hpos (x + 1))).le

/-- **The energy that has passed to the right**, contact by contact. -/
theorem Moves.passed (hU : PulseUnique) (hM : Moves P g a z X E) {n : ZMod L → ℕ} {l : List (ZMod L)} (h : Reach (strike a) n l) :
    P.ω * ∑ x : ZMod L, ∑ m ∈ Finset.range (n x), ((X (m + strike a x)).J x - (X (m + strike a x + dur a x)).J x) = passedL P l z := by
  induction h with
  | nil => simp [passedL]
  | @cons n l x hR hN ih =>
    have hF := hM.follows hU hR
    have j1 := (hF.start hM.adm hN (Or.inl rfl)).2
    have j2 := (hM.finish hU hF hN (Or.inl rfl)).2
    -- the contacts of the other bonds are the same as before
    have e : ∑ y ∈ Finset.univ.erase x, ∑ m ∈ Finset.range (Function.update n x (n x + 1) y),
          ((X (m + strike a y)).J y - (X (m + strike a y + dur a y)).J y) =
        ∑ y ∈ Finset.univ.erase x, ∑ m ∈ Finset.range (n y), ((X (m + strike a y)).J y - (X (m + strike a y + dur a y)).J y) :=
      Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at ih
    rw [passedL, ← ih, ← j1, ← j2, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), e, Function.update_self, Finset.sum_range_succ]
    ring

end chain

end LUniqueAux

variable (P : Params) {L : ℕ} [NeZero L]

open LUniqueAux in
/-- **`runL` is the mechanics of the Hamiltonian `HL`.** Let `X` be a motion of atoms and clocks from a regular state `z`, with admissible initial angles `a` of
the clocks.

First, the actions at the time `s`. Until then the bond `x` has struck `⌊a x + s⌋₊` times. For every list `l` with these numbers of contacts, in an order that
is possible, the actions are those of `runL P l z` up to the contacts that are in progress at the time `s`: the energy `ω d x`, at most the energy of the two
atoms of the bond `x`, is still on its way from `x` to `x + 1`.

Second, the energy that has passed to the right in the first `K` contacts of every bond is `passedL P l z`. -/
theorem motion_eq_runL (hU : PulseUnique) (h3 : 3 ≤ L) (g : LPulses) {a : LField L} (ha : Admissible a) {z : LState L} (hz : RegularL P z) {X : ℝ → LFull L}
    (hX : IsMotionL P g X) (h0 : StartsL X a z) :
    (∀ s, 0 ≤ s → ∀ l, Reach (strike a) (fun x => ⌊a x + s⌋₊) l →
      ∃ d : LField L, (∀ x, (X s).J x = (runL P l z).2 x + d x - d (x - 1)) ∧ ∀ x, |d x| ≤ (runL P l z).2 x + (runL P l z).2 (x + 1)) ∧
    (∀ K : ℕ, ∀ l, Reach (strike a) (fun _ => K) l →
      P.ω * ∑ x : ZMod L, ∑ n ∈ Finset.range K, ((X (n + strike a x)).J x - (X (n + strike a x + dur a x)).J x) = passedL P l z) := by
  have hang := fun s (hs : 0 ≤ s) => clock_angleL hX h0.1 hs
  obtain ⟨hc, E, hE, hH⟩ := hX
  have hM : Moves P g a z X E := ⟨by omega, ha, hz, h0.2.1, h0.2.2, fun x => (hc x).2.2.1, fun x => (hc x).2.2.2, hE, hang, hH⟩
  exact ⟨fun s hs l hl => hM.between hU hs hl, fun K l hl => hM.passed hU hl⟩

end Osc.Loc
