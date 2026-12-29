import Osc.PulseDefs
import Osc.Moments

/-!
# The ring and its clock: from the Hamiltonian `H` to the contact rule `run`

`Defs` contains the Hamiltonian `H` of crystal and clock and, independently of it, the contact rule. This file connects the two. What a pulse does to a
single pair is used in the form of the statements `PulseUnique` and `PulseExists` of `PulseDefs`.

* `exists_pulses`: there are pulses with the required properties.
* `quarter_contact`: the quarter turns of the first two pulses of a slot, a shift of the phases by the third pulse, and the free rotation make the contact rule.
* Hamilton's equations, slot by slot. The angle of the clock is the time (`clock_angle`). In the slot `k+1`, that is, for `k ≤ t ≤ k+1`, only the energies of
  the pairs of this slot are different from zero (`energy_slot`). So the equations of the atoms are equations for single pairs (`atoms_iff`), and in the first
  two thirds of the slot they are the equations of `PulseDefs` (`pairAt_iff_ode`).
* `motion_eq_run`: every motion from a regular state is described by `run` at the ends of the slots.
* `exists_motion`: from every regular state there is a motion of crystal and clock for all times. The thirds of the slots are glued together, and the action of
  the clock is defined by the conservation of `H`. This needs two facts that are not in `PulseExists`. During a pulse the energy of a pair changes only with
  the clock (`conserved`), and the pulse ends where `PulseUnique` says, because otherwise nothing would be known about the pairs of the next slot. In order
  to have the hypothesis `PulseExists` alone, `PulseUnique` is proved here once more (`pulse_end`), by a linear equation for two sines.
* `ae_regular`: almost every initial state is regular.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace Osc

/-! ## Pulses -/

namespace RingAux

/-- A smooth function with period 2 that is zero at all distances between `1/6` and `11/6` from the centre `c`. -/
def bump (c θ : ℝ) : ℝ := expNegInvGlue (Real.cos (Real.pi * (θ - c)) - Real.cos (Real.pi / 6))

theorem bump_differentiable (c : ℝ) : Differentiable ℝ (bump c) := by
  have h1 : Differentiable ℝ expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).differentiable (by norm_num)
  have h2 : Differentiable ℝ fun θ : ℝ => Real.cos (Real.pi * (θ - c)) - Real.cos (Real.pi / 6) := by fun_prop
  exact h1.comp h2

theorem bump_zero {c θ : ℝ} (h1 : 1 / 6 ≤ |θ - c|) (h2 : |θ - c| ≤ 11 / 6) : bump c θ = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  have hpi := Real.pi_pos
  rw [← Real.cos_abs, abs_mul, abs_of_pos hpi]
  set y := |θ - c|
  have key : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi / 6) := by
    rcases le_total y 1 with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    · rw [← Real.cos_two_pi_sub (Real.pi * y)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  linarith

theorem bump_periodic (c θ : ℝ) : bump c (θ + 2) = bump c θ := by
  unfold bump
  rw [show Real.pi * (θ + 2 - c) = Real.pi * (θ - c) + 2 * Real.pi by ring, Real.cos_add_two_pi]

theorem bump_integral_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 < ∫ θ in (0 : ℝ)..1, bump c θ := by
  refine intervalIntegral.integral_pos (by norm_num) (bump_differentiable c).continuous.continuousOn (fun θ _ => expNegInvGlue.nonneg _) ⟨c, hc, ?_⟩
  apply expNegInvGlue.pos_of_pos
  rw [sub_self, mul_zero, Real.cos_zero, Real.cos_pi_div_six]
  have : √3 < 2 := by rw [show (2 : ℝ) = √(2 ^ 2) by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end RingAux

open RingAux in
/-- **There are three pulses with the required properties.** They are smooth bumps in the three thirds of the first slot, continued with the period 2. -/
theorem exists_pulses : Nonempty Pulses := by
  have h1 := bump_integral_pos (c := 1 / 6) ⟨by norm_num, by norm_num⟩
  have h2 := bump_integral_pos (c := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 := bump_integral_pos (c := 5 / 6) ⟨by norm_num, by norm_num⟩
  have nn : ∀ c θ, 0 ≤ bump c θ := fun c θ => expNegInvGlue.nonneg _
  exact ⟨{
    g₁ := fun θ => (∫ s in (0 : ℝ)..1, bump (1 / 6) s)⁻¹ * bump (1 / 6) θ
    g₂ := fun θ => (∫ s in (0 : ℝ)..1, bump (1 / 2) s)⁻¹ * bump (1 / 2) θ
    g₃ := fun θ => (∫ s in (0 : ℝ)..1, bump (5 / 6) s)⁻¹ * bump (5 / 6) θ
    diff₁ := (bump_differentiable _).const_mul _
    diff₂ := (bump_differentiable _).const_mul _
    diff₃ := (bump_differentiable _).const_mul _
    nonneg := fun θ => ⟨mul_nonneg (inv_pos.mpr h1).le (nn _ _), mul_nonneg (inv_pos.mpr h2).le (nn _ _), mul_nonneg (inv_pos.mpr h3).le (nn _ _)⟩
    periodic := fun θ => by simp only [bump_periodic, and_self]
    supp₁ := fun θ hθ h => by
      rw [bump_zero, mul_zero]
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith [hθ.2]
    supp₂ := fun θ hθ h => by
      rw [bump_zero, mul_zero]
      · rcases h with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_le]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    supp₃ := fun θ hθ h => by
      rw [bump_zero, mul_zero]
      · rcases h with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_le]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    int₁ := by rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h1.ne']
    int₂ := by rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h2.ne']
    int₃ := by rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ h3.ne'] }⟩

/-! ## Quarter turns -/

namespace RingAux

/-- The pair on the arc `c` with the coordinates `(w, u)` in the unit square, the total action `s` and the phase `q` of the second atom. -/
def point (n : ℕ) (q c w u s : ℝ) : Pair := ((q + (c + w) / n, u * s), (q, (1 - u) * s))

theorem point_eq {n : ℕ} (hn : 0 < n) {x : Pair} (h : 0 < x.1.2 + x.2.2) :
    x = point n x.2.1 ⌊(n : ℝ) * (x.1.1 - x.2.1)⌋ (Int.fract (n * (x.1.1 - x.2.1))) (x.1.2 / (x.1.2 + x.2.2)) (x.1.2 + x.2.2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h' := h.ne'
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl ?_)
  · simp only [point]; rw [Int.floor_add_fract]; field_simp; ring
  · simp only [point]; field_simp
  · simp only [point]; field_simp; ring

/-- The coordinates of an interior point are in the open unit square. -/
theorem coord_mem {n : ℕ} {x : Pair} (h : Inside n x) :
    Int.fract ((n : ℝ) * (x.1.1 - x.2.1)) ∈ Ioo (0 : ℝ) 1 ∧ x.1.2 / (x.1.2 + x.2.2) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => ?_, Int.fract_lt_one _⟩, by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0.symm
  exact h3 z hz.symm

theorem one_sub_mem {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : 1 - w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩

/-- A quarter turn in the coordinates of the square: `(w, u)` goes to `(u, 1 - w)`. -/
theorem quarter_point {n : ℕ} (hn : 0 < n) {q w u s : ℝ} (c : ℤ) (hs : 0 < s) (hw : w ∈ Ioo (0 : ℝ) 1) :
    quarter n (point n q c w u s) = point n (q - u * (1 - w) / n) c u (1 - w) s := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : u * s + (1 - u) * s = s := by ring
  have e2 : (n : ℝ) * (q + (c + w) / n - q) = c + w := by field_simp; ring
  have e3 : ⌊(c : ℝ) + w⌋ = c := by rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hw.1.le, hw.2⟩, add_zero]
  have e4 : Int.fract ((c : ℝ) + w) = w := by rw [Int.fract_intCast_add]; exact Int.fract_eq_self.mpr ⟨hw.1.le, hw.2⟩
  have e5 : u * s / s = u := by field_simp
  simp only [quarter, point, e1, e2, e3, e4, e5]
  refine Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl ?_)
  simp

/-- Three quarter turns. -/
theorem quarter_three {n : ℕ} (hn : 0 < n) {q w u s : ℝ} (c : ℤ) (hs : 0 < s) (hw : w ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (quarter n)^[3] (point n q c w u s) = point n (q - (1 - u * w) / n) c (1 - u) w s := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [quarter_point hn c hs hw, quarter_point hn c hs hu, quarter_point hn c hs (one_sub_mem hw)]
  congr 1 <;> ring

/-- Four quarter turns lead back to the same point of the square and shift both phases by `-1/n`. -/
theorem quarter_four {n : ℕ} (hn : 0 < n) {q w u s : ℝ} (c : ℤ) (hs : 0 < s) (hw : w ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (quarter n)^[4 * k] (point n q c w u s) = point n (q - k / n) c w u s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 1 + 3 + 4 * k by ring, Function.iterate_add_apply, ih, Function.iterate_add_apply, quarter_three hn c hs hw hu,
      Function.iterate_one, quarter_point hn c hs (one_sub_mem hu)]
    congr 1 <;> push_cast <;> ring

end RingAux

open RingAux in
/-- **The pulses of a slot make the contact rule.** `P.m c` quarter turns with `n = P.N` on the arc `c`, then three quarter turns with `n = 1`, then a shift of
both phases by the free rotation `ω/2π` and by `-b (i + j)`. The phases agree modulo one with those of `contact`, the actions are equal. -/
theorem quarter_contact (P : Params) {p i q j : ℝ} (h : Inside P.N ((p, i), (q, j))) :
    let y := ((quarter 1)^[3] ((quarter P.N)^[P.m (digit P p q)] ((p, i), (q, j)))).rotate (P.ω / (2 * Real.pi) - P.b * (i + j))
    (Int.fract y.1.1, y.1.2) = (contact P p i q j).1 ∧ (Int.fract y.2.1, y.2.2) = (contact P p i q j).2 := by
  have hN : 0 < P.N := by have := P.hN; omega
  have hN' : (0 : ℝ) < P.N := P.N_pos
  have hs : 0 < i + j := add_pos h.1 h.2.1
  obtain ⟨hw, hu⟩ := coord_mem h
  have hx := point_eq hN (x := ((p, i), (q, j))) hs
  simp only at hw hu hx
  set w := Int.fract ((P.N : ℝ) * (p - q)) with hwdef
  set u := i / (i + j) with hudef
  set C := ⌊(P.N : ℝ) * (p - q)⌋ with hC
  -- the digit `c` is the arc `C` modulo `N`
  set c := digit P p q with hc
  set C₁ := ⌊p - q⌋ with hC1
  have hr : (P.N : ℝ) * lead p q = P.N * (p - q) - P.N * C₁ := by unfold lead; rw [Int.fract]; ring
  have hcC : (C : ℝ) = P.N * C₁ + c := by
    have h1 : 0 ≤ (P.N : ℝ) * lead p q := mul_nonneg hN'.le (Int.fract_nonneg _)
    have h2 : (⌊(P.N : ℝ) * lead p q⌋ : ℤ) = C - P.N * C₁ := by
      rw [hr, show (P.N : ℝ) * (p - q) - P.N * C₁ = P.N * (p - q) - ((P.N * C₁ : ℤ) : ℝ) by push_cast; ring, Int.floor_sub_intCast]
    have h3 : ((⌊(P.N : ℝ) * lead p q⌋₊ : ℤ)) = C - P.N * C₁ := by rw [Int.natCast_floor_eq_floor h1, h2]
    have h4 : ((c : ℤ) : ℝ) = ((C - P.N * C₁ : ℤ) : ℝ) := by rw [hc]; unfold digit; rw [h3]
    push_cast at h4; linarith
  have hlead : (P.N : ℝ) * lead p q = c + w := by
    rw [hr]; have : (C : ℝ) + w = P.N * (p - q) := Int.floor_add_fract _
    linarith
  have hu₁ : (c + u) / P.N ∈ Ioo (0 : ℝ) 1 := by
    have h1 : (c : ℝ) + 1 ≤ P.N := by exact_mod_cast digit_lt P p q
    have h2 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    exact ⟨div_pos (by linarith [hu.1]) hN', by rw [div_lt_one hN']; linarith [hu.2]⟩
  -- the first pulse: `w₁ = u`, `u₁ = 1 - w`; the lead afterwards is `(c + u)/N` modulo one
  obtain ⟨k, hk⟩ : ∃ k, P.m c = 4 * k + 1 := ⟨P.m c / 4, by have := P.hm c; omega⟩
  have h1 : (quarter P.N)^[P.m c] ((p, i), (q, j)) = point 1 (q - k / P.N - u * (1 - w) / P.N) C₁ ((c + u) / P.N) (1 - w) (i + j) := by
    rw [hk, Function.iterate_succ_apply', hx, quarter_four hN C hs hw hu, quarter_point hN C hs hw]
    simp only [point, hcC]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    simp only [Nat.cast_one, div_one]
    field_simp; ring
  -- the second pulse: `u₂ = (c + u)/N`, and the lead afterwards is `w` modulo one
  rw [h1, quarter_three one_pos C₁ hs hu₁ (one_sub_mem hw)]
  have hi : i = u * (i + j) := by rw [hudef]; field_simp
  have hl : lead p q = (c + w) / P.N := by rw [← hlead]; field_simp
  have hm : (P.m c : ℝ) = 4 * k + 1 := by rw [hk]; push_cast; ring
  have hsh : share P c i j = (c + u) / P.N * (i + j) := by unfold share; rw [div_mul_eq_mul_div]; congr 1; linarith
  have e2 : q - k / P.N - u * (1 - w) / P.N - (1 - (1 - w) * ((c + u) / P.N)) / (1 : ℕ) + (P.ω / (2 * Real.pi) - P.b * (i + j))
      = q - c * lead p q + shift P c - P.b * (i + j) - 1 := by
    unfold shift; rw [hl, hm]; push_cast; field_simp; ring
  simp only [point, Pair.rotate, contact, ← hc]
  refine ⟨Prod.ext ?_ hsh.symm, Prod.ext ?_ ?_⟩
  · rw [Int.fract_eq_fract]
    refine ⟨C₁ - 1 - c, ?_⟩
    rw [hlead]
    push_cast at e2 ⊢
    linarith
  · dsimp only
    rw [e2]; exact Int.fract_sub_one _
  · dsimp only
    rw [hsh]; ring

namespace RingAux

theorem quarter_rotate (n : ℕ) (a : ℝ) (m : ℕ) (x : Pair) : (quarter n)^[m] (x.rotate a) = ((quarter n)^[m] x).rotate a := by
  have h1 : ∀ x : Pair, quarter n (x.rotate a) = (quarter n x).rotate a := fun x => by
    have e : x.1.1 + a - (x.2.1 + a) = x.1.1 - x.2.1 := by ring
    simp only [quarter, Pair.rotate, e]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> dsimp only <;> ring
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, h1, ih, Function.iterate_succ_apply]

theorem rotate_rotate (a b : ℝ) (x : Pair) : (x.rotate a).rotate b = x.rotate (a + b) := by simp only [Pair.rotate, add_assoc]

theorem quarter_sum (n m : ℕ) (x : Pair) : ((quarter n)^[m] x).1.2 + ((quarter n)^[m] x).2.2 = x.1.2 + x.2.2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; simp only [quarter]; ring

theorem inside_one {n : ℕ} {x : Pair} (h : Inside n x) : Inside 1 x := by
  refine ⟨h.1, h.2.1, fun z hz => h.2.2 (n * z) ?_⟩
  rw [Nat.cast_one, one_mul] at hz
  rw [hz]; push_cast; ring

/-! ## The energy of the active slot -/

variable (P : Params) (g : Pulses) {ℓ : ℕ}

/-- The pair `x` of slot `k` in the state with the phases `φ` and the actions `J`. -/
def pr (k : ℕ) (x : ZMod ℓ) (φ J : Field ℓ) : Pair := ((φ (first k x), J (first k x)), (φ (second k x), J (second k x)))

/-- `pairEnergy` as a function on pairs. -/
def pe (θ : ℝ) (y : Pair) : ℝ := pairEnergy P g θ y.1.1 y.1.2 y.2.1 y.2.2

theorem pe_add_even (m : ℕ) (θ : ℝ) (y : Pair) : pe P g (θ + 2 * m) y = pe P g θ y := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := g.periodic (θ + 2 * m)
    rw [← ih, show θ + 2 * ((m + 1 : ℕ) : ℝ) = θ + 2 * m + 2 by push_cast; ring]
    simp only [pe, pairEnergy, h1, h2, h3]

theorem pe_second_half {θ : ℝ} (h : θ ∈ Icc (1 : ℝ) 2) (y : Pair) : pe P g θ y = 0 := by
  have h' : θ ∈ Icc (0 : ℝ) 2 := ⟨by linarith [h.1], h.2⟩
  simp only [pe, pairEnergy, g.supp₁ θ h' (by linarith [h.1]), g.supp₂ θ h' (Or.inr (by linarith [h.1])), g.supp₃ θ h' (Or.inr h.1)]
  ring

/-- In the first third of a slot the pair energy is that of a pulse with `n = P.N` and the strengths `P.m`. -/
theorem pe_first {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) (1 / 3)) (y : Pair) :
    pe P g θ y = 2 * Real.pi / P.N * (g.g₁ θ * W P.N P.m y.1.1 y.1.2 y.2.1 y.2.2) := by
  have h' : θ ∈ Icc (0 : ℝ) 2 := ⟨h.1, by linarith [h.2]⟩
  simp only [pe, pairEnergy, g.supp₂ θ h' (Or.inl h.2), g.supp₃ θ h' (Or.inl (by linarith [h.2])), W, digit]
  ring

/-- In the second third it is that of a pulse with `n = 1` and the strength `3`. -/
theorem pe_second {θ : ℝ} (h : θ ∈ Icc (1 / 3 : ℝ) (2 / 3)) (y : Pair) :
    pe P g θ y = 2 * Real.pi / (1 : ℕ) * (g.g₂ θ * W 1 (fun _ => 3) y.1.1 y.1.2 y.2.1 y.2.2) := by
  have h' : θ ∈ Icc (0 : ℝ) 2 := ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [pe, pairEnergy, g.supp₁ θ h' h.1, g.supp₃ θ h' (Or.inl h.2), W]
  push_cast; ring

/-- In the last third it depends only on the total action. -/
theorem pe_third {θ : ℝ} (h : θ ∈ Icc (2 / 3 : ℝ) 1) (y : Pair) : pe P g θ y = Real.pi * P.b * g.g₃ θ * (y.1.2 + y.2.2) ^ 2 := by
  have h' : θ ∈ Icc (0 : ℝ) 2 := ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [pe, pairEnergy, g.supp₁ θ h' (by linarith [h.1]), g.supp₂ θ h' (Or.inr h.1)]
  ring

section energy
variable [NeZero ℓ]

/-- The sum of all pair energies when the clock has the angle `θ`. -/
def energy (θ : ℝ) (φ J : Field ℓ) : ℝ := ∑ x : ZMod ℓ, pe P g θ (pr 1 x φ J) + ∑ x : ZMod ℓ, pe P g (θ - 1) (pr 2 x φ J)

theorem H_eq (s : Full ℓ) : H P g s = s.I + P.ω * ∑ a, s.J a - energy P g s.θ s.φ s.J := by simp only [H, energy, pe, pr]; ring

/-- **In the slot `k+1` only the energies of the pairs of this slot are different from zero.** -/
theorem energy_slot (k : ℕ) {θ : ℝ} (h : θ ∈ Icc (k : ℝ) (k + 1)) (φ J : Field ℓ) :
    energy P g θ φ J = ∑ x : ZMod ℓ, pe P g (θ - k) (pr (k + 1) x φ J) := by
  unfold energy
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have e1 : ∀ x : ZMod ℓ, pr (2 * m + 1) x φ J = pr 1 x φ J := fun x => by simp [pr, first, second]
    have e2 : ∀ x : ZMod ℓ, pe P g (θ - 1) (pr 2 x φ J) = 0 := fun x => by
      push_cast at h
      cases m with
      | zero =>
        rw [← pe_add_even P g 1]
        exact pe_second_half P g ⟨by push_cast at h ⊢; linarith [h.1], by push_cast at h ⊢; linarith [h.2]⟩ _
      | succ m =>
        rw [show θ - 1 = (θ - 1 - 2 * m) + 2 * m by ring, pe_add_even]
        exact pe_second_half P g ⟨by push_cast at h ⊢; linarith [h.1], by push_cast at h ⊢; linarith [h.2]⟩ _
    have e3 : ∀ y, pe P g θ y = pe P g (θ - (2 * m : ℕ)) y := fun y => by
      rw [← pe_add_even P g m (θ - (2 * m : ℕ))]; congr 1; push_cast; ring
    simp only [e1, e2, e3, Finset.sum_const_zero, add_zero]
  · have e1 : ∀ x : ZMod ℓ, pr (2 * m + 1 + 1) x φ J = pr 2 x φ J := fun x => by
      have : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      simp [pr, first, second, this]
    have e2 : ∀ x : ZMod ℓ, pe P g θ (pr 1 x φ J) = 0 := fun x => by
      push_cast at h
      rw [show θ = (θ - 2 * m) + 2 * m by ring, pe_add_even]
      exact pe_second_half P g ⟨by linarith [h.1], by linarith [h.2]⟩ _
    have e3 : ∀ y, pe P g (θ - 1) y = pe P g (θ - (2 * m + 1 : ℕ)) y := fun y => by
      rw [← pe_add_even P g m (θ - (2 * m + 1 : ℕ))]; congr 1; push_cast; ring
    simp only [e1, e2, e3, Finset.sum_const_zero, zero_add]

end energy

/-! ## Hamilton's equations, pair by pair -/

theorem hasDerivAt_eq {f f' : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (h1 : ∀ v, f' v = f v) (h2 : a = b) : HasDerivAt f' b x := by
  obtain rfl : f' = f := funext h1
  exact h2 ▸ h

/-- Hamilton's equations at time `t` for one pair with the energy `ω (i + j) - e`. -/
def PairAt (ω : ℝ) (e : Pair → ℝ) (Y : ℝ → Pair) (t : ℝ) : Prop :=
  (∃ a, HasDerivAt (fun v => e (((Y t).1.1, v), (Y t).2)) a (Y t).1.2 ∧ HasDerivAt (fun s => (Y s).1.1) ((ω - a) / (2 * Real.pi)) t) ∧
  (∃ a, HasDerivAt (fun v => e ((v, (Y t).1.2), (Y t).2)) a (Y t).1.1 ∧ HasDerivAt (fun s => (Y s).1.2) (a / (2 * Real.pi)) t) ∧
  (∃ a, HasDerivAt (fun v => e ((Y t).1, ((Y t).2.1, v))) a (Y t).2.2 ∧ HasDerivAt (fun s => (Y s).2.1) ((ω - a) / (2 * Real.pi)) t) ∧
  (∃ a, HasDerivAt (fun v => e ((Y t).1, (v, (Y t).2.2))) a (Y t).2.1 ∧ HasDerivAt (fun s => (Y s).2.2) (a / (2 * Real.pi)) t)

/-- **During a pulse Hamilton's equations of a pair are the equations of `PulseDefs`** with `κ = ω/2π`. -/
theorem pairAt_iff_ode {n : ℕ} (hn : 0 < n) (μ : ℕ → ℕ) (ω γ : ℝ) {e : Pair → ℝ}
    (he : ∀ y : Pair, e y = 2 * Real.pi / n * (γ * W n μ y.1.1 y.1.2 y.2.1 y.2.2)) (Y : ℝ → Pair) (t : ℝ) :
    PairAt ω e Y t ↔ PairODE n μ (ω / (2 * Real.pi)) γ Y t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  -- the partial derivatives of `e` are `2π/n` times those of `γ W`
  have key : ∀ (f F : ℝ → ℝ) (x a : ℝ), (∀ v, F v = 2 * Real.pi / n * f v) → (HasDerivAt F (2 * Real.pi / n * a) x ↔ HasDerivAt f a x) := by
    intro f F x a h
    obtain rfl : F = fun v => 2 * Real.pi / n * f v := funext h
    refine ⟨fun h => ?_, fun h => h.const_mul _⟩
    exact hasDerivAt_eq (h.const_mul (n / (2 * Real.pi))) (fun v => by field_simp) (by field_simp)
  have phase : ∀ (f F : ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ), (∀ v, F v = 2 * Real.pi / n * f v) →
      ((∃ a, HasDerivAt F a x ∧ HasDerivAt φ ((ω - a) / (2 * Real.pi)) t) ↔ ∃ a, HasDerivAt f a x ∧ HasDerivAt φ (ω / (2 * Real.pi) - a / n) t) := by
    intro f F φ x h
    constructor
    · rintro ⟨a, h1, h2⟩
      rw [show a = 2 * Real.pi / n * (n / (2 * Real.pi) * a) by field_simp] at h1
      exact ⟨_, (key f F x _ h).mp h1, h2.congr_deriv (by field_simp)⟩
    · rintro ⟨a, h1, h2⟩
      exact ⟨_, (key f F x a h).mpr h1, h2.congr_deriv (by field_simp)⟩
  have action : ∀ (f F : ℝ → ℝ) (φ : ℝ → ℝ) (x : ℝ), (∀ v, F v = 2 * Real.pi / n * f v) →
      ((∃ a, HasDerivAt F a x ∧ HasDerivAt φ (a / (2 * Real.pi)) t) ↔ ∃ a, HasDerivAt f a x ∧ HasDerivAt φ (a / n) t) := by
    intro f F φ x h
    constructor
    · rintro ⟨a, h1, h2⟩
      rw [show a = 2 * Real.pi / n * (n / (2 * Real.pi) * a) by field_simp] at h1
      exact ⟨_, (key f F x _ h).mp h1, h2.congr_deriv (by field_simp)⟩
    · rintro ⟨a, h1, h2⟩
      exact ⟨_, (key f F x a h).mpr h1, h2.congr_deriv (by field_simp)⟩
  unfold PairAt PairODE
  rw [phase _ _ _ _ fun v => he _, action _ _ _ _ fun v => he _, phase _ _ _ _ fun v => he _, action _ _ _ _ fun v => he _]

/-- A change of one coordinate of one atom changes only the pair of this atom. -/
theorem pr_update (k : ℕ) (x y : ZMod ℓ) (φ J : Field ℓ) (v : ℝ) :
    pr k y (Function.update φ (first k x) v) J = (if y = x then ((v, J (first k x)), (φ (second k x), J (second k x))) else pr k y φ J) ∧
    pr k y (Function.update φ (second k x) v) J = (if y = x then ((φ (first k x), J (first k x)), (v, J (second k x))) else pr k y φ J) ∧
    pr k y φ (Function.update J (first k x) v) = (if y = x then ((φ (first k x), v), (φ (second k x), J (second k x))) else pr k y φ J) ∧
    pr k y φ (Function.update J (second k x) v) = (if y = x then ((φ (first k x), J (first k x)), (φ (second k x), v)) else pr k y φ J) := by
  have h1 := fun x y : ZMod ℓ => first_ne_second k x y
  have h2 := fun x y : ZMod ℓ => (first_ne_second k y x).symm
  by_cases h : y = x
  · subst h; simp [pr, h1, h2]
  · have h3 : (first k y : Atom ℓ) ≠ first k x := fun e => h (by simpa using congrArg (pairOf k) e)
    have h4 : (second k y : Atom ℓ) ≠ second k x := fun e => h (by simpa using congrArg (pairOf k) e)
    simp [pr, h, h1, h2, h3, h4]

variable [NeZero ℓ]

/-- A sum over the pairs in which only the pair `x` depends on `v`. -/
theorem sum_one (x : ZMod ℓ) (e : Pair → ℝ) (f : ZMod ℓ → Pair) (y : ℝ → Pair) (v : ℝ) :
    ∑ z, e (if z = x then y v else f z) = e (y v) + ∑ z ∈ Finset.univ.erase x, e (f z) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [if_neg (Finset.ne_of_mem_erase hz)]

/-- **Hamilton's equations of the atoms in the slot `k+1`** are the equations of the pairs of this slot. -/
theorem atoms_iff (k : ℕ) {X : ℝ → Full ℓ} {t : ℝ} (h : (X t).θ ∈ Icc (k : ℝ) (k + 1)) :
    (∀ c : Atom ℓ,
      (∃ a, HasDerivAt (fun v => H P g { X t with J := Function.update (X t).J c v }) a ((X t).J c) ∧
        HasDerivAt (fun s => (X s).φ c) (a / (2 * Real.pi)) t) ∧
      (∃ a, HasDerivAt (fun v => H P g { X t with φ := Function.update (X t).φ c v }) a ((X t).φ c) ∧
        HasDerivAt (fun s => (X s).J c) (-a / (2 * Real.pi)) t)) ↔
    ∀ x : ZMod ℓ, PairAt P.ω (pe P g ((X t).θ - k)) (fun s => pr (k + 1) x (X s).φ (X s).J) t := by
  -- `H` as a function of one action; `e` is the energy of the pair, `C` that of all other pairs
  have hJ : ∀ (c : Atom ℓ) (e : ℝ → ℝ) (C : ℝ),
      (∀ v, ∑ x : ZMod ℓ, pe P g ((X t).θ - k) (pr (k + 1) x (X t).φ (Function.update (X t).J c v)) = e v + C) →
      ((∃ a, HasDerivAt (fun v => H P g { X t with J := Function.update (X t).J c v }) a ((X t).J c) ∧
        HasDerivAt (fun s => (X s).φ c) (a / (2 * Real.pi)) t) ↔
      ∃ a, HasDerivAt e a ((X t).J c) ∧ HasDerivAt (fun s => (X s).φ c) ((P.ω - a) / (2 * Real.pi)) t) := by
    intro c e C he
    set A := (X t).I + P.ω * ∑ a ∈ Finset.univ \ {c}, (X t).J a - C with hA
    have e1 : ∀ v, H P g { X t with J := Function.update (X t).J c v } = A + P.ω * v - e v := fun v => by
      rw [H_eq, energy_slot P g k h]
      dsimp only
      rw [he, Finset.sum_update_of_mem (Finset.mem_univ c), hA]; ring
    simp_rw [e1]
    have hl : HasDerivAt (fun v => A + P.ω * v) P.ω ((X t).J c) := (((hasDerivAt_id _).const_mul P.ω).const_add A).congr_deriv (mul_one _)
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨P.ω - a, hasDerivAt_eq (hl.sub h1) (fun v => (sub_sub_cancel _ _).symm) rfl, h2.congr_deriv (by ring)⟩,
      fun ⟨a, h1, h2⟩ => ⟨P.ω - a, hl.sub h1, h2⟩⟩
  -- `H` as a function of one phase
  have hφ : ∀ (c : Atom ℓ) (e : ℝ → ℝ) (C : ℝ),
      (∀ v, ∑ x : ZMod ℓ, pe P g ((X t).θ - k) (pr (k + 1) x (Function.update (X t).φ c v) (X t).J) = e v + C) →
      ((∃ a, HasDerivAt (fun v => H P g { X t with φ := Function.update (X t).φ c v }) a ((X t).φ c) ∧
        HasDerivAt (fun s => (X s).J c) (-a / (2 * Real.pi)) t) ↔
      ∃ a, HasDerivAt e a ((X t).φ c) ∧ HasDerivAt (fun s => (X s).J c) (a / (2 * Real.pi)) t) := by
    intro c e C he
    set A := (X t).I + P.ω * ∑ a, (X t).J a - C with hA
    have e1 : ∀ v, H P g { X t with φ := Function.update (X t).φ c v } = A - e v := fun v => by
      rw [H_eq, energy_slot P g k h]
      dsimp only
      rw [he, hA]; ring
    simp_rw [e1]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨-a, hasDerivAt_eq (h1.const_sub A) (fun v => by ring) rfl, h2⟩,
      fun ⟨a, h1, h2⟩ => ⟨-a, h1.const_sub _, h2.congr_deriv (by ring)⟩⟩
  -- the four coordinates of a pair
  have f1 := fun x : ZMod ℓ => hJ (first (k + 1) x) _ _ fun v => by
    simp only [(pr_update _ _ _ _ _ _).2.2.1]
    exact sum_one x (pe P g ((X t).θ - k)) _ (fun v => (((X t).φ (first (k + 1) x), v), ((X t).φ (second (k + 1) x), (X t).J (second (k + 1) x)))) v
  have f2 := fun x : ZMod ℓ => hφ (first (k + 1) x) _ _ fun v => by
    simp only [(pr_update _ _ _ _ _ _).1]
    exact sum_one x (pe P g ((X t).θ - k)) _ (fun v => ((v, (X t).J (first (k + 1) x)), ((X t).φ (second (k + 1) x), (X t).J (second (k + 1) x)))) v
  have f3 := fun x : ZMod ℓ => hJ (second (k + 1) x) _ _ fun v => by
    simp only [(pr_update _ _ _ _ _ _).2.2.2]
    exact sum_one x (pe P g ((X t).θ - k)) _ (fun v => (((X t).φ (first (k + 1) x), (X t).J (first (k + 1) x)), ((X t).φ (second (k + 1) x), v))) v
  have f4 := fun x : ZMod ℓ => hφ (second (k + 1) x) _ _ fun v => by
    simp only [(pr_update _ _ _ _ _ _).2.1]
    exact sum_one x (pe P g ((X t).θ - k)) _ (fun v => (((X t).φ (first (k + 1) x), (X t).J (first (k + 1) x)), (v, (X t).J (second (k + 1) x)))) v
  constructor
  · intro H' x
    exact ⟨(f1 x).mp (H' _).1, (f2 x).mp (H' _).2, (f3 x).mp (H' _).1, (f4 x).mp (H' _).2⟩
  · intro H' c
    by_cases hc : isFirst (k + 1) c
    · rw [show c = first (k + 1) (pairOf (k + 1) c) from hc]
      exact ⟨(f1 _).mpr (H' _).1, (f2 _).mpr (H' _).2.1⟩
    · rw [eq_second_of_not_isFirst (k + 1) hc]
      exact ⟨(f3 _).mpr (H' _).2.2.1, (f4 _).mpr (H' _).2.2.2⟩

/-! ## One slot -/

/-- A continuous function whose derivative vanishes outside a countable set is constant. -/
theorem const_of_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) {E : Set ℝ} (hE : E.Countable) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ E → HasDerivAt f 0 t) : f b = f a := by
  have h := integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => 0) hab hE hc (fun t ht => hd t ht.1 ht.2) (by simp)
  simp at h; linarith

/-- The increment of a continuous function that has the derivative `c + d γ t` outside a countable set. -/
theorem increment {f γ : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) {E : Set ℝ} (hE : E.Countable) (hc : ContinuousOn f (Icc a b)) (hγ : Continuous γ)
    (hd : ∀ t ∈ Ioo a b, t ∉ E → HasDerivAt f (c + d * γ t) t) : f b = f a + c * (b - a) + d * ∫ t in a..b, γ t := by
  have hi : Continuous fun t => c + d * γ t := by fun_prop
  have h := integral_eq_of_hasDerivAt_off_countable_of_le f (fun t => c + d * γ t) hab hE hc (fun t ht => hd t ht.1 ht.2) (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (by simp) ((hγ.const_mul d).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h
  linarith

/-- A pulse that vanishes outside of `[a, b]` has the integral one over the corresponding part of every slot. -/
theorem integral_part {γ : ℝ → ℝ} (hγ : Continuous γ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (h1 : ∫ θ in (0 : ℝ)..1, γ θ = 1)
    (h0 : ∀ θ ∈ Icc (0 : ℝ) 1, θ ≤ a ∨ b ≤ θ → γ θ = 0) (k : ℝ) : ∫ t in (k + a)..(k + b), γ (t - k) = 1 := by
  rw [intervalIntegral.integral_comp_sub_right, add_sub_cancel_left, add_sub_cancel_left]
  have hi : ∀ x y : ℝ, IntervalIntegrable γ volume x y := fun x y => hγ.intervalIntegrable _ _
  have hz : ∀ x y : ℝ, x ≤ y → (∀ θ ∈ Icc x y, γ θ = 0) → ∫ θ in x..y, γ θ = 0 := fun x y hxy h => by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by rwa [uIcc_of_le hxy]), intervalIntegral.integral_zero]
  have e1 := hz 0 a ha.1 fun θ hθ => h0 θ ⟨hθ.1, hθ.2.trans ha.2⟩ (Or.inl hθ.2)
  have e2 := hz b 1 hb.2 fun θ hθ => h0 θ ⟨hb.1.trans hθ.1, hθ.2⟩ (Or.inr hθ.1)
  have := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  have := intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b 1)
  linarith

theorem integral_first (k : ℝ) : ∫ t in k..(k + 1 / 3), g.g₁ (t - k) = 1 := by
  have h := integral_part g.diff₁.continuous (a := 0) (b := 1 / 3) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ g.int₁ (fun θ hθ h => ?_) k
  · rwa [add_zero] at h
  · rcases h with h | h
    · rw [le_antisymm h hθ.1, ← (g.periodic 0).1]
      exact g.supp₁ _ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact g.supp₁ _ ⟨hθ.1, by linarith [hθ.2]⟩ h

theorem integral_second (k : ℝ) : ∫ t in (k + 1 / 3)..(k + 2 / 3), g.g₂ (t - k) = 1 :=
  integral_part g.diff₂.continuous ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ g.int₂
    (fun θ hθ h => g.supp₂ _ ⟨hθ.1, by linarith [hθ.2]⟩ h) k

theorem integral_last (k : ℝ) : ∫ t in (k + 2 / 3)..(k + 1), g.g₃ (t - k) = 1 :=
  integral_part g.diff₃.continuous ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ g.int₃
    (fun θ hθ h => g.supp₃ _ ⟨hθ.1, by linarith [hθ.2]⟩ h) k

/-- The pulses, counted from the beginning of the slot `k+1`, are continuous functions of time. -/
theorem continuous_pulses (k : ℕ) : (Continuous fun t : ℝ => g.g₁ (t - k)) ∧ (Continuous fun t : ℝ => g.g₂ (t - k)) ∧ Continuous fun t : ℝ => g.g₃ (t - k) :=
  ⟨g.diff₁.continuous.comp (continuous_id.sub continuous_const), g.diff₂.continuous.comp (continuous_id.sub continuous_const),
    g.diff₃.continuous.comp (continuous_id.sub continuous_const)⟩

/-- In the last third of a slot the quartic pair energy only shifts the phases. -/
theorem last_third {ω γ b : ℝ} {Y : ℝ → Pair} {t : ℝ} (h : PairAt ω (fun y => Real.pi * b * γ * (y.1.2 + y.2.2) ^ 2) Y t) :
    HasDerivAt (fun s => (Y s).1.1) (ω / (2 * Real.pi) - b * γ * ((Y t).1.2 + (Y t).2.2)) t ∧ HasDerivAt (fun s => (Y s).1.2) 0 t ∧
    HasDerivAt (fun s => (Y s).2.1) (ω / (2 * Real.pi) - b * γ * ((Y t).1.2 + (Y t).2.2)) t ∧ HasDerivAt (fun s => (Y s).2.2) 0 t := by
  obtain ⟨⟨a₁, h1, h1'⟩, ⟨a₂, h2, h2'⟩, ⟨a₃, h3, h3'⟩, ⟨a₄, h4, h4'⟩⟩ := h
  dsimp only at h1 h2 h3 h4
  have hpi := Real.pi_ne_zero
  have e2 : a₂ = 0 := h2.unique (hasDerivAt_const _ _)
  have e4 : a₄ = 0 := h4.unique (hasDerivAt_const _ _)
  have e1 : a₁ = Real.pi * b * γ * (2 * ((Y t).1.2 + (Y t).2.2)) :=
    h1.unique ((((((hasDerivAt_id (Y t).1.2).add_const (Y t).2.2)).pow 2).const_mul (Real.pi * b * γ)).congr_deriv (by simp))
  have e3 : a₃ = Real.pi * b * γ * (2 * ((Y t).1.2 + (Y t).2.2)) :=
    h3.unique ((((((hasDerivAt_id (Y t).2.2).const_add (Y t).1.2)).pow 2).const_mul (Real.pi * b * γ)).congr_deriv (by simp))
  subst e1 e2 e3 e4
  refine ⟨h1'.congr_deriv ?_, h2'.congr_deriv (by simp), h3'.congr_deriv ?_, h4'.congr_deriv (by simp)⟩ <;> field_simp

theorem m_pos (c : ℕ) : 0 < P.m c := by have := P.hm c; omega

theorem N_pos : 0 < P.N := lt_of_lt_of_le two_pos P.hN

/-- **One pair during one slot.** If it is inside of an arc at the beginning, Hamilton's equations lead to the state of `quarter_contact`. -/
theorem pair_slot (hU : PulseUnique) (k : ℕ) {Y : ℝ → Pair} {E : Set ℝ} (hE : E.Countable) (hc : ContinuousOn Y (Icc (k : ℝ) (k + 1)))
    (hd : ∀ t ∈ Ioo (k : ℝ) (k + 1), t ∉ E → PairAt P.ω (pe P g (t - k)) Y t) (h0 : Inside P.N (Y k)) :
    Y (k + 1) = ((quarter 1)^[3] ((quarter P.N)^[P.m (digit P (Y k).1.1 (Y k).2.1)] (Y k))).rotate
      (P.ω / (2 * Real.pi) - P.b * ((Y k).1.2 + (Y k).2.2)) := by
  set κ := P.ω / (2 * Real.pi) with hκ
  obtain ⟨c1, c2, c3⟩ := continuous_pulses g k
  -- first third
  obtain ⟨h1, i1⟩ := hU P.N P.m κ k (k + 1 / 3) (fun t => g.g₁ (t - k)) Y E (N_pos P) (m_pos P) (by linarith) c1 (fun t => (g.nonneg _).1)
    (integral_first g k) (hc.mono (Icc_subset_Icc le_rfl (by linarith))) hE (fun t ht htE => (pairAt_iff_ode (N_pos P) P.m P.ω _
      (pe_first P g ⟨by linarith [ht.1], by linarith [ht.2]⟩) Y t).mp (hd t ⟨ht.1, by linarith [ht.2]⟩ htE)) h0
  -- second third
  obtain ⟨h2, -⟩ := hU 1 (fun _ => 3) κ (k + 1 / 3) (k + 2 / 3) (fun t => g.g₂ (t - k)) Y E one_pos (fun _ => by norm_num) (by linarith) c2
    (fun t => (g.nonneg _).2.1) (integral_second g k) (hc.mono (Icc_subset_Icc (by linarith) (by linarith))) hE
    (fun t ht htE => (pairAt_iff_ode one_pos (fun _ => 3) P.ω _
      (pe_second P g ⟨by linarith [ht.1], by linarith [ht.2]⟩) Y t).mp (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩ htE)) (inside_one i1)
  -- last third: the actions are constant, and both phases have the speed `κ - b g₃ (i + j)`
  have hle : (k : ℝ) + 2 / 3 ≤ k + 1 := by linarith
  have hcl := hc.mono (Icc_subset_Icc (show (k : ℝ) ≤ k + 2 / 3 by linarith) le_rfl)
  have hdl : ∀ t ∈ Ioo ((k : ℝ) + 2 / 3) (k + 1), t ∉ E → _ := fun t ht htE => last_third (b := P.b) (γ := g.g₃ (t - k))
    ((funext (pe_third P g ⟨by linarith [ht.1], by linarith [ht.2]⟩) : pe P g (t - k) = _) ▸ hd t ⟨by linarith [ht.1], ht.2⟩ htE)
  have j1 : ∀ t ∈ Icc ((k : ℝ) + 2 / 3) (k + 1), (Y t).1.2 = (Y (k + 2 / 3)).1.2 := fun t ht =>
    const_of_deriv (f := fun t => (Y t).1.2) ht.1 hE (hcl.mono (Icc_subset_Icc le_rfl ht.2)).fst.snd
      fun s hs hsE => (hdl s ⟨hs.1, by linarith [hs.2, ht.2]⟩ hsE).2.1
  have j2 : ∀ t ∈ Icc ((k : ℝ) + 2 / 3) (k + 1), (Y t).2.2 = (Y (k + 2 / 3)).2.2 := fun t ht =>
    const_of_deriv (f := fun t => (Y t).2.2) ht.1 hE (hcl.mono (Icc_subset_Icc le_rfl ht.2)).snd.snd
      fun s hs hsE => (hdl s ⟨hs.1, by linarith [hs.2, ht.2]⟩ hsE).2.2.2
  set S := (Y (k + 2 / 3)).1.2 + (Y (k + 2 / 3)).2.2 with hS
  have p1 := increment (f := fun t => (Y t).1.1) (c := κ) (d := -(P.b * S)) hle hE hcl.fst.fst c3
    (fun t ht htE => (hdl t ht htE).1.congr_deriv (by rw [j1 t ⟨ht.1.le, ht.2.le⟩, j2 t ⟨ht.1.le, ht.2.le⟩]; ring))
  have p2 := increment (f := fun t => (Y t).2.1) (c := κ) (d := -(P.b * S)) hle hE hcl.snd.fst c3
    (fun t ht htE => (hdl t ht htE).2.2.1.congr_deriv (by rw [j1 t ⟨ht.1.le, ht.2.le⟩, j2 t ⟨ht.1.le, ht.2.le⟩]; ring))
  rw [integral_last] at p1 p2
  have h3 : Y (k + 1) = (Y (k + 2 / 3)).rotate (κ * (1 / 3) - P.b * S) := by
    refine Prod.ext (Prod.ext ?_ (j1 _ ⟨hle, le_rfl⟩)) (Prod.ext ?_ (j2 _ ⟨hle, le_rfl⟩))
    · simp only [Pair.rotate]; rw [p1]; ring
    · simp only [Pair.rotate]; rw [p2]; ring
  -- all together
  have hS0 : S = (Y k).1.2 + (Y k).2.2 := by rw [hS, h2, h1]; simp only [Pair.rotate, quarter_sum]
  rw [h3, h2, h1, quarter_rotate, rotate_rotate, rotate_rotate, hS0]
  congr 1; ring

/-! ## The whole ring over many slots -/

theorem lead_fract (p q : ℝ) : lead (Int.fract p) (Int.fract q) = lead p q := by
  unfold lead
  rw [Int.fract_eq_fract]
  exact ⟨⌊q⌋ - ⌊p⌋, by rw [Int.fract, Int.fract]; push_cast; ring⟩

/-- The contact rule depends on the phases only modulo one. -/
theorem contact_fract (p i q j : ℝ) : contact P (Int.fract p) i (Int.fract q) j = contact P p i q j := by
  have hd : digit P (Int.fract p) (Int.fract q) = digit P p q := by unfold digit; rw [lead_fract]
  simp only [contact, hd, lead_fract]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · dsimp only; rw [Int.fract_eq_fract]; exact ⟨-⌊q⌋, by rw [Int.fract]; push_cast; ring⟩
  · dsimp only; rw [Int.fract_eq_fract]; exact ⟨-⌊q⌋, by rw [Int.fract]; push_cast; ring⟩

theorem share_pos {c : ℕ} (hc : c < P.N) {i j : ℝ} (hi : 0 < i) (hj : 0 < j) : 0 < share P c i j ∧ 0 < i + j - share P c i j := by
  have hN := P.N_pos
  have h1 : (c : ℝ) + 1 ≤ P.N := by exact_mod_cast hc
  have h2 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  refine ⟨by unfold share; positivity, ?_⟩
  have e : i + j - share P c i j = ((P.N - 1 - c) * i + (P.N - c) * j) / P.N := by unfold share; field_simp; ring
  rw [e]
  have h3 : 0 ≤ ((P.N : ℝ) - 1 - c) * i := mul_nonneg (by linarith) hi.le
  have h4 : 0 < ((P.N : ℝ) - c) * j := mul_pos (by linarith) hj
  positivity

omit [NeZero ℓ] in
/-- Actions stay positive. -/
theorem run_pos {z : State ℓ} (hz : ∀ a, 0 < z.2 a) (k : ℕ) (a : Atom ℓ) : 0 < (run P k z).2 a := by
  induction k generalizing a with
  | zero => exact hz a
  | succ k ih =>
    have h := fun x : ZMod ℓ => share_pos P (digit_lt P ((run P k z).1 (first (k + 1) x)) ((run P k z).1 (second (k + 1) x)))
      (ih (first (k + 1) x)) (ih (second (k + 1) x))
    simp only [run, Function.comp_apply, slotMap, meet, contact]
    split_ifs
    · exact (h _).1
    · exact (h _).2

/-- The phases `φ` agree with those of the state `w` modulo one, and the actions are equal. -/
def Rep (w : State ℓ) (φ J : Field ℓ) : Prop := (∀ a, Int.fract (φ a) = w.1 a) ∧ J = w.2

variable {P}

/-- At the beginning of a slot all pairs are inside of their arcs. -/
theorem Rep.inside {z : State ℓ} (hz : Regular P z) {k : ℕ} {φ J : Field ℓ} (h : Rep (run P k z) φ J) (x : ZMod ℓ) :
    Inside P.N (pr (k + 1) x φ J) := by
  obtain ⟨h1, rfl⟩ := h
  refine ⟨run_pos P hz.2.1 _ _, run_pos P hz.2.1 _ _, fun i hi => ?_⟩
  apply hz.2.2 k x (i - P.N * ⌊φ (first (k + 1) x) - φ (second (k + 1) x)⌋)
  rw [← h1, ← h1, lead_fract]
  simp only [pr] at hi
  unfold lead; rw [Int.fract]; push_cast; linarith

/-- **A curve that satisfies Hamilton's equations during the slot `k+1` makes one step of `run`.** -/
theorem Rep.step (hU : PulseUnique) {g : Pulses} {z : State ℓ} (hz : Regular P z) {k : ℕ} {X : ℝ → Full ℓ} {E : Set ℝ} (hE : E.Countable)
    (hθ : ∀ t ∈ Icc (k : ℝ) (k + 1), (X t).θ = t) (cφ : ∀ a, ContinuousOn (fun t => (X t).φ a) (Icc (k : ℝ) (k + 1)))
    (cJ : ∀ a, ContinuousOn (fun t => (X t).J a) (Icc (k : ℝ) (k + 1))) (hH : ∀ t ∈ Ioo (k : ℝ) (k + 1), t ∉ E → HamiltonAt (H P g) X t)
    (h : Rep (run P k z) (X k).φ (X k).J) : Rep (run P (k + 1) z) (X (k + 1)).φ (X (k + 1)).J := by
  -- the two atoms of the pair `x`
  have key : ∀ x : ZMod ℓ, (Int.fract ((X (k + 1)).φ (first (k + 1) x)), (X (k + 1)).J (first (k + 1) x)) = (meet P (k + 1) (run P k z) x).1 ∧
      (Int.fract ((X (k + 1)).φ (second (k + 1) x)), (X (k + 1)).J (second (k + 1) x)) = (meet P (k + 1) (run P k z) x).2 := by
    intro x
    have h2 := pair_slot P g hU k (Y := fun t => pr (k + 1) x (X t).φ (X t).J) hE (((cφ _).prodMk (cJ _)).prodMk ((cφ _).prodMk (cJ _)))
      (fun t ht htE => by
        have ht' : t ∈ Icc (k : ℝ) (k + 1) := ⟨ht.1.le, ht.2.le⟩
        have h1 := (atoms_iff P g k (X := X) (t := t) (by rw [hθ t ht']; exact ht')).mp (hH t ht htE).2.2 x
        rwa [hθ t ht'] at h1) (h.inside hz x)
    have h1 := quarter_contact P (h.inside hz x)
    simp only [pr] at h1 h2
    rw [← h2] at h1
    simp only [meet]
    rw [← h.1, ← h.1, ← h.2, contact_fract]
    exact h1
  have key' : ∀ a : Atom ℓ, Int.fract ((X (k + 1)).φ a) = (slotMap P (k + 1) (run P k z)).1 a ∧
      (X (k + 1)).J a = (slotMap P (k + 1) (run P k z)).2 a := by
    intro a
    by_cases ha : isFirst (k + 1) a
    · have ha' : a = first (k + 1) (pairOf (k + 1) a) := ha
      have h1 := (key (pairOf (k + 1) a)).1
      rw [← ha', Prod.ext_iff] at h1
      simpa only [slotMap, if_pos ha] using h1
    · have h1 := (key (pairOf (k + 1) a)).2
      rw [← eq_second_of_not_isFirst (k + 1) ha, Prod.ext_iff] at h1
      simpa only [slotMap, if_neg ha] using h1
  exact ⟨fun a => (key' a).1, funext fun a => (key' a).2⟩

/-- **The angle of the clock is the time.** -/
theorem clock_angle {g : Pulses} {X : ℝ → Full ℓ} (hX : IsMotion P g X) (h0 : (X 0).θ = 0) {t : ℝ} (ht : 0 ≤ t) : (X t).θ = t := by
  obtain ⟨⟨hc, -⟩, E, hE, hH⟩ := hX
  have h := increment (f := fun t => (X t).θ) (γ := fun _ => 0) (c := 1) (d := 0) ht hE (hc.mono fun s hs => hs.1) continuous_const
    fun s hs hsE => by
      obtain ⟨⟨a, h1, h2⟩, -⟩ := hH s hs.1 hsE
      have h3 : a = 1 := h1.unique (hasDerivAt_eq (((hasDerivAt_id (X s).I).add_const (P.ω * ∑ a, (X s).J a)).sub_const
        (energy P g (X s).θ (X s).φ (X s).J)) (fun v => H_eq P g _) rfl)
      exact h2.congr_deriv (by rw [h3]; ring)
  simp only [h0] at h
  rw [h]; ring

end RingAux

variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-- **`run` is the mechanics of the Hamiltonian `H`.** Every motion of crystal and clock from a regular state `z` is described by `run` at the ends of the
slots: at the time `k` the clock has the angle `k`, and the crystal is in the state `run P k z`. The phases of the motion are real numbers, those of `run` are
their fractional parts. -/
theorem motion_eq_run (hU : PulseUnique) (g : Pulses) {z : State ℓ} (hz : Regular P z) {X : ℝ → Full ℓ} (hX : IsMotion P g X) (h0 : StartsAt X z) (k : ℕ) :
    (X k).θ = k ∧ (∀ a, Int.fract ((X k).φ a) = (run P k z).1 a) ∧ (X k).J = (run P k z).2 := by
  have hθ := fun {t : ℝ} (ht : 0 ≤ t) => RingAux.clock_angle hX h0.1 ht
  refine ⟨hθ (Nat.cast_nonneg k), ?_⟩
  obtain ⟨⟨-, -, cφ, cJ⟩, E, hE, hH⟩ := hX
  change RingAux.Rep (run P k z) (X k).φ (X k).J
  induction k with
  | zero =>
    rw [Nat.cast_zero, h0.2.1, h0.2.2]
    exact ⟨fun a => Int.fract_eq_self.mpr (hz.1 a), rfl⟩
  | succ k ih =>
    have hsub : Icc (k : ℝ) (k + 1) ⊆ Ici 0 := fun t ht => (Nat.cast_nonneg k).trans ht.1
    rw [Nat.cast_succ]
    exact ih.step hU hz hE (fun t ht => hθ (hsub ht)) (fun a => (cφ a).mono hsub) (fun a => (cJ a).mono hsub)
      fun t ht htE => hH t ((Nat.cast_nonneg k).trans_lt ht.1) htE

/-! ## The equations of one pulse, resolved -/

namespace RingAux

/-- The function `x (1 - x)` on `[0,1]`, continued with the period one. -/
def psi (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x)

theorem V_eq (n : ℕ) (p i q j : ℝ) : V n p i q j = min (i * j / (i + j)) ((i + j) * psi (n * (p - q))) := rfl

theorem continuous_psi : Continuous psi := ContinuousOn.comp_fract'' (f := fun x : ℝ => x * (1 - x)) (by fun_prop) (by norm_num)

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := mul_nonneg (Int.fract_nonneg _) (by linarith [Int.fract_lt_one x])

theorem psi_pos_iff {x : ℝ} : 0 < psi x ↔ ∀ z : ℤ, x ≠ z := by
  constructor
  · rintro h z rfl
    simp [psi] at h
  · intro h
    have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => by
      obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0.symm
      exact h z hz.symm
    exact mul_pos h0 (by linarith [Int.fract_lt_one x])

theorem eventually_floor {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) : ∀ᶠ y in 𝓝 x, ⌊y⌋ = ⌊x⌋ := by
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx _).symm
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one x)] with y hy
  exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩

theorem hasDerivAt_psi {x : ℝ} (hx : ∀ z : ℤ, x ≠ z) : HasDerivAt psi (1 - 2 * Int.fract x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y - ⌊x⌋) * (1 - (y - ⌊x⌋))) (1 - 2 * Int.fract x) x := by
    have h := (hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)
    exact (h.mul (h.const_sub 1)).congr_deriv (by simp only [id, Int.fract]; ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_floor hx] with y hy
  simp only [psi, Int.fract, hy]

/-- The arc of a pair depends only on the integer part of `n (p - q)`. -/
theorem arc_eq {n : ℕ} (hn : 0 < n) (p q : ℝ) : ⌊(n : ℝ) * lead p q⌋₊ = (⌊(n : ℝ) * (p - q)⌋ % n).toNat := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) * lead p q := mul_nonneg hn'.le (Int.fract_nonneg _)
  have h1 : (n : ℝ) * lead p q < n := by have := Int.fract_lt_one (p - q); unfold lead; nlinarith
  have h2 : ⌊(n : ℝ) * lead p q⌋ = ⌊(n : ℝ) * (p - q)⌋ - n * ⌊p - q⌋ := by
    rw [show (n : ℝ) * lead p q = n * (p - q) - ((n * ⌊p - q⌋ : ℤ) : ℝ) by unfold lead; rw [Int.fract]; push_cast; ring, Int.floor_sub_intCast]
  have h3 : ⌊(n : ℝ) * lead p q⌋ % (n : ℤ) = ⌊(n : ℝ) * lead p q⌋ :=
    Int.emod_eq_of_lt (Int.floor_nonneg.mpr h0) (Int.floor_lt.mpr (by exact_mod_cast h1))
  rw [← Int.floor_toNat, ← h3, h2, Int.sub_mul_emod_self_left]

/-- The derivative of a multiple of a minimum, if it exists, is that of the smaller function: the difference of the smaller function and the minimum has
a minimum at the point. At a corner this shows that both functions have the same derivative. -/
theorem deriv_min {A B f : ℝ → ℝ} {G a a₁ x : ℝ} (hG : 0 ≤ G) (h : HasDerivAt f a x) (hf : ∀ᶠ v in 𝓝 x, f v = G * min (A v) (B v))
    (hA : HasDerivAt A a₁ x) (hle : A x ≤ B x) : a = G * a₁ := by
  have h1 : HasDerivAt (fun v => G * A v - f v) (G * a₁ - a) x := (hA.const_mul G).sub h
  have h2 : IsLocalMin (fun v => G * A v - f v) x := by
    filter_upwards [hf] with v hv
    rw [hv, hf.self_of_nhds, min_eq_left hle, sub_self, sub_nonneg]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hG
  linarith [h2.hasDerivAt_eq_zero h1]

theorem deriv_min' {A B f : ℝ → ℝ} {G a a₂ x : ℝ} (hG : 0 ≤ G) (h : HasDerivAt f a x) (hf : ∀ᶠ v in 𝓝 x, f v = G * min (A v) (B v))
    (hB : HasDerivAt B a₂ x) (hle : B x ≤ A x) : a = G * a₂ :=
  deriv_min hG h (hf.mono fun v hv => by rw [hv, min_comm]) hB hle

/-- If the smaller one of two functions has the derivative zero at `t`, and both of them in the case of equality, their minimum has the derivative zero. -/
theorem hasDerivAt_min_zero {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (h1 : f t ≤ g t → f' = 0)
    (h2 : g t ≤ f t → g' = 0) : HasDerivAt (fun s => min (f s) (g s)) 0 t := by
  rcases lt_trichotomy (f t) (g t) with h | h | h
  · refine ((h1 h.le) ▸ hf).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt h] with s hs
    exact min_eq_left hs.le
  · rw [h1 h.le] at hf
    rw [h2 h.ge] at hg
    rw [hasDerivAt_iff_isLittleO] at hf hg ⊢
    simp only [smul_zero, sub_zero] at hf hg ⊢
    refine (Asymptotics.isBigO_of_le _ fun s => ?_).trans_isLittleO (hf.norm_left.add hg.norm_left)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (f s - f t)) (abs_nonneg _))]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  · refine ((h2 h.le) ▸ hg).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt h] with s hs
    exact min_eq_right hs.le

/-- **What Hamilton's equations say at an interior point.** Let `s = i + j`, `w = {n (p - q)}` and `G = γ μ(c)`. Either `i j / s` or `s w (1 - w)` is the
smaller one, and the derivatives of phases and actions are those that belong to the smaller one. If both are equal, both alternatives hold. -/
theorem ode_local {n : ℕ} (hn : 0 < n) {μ : ℕ → ℕ} {κ γ : ℝ} (hγ : 0 ≤ γ) {X : ℝ → Pair} {t : ℝ} (hI : Inside n (X t)) (h : PairODE n μ κ γ X t)
    {i j s w G : ℝ} (hi : i = (X t).1.2) (hj : j = (X t).2.2) (hs : s = i + j) (hw : w = Int.fract ((n : ℝ) * ((X t).1.1 - (X t).2.1)))
    (hG : G = γ * μ ⌊(n : ℝ) * lead (X t).1.1 (X t).2.1⌋₊) :
    ∃ p' i' q' j' : ℝ, HasDerivAt (fun r => (X r).1.1) p' t ∧ HasDerivAt (fun r => (X r).1.2) i' t ∧ HasDerivAt (fun r => (X r).2.1) q' t ∧
      HasDerivAt (fun r => (X r).2.2) j' t ∧
      (i * j / s ≤ s * (w * (1 - w)) → p' = κ - G * (j / s) ^ 2 / n ∧ i' = 0 ∧ q' = κ - G * (i / s) ^ 2 / n ∧ j' = 0) ∧
      (s * (w * (1 - w)) ≤ i * j / s → p' = κ - G * (w * (1 - w)) / n ∧ i' = G * (s * (1 - 2 * w)) ∧ q' = κ - G * (w * (1 - w)) / n ∧
        j' = -(G * (s * (1 - 2 * w)))) := by
  obtain ⟨⟨a₁, h1, h1'⟩, ⟨a₂, h2, h2'⟩, ⟨a₃, h3, h3'⟩, ⟨a₄, h4, h4'⟩⟩ := h
  obtain ⟨hi0, hj0, hz⟩ := hI
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set p := (X t).1.1 with hp
  set q := (X t).2.1 with hq
  rw [← hi] at h1 h2 h3 h4 hi0
  rw [← hj] at h1 h2 h3 h4 hj0
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 := hs0.ne'
  -- the energy as a function of each of the four coordinates is a multiple of a minimum of two functions
  have f1 : ∀ v, γ * W n μ p v q j = G * min (v * j / (v + j)) ((v + j) * (w * (1 - w))) := fun v => by
    rw [hG, hw]; simp only [W, V]; ring
  have f3 : ∀ v, γ * W n μ p i q v = G * min (i * v / (i + v)) ((i + v) * (w * (1 - w))) := fun v => by
    rw [hG, hw]; simp only [W, V]; ring
  have f2 : ∀ᶠ v in 𝓝 p, γ * W n μ v i q j = G * min (i * j / s) (s * psi (n * (v - q))) := by
    have hc : ContinuousAt (fun v : ℝ => (n : ℝ) * (v - q)) p := by fun_prop
    filter_upwards [hc.eventually (eventually_floor hz)] with v hv
    rw [hG, hs]; simp only [W, V, psi, arc_eq hn, hv]; ring
  have f4 : ∀ᶠ v in 𝓝 q, γ * W n μ p i v j = G * min (i * j / s) (s * psi (n * (p - v))) := by
    have hc : ContinuousAt (fun v : ℝ => (n : ℝ) * (p - v)) q := by fun_prop
    filter_upwards [hc.eventually (eventually_floor hz)] with v hv
    rw [hG, hs]; simp only [W, V, psi, arc_eq hn, hv]; ring
  -- derivatives of these functions
  have A1 : HasDerivAt (fun v => v * j / (v + j)) ((j / s) ^ 2) i := by
    have h := ((hasDerivAt_id i).mul_const j).div ((hasDerivAt_id i).add_const j) (by simp only [id]; rw [← hs]; exact hs1)
    refine h.congr_deriv ?_
    simp only [id]; rw [← hs]; field_simp; rw [hs]; ring
  have A3 : HasDerivAt (fun v => i * v / (i + v)) ((i / s) ^ 2) j := by
    have h := ((hasDerivAt_id j).const_mul i).div ((hasDerivAt_id j).const_add i) (by simp only [id]; rw [← hs]; exact hs1)
    refine h.congr_deriv ?_
    simp only [id]; rw [← hs]; field_simp; rw [hs]; ring
  have B1 : HasDerivAt (fun v => (v + j) * (w * (1 - w))) (w * (1 - w)) i :=
    (((hasDerivAt_id i).add_const j).mul_const _).congr_deriv (by ring)
  have B3 : HasDerivAt (fun v => (i + v) * (w * (1 - w))) (w * (1 - w)) j :=
    (((hasDerivAt_id j).const_add i).mul_const _).congr_deriv (by ring)
  have B2 : HasDerivAt (fun v => s * psi (n * (v - q))) (s * ((1 - 2 * w) * n)) p := by
    have h := (hasDerivAt_psi hz).comp p (((hasDerivAt_id p).sub_const q).const_mul (n : ℝ))
    exact (h.const_mul s).congr_deriv (by rw [← hw]; ring)
  have B4 : HasDerivAt (fun v => s * psi (n * (p - v))) (-(s * ((1 - 2 * w) * n))) q := by
    have h := (hasDerivAt_psi hz).comp q (((hasDerivAt_id q).const_sub p).const_mul (n : ℝ))
    exact (h.const_mul s).congr_deriv (by rw [← hw]; ring)
  have e1 := Eventually.of_forall (f := 𝓝 i) f1
  have e3 := Eventually.of_forall (f := 𝓝 j) f3
  have ew : psi (n * (p - q)) = w * (1 - w) := by rw [hw]; rfl
  refine ⟨_, _, _, _, h1', h2', h3', h4', fun hle => ⟨?_, ?_, ?_, ?_⟩, fun hle => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [deriv_min hG0 h1 e1 A1 (by rw [← hs]; exact hle)]
  · rw [deriv_min hG0 h2 f2 (hasDerivAt_const _ _) (by rw [ew]; exact hle)]; simp
  · rw [deriv_min hG0 h3 e3 A3 (by rw [← hs]; exact hle)]
  · rw [deriv_min hG0 h4 f4 (hasDerivAt_const _ _) (by rw [ew]; exact hle)]; simp
  · rw [deriv_min' hG0 h1 e1 B1 (by rw [← hs]; exact hle)]
  · rw [deriv_min' hG0 h2 f2 B2 (by rw [ew]; exact hle)]; field_simp
  · rw [deriv_min' hG0 h3 e3 B3 (by rw [← hs]; exact hle)]
  · rw [deriv_min' hG0 h4 f4 B4 (by rw [ew]; exact hle)]; field_simp

/-! ## Conservation laws of a pulse -/

theorem isOpen_inside (n : ℕ) : IsOpen {x : Pair | Inside n x} := by
  have e : {x : Pair | Inside n x} = {x | 0 < x.1.2} ∩ ({x | 0 < x.2.2} ∩ {x | 0 < psi (n * (x.1.1 - x.2.1))}) := by
    ext x; simp only [Inside, psi_pos_iff, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  have hc : Continuous fun x : Pair => psi (n * (x.1.1 - x.2.1)) := continuous_psi.comp (by fun_prop)
  exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const hc))

/-- If the total action is positive, the interior points are those with `V > 0`. -/
theorem inside_iff {n : ℕ} {x : Pair} (hs : 0 < x.1.2 + x.2.2) : Inside n x ↔ 0 < V n x.1.1 x.1.2 x.2.1 x.2.2 := by
  rw [V_eq, lt_min_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by positivity, mul_pos hs (psi_pos_iff.mpr h3)⟩
  · rintro ⟨h1, h2⟩
    have h3 : 0 < x.1.2 * x.2.2 := (div_pos_iff_of_pos_right hs).mp h1
    have h4 : 0 < x.1.2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h (show x.2.2 ≤ 0 by by_contra h'; push Not at h'; nlinarith)]
    exact ⟨h4, (pos_iff_pos_of_mul_pos h3).mp h4, psi_pos_iff.mp ((pos_iff_pos_of_mul_pos h2).mp hs)⟩

/-- A continuous function without integer values has a constant integer part. -/
theorem floor_const {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Icc a b, ∀ z : ℤ, f t ≠ z) {t : ℝ} (ht : t ∈ Icc a b) :
    ⌊f t⌋ = ⌊f a⌋ := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ¬ ⌊f x⌋ < ⌊f y⌋ := fun x hx y hy hlt => by
    have h1 : f x < ⌊f y⌋ := (Int.lt_floor_add_one _).trans_le (by exact_mod_cast hlt)
    obtain ⟨r, hr, hr'⟩ := isPreconnected_Icc.intermediate_value hx hy hc ⟨h1.le, Int.floor_le _⟩
    exact h r hr _ hr'
  exact le_antisymm (not_lt.mp (key a ha t ht)) (not_lt.mp (key t ht a ha))

section conserve
variable {n : ℕ} {μ : ℕ → ℕ} {κ : ℝ} {γ : ℝ → ℝ} {X : ℝ → Pair} {E : Set ℝ} {a b : ℝ}

/-- At interior points the total action and `V` have the derivative zero. -/
theorem deriv_conserved (hn : 0 < n) {t : ℝ} (hγ : 0 ≤ γ t) (hI : Inside n (X t)) (h : PairODE n μ κ (γ t) X t) :
    HasDerivAt (fun r => (X r).1.2 + (X r).2.2) 0 t ∧ HasDerivAt (fun r => V n (X r).1.1 (X r).1.2 (X r).2.1 (X r).2.2) 0 t := by
  obtain ⟨p', i', q', j', hp, hi, hq, hj, h1, h2⟩ := ode_local hn hγ hI h rfl rfl rfl rfl rfl
  have hs : 0 < (X t).1.2 + (X t).2.2 := add_pos hI.1 hI.2.1
  have hsum : i' + j' = 0 := by
    rcases le_total ((X t).1.2 * (X t).2.2 / ((X t).1.2 + (X t).2.2)) (((X t).1.2 + (X t).2.2) * (Int.fract ((n : ℝ) * ((X t).1.1 - (X t).2.1)) *
      (1 - Int.fract ((n : ℝ) * ((X t).1.1 - (X t).2.1))))) with h | h
    · obtain ⟨-, e1, -, e2⟩ := h1 h; rw [e1, e2, add_zero]
    · obtain ⟨-, e1, -, e2⟩ := h2 h; rw [e1, e2, add_neg_cancel]
  refine ⟨(hi.add hj).congr_deriv hsum, ?_⟩
  have hA : HasDerivAt (fun r => (X r).1.2 * (X r).2.2 / ((X r).1.2 + (X r).2.2)) _ t := (hi.mul hj).div (hi.add hj) hs.ne'
  have hr : HasDerivAt (fun r => (n : ℝ) * ((X r).1.1 - (X r).2.1)) (n * (p' - q')) t := (hp.sub hq).const_mul _
  have hψ : HasDerivAt (fun r => psi (n * ((X r).1.1 - (X r).2.1))) _ t := HasDerivAt.comp (h₂ := psi) t (hasDerivAt_psi hI.2.2) hr
  have hB : HasDerivAt (fun r => ((X r).1.2 + (X r).2.2) * psi (n * ((X r).1.1 - (X r).2.1))) _ t := (hi.add hj).mul hψ
  refine hasDerivAt_min_zero hA hB (fun hle => ?_) (fun hle => ?_)
  · obtain ⟨-, e1, -, e2⟩ := h1 hle
    simp [e1, e2]
  · obtain ⟨e1, -, e2, -⟩ := h2 hle
    simp only [hsum, e1, e2, sub_self, mul_zero, zero_mul, add_zero]

/-- As long as a pair is inside of an arc, the total action and `V` are constant, also at the end of the time interval. -/
theorem conserved_of_inside (hn : 0 < n) (hab : a ≤ b) (hγ : ∀ t, 0 ≤ γ t) (hc : ContinuousOn X (Icc a b)) (hE : E.Countable)
    (hd : ∀ t ∈ Ioo a b, t ∉ E → PairODE n μ κ (γ t) X t) (hI : ∀ t ∈ Ico a b, Inside n (X t)) (ha : Inside n (X a)) :
    (X b).1.2 + (X b).2.2 = (X a).1.2 + (X a).2.2 ∧ V n (X b).1.1 (X b).1.2 (X b).2.1 (X b).2.2 = V n (X a).1.1 (X a).1.2 (X a).2.1 (X a).2.2 := by
  have hs0 : 0 < (X a).1.2 + (X a).2.2 := add_pos ha.1 ha.2.1
  have hs : (X b).1.2 + (X b).2.2 = (X a).1.2 + (X a).2.2 :=
    const_of_deriv (f := fun t => (X t).1.2 + (X t).2.2) hab hE (hc.fst.snd.add hc.snd.snd) fun t ht htE =>
      (deriv_conserved hn (hγ t) (hI t ⟨ht.1.le, ht.2⟩) (hd t ht htE)).1
  refine ⟨hs, const_of_deriv (f := fun t => V n (X t).1.1 (X t).1.2 (X t).2.1 (X t).2.2) hab hE ?_ fun t ht htE =>
      (deriv_conserved hn (hγ t) (hI t ⟨ht.1.le, ht.2⟩) (hd t ht htE)).2⟩
  simp only [V_eq]
  refine ContinuousOn.inf ((hc.fst.snd.mul hc.snd.snd).div (hc.fst.snd.add hc.snd.snd) fun t ht => ?_)
    ((hc.fst.snd.add hc.snd.snd).mul (continuous_psi.comp_continuousOn (continuousOn_const.mul (hc.fst.fst.sub hc.snd.fst))))
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h, hs]; exact hs0.ne'
  · exact (add_pos (hI t ⟨ht.1, h⟩).1 (hI t ⟨ht.1, h⟩).2.1).ne'

/-- **Conservation laws of a pulse.** A pair never leaves its arc, and the total action, the arc and `V` are constant. -/
theorem conserved (hn : 0 < n) (hγ : ∀ t, 0 ≤ γ t) (hc : ContinuousOn X (Icc a b)) (hE : E.Countable)
    (hd : ∀ t ∈ Ioo a b, t ∉ E → PairODE n μ κ (γ t) X t) (ha : Inside n (X a)) {t : ℝ} (ht : t ∈ Icc a b) :
    Inside n (X t) ∧ (X t).1.2 + (X t).2.2 = (X a).1.2 + (X a).2.2 ∧ ⌊(n : ℝ) * ((X t).1.1 - (X t).2.1)⌋ = ⌊(n : ℝ) * ((X a).1.1 - (X a).2.1)⌋ ∧
      V n (X t).1.1 (X t).1.2 (X t).2.1 (X t).2.2 = V n (X a).1.1 (X a).1.2 (X a).2.1 (X a).2.2 := by
  have hs0 : 0 < (X a).1.2 + (X a).2.2 := add_pos ha.1 ha.2.1
  -- the first time `T` at which the pair is not inside of an arc would contradict the conservation of `V` on `[a, T]`
  have hI : ∀ t ∈ Icc a b, Inside n (X t) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hr'⟩ := hcon
    have hcl : IsClosed (Icc a b ∩ X ⁻¹' {x | Inside n x}ᶜ) := hc.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_inside n).isClosed_compl
    obtain ⟨T, ⟨hT, hT'⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isLeast ⟨r, hr, hr'⟩
    have hbelow : ∀ s ∈ Ico a T, Inside n (X s) := fun s hs => by
      by_contra h
      exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hT.2⟩, h⟩) (not_le.mpr hs.2)
    obtain ⟨e1, e2⟩ := conserved_of_inside hn hT.1 hγ (hc.mono (Icc_subset_Icc le_rfl hT.2)) hE
      (fun s hs hsE => hd s ⟨hs.1, hs.2.trans_le hT.2⟩ hsE) hbelow ha
    apply hT'
    change Inside n (X T)
    rw [inside_iff (by rw [e1]; exact hs0), e2]
    exact (inside_iff hs0).mp ha
  obtain ⟨e1, e2⟩ := conserved_of_inside hn ht.1 hγ (hc.mono (Icc_subset_Icc le_rfl ht.2)) hE
    (fun s hs hsE => hd s ⟨hs.1, hs.2.trans_le ht.2⟩ hsE) (fun s hs => hI s ⟨hs.1, hs.2.le.trans ht.2⟩) ha
  exact ⟨hI t ht, e1, floor_const (f := fun t => (n : ℝ) * ((X t).1.1 - (X t).2.1)) (continuousOn_const.mul (hc.fst.fst.sub hc.snd.fst))
    (fun s hs => (hI s hs).2.2) ht, e2⟩

end conserve

/-! ## The end of a pulse

In the coordinates `A = u - 1/2`, `B = w - 1/2` the motion runs along a square `max |A| |B| = ρ`. On this square the numbers `sin (π (A - B)/(4ρ))` and
`sin (π (A + B)/(4ρ))` are cosine and sine of an angle that grows by `π/2` for every side of the square. So they solve a linear equation, in which the
corners of the square do not matter. -/

/-- The quarter turn in the coordinates `A = u - 1/2`, `B = w - 1/2`. -/
def turn (y : ℝ × ℝ) : ℝ × ℝ := (-y.2, y.1)

/-- `M` quarter turns in the coordinates `A`, `B`. The phase follows from the fact that `n q + B (A + 1)/2` decreases by `1/4` with every quarter turn. -/
theorem quarter_iterate {n : ℕ} (hn : 0 < n) (c : ℤ) {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : r < 1 / 2) (M : ℕ) (q : ℝ) {y : ℝ × ℝ}
    (h1 : |y.1| ≤ r) (h2 : |y.2| ≤ r) :
    |(turn^[M] y).1| ≤ r ∧ |(turn^[M] y).2| ≤ r ∧ (quarter n)^[M] (point n q c (1 / 2 + y.2) (1 / 2 + y.1) s) =
      point n (q + (y.2 * (y.1 + 1) / 2 - (turn^[M] y).2 * ((turn^[M] y).1 + 1) / 2 - M / 4) / n) c (1 / 2 + (turn^[M] y).2) (1 / 2 + (turn^[M] y).1) s := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  induction M with
  | zero => refine ⟨h1, h2, ?_⟩; simp
  | succ M ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hw : 1 / 2 + (turn^[M] y).2 ∈ Ioo (0 : ℝ) 1 := by
      have := abs_le.mp i2; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', i3, quarter_point hn c hs hw]
    simp only [turn, abs_neg]
    refine ⟨i2, i1, ?_⟩
    congr 1
    · push_cast; field_simp; ring
    · ring

/-- An identity between the two sines on the side `|A| = ρ` of the square. -/
theorem side {A B ρ : ℝ} (hρ : 0 < ρ) (h : A ^ 2 = ρ ^ 2) :
    Real.cos (Real.pi / (4 * ρ) * (A - B)) * (A / ρ) = Real.sin (Real.pi / (4 * ρ) * (A + B)) := by
  have h0 := hρ.ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
  · rw [div_self h0, mul_one, ← Real.sin_pi_div_two_sub]
    congr 1; field_simp; ring
  · rw [show Real.pi / (4 * ρ) * (-ρ - B) = -(Real.pi / (4 * ρ) * (ρ + B)) by ring, Real.cos_neg,
      show Real.pi / (4 * ρ) * (-ρ + B) = -(Real.pi / (4 * ρ) * (ρ - B)) by ring, Real.sin_neg, neg_div, div_self h0, mul_neg, mul_one, neg_inj,
      ← Real.sin_pi_div_two_sub]
    congr 1; field_simp; ring

/-- `M` quarter turns in terms of the two sines. -/
theorem sin_turn (k : ℝ) (M : ℕ) (y : ℝ × ℝ) :
    Real.sin (k * ((turn^[M] y).1 - (turn^[M] y).2)) =
      Real.sin (k * (y.1 - y.2)) * Real.cos (Real.pi / 2 * M) - Real.sin (k * (y.1 + y.2)) * Real.sin (Real.pi / 2 * M) ∧
    Real.sin (k * ((turn^[M] y).1 + (turn^[M] y).2)) =
      Real.sin (k * (y.1 - y.2)) * Real.sin (Real.pi / 2 * M) + Real.sin (k * (y.1 + y.2)) * Real.cos (Real.pi / 2 * M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : Real.pi / 2 * ((M + 1 : ℕ) : ℝ) = Real.pi / 2 * M + Real.pi / 2 := by push_cast; ring
    rw [Function.iterate_succ_apply', e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    obtain ⟨i1, i2⟩ := ih
    simp only [turn]
    constructor
    · rw [show k * (-(turn^[M] y).2 - (turn^[M] y).1) = -(k * ((turn^[M] y).1 + (turn^[M] y).2)) by ring, Real.sin_neg, i2]; ring
    · rw [show k * (-(turn^[M] y).2 + (turn^[M] y).1) = k * ((turn^[M] y).1 - (turn^[M] y).2) by ring, i1]; ring

/-- **The motion along the square.** Outside a countable set either `|A| = ρ`, `A` is constant and `B` moves with the speed `2 γ M A`, or `|B| = ρ`, `B` is
constant and `A` moves with the speed `-2 γ M B`. If the integral of `γ` is one, the result is `M` quarter turns. -/
theorem square_motion {A B γ : ℝ → ℝ} {ρ a b : ℝ} {M : ℕ} {E : Set ℝ} (hab : a ≤ b) (hρ : 0 ≤ ρ) (hE : E.Countable) (hγ : Continuous γ)
    (h1 : ∫ t in a..b, γ t = 1) (cA : ContinuousOn A (Icc a b)) (cB : ContinuousOn B (Icc a b))
    (hle : ∀ t ∈ Icc a b, |A t| ≤ ρ ∧ |B t| ≤ ρ)
    (hd : ∀ t ∈ Ioo a b, t ∉ E → (A t ^ 2 = ρ ^ 2 ∧ HasDerivAt A 0 t ∧ HasDerivAt B (2 * (γ t * M) * A t) t) ∨
      (B t ^ 2 = ρ ^ 2 ∧ HasDerivAt A (-(2 * (γ t * M) * B t)) t ∧ HasDerivAt B 0 t)) :
    (A b, B b) = turn^[M] (A a, B a) := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hturn : ∀ m : ℕ, |(turn^[m] (A a, B a)).1| ≤ ρ ∧ |(turn^[m] (A a, B a)).2| ≤ ρ := by
    intro m
    induction m with
    | zero => exact hle a ⟨le_rfl, hab⟩
    | succ m ih => rw [Function.iterate_succ_apply']; simp only [turn, abs_neg]; exact ih.symm
  rcases hρ.eq_or_lt with rfl | hρ
  · -- the centre of the square is at rest
    have e1 := hle b hb
    have e2 := hturn M
    simp only [abs_nonpos_iff] at e1 e2
    exact Prod.ext (by rw [e1.1, e2.1]) (by rw [e1.2, e2.2])
  set k := Real.pi / (4 * ρ) with hk
  have hk0 : 0 < k := by positivity
  have hk1 : k * (2 * ρ) = Real.pi / 2 := by rw [hk]; field_simp; ring
  have hk2 : k * 2 = Real.pi / 2 / ρ := by rw [hk]; field_simp; ring
  -- the two sines solve a linear equation
  have hz : ∀ t ∈ Ioo a b, t ∉ E →
      HasDerivAt (fun t => Real.sin (k * (A t - B t))) (-(Real.pi / 2 * (γ t * M)) * Real.sin (k * (A t + B t))) t ∧
      HasDerivAt (fun t => Real.sin (k * (A t + B t))) (Real.pi / 2 * (γ t * M) * Real.sin (k * (A t - B t))) t := by
    intro t ht htE
    rcases hd t ht htE with ⟨hs, dA, dB⟩ | ⟨hs, dA, dB⟩
    · have s1 := side (B := B t) hρ hs
      have s2 := side (B := -B t) hρ hs
      rw [← hk] at s1 s2
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at s2
      refine ⟨((dA.sub dB).const_mul k).sin.congr_deriv ?_, ((dA.add dB).const_mul k).sin.congr_deriv ?_⟩
      · rw [← s1]
        linear_combination (-(Real.cos (k * (A t - B t)) * (γ t * M) * A t)) * hk2
      · rw [← s2]
        linear_combination ((Real.cos (k * (A t + B t)) * (γ t * M) * A t)) * hk2
    · have s1 := side (B := A t) hρ hs
      have s2 := side (B := -A t) hρ hs
      rw [← hk] at s1 s2
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at s2
      refine ⟨((dA.sub dB).const_mul k).sin.congr_deriv ?_, ((dA.add dB).const_mul k).sin.congr_deriv ?_⟩
      · rw [Pi.sub_apply, add_comm (A t), ← s1, ← Real.cos_neg, show -(k * (A t - B t)) = k * (B t - A t) by ring]
        linear_combination (-(Real.cos (k * (B t - A t)) * (γ t * M) * B t)) * hk2
      · rw [Pi.add_apply, show k * (A t - B t) = -(k * (B t - A t)) by ring, Real.sin_neg, ← s2, add_comm (A t)]
        linear_combination (-(Real.cos (k * (B t + A t)) * (γ t * M) * B t)) * hk2
  -- so they rotate with the angle `π/2 M τ`, where `τ` is the integral of `γ`
  set τ : ℝ → ℝ := fun t => ∫ r in a..t, γ r with hτ
  have hτd : ∀ t, HasDerivAt τ (γ t) t := fun t => intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable _ _)
    hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt
  have cτ : Continuous τ := continuous_iff_continuousAt.mpr fun t => (hτd t).continuousAt
  have cz1 : ContinuousOn (fun t => Real.sin (k * (A t - B t))) (Icc a b) := Real.continuous_sin.comp_continuousOn (continuousOn_const.mul (cA.sub cB))
  have cz2 : ContinuousOn (fun t => Real.sin (k * (A t + B t))) (Icc a b) := Real.continuous_sin.comp_continuousOn (continuousOn_const.mul (cA.add cB))
  have hC : ∀ t, HasDerivAt (fun t => Real.cos (Real.pi / 2 * M * τ t)) (-Real.sin (Real.pi / 2 * M * τ t) * (Real.pi / 2 * M * γ t)) t := fun t =>
    ((hτd t).const_mul (Real.pi / 2 * M)).cos
  have hS : ∀ t, HasDerivAt (fun t => Real.sin (Real.pi / 2 * M * τ t)) (Real.cos (Real.pi / 2 * M * τ t) * (Real.pi / 2 * M * γ t)) t := fun t =>
    ((hτd t).const_mul (Real.pi / 2 * M)).sin
  have cC : Continuous fun t => Real.cos (Real.pi / 2 * M * τ t) := by fun_prop
  have cS : Continuous fun t => Real.sin (Real.pi / 2 * M * τ t) := by fun_prop
  have r1 := const_of_deriv (f := fun t => Real.sin (k * (A t - B t)) * Real.cos (Real.pi / 2 * M * τ t) +
    Real.sin (k * (A t + B t)) * Real.sin (Real.pi / 2 * M * τ t)) hab hE ((cz1.mul cC.continuousOn).add (cz2.mul cS.continuousOn))
    fun t ht htE => (((hz t ht htE).1.mul (hC t)).add ((hz t ht htE).2.mul (hS t))).congr_deriv (by ring)
  have r2 := const_of_deriv (f := fun t => Real.sin (k * (A t + B t)) * Real.cos (Real.pi / 2 * M * τ t) -
    Real.sin (k * (A t - B t)) * Real.sin (Real.pi / 2 * M * τ t)) hab hE ((cz2.mul cC.continuousOn).sub (cz1.mul cS.continuousOn))
    fun t ht htE => (((hz t ht htE).2.mul (hC t)).sub ((hz t ht htE).1.mul (hS t))).congr_deriv (by ring)
  have τa : τ a = 0 := intervalIntegral.integral_same
  have τb : τ b = 1 := h1
  simp only [τa, τb, mul_zero, mul_one, Real.cos_zero, Real.sin_zero, add_zero, sub_zero] at r1 r2
  -- the same rotation by the angle `π/2 M` belongs to `M` quarter turns
  obtain ⟨t1, t2⟩ := sin_turn k M (A a, B a)
  dsimp only at t1 t2
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / 2 * M)
  have e1 : Real.sin (k * (A b - B b)) = Real.sin (k * ((turn^[M] (A a, B a)).1 - (turn^[M] (A a, B a)).2)) := by
    rw [t1, ← r1, ← r2]; linear_combination (-Real.sin (k * (A b - B b))) * hcs
  have e2 : Real.sin (k * (A b + B b)) = Real.sin (k * ((turn^[M] (A a, B a)).1 + (turn^[M] (A a, B a)).2)) := by
    rw [t2, ← r1, ← r2]; linear_combination (-Real.sin (k * (A b + B b))) * hcs
  -- the sine is injective on `[-π/2, π/2]`
  have hinj : ∀ x y : ℝ, |x| ≤ 2 * ρ → |y| ≤ 2 * ρ → Real.sin (k * x) = Real.sin (k * y) → x = y := by
    intro x y hx hy h
    have hmem : ∀ x : ℝ, |x| ≤ 2 * ρ → k * x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun x hx => by
      have := abs_le.mp hx
      rw [← hk1]
      exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
    exact mul_left_cancel₀ hk0.ne' (Real.injOn_sin (hmem x hx) (hmem y hy) h)
  have hsum : ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → |x - y| ≤ 2 * ρ ∧ |x + y| ≤ 2 * ρ := fun x y hx hy =>
    ⟨(abs_sub _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith)⟩
  obtain ⟨l1, l2⟩ := hsum _ _ (hle b hb).1 (hle b hb).2
  obtain ⟨l3, l4⟩ := hsum _ _ (hturn M).1 (hturn M).2
  have g1 := hinj _ _ l1 l3 e1
  have g2 := hinj _ _ l2 l4 e2
  exact Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)

/-- **`PulseUnique`.** It is proved here again because the existence of a motion of the ring depends on it, see the head of this file. -/
theorem pulse_end : PulseUnique := by
  intro n μ κ t₀ t₁ γ X E hn hμ h01 hγ hγ0 hint hc hE hd hI
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcons := fun t (ht : t ∈ Icc t₀ t₁) => conserved hn hγ0 hc hE hd hI ht
  have h0 : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, h01⟩
  have h1 : t₁ ∈ Icc t₀ t₁ := ⟨h01, le_rfl⟩
  have hs : 0 < (X t₀).1.2 + (X t₀).2.2 := add_pos hI.1 hI.2.1
  have hV : 0 < V n (X t₀).1.1 (X t₀).1.2 (X t₀).2.1 (X t₀).2.2 := (inside_iff hs).mp hI
  refine ⟨?_, (hcons t₁ h1).1⟩
  -- the constants: number `M` of quarter turns, arc `m`, energy `V₀`, total action `s`
  set M := μ ⌊(n : ℝ) * lead (X t₀).1.1 (X t₀).2.1⌋₊ with hM
  have harc : ∀ t ∈ Icc t₀ t₁, μ ⌊(n : ℝ) * lead (X t).1.1 (X t).2.1⌋₊ = M := fun t ht => by
    rw [hM, arc_eq hn, arc_eq hn, (hcons t ht).2.2.1]
  set m := ⌊(n : ℝ) * ((X t₀).1.1 - (X t₀).2.1)⌋ with hm
  set V₀ := V n (X t₀).1.1 (X t₀).1.2 (X t₀).2.1 (X t₀).2.2 with hV₀
  set s := (X t₀).1.2 + (X t₀).2.2 with hsdef
  have hs' := hs.ne'
  -- coordinates with the origin in the centre of the square
  set A : ℝ → ℝ := fun t => (X t).1.2 / s - 1 / 2 with hA
  set B : ℝ → ℝ := fun t => (n : ℝ) * ((X t).1.1 - (X t).2.1) - m - 1 / 2 with hB
  have eu : ∀ t, (X t).1.2 / s = 1 / 2 + A t := fun t => by simp only [hA]; ring
  have ev : ∀ t ∈ Icc t₀ t₁, (X t).2.2 / s = 1 / 2 - A t := fun t ht => by
    simp only [hA]; rw [← (hcons t ht).2.1]
    have : (X t).1.2 + (X t).2.2 ≠ 0 := by rw [(hcons t ht).2.1]; exact hs'
    field_simp; ring
  have ew : ∀ t ∈ Icc t₀ t₁, Int.fract ((n : ℝ) * ((X t).1.1 - (X t).2.1)) = 1 / 2 + B t := fun t ht => by
    rw [Int.fract, (hcons t ht).2.2.1]; simp only [hB]; ring
  have eA : ∀ t ∈ Icc t₀ t₁, (X t).1.2 * (X t).2.2 / s = s * (1 / 4 - A t ^ 2) := fun t ht => by
    rw [show (X t).1.2 * (X t).2.2 / s = s * ((X t).1.2 / s * ((X t).2.2 / s)) by field_simp, eu, ev t ht]; ring
  have hmin : ∀ t ∈ Icc t₀ t₁, min (s * (1 / 4 - A t ^ 2)) (s * (1 / 4 - B t ^ 2)) = V₀ := fun t ht => by
    rw [← (hcons t ht).2.2.2, V, (hcons t ht).2.1, ew t ht, eA t ht]
    congr 1; ring
  -- half the side of the square
  set ρ := √(1 / 4 - V₀ / s) with hρ
  have hle : ∀ t ∈ Icc t₀ t₁, A t ^ 2 ≤ 1 / 4 - V₀ / s ∧ B t ^ 2 ≤ 1 / 4 - V₀ / s := fun t ht => by
    have h2 := hmin t ht
    have h3 : V₀ ≤ s * (1 / 4 - A t ^ 2) := h2 ▸ min_le_left _ _
    have h4 : V₀ ≤ s * (1 / 4 - B t ^ 2) := h2 ▸ min_le_right _ _
    rw [le_sub_comm, le_sub_comm (a := B t ^ 2), div_le_iff₀ hs, div_le_iff₀ hs]
    exact ⟨by linarith, by linarith⟩
  have hρ2 : ρ ^ 2 = 1 / 4 - V₀ / s := Real.sq_sqrt ((sq_nonneg (A t₀)).trans (hle t₀ h0).1)
  have hρlt : ρ < 1 / 2 := by
    rw [hρ, Real.sqrt_lt' (by norm_num)]
    have : 0 < V₀ / s := div_pos hV hs
    linarith
  -- the equations of motion
  have hode : ∀ t ∈ Ioo t₀ t₁, t ∉ E →
      ((A t ^ 2 = ρ ^ 2 ∧ HasDerivAt A 0 t ∧ HasDerivAt B (2 * (γ t * M) * A t) t) ∨
        (B t ^ 2 = ρ ^ 2 ∧ HasDerivAt A (-(2 * (γ t * M) * B t)) t ∧ HasDerivAt B 0 t)) ∧
      HasDerivAt (fun t => (n : ℝ) * ((X t).2.1 - κ * t) + B t * (A t + 1) / 2) (0 + -(M / 4 : ℝ) * γ t) t := by
    intro t ht htE
    have ht' : t ∈ Icc t₀ t₁ := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨p', i', q', j', dp, di, dq, dj, k1, k2⟩ := ode_local hn (hγ0 t) (hcons t ht').1 (hd t ht htE) rfl rfl (hcons t ht').2.1.symm rfl rfl
    have e0 : s * ((1 / 2 + B t) * (1 - (1 / 2 + B t))) = s * (1 / 4 - B t ^ 2) := by ring
    rw [harc t ht', ew t ht', ev t ht', eu, eA t ht', e0] at k1
    rw [harc t ht', ew t ht', eA t ht', e0] at k2
    have dA : HasDerivAt A (i' / s) t := (di.div_const s).sub_const _
    have dB : HasDerivAt B (n * (p' - q')) t := (((dp.sub dq).const_mul (n : ℝ)).sub_const _).sub_const _
    have dQ : HasDerivAt (fun t => (n : ℝ) * ((X t).2.1 - κ * t) + B t * (A t + 1) / 2)
        (n * (q' - κ) + (n * (p' - q') * (A t + 1) + B t * (i' / s)) / 2) t :=
      (((dq.sub ((hasDerivAt_id t).const_mul κ)).const_mul (n : ℝ)).add ((dB.mul (dA.add_const 1)).div_const 2)).congr_deriv (by ring)
    have hV2 := hmin t ht'
    rcases le_total (s * (1 / 4 - A t ^ 2)) (s * (1 / 4 - B t ^ 2)) with h | h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := k1 h
      rw [min_eq_left h] at hV2
      refine ⟨Or.inl ⟨?_, dA.congr_deriv (by simp), dB.congr_deriv ?_⟩, dQ.congr_deriv ?_⟩
      · rw [hρ2, ← hV2]; field_simp; ring
      · field_simp; ring
      · field_simp; ring
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := k2 h
      rw [min_eq_right h] at hV2
      refine ⟨Or.inr ⟨?_, dA.congr_deriv ?_, dB.congr_deriv (by ring)⟩, dQ.congr_deriv ?_⟩
      · rw [hρ2, ← hV2]; field_simp; ring
      · field_simp; ring
      · field_simp; ring
  have cA : ContinuousOn A (Icc t₀ t₁) := (hc.fst.snd.div_const s).sub continuousOn_const
  have cB : ContinuousOn B (Icc t₀ t₁) := ((continuousOn_const.mul (hc.fst.fst.sub hc.snd.fst)).sub continuousOn_const).sub continuousOn_const
  -- place on the square and phase at the end
  have hsq := square_motion (M := M) h01 (Real.sqrt_nonneg _) hE hγ hint cA cB
    (fun t ht => ⟨Real.abs_le_sqrt (hle t ht).1, Real.abs_le_sqrt (hle t ht).2⟩) fun t ht htE => (hode t ht htE).1
  have hq := increment (f := fun t => (n : ℝ) * ((X t).2.1 - κ * t) + B t * (A t + 1) / 2) h01 hE
    ((continuousOn_const.mul (hc.snd.fst.sub (continuousOn_const.mul continuousOn_id))).add ((cB.mul (cA.add continuousOn_const)).div_const 2)) hγ
    fun t ht htE => (hode t ht htE).2
  rw [hint] at hq
  have hx : ∀ t ∈ Icc t₀ t₁, X t = point n (X t).2.1 m (1 / 2 + B t) (1 / 2 + A t) s := fun t ht => by
    have h2 := point_eq hn (x := X t) (by rw [(hcons t ht).2.1]; exact hs)
    rwa [(hcons t ht).2.1, (hcons t ht).2.2.1, ew t ht, eu] at h2
  have h2 := (quarter_iterate hn m hs hρlt M (X t₀).2.1 (y := (A t₀, B t₀)) (Real.abs_le_sqrt (hle t₀ h0).1) (Real.abs_le_sqrt (hle t₀ h0).2)).2.2
  rw [← hsq] at h2
  dsimp only at h2
  rw [← hx t₀ h0] at h2
  have hrot : ∀ q c w u s a, (point n q c w u s).rotate a = point n (q + a) c w u s := fun q c w u s a => by
    simp only [point, Pair.rotate]
    exact Prod.ext (Prod.ext (by dsimp only; ring) rfl) rfl
  rw [h2, hrot, hx t₁ h1]
  congr 1
  field_simp
  linarith

/-! ## Existence of a motion -/

section existence
variable {ℓ : ℕ}

/-- The state of the ring whose pairs of slot `k` are `y`. -/
def assemble (k : ℕ) (y : ZMod ℓ → Pair) : State ℓ :=
  (fun a => if isFirst k a then (y (pairOf k a)).1.1 else (y (pairOf k a)).2.1, fun a => if isFirst k a then (y (pairOf k a)).1.2 else (y (pairOf k a)).2.2)

theorem pr_assemble (k : ℕ) (y : ZMod ℓ → Pair) (x : ZMod ℓ) : pr k x (assemble k y).1 (assemble k y).2 = y x := by simp [pr, assemble]

theorem assemble_pr (k : ℕ) (z : State ℓ) : assemble k (fun x => pr k x z.1 z.2) = z := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> simp only [assemble, pr] <;> split_ifs with h
  · exact congrArg _ (show a = first k (pairOf k a) from h).symm
  · exact congrArg _ (eq_second_of_not_isFirst k h).symm
  · exact congrArg _ (show a = first k (pairOf k a) from h).symm
  · exact congrArg _ (eq_second_of_not_isFirst k h).symm

/-- Whether Hamilton's equations hold at time `t` depends only on the curve near `t`. -/
theorem hamiltonAt_congr {K : Full ℓ → ℝ} {X X' : ℝ → Full ℓ} {t : ℝ} (h : HamiltonAt K X t) (e : X' =ᶠ[𝓝 t] X) : HamiltonAt K X' t := by
  unfold HamiltonAt at h ⊢
  rw [e.self_of_nhds]
  obtain ⟨⟨a, h1, h2⟩, ⟨b, h3, h4⟩, h5⟩ := h
  refine ⟨⟨a, h1, h2.congr_of_eventuallyEq (e.fun_comp Full.θ)⟩, ⟨b, h3, h4.congr_of_eventuallyEq (e.fun_comp Full.I)⟩, fun c => ?_⟩
  obtain ⟨⟨a, h1, h2⟩, ⟨b, h3, h4⟩⟩ := h5 c
  exact ⟨⟨a, h1, h2.congr_of_eventuallyEq (e.fun_comp fun s => s.φ c)⟩, ⟨b, h3, h4.congr_of_eventuallyEq (e.fun_comp fun s => s.J c)⟩⟩

variable [NeZero ℓ]

/-- The curve of crystal and clock that belongs to a curve `Z` of the crystal. The angle of the clock is the time. Its action follows from the conservation of
`H`, because the energy `ω ∑ J` of the atoms is constant. -/
def withClock (P : Params) (g : Pulses) (I₀ : ℝ) (Z : ℝ → State ℓ) (t : ℝ) : Full ℓ := ⟨t, I₀ + energy P g t (Z t).1 (Z t).2, (Z t).1, (Z t).2⟩

/-- `Z` is a motion of the crystal on `[a, b]`. -/
def Sol (P : Params) (g : Pulses) (I₀ : ℝ) (Z : ℝ → State ℓ) (a b : ℝ) : Prop :=
  ContinuousOn Z (Icc a b) ∧ ContinuousOn (fun t => energy P g t (Z t).1 (Z t).2) (Icc a b) ∧
  (0 ≤ P.b → ∀ t ∈ Icc a b, 0 ≤ energy P g t (Z t).1 (Z t).2) ∧
  ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo a b, t ∉ E → HamiltonAt (H P g) (withClock P g I₀ Z) t

/-- There is a motion of the crystal on `[a, b]` from the state `z` to the state `z'`. -/
def Reach (P : Params) (g : Pulses) (I₀ a b : ℝ) (z z' : State ℓ) : Prop := ∃ Z : ℝ → State ℓ, Sol P g I₀ Z a b ∧ Z a = z ∧ Z b = z'

variable {P : Params} {g : Pulses} {I₀ : ℝ}

theorem Sol.congr {Z Z' : ℝ → State ℓ} {a b : ℝ} (h : Sol P g I₀ Z a b) (e : ∀ t ∈ Icc a b, Z' t = Z t) : Sol P g I₀ Z' a b := by
  obtain ⟨h1, h2, h3, E, hE, h4⟩ := h
  refine ⟨h1.congr e, h2.congr fun t ht => by simp only [e t ht], fun hb t ht => by rw [e t ht]; exact h3 hb t ht, E, hE, fun t ht htE => ?_⟩
  refine hamiltonAt_congr (h4 t ht htE) ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  simp only [withClock, e s ⟨hs.1.le, hs.2.le⟩]

/-- Two motions one after the other. -/
theorem Reach.trans {a b c : ℝ} {z z' z'' : State ℓ} (hab : a ≤ b) (hbc : b ≤ c) (h : Reach P g I₀ a b z z') (h' : Reach P g I₀ b c z' z'') :
    Reach P g I₀ a c z z'' := by
  obtain ⟨Z, h1, h2, h3⟩ := h
  obtain ⟨Z', h1', h2', h3'⟩ := h'
  -- the new curve agrees with `Z` on `[a, b]` and with `Z'` on `[b, c]`
  have e2 : ∀ t ∈ Icc b c, (if t ≤ b then Z t else Z' t) = Z' t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · rw [if_pos le_rfl, h3, h2']
    · rw [if_neg (not_le.mpr h)]
  obtain ⟨p1, p2, p3, E, hE, p4⟩ := h1.congr (Z' := fun t => if t ≤ b then Z t else Z' t) fun t ht => if_pos ht.2
  obtain ⟨q1, q2, q3, E', hE', q4⟩ := h1'.congr (Z' := fun t => if t ≤ b then Z t else Z' t) e2
  have hu := Icc_union_Icc_eq_Icc hab hbc
  refine ⟨fun t => if t ≤ b then Z t else Z' t, ⟨?_, ?_, fun hb t ht => ?_, E ∪ E' ∪ {b}, (hE.union hE').union (countable_singleton b), fun t ht htE => ?_⟩,
    (if_pos hab).trans h2, (e2 c ⟨hbc, le_rfl⟩).trans h3'⟩
  · rw [← hu]; exact p1.union_of_isClosed q1 isClosed_Icc isClosed_Icc
  · rw [← hu]; exact p2.union_of_isClosed q2 isClosed_Icc isClosed_Icc
  · rw [← hu] at ht; exact ht.elim (p3 hb t) (q3 hb t)
  · simp only [mem_union, mem_singleton_iff, not_or] at htE
    rcases lt_or_gt_of_ne htE.2 with hlt | hlt
    · exact p4 t ⟨ht.1, hlt⟩ htE.1.1
    · exact q4 t ⟨hlt, ht.2⟩ htE.1.2

/-- Let `[a, b]` be a part of the slot `k+1`. Let the pairs of this slot move by their equations, and let the pair energies change only with the clock and not
with the motion of the atoms (`hfr`). Then crystal and clock move by Hamilton's equations. -/
theorem sol_of_pairs (k : ℕ) {a b : ℝ} (hab : a ≤ b) (ha : (k : ℝ) ≤ a) (hb : b ≤ k + 1) {Y : ZMod ℓ → ℝ → Pair}
    (hc : ∀ x, ContinuousOn (Y x) (Icc a b)) (hpos : ∀ x, ∀ t ∈ Icc a b, 0 < (Y x t).1.2 ∧ 0 < (Y x t).2.2)
    (hfr : ∀ x, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, pe P g (s - k) (Y x s) = pe P g (s - k) (Y x t))
    {E : Set ℝ} (hE : E.Countable) (hd : ∀ x, ∀ t ∈ Ioo a b, t ∉ E → PairAt P.ω (pe P g (t - k)) (Y x) t) :
    Sol P g I₀ (fun t => assemble (k + 1) fun x => Y x t) a b := by
  have hsub : ∀ t ∈ Icc a b, t ∈ Icc (k : ℝ) (k + 1) := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  -- the energy is a differentiable function of the angle of the clock
  have hdiff : ∀ y : Pair, Differentiable ℝ fun θ => pe P g θ y := fun y => by
    have h1 := g.diff₁; have h2 := g.diff₂; have h3 := g.diff₃
    simp only [pe, pairEnergy]
    fun_prop
  have hdE : ∀ z : State ℓ, Differentiable ℝ fun θ => energy P g θ z.1 z.2 := fun z =>
    (Differentiable.fun_sum fun x _ => hdiff _).add (Differentiable.fun_sum fun x _ => (hdiff _).comp (differentiable_id.sub_const 1))
  -- the motion of the atoms does not change the energy, so along the motion it has the derivative with respect to the angle of the clock
  have hfr' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, energy P g s (assemble (k + 1) fun x => Y x s).1 (assemble (k + 1) fun x => Y x s).2 =
      energy P g s (assemble (k + 1) fun x => Y x t).1 (assemble (k + 1) fun x => Y x t).2 := fun s hs t ht => by
    rw [energy_slot P g k (hsub s hs), energy_slot P g k (hsub s hs)]
    simp only [pr_assemble]
    exact Finset.sum_congr rfl fun x _ => hfr x s hs t ht
  refine ⟨?_, ?_, fun hb t ht => ?_, E, hE, fun t ht htE => ?_⟩
  · refine (continuousOn_pi.mpr fun c => ?_).prodMk (continuousOn_pi.mpr fun c => ?_) <;> by_cases h : isFirst (k + 1) c
    · simp only [if_pos h]; exact (hc _).fst.fst
    · simp only [if_neg h]; exact (hc _).snd.fst
    · simp only [if_pos h]; exact (hc _).fst.snd
    · simp only [if_neg h]; exact (hc _).snd.snd
  · exact (hdE _).continuous.continuousOn.congr fun t ht => hfr' t ht a ⟨le_rfl, hab⟩
  · rw [energy_slot P g k (hsub t ht)]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [pr_assemble]
    obtain ⟨h1, h2⟩ := hpos x t ht
    have hV : ∀ n, 0 ≤ V n (Y x t).1.1 (Y x t).1.2 (Y x t).2.1 (Y x t).2.2 := fun n => by
      rw [V_eq]; exact le_min (by positivity) (mul_nonneg (by positivity) (psi_nonneg _))
    have := hV P.N; have := hV 1; have := (g.nonneg (t - k)).1; have := (g.nonneg (t - k)).2.1; have := (g.nonneg (t - k)).2.2
    unfold pe pairEnergy
    positivity
  · have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    set z : State ℓ := assemble (k + 1) fun x => Y x t with hz
    refine ⟨⟨1, ?_, hasDerivAt_id t⟩, ⟨-deriv (fun θ => energy P g θ z.1 z.2) t, ?_, ?_⟩, ?_⟩
    · exact hasDerivAt_eq (((hasDerivAt_id _).add_const (P.ω * ∑ a, z.2 a)).sub_const (energy P g t z.1 z.2)) (fun v => H_eq P g _) rfl
    · exact hasDerivAt_eq ((((hdE z) t).hasDerivAt).const_sub (I₀ + energy P g t z.1 z.2 + P.ω * ∑ a, z.2 a)) (fun v => H_eq P g _) rfl
    · rw [neg_neg]
      refine (((hdE z) t).hasDerivAt.const_add I₀).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp only [withClock]
      rw [hfr' s ⟨hs.1.le, hs.2.le⟩ t ht']
    · refine (atoms_iff P g k (X := withClock P g I₀ fun t => assemble (k + 1) fun x => Y x t) (t := t) (hsub t ht')).mpr fun x => ?_
      simp only [withClock, pr_assemble]
      exact hd x t ht htE

/-- The motion during a pulse of the form of `PulseDefs`. -/
theorem reach_pulse (hE : PulseExists) (k : ℕ) {n : ℕ} {μ : ℕ → ℕ} {γ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : (k : ℝ) ≤ a) (hb : b ≤ k + 1)
    (hn : 0 < n) (hμ : ∀ c, 0 < μ c) (hγ : Continuous γ) (hγ0 : ∀ t, 0 ≤ γ t)
    (hpe : ∀ t ∈ Icc a b, ∀ y : Pair, pe P g (t - k) y = 2 * Real.pi / n * (γ t * W n μ y.1.1 y.1.2 y.2.1 y.2.2))
    {y : ZMod ℓ → Pair} (hy : ∀ x, Inside n (y x)) :
    ∃ y' : ZMod ℓ → Pair, (∀ x, Inside n (y' x)) ∧ Reach P g I₀ a b (assemble (k + 1) y) (assemble (k + 1) y') := by
  choose Y E hc hE h0 hI hd using fun x : ZMod ℓ => hE n μ (P.ω / (2 * Real.pi)) a γ (y x) hn hμ hγ hγ0 (hy x)
  refine ⟨fun x => Y x b, fun x => hI x b, _, sol_of_pairs k hab ha hb (fun x => (hc x).continuousOn) (fun x t _ => ⟨(hI x t).1, (hI x t).2.1⟩)
    (fun x s hs t ht => ?_) (countable_iUnion hE) fun x t ht htE => ?_, by simp only [h0], rfl⟩
  · -- arc and `V` are constant, so the energy of the pair changes only with `γ`
    have h := fun t (ht : t ∈ Icc a b) => conserved hn hγ0 (hc x).continuousOn (hE x) (fun t _ htE => hd x t htE) (hI x a) ht
    rw [hpe s hs, hpe s hs, W, W, arc_eq hn, arc_eq hn, (h s hs).2.2.1, (h t ht).2.2.1, (h s hs).2.2.2, (h t ht).2.2.2]
  · exact (pairAt_iff_ode hn μ P.ω _ (hpe t ⟨ht.1.le, ht.2.le⟩) (Y x) t).mpr (hd x t fun h => htE (mem_iUnion.mpr ⟨x, h⟩))

/-- The motion of one pair during the last third of a slot. -/
theorem pairAt_rotate {ω β c : ℝ} {γ : ℝ → ℝ} (hγ : Continuous γ) (y : Pair) (t : ℝ) :
    PairAt ω (fun y => Real.pi * β * γ t * (y.1.2 + y.2.2) ^ 2)
      (fun t => y.rotate (ω / (2 * Real.pi) * (t - c) - β * (y.1.2 + y.2.2) * ∫ r in c..t, γ r)) t := by
  have h : HasDerivAt (fun t => ω / (2 * Real.pi) * (t - c) - β * (y.1.2 + y.2.2) * ∫ r in c..t, γ r)
      (ω / (2 * Real.pi) - β * (y.1.2 + y.2.2) * γ t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable c t) hγ.aestronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt
    exact ((((hasDerivAt_id t).sub_const c).const_mul _).sub (h1.const_mul (β * (y.1.2 + y.2.2)))).congr_deriv (by ring)
  have hpi := Real.pi_ne_zero
  refine ⟨⟨Real.pi * β * γ t * (2 * (y.1.2 + y.2.2)), ?_, (h.const_add _).congr_deriv ?_⟩, ⟨0, ?_, ?_⟩,
    ⟨Real.pi * β * γ t * (2 * (y.1.2 + y.2.2)), ?_, (h.const_add _).congr_deriv ?_⟩, ⟨0, ?_, ?_⟩⟩
  · exact ((((hasDerivAt_id y.1.2).add_const y.2.2).pow 2).const_mul (Real.pi * β * γ t)).congr_deriv (by simp)
  · field_simp
  · exact hasDerivAt_const _ (Real.pi * β * γ t * (y.1.2 + y.2.2) ^ 2)
  · exact (hasDerivAt_const _ _).congr_deriv (by simp)
  · exact ((((hasDerivAt_id y.2.2).const_add y.1.2).pow 2).const_mul (Real.pi * β * γ t)).congr_deriv (by simp)
  · field_simp
  · exact hasDerivAt_const _ (Real.pi * β * γ t * (y.1.2 + y.2.2) ^ 2)
  · exact (hasDerivAt_const _ _).congr_deriv (by simp)

/-- The motion of the ring during the last third of a slot. -/
theorem reach_last (k : ℕ) {y : ZMod ℓ → Pair} (hy : ∀ x, 0 < (y x).1.2 ∧ 0 < (y x).2.2) :
    ∃ z' : State ℓ, Reach P g I₀ (k + 2 / 3) (k + 1) (assemble (k + 1) y) z' := by
  have hd := fun x t => pairAt_rotate (ω := P.ω) (β := P.b) (c := k + 2 / 3) (continuous_pulses g k).2.2 (y x) t
  refine ⟨_, _, sol_of_pairs (P := P) (g := g) k (Y := fun x t => (y x).rotate (P.ω / (2 * Real.pi) * (t - (k + 2 / 3)) -
      P.b * ((y x).1.2 + (y x).2.2) * ∫ r in (k + 2 / 3 : ℝ)..t, g.g₃ (r - k)))
    (by linarith) (by linarith) le_rfl (fun x => ?_) (fun x _ _ => hy x) (fun x s hs t ht => ?_) countable_empty fun x t ht _ => ?_, ?_, rfl⟩
  · refine Continuous.continuousOn (((continuous_iff_continuousAt.mpr fun t => ?_).prodMk continuous_const).prodMk
      ((continuous_iff_continuousAt.mpr fun t => ?_).prodMk continuous_const))
    · obtain ⟨⟨_, _, h⟩, -⟩ := hd x t; exact h.continuousAt
    · obtain ⟨-, -, ⟨_, _, h⟩, -⟩ := hd x t; exact h.continuousAt
  · rw [pe_third P g ⟨by linarith [hs.1], by linarith [hs.2]⟩, pe_third P g ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    simp only [Pair.rotate]
  · rw [show pe P g (t - k) = fun y => Real.pi * P.b * g.g₃ (t - k) * (y.1.2 + y.2.2) ^ 2 from
      funext (pe_third P g ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    exact hd x t
  · simp [Pair.rotate]

/-- **One slot.** From a state in which all pairs are inside of their arcs there is a motion during the slot `k+1`. -/
theorem reach_slot (hE : PulseExists) (k : ℕ) (z : State ℓ) (hz : ∀ x, Inside P.N (pr (k + 1) x z.1 z.2)) : ∃ z' : State ℓ, Reach P g I₀ k (k + 1) z z' := by
  obtain ⟨c1, c2, -⟩ := continuous_pulses g k
  obtain ⟨y₁, h1, r1⟩ := reach_pulse (P := P) (g := g) (I₀ := I₀) hE k (a := k) (b := k + 1 / 3) (by linarith) le_rfl (by linarith)
    (N_pos P) (m_pos P) c1 (fun t => (g.nonneg _).1) (fun t ht y => pe_first P g ⟨by linarith [ht.1], by linarith [ht.2]⟩ y) hz
  obtain ⟨y₂, h2, r2⟩ := reach_pulse (P := P) (g := g) (I₀ := I₀) hE k (a := k + 1 / 3) (b := k + 2 / 3) (μ := fun _ => 3) (by linarith) (by linarith)
    (by linarith) one_pos (fun _ => by norm_num) c2 (fun t => (g.nonneg _).2.1)
    (fun t ht y => pe_second P g ⟨by linarith [ht.1], by linarith [ht.2]⟩ y) fun x => inside_one (h1 x)
  obtain ⟨z', r3⟩ := reach_last (P := P) (g := g) (I₀ := I₀) k fun x => ⟨(h2 x).1, (h2 x).2.1⟩
  rw [assemble_pr] at r1
  exact ⟨z', (r1.trans (by linarith) (by linarith) r2).trans (by linarith) (by linarith) r3⟩

end existence

/-- A function that is continuous on every slot is continuous for all times. -/
theorem continuousOn_slots {α : Type*} [TopologicalSpace α] {f : ℝ → α} (h : ∀ k : ℕ, ContinuousOn f (Icc (k : ℝ) (k + 1))) : ContinuousOn f (Ici 0) := by
  have h1 : ∀ n : ℕ, ContinuousOn f (Icc (0 : ℝ) n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (show (n : ℝ) ≤ n + 1 by linarith)]
      exact ih.union_of_isClosed (h n) isClosed_Icc isClosed_Icc
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine (h1 n t ⟨ht, hn.le⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio n, isOpen_Iio, hn, fun s hs => ⟨hs.2, le_of_lt hs.1⟩⟩

end RingAux

open RingAux in
/-- **From every regular state there is a motion of crystal and clock for all times**, with any action `I₀` of the clock at the beginning. If `P.b ≥ 0`, all
pair energies have the same sign, and the action of the clock is never smaller than at the beginning. (For `P.b < 0` this is false: the action of the clock is
`I₀ + π b g₃ ∑ (i + j)²` during the third pulse of a slot.) -/
theorem exists_motion (hE : PulseExists) (g : Pulses) {z : State ℓ} (hz : Regular P z) (I₀ : ℝ) :
    ∃ X : ℝ → Full ℓ, IsMotion P g X ∧ StartsAt X z ∧ (X 0).I = I₀ ∧ (0 ≤ P.b → ∀ t, 0 ≤ t → I₀ ≤ (X t).I) := by
  -- one slot, from a state that agrees with `run P k z` modulo one to a state that agrees with `run P (k + 1) z`
  have step : ∀ (k : ℕ) (y : {y : State ℓ // Rep (run P k z) y.1 y.2}), ∃ Z : ℝ → State ℓ, Sol P g I₀ Z k (k + 1) ∧ Z k = y.1 ∧
      Rep (run P (k + 1) z) (Z (k + 1)).1 (Z (k + 1)).2 := by
    rintro k ⟨y, hy⟩
    obtain ⟨-, Z, hZ, h0, -⟩ := reach_slot (P := P) (g := g) (I₀ := I₀) hE k y (hy.inside hz)
    refine ⟨Z, hZ, h0, ?_⟩
    obtain ⟨hc, -, -, E, hE', hH⟩ := hZ
    exact Rep.step (X := withClock P g I₀ Z) pulse_end hz hE' (fun _ _ => rfl) (fun a => (continuous_apply a).comp_continuousOn hc.fst)
      (fun a => (continuous_apply a).comp_continuousOn hc.snd) hH (by simp only [withClock, h0]; exact hy)
  choose F hF h0 hR using step
  -- the states at the ends of the slots, the motions `Y k` during the slots, and the motion `Z` for all times
  let st : (k : ℕ) → {y : State ℓ // Rep (run P k z) y.1 y.2} := fun k => Nat.rec
    ⟨z, fun a => Int.fract_eq_self.mpr (hz.1 a), rfl⟩ (fun k y => ⟨F k y (k + 1), hR k y⟩) k
  let Y : ℕ → ℝ → State ℓ := fun k => F k (st k)
  let Z : ℝ → State ℓ := fun t => Y ⌊t⌋₊ t
  have hZ : ∀ k : ℕ, ∀ t ∈ Icc (k : ℝ) (k + 1), Z t = Y k t := by
    intro k t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · have h1 : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (k + 1)
      have h2 := h0 (k + 1) (st (k + 1))
      push_cast at h2
      change Y ⌊(k : ℝ) + 1⌋₊ (k + 1) = Y k (k + 1)
      rw [h1]
      exact h2
    · have h1 : ⌊t⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).mpr ⟨ht.1, hlt⟩
      change Y ⌊t⌋₊ t = Y k t
      rw [h1]
  have hS : ∀ k : ℕ, Sol P g I₀ Z k (k + 1) := fun k => (hF k (st k)).congr (hZ k)
  have hZ0 : Z 0 = z := by
    have h1 := h0 0 (st 0)
    rw [Nat.cast_zero] at h1
    exact (hZ 0 0 (by simp)).trans h1
  have cZ : ContinuousOn Z (Ici 0) := continuousOn_slots fun k => (hS k).1
  have ce : ContinuousOn (fun t => energy P g t (Z t).1 (Z t).2) (Ici 0) := continuousOn_slots fun k => (hS k).2.1
  have hfl : ∀ t : ℝ, 0 ≤ t → t ∈ Icc (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1) := fun t ht => ⟨Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
  choose E hE' hH using fun k => (hS k).2.2.2
  refine ⟨withClock P g I₀ Z, ⟨⟨continuousOn_id, continuousOn_const.add ce, fun a => (continuous_apply a).comp_continuousOn cZ.fst,
    fun a => (continuous_apply a).comp_continuousOn cZ.snd⟩, (⋃ k, E k) ∪ range (Nat.cast : ℕ → ℝ), (countable_iUnion hE').union (countable_range _),
    fun t ht htE => ?_⟩, ⟨rfl, ?_, ?_⟩, ?_, fun hb t ht => ?_⟩
  · simp only [mem_union, mem_iUnion, mem_range, not_or, not_exists] at htE
    exact hH ⌊t⌋₊ t ⟨lt_of_le_of_ne (hfl t ht.le).1 (htE.2 _), Nat.lt_floor_add_one t⟩ (htE.1 _)
  · simp only [withClock, hZ0]
  · simp only [withClock, hZ0]
  · -- at the angle zero there is no pair energy
    have h1 : ∀ y, pe P g 0 y = 0 := fun y => by
      rw [← pe_add_even P g 1 0 y]
      exact pe_second_half P g ⟨by norm_num, by norm_num⟩ y
    simp only [withClock]
    rw [energy_slot P g 0 (θ := 0) (by simp) (Z 0).1 (Z 0).2]
    simp [h1]
  · simp only [withClock]
    linarith [(hS ⌊t⌋₊).2.2.1 hb t (hfl t ht)]

/-! ## Almost every state is regular -/

namespace RingAux

theorem prob_unif : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem prob_phases : IsProbabilityMeasure (phases ℓ) := by
  have := prob_unif
  unfold phases; infer_instance

/-- The difference of the phases of two different atoms is almost surely different from a given number. -/
theorem ae_sub_ne {a b : Atom ℓ} (hab : a ≠ b) (r : ℝ) : ∀ᵐ φ ∂(phases ℓ), φ a - φ b ≠ r := by
  have := prob_unif
  have := prob_phases (ℓ := ℓ)
  -- the pair of the two phases has the law `unif.prod unif`
  have hind : ProbabilityTheory.IndepFun (fun φ : Field ℓ => φ a) (fun φ : Field ℓ => φ b) (phases ℓ) :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Atom ℓ => unif) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hab
  have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable (measurable_pi_apply b).aemeasurable).mp hind
  have he : ∀ a : Atom ℓ, Measure.map (fun φ : Field ℓ => φ a) (phases ℓ) = unif := fun a =>
    (measurePreserving_eval (fun _ : Atom ℓ => unif) a).map_eq
  rw [he, he] at hmap
  have hms : MeasurableSet {w : ℝ × ℝ | w.1 - w.2 = r} := measurableSet_eq_fun (by fun_prop) measurable_const
  have h0 : ∀ᵐ w ∂(unif.prod unif), w.1 - w.2 ≠ r := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.measure_prod_null hms]
    refine Eventually.of_forall fun x => ?_
    have h1 : Prod.mk x ⁻¹' {w : ℝ × ℝ | w.1 - w.2 = r} = {x - r} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
    change unif _ = 0
    rw [h1]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  rw [← hmap] at h0
  exact ae_of_ae_map (f := fun φ : Field ℓ => (φ a, φ b)) (by fun_prop) h0

/-- The lead of one atom over another one is almost surely not on the boundary of an arc. -/
theorem ae_lead {a b : Atom ℓ} (hab : a ≠ b) : ∀ᵐ φ ∂(phases ℓ), ∀ i : ℤ, (P.N : ℝ) * lead (φ a) (φ b) ≠ i := by
  have h : ∀ᵐ φ ∂(phases ℓ), ∀ i m : ℤ, φ a - φ b ≠ (i : ℝ) / P.N + (m : ℝ) := ae_all_iff.mpr fun i => ae_all_iff.mpr fun m => ae_sub_ne hab _
  filter_upwards [h] with φ hφ i hi
  apply hφ i ⌊φ a - φ b⌋
  have hN := P.N_pos.ne'
  rw [← hi, lead, Int.fract]; field_simp; ring

/-- After every number of slots the phases are independent, uniform, and independent of the actions. -/
theorem law_run (hF : FreshDigits P) (ν : Measure (Field ℓ)) [IsFiniteMeasure ν] (k : ℕ) :
    Measurable (run P k : State ℓ → State ℓ) ∧
      ∃ ν' : Measure (Field ℓ), IsFiniteMeasure ν' ∧ Measure.map (run P k) ((phases ℓ).prod ν) = (phases ℓ).prod ν' := by
  have := prob_phases (ℓ := ℓ)
  induction k with
  | zero => exact ⟨measurable_id, ν, inferInstance, Measure.map_id⟩
  | succ k ih =>
    obtain ⟨hm, ν', hν', h⟩ := ih
    -- `FreshDigits` with a trivial further random variable
    let ι : Field ℓ → Unit × Field ℓ := fun J => ((), J)
    have hι : Measurable ι := by fun_prop
    obtain ⟨hs, he⟩ := hF ℓ inferInstance Unit inferInstance (k + 1) (Measure.map ι ν') inferInstance
    have hfin : IsFiniteMeasure (avg P (fun c (v : Unit × Field ℓ) => (v.1, slotJ P (k + 1) c v.2)) (Measure.map ι ν')) := by
      have h1 : ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by exact_mod_cast (N_pos P).ne'))
      unfold avg; exact Measure.smul_finite _ h1
    refine ⟨hs.comp hm, Measure.map Prod.snd (avg P (fun c (v : Unit × Field ℓ) => (v.1, slotJ P (k + 1) c v.2)) (Measure.map ι ν')), inferInstance, ?_⟩
    have hs' : Measurable fun w : Field ℓ × (Unit × Field ℓ) => slotMap P (k + 1) (w.1, w.2.2) := hs.comp (by fun_prop)
    have hs'' : Measurable fun w : Field ℓ × (Unit × Field ℓ) => ((slotMap P (k + 1) (w.1, w.2.2)).1, (w.2.1, (slotMap P (k + 1) (w.1, w.2.2)).2)) :=
      hs'.fst.prodMk ((by fun_prop : Measurable fun w : Field ℓ × (Unit × Field ℓ) => w.2.1).prodMk hs'.snd)
    -- insert the trivial variable at the beginning and forget it at the end
    have e1 := congrArg (Measure.map (Prod.map id Prod.snd)) he
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_map (measurable_id.prodMap measurable_snd) hs''] at e1
    have e2 : (phases ℓ).prod (Measure.map ι ν') = Measure.map (Prod.map id ι) ((phases ℓ).prod ν') := by
      rw [← Measure.map_prod_map _ _ measurable_id hι, Measure.map_id]
    rw [e2, Measure.map_map ((measurable_id.prodMap measurable_snd).comp hs'') (measurable_id.prodMap hι)] at e1
    rw [← e1, show (run P (k + 1) : State ℓ → State ℓ) = slotMap P (k + 1) ∘ run P k from rfl, ← Measure.map_map hs hm, h]
    rfl

end RingAux

/-- **Almost every initial state is regular.** The actions are positive almost surely, and after every number of slots the phases are independent and uniform,
so that the lead in a contact is on the boundary of an arc with probability zero. -/
theorem ae_regular (hF : FreshDigits P) {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) : ∀ᵐ z ∂(localGibbs P T₀ : Measure (State ℓ)), Regular P z := by
  have := RingAux.prob_unif
  have := RingAux.prob_phases (ℓ := ℓ)
  have hpos : ∀ a : Atom ℓ, 0 < T₀ (place a) := fun a => h _
  have := isProb_actions P hpos
  have h1 : ∀ᵐ φ ∂(phases ℓ), ∀ a, φ a ∈ Ico (0 : ℝ) 1 := ae_all_iff.mpr fun a =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Atom ℓ => unif) a).ae (ae_restrict_mem measurableSet_Ico)
  have h2 : ∀ᵐ z ∂(localGibbs P T₀ : Measure (State ℓ)), ∀ a, z.1 a ∈ Ico (0 : ℝ) 1 := Measure.quasiMeasurePreserving_fst.ae h1
  have h3 : ∀ᵐ z ∂(localGibbs P T₀ : Measure (State ℓ)), ∀ a, 0 < z.2 a := Measure.quasiMeasurePreserving_snd.ae (actions_pos P hpos)
  have h4 : ∀ᵐ z ∂(localGibbs P T₀ : Measure (State ℓ)), ∀ (k : ℕ) (x : ZMod ℓ) (i : ℤ),
      (P.N : ℝ) * lead ((run P k z).1 (first (k + 1) x)) ((run P k z).1 (second (k + 1) x)) ≠ i := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun x => ?_
    obtain ⟨hm, ν', hν', hr⟩ := RingAux.law_run P hF (actions P fun a : Atom ℓ => T₀ (place a)) k
    have h5 : ∀ᵐ w ∂((phases ℓ).prod ν'), ∀ i : ℤ, (P.N : ℝ) * lead (w.1 (first (k + 1) x)) (w.1 (second (k + 1) x)) ≠ i :=
      Measure.quasiMeasurePreserving_fst.ae (RingAux.ae_lead P (first_ne_second (k + 1) x x))
    rw [← hr] at h5
    exact ae_of_ae_map hm.aemeasurable h5
  filter_upwards [h2, h3, h4] with z k1 k2 k3
  exact ⟨k1, k2, k3⟩

end Osc
