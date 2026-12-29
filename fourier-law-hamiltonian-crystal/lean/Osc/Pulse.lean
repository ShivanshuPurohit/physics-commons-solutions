import Osc.PulseDefs
import Osc.Square

/-! One pulse on one pair of atoms: existence and uniqueness of the motion, and the number of quarter turns that it does.

On the arc `c` a pair with the sum `s` of the actions has the coordinates `ξ = n (p - q) - c - 1/2` and `η = i/s - 1/2`. Hamilton's equations say that `s` is
constant, that `(ξ, η)` moves on its concentric square at the rate `G = γ μ(c)` (see `Square`), and that the phase `n q + ξ (1 + η)/2` has the derivative
`n κ - G/4` everywhere on the square. So the phases need no separate discussion of the four sides. -/

open MeasureTheory Set Filter Topology

noncomputable section
namespace Osc
namespace PulseAux

/-! ### Hamilton's equations of a pair -/

/-- The strength of the pulse on the arc `c`. -/
def str (n : ℕ) (μ : ℕ → ℕ) (c : ℤ) : ℝ := μ (c % n).toNat

theorem digit_floor {n : ℕ} (hn : 0 < n) (p q : ℝ) : ⌊(n : ℝ) * lead p q⌋₊ = (⌊(n : ℝ) * (p - q)⌋ % n).toNat := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) * lead p q = n * (p - q) - ((n * ⌊p - q⌋ : ℤ) : ℝ) := by unfold lead Int.fract; push_cast; ring
  have h2 : ⌊(n : ℝ) * lead p q⌋ = ⌊(n : ℝ) * (p - q)⌋ - n * ⌊p - q⌋ := by rw [h1, Int.floor_sub_intCast]
  have h3 : 0 ≤ ⌊(n : ℝ) * lead p q⌋ := Int.floor_nonneg.2 (mul_nonneg hn'.le (Int.fract_nonneg _))
  have h4 : ⌊(n : ℝ) * lead p q⌋ < n := by
    rw [Int.floor_lt]; push_cast
    have : lead p q < 1 := Int.fract_lt_one _
    nlinarith
  rw [← Int.floor_toNat]
  congr 1
  rw [show ⌊(n : ℝ) * (p - q)⌋ = ⌊(n : ℝ) * lead p q⌋ + n * ⌊p - q⌋ by rw [h2]; ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]

/-- The energy on the arc `c`. -/
theorem W_eq {n : ℕ} (hn : 0 < n) (μ : ℕ → ℕ) {c : ℤ} {p q : ℝ} (h1 : (c : ℝ) ≤ n * (p - q)) (h2 : n * (p - q) < c + 1) (i j : ℝ) :
    W n μ p i q j = str n μ c * min (i * j / (i + j)) ((i + j) * (1 / 4 - (n * (p - q) - c - 1 / 2) ^ 2)) := by
  have hf : ⌊(n : ℝ) * (p - q)⌋ = c := Int.floor_eq_iff.2 ⟨h1, h2⟩
  unfold W V
  rw [digit_floor hn, hf, str, Int.fract, hf, show ∀ x : ℝ, (x - c) * (1 - (x - c)) = 1 / 4 - (x - c - 1 / 2) ^ 2 from fun x => by ring]

/-- One of Hamilton's equations, if the energy is locally the smaller one of two smooth functions `A` and `B`. -/
theorem conj_iff {f U A B F : ℝ → ℝ} {a₁ a₂ G x t : ℝ} (hF : Function.Injective F) (hU : U =ᶠ[𝓝 x] fun v => G * min (A v) (B v))
    (hA : HasDerivAt A a₁ x) (hB : HasDerivAt B a₂ x) (hG : 0 ≤ G) :
    (∃ a, HasDerivAt U a x ∧ HasDerivAt f (F a) t) ↔ (A x ≤ B x → HasDerivAt f (F (G * a₁)) t) ∧ (B x ≤ A x → HasDerivAt f (F (G * a₂)) t) := by
  constructor
  · rintro ⟨a, h1, h2⟩
    obtain ⟨h3, h4⟩ := (hasDerivAt_min_iff hA hB hG).1 (h1.congr_of_eventuallyEq hU.symm)
    exact ⟨fun h => h3 h ▸ h2, fun h => h4 h ▸ h2⟩
  · rintro ⟨h1, h2⟩
    rcases le_total (A x) (B x) with h | h
    · exact ⟨G * a₁, ((hasDerivAt_min_iff hA hB hG).2 ⟨fun _ => rfl, fun h' => hF ((h1 h).unique (h2 h'))⟩).congr_of_eventuallyEq hU, h1 h⟩
    · exact ⟨G * a₂, ((hasDerivAt_min_iff hA hB hG).2 ⟨fun h' => hF ((h2 h).unique (h1 h')), fun _ => rfl⟩).congr_of_eventuallyEq hU, h2 h⟩

theorem branch_le {s ξ η : ℝ} (hs : 0 < s) : s * (1 / 4 - η ^ 2) ≤ s * (1 / 4 - ξ ^ 2) ↔ |ξ| ≤ |η| := by
  rw [← sq_le_sq, mul_le_mul_iff_right₀ hs]
  constructor <;> intro h <;> linarith

/-- The equation for a phase. The derivative is taken with respect to the action `i = s (1/2 + η)`, the other action is `j`. -/
theorem phase_eqn {f U : ℝ → ℝ} {t κ n i j s ξ η G : ℝ} (hn : n ≠ 0) (hs : 0 < s) (hG : 0 ≤ G) (hi : i = s * (1 / 2 + η)) (hj : j = s * (1 / 2 - η))
    (hU : ∀ v, U v = G * min (v * j / (v + j)) ((v + j) * (1 / 4 - ξ ^ 2))) :
    (∃ a, HasDerivAt U a i ∧ HasDerivAt f (κ - a / n) t) ↔
      (|ξ| ≤ |η| → HasDerivAt f (κ - G * (1 / 2 - η) ^ 2 / n) t) ∧ (|η| ≤ |ξ| → HasDerivAt f (κ - G * (1 / 4 - ξ ^ 2) / n) t) := by
  have hij : i + j = s := by rw [hi, hj]; ring
  have hA : i * j / (i + j) = s * (1 / 4 - η ^ 2) := by rw [hij, hi, hj]; field_simp; ring
  rw [← branch_le hs, ← branch_le hs, ← hA, ← hij]
  refine conj_iff (A := fun v => v * j / (v + j)) (B := fun v => (v + j) * (1 / 4 - ξ ^ 2)) (F := fun a => κ - a / n)
    (fun a b h => (div_left_inj' hn).1 (by simp only at h; linarith)) (Eventually.of_forall hU) ?_ ?_ hG
  · refine deriv_congr (((hasDerivAt_id i).mul_const j).div ((hasDerivAt_id i).add_const j) (by rw [id, hij]; exact hs.ne')) ?_
    simp only [id]
    rw [eq_div_iff (by rw [hij]; positivity), hij, hi, hj]; ring
  · exact deriv_congr (((hasDerivAt_id i).add_const j).mul_const (1 / 4 - ξ ^ 2)) (by ring)

/-- The equation for an action. The derivative is taken with respect to a phase, `z` is the coordinate `ξ` as a function of this phase. -/
theorem action_eqn {f U z : ℝ → ℝ} {t n m p s ξ η G : ℝ} (hn : n ≠ 0) (hs : 0 < s) (hG : 0 ≤ G) (hz : HasDerivAt z m p) (hp : z p = ξ)
    (hU : U =ᶠ[𝓝 p] fun v => G * min (s * (1 / 4 - η ^ 2)) (s * (1 / 4 - z v ^ 2))) :
    (∃ a, HasDerivAt U a p ∧ HasDerivAt f (a / n) t) ↔ (|ξ| ≤ |η| → HasDerivAt f 0 t) ∧ (|η| ≤ |ξ| → HasDerivAt f (-(2 * G * s * ξ * m / n)) t) := by
  have h := conj_iff (f := f) (t := t) (A := fun _ => s * (1 / 4 - η ^ 2)) (B := fun v => s * (1 / 4 - z v ^ 2)) (F := fun a => a / n)
    (a₂ := -(2 * s * ξ * m)) (fun a b h => (div_left_inj' hn).1 h) hU (hasDerivAt_const p _)
    (deriv_congr (((hz.pow 2).const_sub (1 / 4)).const_mul s) (by rw [hp]; ring)) hG
  simp only [hp] at h
  rw [branch_le hs, branch_le hs, mul_zero, zero_div, show G * -(2 * s * ξ * m) / n = -(2 * G * s * ξ * m / n) by ring] at h
  exact h

/-- Hamilton's equations of the pair on the arc `c`. The first line belongs to the upper and the lower side of the square, the second line to the others. -/
theorem pair_iff {n : ℕ} (hn : 0 < n) (μ : ℕ → ℕ) {κ γ t : ℝ} (hγ : 0 ≤ γ) {X : ℝ → Pair} {c : ℤ} {s ξ η G : ℝ} (hs : 0 < s)
    (hi : (X t).1.2 = s * (1 / 2 + η)) (hj : (X t).2.2 = s * (1 / 2 - η)) (hr : n * ((X t).1.1 - (X t).2.1) = c + 1 / 2 + ξ)
    (hξ : |ξ| < 1 / 2) (hG : G = γ * str n μ c) :
    PairODE n μ κ γ X t ↔
      (|ξ| ≤ |η| → HasDerivAt (fun r => (X r).1.1) (κ - G * (1 / 2 - η) ^ 2 / n) t ∧ HasDerivAt (fun r => (X r).1.2) 0 t ∧
        HasDerivAt (fun r => (X r).2.1) (κ - G * (1 / 2 + η) ^ 2 / n) t ∧ HasDerivAt (fun r => (X r).2.2) 0 t) ∧
      (|η| ≤ |ξ| → HasDerivAt (fun r => (X r).1.1) (κ - G * (1 / 4 - ξ ^ 2) / n) t ∧ HasDerivAt (fun r => (X r).1.2) (-(2 * G * s * ξ)) t ∧
        HasDerivAt (fun r => (X r).2.1) (κ - G * (1 / 4 - ξ ^ 2) / n) t ∧ HasDerivAt (fun r => (X r).2.2) (2 * G * s * ξ) t) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg hγ (Nat.cast_nonneg _)
  obtain ⟨hξ1, hξ2⟩ := abs_lt.1 hξ
  unfold PairODE
  generalize (X t).1.1 = p at *
  generalize (X t).1.2 = i at *
  generalize (X t).2.1 = q at *
  generalize (X t).2.2 = j at *
  have hij : i + j = s := by rw [hi, hj]; ring
  have hA : i * j / (i + j) = s * (1 / 4 - η ^ 2) := by rw [hij, hi, hj]; field_simp; ring
  -- the energy near the point, as a function of the actions and as a function of the phases
  have hWc : ∀ v v', γ * W n μ p v q v' = G * min (v * v' / (v + v')) ((v + v') * (1 / 4 - ξ ^ 2)) := fun v v' => by
    rw [W_eq hn μ (c := c) (by linarith) (by linarith), hG, mul_assoc, show n * (p - q) - c - 1 / 2 = ξ by linarith]
  have hWp : ∀ v v', (c : ℝ) < n * (v - v') → n * (v - v') < c + 1 →
      γ * W n μ v i v' j = G * min (s * (1 / 4 - η ^ 2)) (s * (1 / 4 - (n * (v - v') - c - 1 / 2) ^ 2)) := fun v v' h1 h2 => by
    rw [W_eq hn μ (c := c) h1.le h2, hG, mul_assoc, hA, hij]
  -- the four equations
  have E1 := phase_eqn (f := fun r => (X r).1.1) (t := t) (κ := κ) hn' hs hG0 hi hj fun v => hWc v j
  have E3 := phase_eqn (f := fun r => (X r).2.1) (t := t) (κ := κ) (i := j) (j := i) (η := -η) hn' hs hG0 (by rw [hj]; ring) (by rw [hi]; ring)
    (U := fun v => γ * W n μ p i q v) fun v => by rw [hWc i v, add_comm i v, mul_comm i v]
  have c1 : Continuous fun v : ℝ => (n : ℝ) * (v - q) := by fun_prop
  have E2 := action_eqn (f := fun r => (X r).1.2) (t := t) (U := fun v => γ * W n μ v i q j) (z := fun v => n * (v - q) - c - 1 / 2) (m := n)
    (p := p) (η := η) hn' hs hG0 (deriv_congr (((((hasDerivAt_id p).sub_const q).const_mul (n : ℝ)).sub_const (c : ℝ)).sub_const (1 / 2)) (by ring))
    (show n * (p - q) - c - 1 / 2 = ξ by linarith) (by
      filter_upwards [c1.continuousAt.eventually_lt continuousAt_const (show n * (p - q) < c + 1 by linarith),
        continuousAt_const.eventually_lt c1.continuousAt (show (c : ℝ) < n * (p - q) by linarith)] with v h1 h2
      exact hWp v q h2 h1)
  have c2 : Continuous fun v : ℝ => (n : ℝ) * (p - v) := by fun_prop
  have E4 := action_eqn (f := fun r => (X r).2.2) (t := t) (U := fun v => γ * W n μ p i v j) (z := fun v => n * (p - v) - c - 1 / 2) (m := -n)
    (p := q) (η := η) hn' hs hG0 (deriv_congr (((((hasDerivAt_id q).const_sub p).const_mul (n : ℝ)).sub_const (c : ℝ)).sub_const (1 / 2)) (by ring))
    (show n * (p - q) - c - 1 / 2 = ξ by linarith) (by
      filter_upwards [c2.continuousAt.eventually_lt continuousAt_const (show n * (p - q) < c + 1 by linarith),
        continuousAt_const.eventually_lt c2.continuousAt (show (c : ℝ) < n * (p - q) by linarith)] with v h1 h2
      exact hWp p v h2 h1)
  rw [abs_neg, sub_neg_eq_add] at E3
  rw [show -(2 * G * s * ξ * n / n) = -(2 * G * s * ξ) by field_simp] at E2
  rw [show -(2 * G * s * ξ * -n / n) = 2 * G * s * ξ by field_simp] at E4
  rw [E1, E2, E3, E4]
  constructor
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩
    exact ⟨fun h => ⟨a1 h, b1 h, c1 h, d1 h⟩, fun h => ⟨a2 h, b2 h, c2 h, d2 h⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun h => (h1 h).1, fun h => (h2 h).1⟩, ⟨fun h => (h1 h).2.1, fun h => (h2 h).2.1⟩, ⟨fun h => (h1 h).2.2.1, fun h => (h2 h).2.2.1⟩,
      ⟨fun h => (h1 h).2.2.2, fun h => (h2 h).2.2.2⟩⟩

/-- The sum of the actions is conserved, because the energy depends on the difference of the phases only. -/
theorem sum_deriv {n : ℕ} {μ : ℕ → ℕ} {κ γ t : ℝ} {X : ℝ → Pair} (h : PairODE n μ κ γ X t) : HasDerivAt (fun r => (X r).1.2 + (X r).2.2) 0 t := by
  obtain ⟨-, ⟨a, ha, hi⟩, -, ⟨b, hb, hj⟩⟩ := h
  generalize (X t).1.1 = p at *
  generalize (X t).1.2 = i at *
  generalize (X t).2.1 = q at *
  generalize (X t).2.2 = j at *
  have e : ∀ v v', γ * W n μ v i v' j = (fun r => γ * W n μ r i 0 j) (v - v') := fun v v' => by simp [W, V, lead]
  generalize (fun r => γ * W n μ r i 0 j) = F at e
  have h1 : HasDerivAt F a (p - q) := by
    have h : HasDerivAt (fun v => F (v - q)) a (p - q + q) := by rw [sub_add_cancel]; exact deriv_congr ha rfl fun v => (e v q).symm
    exact deriv_congr (h.comp_add_const (p - q) q) rfl fun v => by rw [add_sub_cancel_right]
  have h2 : HasDerivAt F (-b) (p - q) := by
    have h : HasDerivAt (fun v => F (p - v)) b (p - (p - q)) := by rw [sub_sub_cancel]; exact deriv_congr hb rfl fun v => (e p v).symm
    exact deriv_congr (h.comp_const_sub p (p - q)) rfl fun v => by rw [sub_sub_cancel]
  exact deriv_congr (hi.add hj) (by rw [h1.unique h2]; ring)

/-! ### Coordinates -/

/-- The coordinate `ξ = w - 1/2` on the arc `c`. -/
def px (n : ℕ) (c : ℤ) (x : Pair) : ℝ := n * (x.1.1 - x.2.1) - c - 1 / 2
/-- The coordinate `η = u - 1/2` for the sum `s` of the actions. -/
def py (s : ℝ) (x : Pair) : ℝ := x.1.2 / s - 1 / 2
/-- The phase of the second atom with a correction that makes its rate the same on all sides of the square. -/
def pk (n : ℕ) (c : ℤ) (s : ℝ) (x : Pair) : ℝ := n * x.2.1 + px n c x * (1 + py s x) / 2
/-- The pair with given coordinates. -/
def asm (n : ℕ) (c : ℤ) (s k ξ η : ℝ) : Pair :=
  (((k - ξ * (1 + η) / 2 + (c + 1 / 2 + ξ)) / n, s * (1 / 2 + η)), ((k - ξ * (1 + η) / 2) / n, s * (1 / 2 - η)))

theorem asm_coord {n : ℕ} (hn : (n : ℝ) ≠ 0) (c : ℤ) {s : ℝ} (hs : s ≠ 0) {x : Pair} (h : x.1.2 + x.2.2 = s) :
    asm n c s (pk n c s x) (px n c x) (py s x) = x := by
  obtain ⟨⟨p, i⟩, ⟨q, j⟩⟩ := x
  obtain rfl : j = s - i := by simp only at h; linarith
  simp only [asm, pk, px, py, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- The coordinates of an interior point, on the arc on which it lies. -/
theorem Inside.bounds {n : ℕ} {x : Pair} (h : Inside n x) :
    0 < x.1.2 + x.2.2 ∧ |px n ⌊(n : ℝ) * (x.1.1 - x.2.1)⌋ x| < 1 / 2 ∧ |py (x.1.2 + x.2.2) x| < 1 / 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : 0 < x.1.2 + x.2.2 := by linarith
  have h4 := lt_of_le_of_ne (Int.floor_le ((n : ℝ) * (x.1.1 - x.2.1))) (h3 _).symm
  have h5 := Int.lt_floor_add_one ((n : ℝ) * (x.1.1 - x.2.1))
  have h6 := div_pos h1 hs
  have h7 : x.1.2 / (x.1.2 + x.2.2) < 1 := by rw [div_lt_one hs]; linarith
  unfold px py
  exact ⟨hs, abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- Hamilton's equations in the coordinates. -/
theorem coords {n : ℕ} (hn : 0 < n) {μ : ℕ → ℕ} {κ γ t : ℝ} (hγ : 0 ≤ γ) {X : ℝ → Pair} {c : ℤ} {s : ℝ} (hs : 0 < s) (h : PairODE n μ κ γ X t)
    (hsum : (X t).1.2 + (X t).2.2 = s) (hξ : |px n c (X t)| < 1 / 2) :
    SqODE (γ * str n μ c) (fun r => px n c (X r)) (fun r => py s (X r)) t ∧
      HasDerivAt (fun r => pk n c s (X r)) (n * κ - γ * str n μ c / 4) t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ {p' i' q' : ℝ}, HasDerivAt (fun r => (X r).1.1) p' t → HasDerivAt (fun r => (X r).1.2) i' t → HasDerivAt (fun r => (X r).2.1) q' t →
      HasDerivAt (fun r => px n c (X r)) (n * (p' - q')) t ∧ HasDerivAt (fun r => py s (X r)) (i' / s) t ∧
      HasDerivAt (fun r => pk n c s (X r)) (n * q' + (n * (p' - q') * (1 + py s (X t)) + px n c (X t) * (i' / s)) / 2) t := by
    intro p' i' q' h1 h2 h3
    have d1 : HasDerivAt (fun r => px n c (X r)) (n * (p' - q')) t := (((h1.sub h3).const_mul (n : ℝ)).sub_const (c : ℝ)).sub_const (1 / 2)
    have d2 : HasDerivAt (fun r => py s (X r)) (i' / s) t := (h2.div_const s).sub_const (1 / 2)
    exact ⟨d1, d2, (h3.const_mul (n : ℝ)).add ((d1.mul (d2.const_add 1)).div_const 2)⟩
  obtain ⟨H1, H2⟩ := (pair_iff hn μ (X := X) (c := c) (ξ := px n c (X t)) (η := py s (X t)) hγ hs (by unfold py; field_simp; ring)
    (by unfold py; field_simp; linarith) (by unfold px; ring) hξ rfl).1 h
  generalize γ * str n μ c = G at *
  have c1 : |px n c (X t)| ≤ |py s (X t)| → HasDerivAt (fun r => px n c (X r)) (2 * G * py s (X t)) t ∧ HasDerivAt (fun r => py s (X r)) 0 t ∧
      HasDerivAt (fun r => pk n c s (X r)) (n * κ - G / 4) t := fun hle => by
    obtain ⟨h1, h2, h3, -⟩ := H1 hle
    obtain ⟨d1, d2, d3⟩ := key h1 h2 h3
    exact ⟨deriv_congr d1 (by field_simp; ring), deriv_congr d2 (by ring), deriv_congr d3 (by field_simp; ring)⟩
  have c2 : |py s (X t)| ≤ |px n c (X t)| → HasDerivAt (fun r => px n c (X r)) 0 t ∧ HasDerivAt (fun r => py s (X r)) (-(2 * G * px n c (X t))) t ∧
      HasDerivAt (fun r => pk n c s (X r)) (n * κ - G / 4) t := fun hle => by
    obtain ⟨h1, h2, h3, -⟩ := H2 hle
    obtain ⟨d1, d2, d3⟩ := key h1 h2 h3
    exact ⟨deriv_congr d1 (by ring), deriv_congr d2 (by field_simp), deriv_congr d3 (by field_simp; ring)⟩
  exact ⟨⟨fun hle => ⟨(c1 hle).1, (c1 hle).2.1⟩, fun hle => ⟨(c2 hle).1, (c2 hle).2.1⟩⟩,
    (le_total |px n c (X t)| |py s (X t)|).elim (fun hle => (c1 hle).2.2) fun hle => (c2 hle).2.2⟩

/-- A motion on the square gives a solution of Hamilton's equations. -/
theorem pairODE_asm {n : ℕ} (hn : 0 < n) {μ : ℕ → ℕ} {κ γ t : ℝ} (hγ : 0 ≤ γ) {c : ℤ} {s : ℝ} (hs : 0 < s) {k ξ η : ℝ → ℝ}
    (h : SqODE (γ * str n μ c) ξ η t) (hk : HasDerivAt k (n * κ - γ * str n μ c / 4) t) (hξ : |ξ t| < 1 / 2) :
    PairODE n μ κ γ (fun r => asm n c s (k r) (ξ r) (η r)) t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine (pair_iff hn μ (c := c) (s := s) (ξ := ξ t) (η := η t) hγ hs rfl rfl (by simp only [asm]; field_simp; ring) hξ rfl).2 ?_
  generalize γ * str n μ c = G at *
  have key : ∀ {ξ' η' : ℝ}, HasDerivAt ξ ξ' t → HasDerivAt η η' t →
      HasDerivAt (fun r => (asm n c s (k r) (ξ r) (η r)).1.1) ((n * κ - G / 4 - (ξ' * (1 + η t) + ξ t * η') / 2 + ξ') / n) t ∧
      HasDerivAt (fun r => (asm n c s (k r) (ξ r) (η r)).1.2) (s * η') t ∧
      HasDerivAt (fun r => (asm n c s (k r) (ξ r) (η r)).2.1) ((n * κ - G / 4 - (ξ' * (1 + η t) + ξ t * η') / 2) / n) t ∧
      HasDerivAt (fun r => (asm n c s (k r) (ξ r) (η r)).2.2) (s * -η') t := fun h1 h2 => by
    have d := hk.sub ((h1.mul (h2.const_add 1)).div_const 2)
    exact ⟨(d.add (h1.const_add ((c : ℝ) + 1 / 2))).div_const (n : ℝ), (h2.const_add (1 / 2)).const_mul s, d.div_const (n : ℝ),
      (h2.const_sub (1 / 2)).const_mul s⟩
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · obtain ⟨d1, d2, d3, d4⟩ := key (h.1 hle).1 (h.1 hle).2
    exact ⟨deriv_congr d1 (by field_simp; ring), deriv_congr d2 (by ring), deriv_congr d3 (by field_simp; ring), deriv_congr d4 (by ring)⟩
  · obtain ⟨d1, d2, d3, d4⟩ := key (h.2 hle).1 (h.2 hle).2
    exact ⟨deriv_congr d1 (by field_simp; ring), deriv_congr d2 (by ring), deriv_congr d3 (by field_simp; ring), deriv_congr d4 (by ring)⟩

/-! ### Uniqueness for a short time -/

/-- A motion of the pair remains on its arc for a while. In this time the sum of the actions is constant, the coordinates move on the square, and the
corrected phase moves at a known rate. -/
theorem exists_square {n : ℕ} (hn : 0 < n) {μ : ℕ → ℕ} {κ : ℝ} {γ : ℝ → ℝ} (hγ : ∀ t, 0 ≤ γ t) {X : ℝ → Pair} {a b : ℝ} {E : Set ℝ} (hab : a < b)
    (hE : E.Countable) (cX : ContinuousOn X (Icc a b)) (hX : ∀ t ∈ Ioo a b, t ∉ E → PairODE n μ κ (γ t) X t) {c : ℤ} {s : ℝ} (hs : 0 < s)
    (hsum : (X a).1.2 + (X a).2.2 = s) (hc : |px n c (X a)| < 1 / 2) :
    ∃ b', a < b' ∧ b' ≤ b ∧ (∀ t ∈ Icc a b', (X t).1.2 + (X t).2.2 = s) ∧
      Motion (fun t => γ t * str n μ c) E a b' (fun t => px n c (X t)) (fun t => py s (X t)) ∧ ContinuousOn (fun t => pk n c s (X t)) (Icc a b') ∧
      ∀ t ∈ Ioo a b', t ∉ E → HasDerivAt (fun t => pk n c s (X t)) (n * κ - γ t * str n μ c / 4) t := by
  have cpx : Continuous (px n c) := by unfold px; fun_prop
  have cpy : Continuous (py s) := by unfold py; fun_prop
  have cpk : Continuous (pk n c s) := by unfold pk px py; fun_prop
  have sum : ∀ t ∈ Icc a b, (X t).1.2 + (X t).2.2 = s := fun t ht => by
    rw [← hsum]
    exact const_of_deriv_zero (f := fun t => (X t).1.2 + (X t).2.2) (cX.fst.snd.add cX.snd.snd) hE (fun t ht htE => sum_deriv (hX t ht htE)) t ht
  obtain ⟨b', h1, h2, h3⟩ := exists_shorter hab
    (((cpx.abs.comp_continuousOn cX) a (left_mem_Icc.2 hab.le)).eventually_lt continuousWithinAt_const hc)
  have sub : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right h2
  have co := fun t (ht : t ∈ Ioo a b') (htE : t ∉ E) =>
    coords hn (hγ t) hs (hX t ⟨ht.1, ht.2.trans_le h2⟩ htE) (sum t (sub (Ioo_subset_Icc_self ht))) (h3 t (Ioo_subset_Icc_self ht))
  exact ⟨b', h1, h2, fun t ht => sum t (sub ht),
    ⟨cpx.comp_continuousOn (cX.mono sub), cpy.comp_continuousOn (cX.mono sub), fun t ht htE => (co t ht htE).1⟩,
    cpk.comp_continuousOn (cX.mono sub), fun t ht htE => (co t ht htE).2⟩

/-- Two motions of the pair that coincide at an interior point at the time `a` coincide for a while. -/
theorem pair_locally_unique {n : ℕ} (hn : 0 < n) {μ : ℕ → ℕ} {κ : ℝ} {γ : ℝ → ℝ} (hγ : ∀ t, 0 ≤ γ t) {X Y : ℝ → Pair} {a b : ℝ} {E : Set ℝ}
    (hab : a < b) (hE : E.Countable) (cX : ContinuousOn X (Icc a b)) (cY : ContinuousOn Y (Icc a b))
    (hX : ∀ t ∈ Ioo a b, t ∉ E → PairODE n μ κ (γ t) X t) (hY : ∀ t ∈ Ioo a b, t ∉ E → PairODE n μ κ (γ t) Y t) (h0 : X a = Y a)
    (hin : Inside n (X a)) : ∃ b', a < b' ∧ ∀ t ∈ Icc a b', X t = Y t := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hs, hc, -⟩ := Inside.bounds hin
  generalize ⌊(n : ℝ) * ((X a).1.1 - (X a).2.1)⌋ = c at hc
  generalize hs' : (X a).1.2 + (X a).2.2 = s at hs
  obtain ⟨b₁, hb₁, -, sX, mX, kX, dX⟩ := exists_square hn hγ hab hE cX hX hs hs' hc
  obtain ⟨b₂, hb₂, -, sY, mY, kY, dY⟩ := exists_square hn hγ hab hE cY hY hs (h0 ▸ hs') (h0 ▸ hc)
  obtain ⟨b', h1, h2, h3⟩ := (mX.mono (min_le_left b₁ b₂)).locally_unique (lt_min hb₁ hb₂) hE (mY.mono (min_le_right b₁ b₂)) (by rw [h0]) (by rw [h0])
  have l₁ := h2.trans (min_le_left _ _)
  have l₂ := h2.trans (min_le_right _ _)
  have hk := const_of_deriv_zero ((kX.mono (Icc_subset_Icc_right l₁)).sub (kY.mono (Icc_subset_Icc_right l₂))) hE fun t ht htE =>
    deriv_congr ((dX t ⟨ht.1, ht.2.trans_le l₁⟩ htE).sub (dY t ⟨ht.1, ht.2.trans_le l₂⟩ htE)) (by ring)
  refine ⟨b', h1, fun t ht => ?_⟩
  have h4 := hk t ht
  simp only [Pi.sub_apply, h0, sub_self, sub_eq_zero] at h4
  rw [← asm_coord hn' c hs.ne' (sX t ⟨ht.1, ht.2.trans l₁⟩), ← asm_coord hn' c hs.ne' (sY t ⟨ht.1, ht.2.trans l₂⟩), h4, (h3 t ht).1, (h3 t ht).2]

/-! ### The explicit motion -/

/-- The orbits of the quarter turn as curves with the parameter `σ`. -/
def orbit (n : ℕ) (c : ℤ) (s ρ k σ : ℝ) : Pair := asm n c s (k - σ / 4) (ρ * (tri σ + tri (σ + 1))) (ρ * (tri (σ + 1) - tri σ))

theorem abs_orbit_le {ρ σ : ℝ} (hρ : 0 ≤ ρ) : |ρ * (tri σ + tri (σ + 1))| ≤ ρ ∧ |ρ * (tri (σ + 1) - tri σ)| ≤ ρ := by
  have h := abs_tri_add σ
  rw [abs_mul, abs_mul, abs_of_nonneg hρ]
  exact ⟨mul_le_of_le_one_right hρ ((abs_add_le _ _).trans h.le), mul_le_of_le_one_right hρ ((abs_sub _ _).trans (by linarith))⟩

theorem quarter_asm {n : ℕ} (hn : (n : ℝ) ≠ 0) (c : ℤ) {s : ℝ} (hs : s ≠ 0) {ξ : ℝ} (hξ : |ξ| < 1 / 2) (k η : ℝ) :
    quarter n (asm n c s k ξ η) = asm n c s (k - 1 / 4) η (-ξ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hξ
  have e1 : (n : ℝ) * ((k - ξ * (1 + η) / 2 + (c + 1 / 2 + ξ)) / n - (k - ξ * (1 + η) / 2) / n) = c + 1 / 2 + ξ := by field_simp; ring
  have e2 : ⌊(c : ℝ) + 1 / 2 + ξ⌋ = c := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have e3 : s * (1 / 2 + η) + s * (1 / 2 - η) = s := by ring
  simp only [quarter, asm, e1, e2, e3, Int.fract, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- The quarter turn increases the parameter by one. -/
theorem quarter_orbit {n : ℕ} (hn : (n : ℝ) ≠ 0) (c : ℤ) {s ρ : ℝ} (hs : s ≠ 0) (hρ : 0 ≤ ρ) (hρ' : ρ < 1 / 2) (k σ : ℝ) (m : ℕ) :
    (quarter n)^[m] (orbit n c s ρ k σ) = orbit n c s ρ k (σ + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, orbit, quarter_asm hn c hs ((abs_orbit_le hρ).1.trans_lt hρ'), orbit]
    push_cast
    rw [show σ + (m + 1 : ℝ) + 1 = σ + m + 2 by ring, show σ + ((m : ℝ) + 1) = σ + m + 1 by ring, tri_add_two]
    congr 1 <;> ring

/-- Every interior point lies on an orbit. -/
theorem exists_orbit {n : ℕ} (hn : 0 < n) {x : Pair} (hx : Inside n x) :
    ∃ ρ k σ, 0 ≤ ρ ∧ ρ < 1 / 2 ∧ orbit n ⌊(n : ℝ) * (x.1.1 - x.2.1)⌋ (x.1.2 + x.2.2) ρ k σ = x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨hs, h1, h2⟩ := Inside.bounds hx
  generalize ⌊(n : ℝ) * (x.1.1 - x.2.1)⌋ = c at *
  have hc := asm_coord hn' c hs.ne' (x := x) rfl
  generalize x.1.2 + x.2.2 = s at *
  have key : ∀ ξ η : ℝ, ∃ σ, max |ξ| |η| * (tri σ + tri (σ + 1)) = ξ ∧ max |ξ| |η| * (tri (σ + 1) - tri σ) = η := by
    intro ξ η
    rcases (le_max_of_le_left (abs_nonneg ξ) : 0 ≤ max |ξ| |η|).eq_or_lt with h0 | h0
    · have hξ : ξ = 0 := abs_nonpos_iff.1 (h0 ▸ le_max_left _ _)
      have hη : η = 0 := abs_nonpos_iff.1 (h0 ▸ le_max_right _ _)
      exact ⟨0, by simp [hξ, hη], by simp [hξ, hη]⟩
    · have h3 : |ξ - η| + |ξ + η| = 2 * max |ξ| |η| := by
        rcases lt_trichotomy η ξ with h | h | h
        · rw [abs_of_pos (by linarith), sub_eq_of_lt h]; ring
        · rw [h, max_self, sub_self, abs_zero, ← two_mul, abs_mul, abs_two]; ring
        · rw [abs_sub_comm, abs_of_pos (by linarith), sub_eq_of_lt h, max_comm, add_comm η ξ]; ring
      generalize max |ξ| |η| = ρ at *
      have h4 : 0 < 2 * ρ := by linarith
      obtain ⟨σ, h5, h6⟩ := exists_tri (a := (ξ - η) / (2 * ρ)) (b := (ξ + η) / (2 * ρ))
        (by rw [abs_div, abs_div, abs_of_pos h4, ← add_div, h3, div_self h4.ne'])
      exact ⟨σ, by rw [h5, h6]; field_simp; ring, by rw [h5, h6]; field_simp; ring⟩
  obtain ⟨σ, h3, h4⟩ := key (px n c x) (py s x)
  refine ⟨max |px n c x| |py s x|, pk n c s x + σ / 4, σ, le_max_of_le_left (abs_nonneg _), max_lt h1 h2, ?_⟩
  rw [orbit, h3, h4, add_sub_cancel_right, hc]

/-- The explicit motion through an interior point, for all times. If the integral of the pulse is one, it does as many quarter turns as the strength of the
arc tells. -/
theorem exists_motion {n : ℕ} (hn : 0 < n) {μ : ℕ → ℕ} (hμ : ∀ c, 0 < μ c) (κ t₀ : ℝ) {γ : ℝ → ℝ} (hc : Continuous γ) (hγ : ∀ t, 0 ≤ γ t) {x : Pair}
    (hx : Inside n x) :
    ∃ (X : ℝ → Pair) (E : Set ℝ), Continuous X ∧ E.Countable ∧ X t₀ = x ∧ (∀ t, Inside n (X t)) ∧ (∀ t, t ∉ E → PairODE n μ κ (γ t) X t) ∧
      ∀ t, ∫ r in t₀..t, γ r = 1 → X t = ((quarter n)^[μ ⌊(n : ℝ) * lead x.1.1 x.2.1⌋₊] x).rotate (κ * (t - t₀)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨ρ, k, σ₀, hρ, hρ', ho⟩ := exists_orbit hn hx
  have hs := (Inside.bounds hx).1
  rw [digit_floor hn]
  generalize ⌊(n : ℝ) * (x.1.1 - x.2.1)⌋ = c at *
  generalize x.1.2 + x.2.2 = s at *
  have hM : 0 < str n μ c := by unfold str; exact_mod_cast hμ _
  -- the parameter of the orbit grows by the strength of the arc times the integral of the pulse
  let σ : ℝ → ℝ := fun t => σ₀ + str n μ c * ∫ r in t₀..t, γ r
  have dσ : ∀ t, HasDerivAt σ (γ t * str n μ c) t := fun t =>
    deriv_congr (((hc.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_mul (str n μ c)).const_add σ₀) (mul_comm _ _)
  have cσ : Continuous σ := continuous_iff_continuousAt.2 fun t => (dσ t).continuousAt
  have hX : ∀ t, (orbit n c s ρ k (σ t)).rotate (κ * (t - t₀)) =
      asm n c s (k - σ t / 4 + n * κ * (t - t₀)) (ρ * (tri (σ t) + tri (σ t + 1))) (ρ * (tri (σ t + 1) - tri (σ t))) := fun t => by
    simp only [orbit, asm, Pair.rotate, Prod.mk.injEq, and_true]
    constructor <;> field_simp <;> ring
  refine ⟨fun t => (orbit n c s ρ k (σ t)).rotate (κ * (t - t₀)), {t | 0 < γ t ∧ ∃ z : ℤ, σ t = z}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun t => tri (σ t) := tri_continuous.comp cσ
    have h2 : Continuous fun t => tri (σ t + 1) := tri_continuous.comp (cσ.add continuous_const)
    simp only [hX, asm]
    fun_prop
  · -- the corners are passed at countably many times, because the parameter takes every value at most once while the pulse is on
    have hsub : {t | 0 < γ t ∧ ∃ z : ℤ, σ t = z} ⊆ ⋃ z : ℤ, {t | 0 < γ t ∧ σ t = z} := fun t ⟨h, z, hz⟩ => mem_iUnion.2 ⟨z, h, hz⟩
    refine (countable_iUnion fun z => Subsingleton.countable ?_).mono hsub
    have key : ∀ t t' : ℝ, 0 < γ t → t < t' → σ t < σ t' := fun t t' h1 h2 => by
      have h3 : 0 < ∫ r in t..t', γ r := intervalIntegral.integral_pos h2 hc.continuousOn (fun r _ => hγ r) ⟨t, left_mem_Icc.2 h2.le, h1⟩
      have h4 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable t₀ t) (hc.intervalIntegrable (μ := volume) t t')
      have h5 := mul_pos hM h3
      simp only [σ, ← h4, mul_add]
      linarith
    intro t ht t' ht'
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd (ht.2.trans ht'.2.symm) (key t t' ht.1 h).ne
    · exact h
    · exact absurd (ht'.2.trans ht.2.symm) (key t' t ht'.1 h).ne
  · simp [σ, ho, Pair.rotate]
  · intro t
    obtain ⟨h1, h2⟩ := abs_orbit_le (ρ := ρ) (σ := σ t) hρ
    obtain ⟨h3, h4⟩ := abs_lt.1 (h1.trans_lt hρ')
    obtain ⟨h5, h6⟩ := abs_lt.1 (h2.trans_lt hρ')
    simp only [hX]
    refine ⟨mul_pos hs (by linarith), mul_pos hs (by linarith), fun z hz => ?_⟩
    rw [show (n : ℝ) * (_ - _) = c + 1 / 2 + ρ * (tri (σ t) + tri (σ t + 1)) by simp only [asm]; field_simp; ring] at hz
    have h7 : c < z := by exact_mod_cast (by linarith : (c : ℝ) < z)
    have h8 : z < c + 1 := by exact_mod_cast (by linarith : (z : ℝ) < c + 1)
    omega
  · intro t ht
    simp only [hX]
    refine pairODE_asm hn (hγ t) hs (sqODE_tri hρ (dσ t) ?_) ?_ ((abs_orbit_le hρ).1.trans_lt hρ')
    · by_cases h : 0 < γ t
      · exact Or.inr fun z hz => ht ⟨h, z, hz⟩
      · exact Or.inl (by rw [le_antisymm (not_lt.1 h) (hγ t), zero_mul])
    · exact deriv_congr ((((dσ t).div_const 4).const_sub k).add (((hasDerivAt_id t).sub_const t₀).const_mul (n * κ))) (by ring)
  · intro t ht
    simp only [σ, ht, mul_one]
    rw [str, ← quarter_orbit hn' c hs.ne' hρ hρ', ho]

end PulseAux

open PulseAux

/-- There is a motion from every interior point: the point `(w, u)` of the unit square moves along its concentric square. Hamilton's equations hold except at
the countably many times at which it passes a corner while the pulse is on. -/
theorem pulseExists : PulseExists := by
  intro n μ κ t₀ γ x hn hμ hc hγ hx
  obtain ⟨X, E, h1, h2, h3, h4, h5, -⟩ := exists_motion hn hμ κ t₀ hc hγ hx
  exact ⟨X, E, h1, h2, h3, h4, h5⟩

/-- Every motion during a pulse with integral one that starts on the arc `c` does `μ c` quarter turns, whatever the shape of the pulse, and it ends inside. -/
theorem pulseUnique : PulseUnique := by
  intro n μ κ t₀ t₁ γ X E hn hμ ht hc hγ hint cX hE hX hin
  obtain ⟨Y, E', h1, h2, h3, h4, h5, h6⟩ := exists_motion hn hμ κ t₀ hc hγ hin
  -- the set of times at which `X` is the explicit motion `Y` is closed, and open to the right
  have key : Icc t₀ t₁ ⊆ {t | X t = Y t} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h3.symm ?_
    · rw [inter_comm]
      exact (cX.prodMk h1.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    · rintro a ⟨ha, ha1, ha2⟩
      obtain ⟨b', h7, h8⟩ := pair_locally_unique hn hγ ha2 (hE.union h2) (cX.mono (Icc_subset_Icc_left ha1)) h1.continuousOn
        (fun t ht htE => hX t ⟨ha1.trans_lt ht.1, ht.2⟩ fun h => htE (Or.inl h)) (fun t _ htE => h5 t fun h => htE (Or.inr h)) ha
        (by rw [show X a = Y a from ha]; exact h4 a)
      exact mem_of_superset (Icc_mem_nhdsGT h7) h8
  rw [show X t₁ = Y t₁ from key (right_mem_Icc.2 ht)]
  exact ⟨h6 t₁ hint, h4 t₁⟩

end Osc
