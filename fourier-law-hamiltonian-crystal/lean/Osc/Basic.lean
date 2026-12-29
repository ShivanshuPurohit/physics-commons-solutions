import Osc.Defs

/-! Auxiliary definitions that all proof files share. -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ}

/-- The other atom of the pair to which `a` belongs in slot `k`. -/
def partner (k : ℕ) (a : Atom ℓ) : Atom ℓ := if isFirst k a then second k (pairOf k a) else first k (pairOf k a)

/-- Actions after slot `k` if the digits of the pairs are `c`. -/
def slotJ (k : ℕ) (c : ZMod ℓ → Fin P.N) (J : Field ℓ) : Field ℓ := fun a =>
  if isFirst k a then share P (c (pairOf k a)) (J (first k (pairOf k a))) (J (second k (pairOf k a)))
  else J (first k (pairOf k a)) + J (second k (pairOf k a)) - share P (c (pairOf k a)) (J (first k (pairOf k a))) (J (second k (pairOf k a)))

/-- Average over all digit vectors `c` of the images of `ν` under `g c`. -/
def avg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [NeZero ℓ] (g : (ZMod ℓ → Fin P.N) → α → β) (ν : Measure α) : Measure β :=
  ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ • ∑ c : ZMod ℓ → Fin P.N, Measure.map (g c) ν

/-- Law of the actions after `k` slots when the digits are independent and uniform. -/
def law [NeZero ℓ] (ν : Measure (Field ℓ)) : ℕ → Measure (Field ℓ)
  | 0 => ν
  | k + 1 => avg P (slotJ P (k + 1)) (law ν k)

/-- **The digits of a slot are fresh.** Let the phases be independent and uniform, and independent of the actions and of any further random variable `b`
(for instance the whole past of the energies). After a slot the phases are again independent and uniform and independent of `b` and the new actions, and the
new actions arise from the old ones by digits that are independent, uniform, and independent of `b` and the old actions. Proved in `Digits`. -/
def FreshDigits (P : Params) : Prop :=
  ∀ (ℓ : ℕ) (_ : NeZero ℓ) (β : Type) (_ : MeasurableSpace β) (k : ℕ) (ν : Measure (β × Field ℓ)), IsFiniteMeasure ν →
    Measurable (slotMap P k : State ℓ → State ℓ) ∧
    Measure.map (fun w : Field ℓ × (β × Field ℓ) => ((slotMap P k (w.1, w.2.2)).1, (w.2.1, (slotMap P k (w.1, w.2.2)).2))) ((phases ℓ).prod ν)
      = (phases ℓ).prod (avg P (fun c v => (v.1, slotJ P k c v.2)) ν)

/-- Test functions on the atoms. -/
abbrev Obs (ℓ : ℕ) := Atom ℓ → ℂ

/-- Actions tested with `f`. -/
def Q [NeZero ℓ] (f : Obs ℓ) (J : Field ℓ) : ℂ := ∑ a, f a * (J a : ℂ)

/-- One step of the random walk of the energy, acting on test functions. -/
def Pop (k : ℕ) (f : Obs ℓ) : Obs ℓ := fun a => ((1 - P.σ : ℝ) : ℂ) * f a + (P.σ : ℂ) * f (partner k a)

/-- `Pop 1 (Pop 2 (... (Pop k f)))` -/
def down : ℕ → Obs ℓ → Obs ℓ
  | 0, f => f
  | k + 1, f => down k (Pop P (k + 1) f)

/-- Sum of the squared differences of `f` over the pairs of slot `k`. -/
def grad [NeZero ℓ] (k : ℕ) (f : Obs ℓ) : ℝ≥0∞ := ∑ x : ZMod ℓ, ‖f (first k x) - f (second k x)‖ₑ ^ 2

/-- Sum of `grad` over the slots `k, k-1, ..., 1` along `down`. -/
def gradSum [NeZero ℓ] : ℕ → Obs ℓ → ℝ≥0∞
  | 0, _ => 0
  | k + 1, f => grad (k + 1) f + gradSum k (Pop P (k + 1) f)

/-- The plane wave with wave number `j` and coefficients `a.1` on the even and `a.2` on the odd sites. -/
def wave (j : ℤ) (a : ℂ × ℂ) : Obs ℓ := fun x => (if x.2 then a.2 else a.1) * Complex.exp (2 * Real.pi * Complex.I * j * (place x : ℝ))

/-- `Pop` on plane waves, `ε = π j / ℓ`. -/
def sym (ε : ℝ) (k : ℕ) (a : ℂ × ℂ) : ℂ × ℂ :=
  let s : ℝ := if Even k then -1 else 1
  (((1 - P.σ : ℝ) : ℂ) * a.1 + (P.σ : ℂ) * Complex.exp ((s * ε : ℝ) * Complex.I) * a.2,
   (P.σ : ℂ) * Complex.exp (-(s * ε : ℝ) * Complex.I) * a.1 + ((1 - P.σ : ℝ) : ℂ) * a.2)

/-- `sym 1 (sym 2 (... (sym k a)))` -/
def symDown (ε : ℝ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, a => a
  | k + 1, a => symDown ε k (sym P ε (k + 1) a)

/-- The initial state is regular: up to all times no pair starts a contact with a lead on the boundary of an arc or with an atom at rest. Almost every state is regular. -/
def Regular [NeZero ℓ] (z : State ℓ) : Prop :=
  (∀ a, z.1 a ∈ Set.Ico (0 : ℝ) 1) ∧ (∀ a, 0 < z.2 a) ∧
  ∀ (k : ℕ) (x : ZMod ℓ) (i : ℤ), (P.N : ℝ) * lead ((run P k z).1 (first (k + 1) x)) ((run P k z).1 (second (k + 1) x)) ≠ i

section pairs
variable (k : ℕ)

@[simp] theorem pairOf_first (x : ZMod ℓ) : pairOf k (first k x) = x := by unfold pairOf first; split_ifs <;> simp_all
@[simp] theorem pairOf_second (x : ZMod ℓ) : pairOf k (second k x) = x := by unfold pairOf second; split_ifs <;> simp_all
@[simp] theorem isFirst_first (x : ZMod ℓ) : isFirst k (first k x) := by simp [isFirst]
theorem first_ne_second (x y : ZMod ℓ) : (first k x : Atom ℓ) ≠ second k y := by unfold first second; split_ifs <;> simp
@[simp] theorem not_isFirst_second (x : ZMod ℓ) : ¬ isFirst k (second k x) := by
  simp only [isFirst, pairOf_second]; exact fun h => first_ne_second k x x h.symm
theorem eq_second_of_not_isFirst {a : Atom ℓ} (h : ¬ isFirst k a) : a = second k (pairOf k a) := by
  obtain ⟨x, t⟩ := a; revert h; unfold isFirst first second pairOf; split_ifs <;> cases t <;> simp_all
@[simp] theorem partner_first (x : ZMod ℓ) : partner k (first k x) = second k x := by simp [partner]
@[simp] theorem partner_second (x : ZMod ℓ) : partner k (second k x) = first k x := by simp [partner]
theorem partner_partner (a : Atom ℓ) : partner k (partner k a) = a := by
  by_cases h : isFirst k a
  · have : a = first k (pairOf k a) := h
    rw [this]; simp
  · rw [eq_second_of_not_isFirst k h]; simp

/-- The atoms are the first and the second atoms of the pairs of slot `k`. -/
def pairEquiv : ZMod ℓ × Bool ≃ Atom ℓ where
  toFun p := if p.2 then second k p.1 else first k p.1
  invFun a := (pairOf k a, !decide (isFirst k a))
  left_inv p := by obtain ⟨x, t⟩ := p; cases t <;> simp
  right_inv a := by
    by_cases h : isFirst k a
    · simp [h]; exact h.symm
    · simp [h]; exact (eq_second_of_not_isFirst k h).symm

theorem sum_pairs [NeZero ℓ] {E : Type*} [AddCommMonoid E] (f : Atom ℓ → E) :
    ∑ a, f a = ∑ x : ZMod ℓ, (f (first k x) + f (second k x)) := by
  rw [← (pairEquiv (ℓ := ℓ) k).sum_comp f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [pairEquiv, add_comm]

end pairs

theorem digit_lt (p q : ℝ) : digit P p q < P.N := by
  have hN : (0 : ℝ) < P.N := by have := P.hN; positivity
  have h0 : 0 ≤ lead p q := Int.fract_nonneg _
  have h1 : lead p q < 1 := Int.fract_lt_one _
  unfold digit
  rw [Nat.floor_lt (mul_nonneg hN.le h0)]
  nlinarith

/-- The digits of the pairs in slot `k`. -/
def digits (k : ℕ) (φ : Field ℓ) : ZMod ℓ → Fin P.N := fun x => ⟨digit P (φ (first k x)) (φ (second k x)), digit_lt P _ _⟩

theorem slotMap_snd (k : ℕ) (z : State ℓ) : (slotMap P k z).2 = slotJ P k (digits P k z.1) z.2 := by
  funext a
  simp only [slotMap, slotJ, meet, contact, digits]

namespace Params
variable (P : Params)
theorem N_pos : (0 : ℝ) < P.N := by have := P.hN; positivity
theorem two_le_N : (2 : ℝ) ≤ P.N := by exact_mod_cast P.hN
theorem σ_pos : 0 < P.σ := by
  have h := P.two_le_N; unfold σ; apply div_pos <;> linarith
theorem σ_lt_half : P.σ < 1 / 2 := by
  have h := P.two_le_N; unfold σ; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
theorem σ_lt_one : P.σ < 1 := by have := P.σ_lt_half; linarith
theorem D_pos : 0 < P.D := by
  have h := P.two_le_N; unfold D; apply div_pos <;> linarith
/-- `D = σ/(2(1-σ))` -/
theorem D_eq : P.D = P.σ / (2 * (1 - P.σ)) := by
  have h := P.two_le_N
  have h1 : (P.N : ℝ) ≠ 0 := by linarith
  have h2 : (P.N : ℝ) + 1 ≠ 0 := by linarith
  have h3 : 1 - P.σ = ((P.N : ℝ) + 1) / (2 * P.N) := by unfold σ; field_simp; ring
  rw [h3]; unfold D σ; field_simp
/-- `2σ - 1 = -1/N` -/
theorem two_σ_sub_one : 2 * P.σ - 1 = -1 / P.N := by
  have h1 : (P.N : ℝ) ≠ 0 := P.N_pos.ne'
  unfold σ; field_simp; ring
end Params

end Osc
