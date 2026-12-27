import Osc.Basic

/-! One pulse of the pair energy on one pair of atoms: definitions and the two statements that `Pulse` proves and `Ring` uses.

The pair energy of a pulse is `-(2π/n) γ(t) μ(c) V_n` with the arc `c = ⌊n r⌋`, `r = p - q` modulo one. In the coordinates `w = {n r}`, `u = i/(i+j)` the function `V_n` is
`(i+j) min (u(1-u), w(1-w))`, so its level lines are concentric squares, and all points of the unit square move along them at a rate that brings them forward by one side
per unit of `∫ γ μ(c)`. -/

open MeasureTheory

noncomputable section
namespace Osc

/-- A pair of atoms: phase and action of the first atom, phase and action of the second atom. -/
abbrev Pair := (ℝ × ℝ) × (ℝ × ℝ)

/-- The energy of a pulse apart from the factor `-(2π/n) γ(t)`. -/
def W (n : ℕ) (μ : ℕ → ℕ) (p i q j : ℝ) : ℝ := μ ⌊(n : ℝ) * lead p q⌋₊ * V n p i q j

/-- Hamilton's equations at time `t` for the pair with the energy `2πκ (i + j) - (2π/n) γ W`, where `γ` is the value of the pulse at the time `t`. -/
def PairODE (n : ℕ) (μ : ℕ → ℕ) (κ γ : ℝ) (X : ℝ → Pair) (t : ℝ) : Prop :=
  (∃ a, HasDerivAt (fun v => γ * W n μ (X t).1.1 v (X t).2.1 (X t).2.2) a (X t).1.2 ∧ HasDerivAt (fun s => (X s).1.1) (κ - a / n) t) ∧
  (∃ a, HasDerivAt (fun v => γ * W n μ v (X t).1.2 (X t).2.1 (X t).2.2) a (X t).1.1 ∧ HasDerivAt (fun s => (X s).1.2) (a / n) t) ∧
  (∃ a, HasDerivAt (fun v => γ * W n μ (X t).1.1 (X t).1.2 (X t).2.1 v) a (X t).2.2 ∧ HasDerivAt (fun s => (X s).2.1) (κ - a / n) t) ∧
  (∃ a, HasDerivAt (fun v => γ * W n μ (X t).1.1 (X t).1.2 v (X t).2.2) a (X t).2.1 ∧ HasDerivAt (fun s => (X s).2.2) (a / n) t)

/-- A quarter turn clockwise of the square `(w, u)`, together with the phases. -/
def quarter (n : ℕ) (x : Pair) : Pair :=
  let s := x.1.2 + x.2.2
  let u := x.1.2 / s
  let w := Int.fract (n * (x.1.1 - x.2.1))
  let q' := x.2.1 - u * (1 - w) / n
  ((q' + (⌊(n : ℝ) * (x.1.1 - x.2.1)⌋ + u) / n, (1 - w) * s), (q', w * s))

/-- Both atoms move, and no arc boundary is met. -/
def Inside (n : ℕ) (x : Pair) : Prop := 0 < x.1.2 ∧ 0 < x.2.2 ∧ ∀ z : ℤ, (n : ℝ) * (x.1.1 - x.2.1) ≠ z

/-- Both phases are shifted by `a`. -/
def Pair.rotate (a : ℝ) (x : Pair) : Pair := ((x.1.1 + a, x.1.2), (x.2.1 + a, x.2.2))

/-- Every motion during a pulse with integral one does the right number of quarter turns, whatever the shape of the pulse. -/
def PulseUnique : Prop :=
  ∀ (n : ℕ) (μ : ℕ → ℕ) (κ t₀ t₁ : ℝ) (γ : ℝ → ℝ) (X : ℝ → Pair) (E : Set ℝ), 0 < n → (∀ c, 0 < μ c) → t₀ ≤ t₁ → Continuous γ → (∀ t, 0 ≤ γ t) →
    ∫ t in t₀..t₁, γ t = 1 → ContinuousOn X (Set.Icc t₀ t₁) → E.Countable → (∀ t ∈ Set.Ioo t₀ t₁, t ∉ E → PairODE n μ κ (γ t) X t) → Inside n (X t₀) →
    X t₁ = ((quarter n)^[μ ⌊(n : ℝ) * lead (X t₀).1.1 (X t₀).2.1⌋₊] (X t₀)).rotate (κ * (t₁ - t₀)) ∧ Inside n (X t₁)

/-- There is a motion from every interior point. -/
def PulseExists : Prop :=
  ∀ (n : ℕ) (μ : ℕ → ℕ) (κ t₀ : ℝ) (γ : ℝ → ℝ) (x : Pair), 0 < n → (∀ c, 0 < μ c) → Continuous γ → (∀ t, 0 ≤ γ t) → Inside n x →
    ∃ (X : ℝ → Pair) (E : Set ℝ), Continuous X ∧ E.Countable ∧ X t₀ = x ∧ (∀ t, Inside n (X t)) ∧ ∀ t, t ∉ E → PairODE n μ κ (γ t) X t

end Osc
