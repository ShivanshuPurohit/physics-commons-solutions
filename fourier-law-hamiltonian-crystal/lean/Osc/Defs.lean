import Mathlib

/-!
# The crystal of oscillators in one dimension: definitions

Units: Boltzmann's constant, the lattice constant and the duration of a slot are 1. The angle `θ` of the clock grows by 1 in every slot, so a turn has the length 2.
The ring has `2 ℓ` atoms. The atom `(x, false)` sits at the site `2 x`, the atom `(x, true)` at the site `2 x + 1`.
An atom has a phase `φ`, measured in turns, and an action `J ≥ 0`. Its energy is `ω J`. The canonical form is `2 π ∑ dφ ∧ dJ + dθ ∧ dI`.
Slots are counted from 1. In odd slots the sites `2 x` and `2 x + 1` meet, in even slots the sites `2 x + 1` and `2 x + 2`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Osc

/-- The constants of the crystal. -/
structure Params where
  /-- number of arcs, `2` for the rule "the atom that is ahead doubles its lead and gives half of its energy to the other one" -/
  N : ℕ
  /-- strength of the first pulse on each arc, `1` for the simplest crystal -/
  m : ℕ → ℕ
  /-- strength of the quartic pair energy, by which the energies act on the phases -/
  b : ℝ
  /-- frequency of all atoms -/
  ω : ℝ
  hN : 2 ≤ N
  hm : ∀ c, m c % 4 = 1
  hω : 0 < ω

namespace Params
variable (P : Params)

/-- mean fraction of the energy difference that passes in a contact -/
def σ : ℝ := ((P.N : ℝ) - 1) / (2 * P.N)
/-- diffusion constant per slot, lattice constant 1; this is also the conductivity, because the heat capacity per site is 1 -/
def D : ℝ := ((P.N : ℝ) - 1) / (2 * (P.N + 1))

end Params

/-- The atoms of the ring: `(x, false)` is the site `2 x`, `(x, true)` the site `2 x + 1`. -/
abbrev Atom (ℓ : ℕ) := ZMod ℓ × Bool
/-- A real number for every atom. -/
abbrev Field (ℓ : ℕ) := Atom ℓ → ℝ
/-- The state of the crystal: phases (in turns) and actions. -/
abbrev State (ℓ : ℕ) := Field ℓ × Field ℓ

variable (P : Params) {ℓ : ℕ}

/-! ## The contact rule -/

/-- The lead of a phase `p` over a phase `q`, a number in `[0,1)`. -/
def lead (p q : ℝ) : ℝ := Int.fract (p - q)

/-- The digit of a contact: the arc `c` in which the lead of the first atom lies. -/
def digit (p q : ℝ) : ℕ := ⌊(P.N : ℝ) * lead p q⌋₊

/-- The constant by which the phases are shifted on the arc `c`, including the rotation `ω/2π` of a free atom during a slot. -/
def shift (c : ℕ) : ℝ := ((2 * (c : ℝ) + 1) ^ 2 - P.m c) / (4 * P.N) + P.ω / (2 * Real.pi)

/-- New action of the first atom, if the digit is `c` and the actions were `i` (first atom) and `j` (second atom). -/
def share (c : ℕ) (i j : ℝ) : ℝ := (i + c * (i + j)) / P.N

/-- The contact rule. The first atom has phase `p` and action `i`, the second one phase `q` and action `j`. The result is
`((phase, action) of the first atom, (phase, action) of the second atom)`. -/
def contact (p i q j : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let c := digit P p q
  let q' := q - c * lead p q + shift P c - P.b * (i + j)
  ((Int.fract (q' + P.N * lead p q), share P c i j), (Int.fract q', i + j - share P c i j))

/-- The first atom of the pair `x` in slot `k`. -/
def first (k : ℕ) (x : ZMod ℓ) : Atom ℓ := if Even k then (x, true) else (x, false)
/-- The second atom of the pair `x` in slot `k`, its right neighbour. -/
def second (k : ℕ) (x : ZMod ℓ) : Atom ℓ := if Even k then (x + 1, false) else (x, true)
/-- The number of the pair to which an atom belongs in slot `k`. -/
def pairOf (k : ℕ) (a : Atom ℓ) : ZMod ℓ := if Even k then (if a.2 then a.1 else a.1 - 1) else a.1
/-- Is the atom the first one of its pair in slot `k`? -/
def isFirst (k : ℕ) (a : Atom ℓ) : Prop := a = first k (pairOf k a)

instance (k : ℕ) (a : Atom ℓ) : Decidable (isFirst k a) := by unfold isFirst; infer_instance

/-- The contact of the pair `x` in slot `k`. -/
def meet (k : ℕ) (z : State ℓ) (x : ZMod ℓ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  contact P (z.1 (first k x)) (z.2 (first k x)) (z.1 (second k x)) (z.2 (second k x))

/-- One slot of the crystal. -/
def slotMap (k : ℕ) (z : State ℓ) : State ℓ :=
  (fun a => if isFirst k a then (meet P k z (pairOf k a)).1.1 else (meet P k z (pairOf k a)).2.1,
   fun a => if isFirst k a then (meet P k z (pairOf k a)).1.2 else (meet P k z (pairOf k a)).2.2)

/-- The first `k` slots. -/
def run : ℕ → State ℓ → State ℓ
  | 0 => id
  | k + 1 => slotMap P (k + 1) ∘ run k

/-! ## Gibbs states -/

/-- Uniform law on `[0,1)`. -/
def unif : Measure ℝ := volume.restrict (Set.Ico 0 1)

/-- Independent uniform phases of all atoms. -/
def phases (ℓ : ℕ) [NeZero ℓ] : Measure (Field ℓ) := Measure.pi fun _ => unif

/-- Independent actions with exponential laws, such that the mean energy of the atom `a` is `t a`. -/
def actions [NeZero ℓ] (t : Field ℓ) : Measure (Field ℓ) := Measure.pi fun a => ProbabilityTheory.expMeasure (P.ω / t a)

/-- Place of an atom on the circle of length 1. -/
def place (a : Atom ℓ) : ℝ := (2 * (a.1.val : ℝ) + if a.2 then 1 else 0) / (2 * ℓ)

/-- The local Gibbs state with the temperature profile `T₀`. -/
def localGibbs [NeZero ℓ] (T₀ : ℝ → ℝ) : Measure (State ℓ) := (phases ℓ).prod (actions P fun a => T₀ (place a))

/-- The energy profile tested with `f`: mean over the atoms of `f(place) * energy`. -/
def profile [NeZero ℓ] (f : ℝ → ℝ) (J : Field ℓ) : ℝ := (2 * (ℓ : ℝ))⁻¹ * ∑ a : Atom ℓ, f (place a) * (P.ω * J a)

/-! ## Statements for the contact rule -/

/-- Classical solution of the heat equation `∂T/∂s = D ∂²T/∂x²` on the circle of length 1, continuous up to `s = 0`. -/
structure HeatSolution (D : ℝ) (T : ℝ → ℝ → ℝ) : Prop where
  periodic : ∀ s x, T s (x + 1) = T s x
  cont : ContinuousOn (fun z : ℝ × ℝ => T z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  eqn : ∃ T' T'' : ℝ → ℝ → ℝ, (∀ s, 0 < s → ∀ x, HasDerivAt (T s) (T' s x) x ∧ HasDerivAt (T' s) (T'' s x) x ∧
      HasDerivAt (fun r => T r x) (D * T'' s x) s) ∧
    ContinuousOn (fun z : ℝ × ℝ => T'' z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ)

/-- **Heat equation.** For every classical solution `T` with positive initial temperature, started in the local Gibbs state with the profile `T 0`,
the energy profile converges in mean square to `T`, uniformly for `k ≤ S (2ℓ)²` slots. The integral is a lower Lebesgue integral, so nothing is hidden
by a convention about functions that are not integrable. -/
def HeatEquationStatement (P : Params) : Prop :=
  ∀ T : ℝ → ℝ → ℝ, HeatSolution P.D T → (∀ x, 0 < T 0 x) →
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (x + 1) = f x) →
  ∀ S : ℝ, ∀ ε : ℝ, 0 < ε → ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ, ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
    ∫⁻ z : State ℓ, ENNReal.ofReal
        ((profile P f (run P k z).2 - ∫ x in (0 : ℝ)..1, f x * T (k / (2 * ℓ) ^ 2) x) ^ 2) ∂(localGibbs P (T 0))
      ≤ ENNReal.ofReal ε

/-- Energy that passes in slot `k` from the first to the second atoms of all pairs, that is, one lattice constant to the right. -/
def current [NeZero ℓ] (k : ℕ) (z : State ℓ) : ℝ :=
  ∑ x : ZMod ℓ, P.ω * ((run P (k - 1) z).2 (first k x) - (run P k z).2 (first k x))

/-- **Green–Kubo formula, correlations.** In equilibrium at temperature `T` the energies that pass in the slots `j < k` have the covariance
`2 ℓ T² σ² (-1/N)^(k-j-1)`, and the energy that passes in one slot has the variance `2 ℓ T² σ`. -/
def CorrelationStatement (P : Params) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ j : ℕ, 1 ≤ j →
    (∫ z : State ℓ, current P j z ^ 2 ∂(localGibbs P fun _ => T)) = 2 * ℓ * T ^ 2 * P.σ ∧
    ∀ n : ℕ, (∫ z : State ℓ, current P j z * current P (j + 1 + n) z ∂(localGibbs P fun _ => T))
      = 2 * ℓ * T ^ 2 * P.σ ^ 2 * (-1 / (P.N : ℝ)) ^ n

/-- **Green–Kubo formula.** The sum over all later slots, with half of the term of the same slot, is the conductivity `D` of the heat equation, and so is
the limit of `E (∑ current)² / (2 K (2ℓ) T²)`, for every size of the ring. -/
def GreenKuboStatement (P : Params) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ℓ : ℕ, ∀ _ : NeZero ℓ,
    (∀ j : ℕ, 1 ≤ j → HasSum (fun n : ℕ => ∫ z : State ℓ, current P j z * current P (j + 1 + n) z ∂(localGibbs P fun _ => T))
      (2 * ℓ * T ^ 2 * P.D - (∫ z : State ℓ, current P j z ^ 2 ∂(localGibbs P fun _ => T)) / 2)) ∧
    Filter.Tendsto (fun K : ℕ => (2 * K * (2 * ℓ) * T ^ 2)⁻¹ *
        ∫ z : State ℓ, (∑ k ∈ Finset.Icc 1 K, current P k z) ^ 2 ∂(localGibbs P fun _ => T))
      Filter.atTop (nhds P.D)

/-! ## The Hamiltonian -/

/-- The three pulses of a slot, as functions of the angle of the clock: period 2, zero except on one third of the first slot each, integral one. -/
structure Pulses where
  g₁ : ℝ → ℝ
  g₂ : ℝ → ℝ
  g₃ : ℝ → ℝ
  diff₁ : Differentiable ℝ g₁
  diff₂ : Differentiable ℝ g₂
  diff₃ : Differentiable ℝ g₃
  nonneg : ∀ θ, 0 ≤ g₁ θ ∧ 0 ≤ g₂ θ ∧ 0 ≤ g₃ θ
  periodic : ∀ θ, g₁ (θ + 2) = g₁ θ ∧ g₂ (θ + 2) = g₂ θ ∧ g₃ (θ + 2) = g₃ θ
  supp₁ : ∀ θ ∈ Set.Icc (0 : ℝ) 2, 1 / 3 ≤ θ → g₁ θ = 0
  supp₂ : ∀ θ ∈ Set.Icc (0 : ℝ) 2, (θ ≤ 1 / 3 ∨ 2 / 3 ≤ θ) → g₂ θ = 0
  supp₃ : ∀ θ ∈ Set.Icc (0 : ℝ) 2, (θ ≤ 2 / 3 ∨ 1 ≤ θ) → g₃ θ = 0
  int₁ : ∫ θ in (0 : ℝ)..1, g₁ θ = 1
  int₂ : ∫ θ in (0 : ℝ)..1, g₂ θ = 1
  int₃ : ∫ θ in (0 : ℝ)..1, g₃ θ = 1

/-- The function `V_n = min (J_x J_y / (J_x + J_y), (J_x + J_y) {n r} (1 - {n r}))` with `r = φ_x - φ_y`. -/
def V (n : ℕ) (p i q j : ℝ) : ℝ :=
  min (i * j / (i + j)) ((i + j) * (Int.fract (n * (p - q)) * (1 - Int.fract (n * (p - q)))))

/-- The pair energy (with the opposite sign) when the angle of the clock, counted from the beginning of the slot of the pair, is `θ`. -/
def pairEnergy (g : Pulses) (θ p i q j : ℝ) : ℝ :=
  2 * Real.pi / P.N * P.m (digit P p q) * g.g₁ θ * V P.N p i q j + 6 * Real.pi * g.g₂ θ * V 1 p i q j + Real.pi * P.b * g.g₃ θ * (i + j) ^ 2

/-- State of crystal and clock: angle and action of the clock, phases and actions of the atoms. -/
@[ext] structure Full (ℓ : ℕ) where
  θ : ℝ
  I : ℝ
  φ : Field ℓ
  J : Field ℓ

/-- **The Hamiltonian.** Clock, atoms, and the pair energies of the two slots of a turn. It does not depend on time. -/
def H [NeZero ℓ] (g : Pulses) (s : Full ℓ) : ℝ :=
  s.I + P.ω * ∑ a, s.J a
    - ∑ x : ZMod ℓ, pairEnergy P g s.θ (s.φ (first 1 x)) (s.J (first 1 x)) (s.φ (second 1 x)) (s.J (second 1 x))
    - ∑ x : ZMod ℓ, pairEnergy P g (s.θ - 1) (s.φ (first 2 x)) (s.J (first 2 x)) (s.φ (second 2 x)) (s.J (second 2 x))

/-- Hamilton's equations for a function `H` hold for the curve `X` at time `t`: all partial derivatives of `H` that occur exist, and the curve has the
derivative that they prescribe. The form is `dθ ∧ dI + 2 π ∑ dφ ∧ dJ`. -/
def HamiltonAt (H : Full ℓ → ℝ) (X : ℝ → Full ℓ) (t : ℝ) : Prop :=
  (∃ a, HasDerivAt (fun v => H { X t with I := v }) a (X t).I ∧ HasDerivAt (fun s => (X s).θ) a t) ∧
  (∃ a, HasDerivAt (fun v => H { X t with θ := v }) a (X t).θ ∧ HasDerivAt (fun s => (X s).I) (-a) t) ∧
  ∀ c : Atom ℓ,
    (∃ a, HasDerivAt (fun v => H { X t with J := Function.update (X t).J c v }) a ((X t).J c) ∧
      HasDerivAt (fun s => (X s).φ c) (a / (2 * Real.pi)) t) ∧
    (∃ a, HasDerivAt (fun v => H { X t with φ := Function.update (X t).φ c v }) a ((X t).φ c) ∧
      HasDerivAt (fun s => (X s).J c) (-a / (2 * Real.pi)) t)

/-- A motion of crystal and clock: a continuous curve on `[0,∞)` that satisfies Hamilton's equations except at countably many times. The exceptional times
are those at which the continuous function `H` has no derivative along one of the coordinates. -/
def IsMotion [NeZero ℓ] (g : Pulses) (X : ℝ → Full ℓ) : Prop :=
  (ContinuousOn (fun t => (X t).θ) (Set.Ici 0) ∧ ContinuousOn (fun t => (X t).I) (Set.Ici 0) ∧
    (∀ a, ContinuousOn (fun t => (X t).φ a) (Set.Ici 0)) ∧ ∀ a, ContinuousOn (fun t => (X t).J a) (Set.Ici 0)) ∧
  ∃ E : Set ℝ, E.Countable ∧ ∀ t, 0 < t → t ∉ E → HamiltonAt (H P g) X t

/-- The motion starts with the crystal in the state `z`, the clock at the angle `0`, and some action of the clock. -/
def StartsAt (X : ℝ → Full ℓ) (z : State ℓ) : Prop := (X 0).θ = 0 ∧ (X 0).φ = z.1 ∧ (X 0).J = z.2

end Osc
