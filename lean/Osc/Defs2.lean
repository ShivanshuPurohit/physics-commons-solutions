import Osc.Basic

/-! # Statements about local equilibrium and about a conductor between two reservoirs -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ}

/-! ## Local equilibrium -/

/-- A solution of the heat equation on the circle of length 1 with bounded derivatives up to the order four, up to the time zero. -/
structure SmoothSolution (D : ℝ) (T : ℝ → ℝ → ℝ) : Prop where
  periodic : ∀ s x, T s (x + 1) = T s x
  smooth : ∃ T₁ T₂ T₃ T₄ : ℝ → ℝ → ℝ, ∃ B : ℝ, ∀ s, 0 ≤ s → ∀ x,
    HasDerivAt (T s) (T₁ s x) x ∧ HasDerivAt (T₁ s) (T₂ s x) x ∧ HasDerivAt (T₂ s) (T₃ s x) x ∧ HasDerivAt (T₃ s) (T₄ s x) x ∧
    HasDerivWithinAt (fun r => T r x) (D * T₂ s x) (Set.Ici 0) s ∧ HasDerivWithinAt (fun r => T₂ r x) (D * T₄ s x) (Set.Ici 0) s ∧
    |T s x| ≤ B ∧ |T₁ s x| ≤ B ∧ |T₂ s x| ≤ B ∧ |T₃ s x| ≤ B ∧ |T₄ s x| ≤ B

/-- The shadow of the crystal: energies in units of the local temperature at time zero, which are then moved by the same digits as the energies of the crystal. -/
def shadow (T₀ : ℝ → ℝ) (z : State ℓ) : ℕ → Field ℓ
  | 0 => fun a => P.ω * z.2 a / T₀ (place a)
  | k + 1 => slotJ P (k + 1) (digits P (k + 1) (run P k z).1) (shadow T₀ z k)

/-- **Local equilibrium.** Start in the local Gibbs state of a smooth positive temperature profile. Up to the time `S (2ℓ)²` the phases and the shadow are in the
Gibbs state of temperature one (independent, phases uniform, energies exponential with mean one), and the energy of every atom is the local temperature
times its shadow, up to a mean square error `C/ℓ`. -/
def LocalEquilibriumStatement (P : Params) : Prop :=
  ∀ T : ℝ → ℝ → ℝ, SmoothSolution P.D T → (∀ x, 0 < T 0 x) → ∀ S : ℝ, ∃ C : ℝ, ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
    Measure.map (fun z : State ℓ => ((run P k z).1, shadow P (T 0) z k)) (localGibbs P (T 0)) = (phases ℓ).prod (Measure.pi fun _ => expMeasure 1) ∧
    ∀ a : Atom ℓ, ∫⁻ z : State ℓ, ENNReal.ofReal ((P.ω * (run P k z).2 a - T (k / (2 * ℓ) ^ 2) (place a) * shadow P (T 0) z k a) ^ 2) ∂(localGibbs P (T 0))
      ≤ ENNReal.ofReal (C / ℓ)

/-! ## A conductor between two reservoirs

One ring of `2ℓ` atoms. The sites `A+1, ..., A+L` are the conductor. Two neighbours in the conductor meet by the contact rule. All other pairs exchange their states
(this is the flow of the quadratic energy `-(π/2) γ |z_x - z_y|²` over a slot), so the rest of the ring is a harmonic crystal, in which states move ballistically.
The sites `0..A` are the reservoir on the left, the sites `A+L+1..2ℓ-1` the one on the right. As long as less than about `min(A, 2ℓ-A-L)` slots have passed,
the conductor sees two infinite reservoirs. -/

/-- The site of an atom, a number from `0` to `2ℓ - 1`. -/
def site (a : Atom ℓ) : ℕ := 2 * a.1.val + if a.2 then 1 else 0

/-- Does the atom belong to the conductor of `L` atoms behind the site `A`? -/
def inside (A L : ℕ) (a : Atom ℓ) : Prop := A < site a ∧ site a ≤ A + L

instance (A L : ℕ) (a : Atom ℓ) : Decidable (inside A L a) := by unfold inside; infer_instance

/-- One slot of the ring that contains the conductor: contacts in the conductor, exchange of the states everywhere else. -/
def leadMap (A L k : ℕ) (z : State ℓ) : State ℓ :=
  (fun a => if inside A L (first k (pairOf k a)) ∧ inside A L (second k (pairOf k a)) then (slotMap P k z).1 a else z.1 (partner k a),
   fun a => if inside A L (first k (pairOf k a)) ∧ inside A L (second k (pairOf k a)) then (slotMap P k z).2 a else z.2 (partner k a))

/-- The first `k` slots of the ring with the conductor. -/
def leadRun (A L : ℕ) : ℕ → State ℓ → State ℓ
  | 0 => id
  | k + 1 => leadMap P A L (k + 1) ∘ leadRun A L k

/-- Energy that passes from the atom `a` to its partner in slot `k`. -/
def leadCurrent (A L k : ℕ) (z : State ℓ) (a : Atom ℓ) : ℝ := P.ω * ((leadRun P A L (k - 1) z).2 a - (leadRun P A L k z).2 a)

/-- **Current between two reservoirs.** Let the phases be independent and uniform and independent of the energies. Let the energies of the atoms on the left of the
conductor have the mean `Tl` and those on the right the mean `Tr`, and let the energies in the conductor have any means between `0` and `B` (no other property of the
law `ν` of the actions is used). Then the mean energy that passes a bond of the conductor in one turn converges to `(Tl - Tr)(N-1)/((N+1)L-2)`, for every
length `L ≥ 2`, uniformly in the size of the reservoirs as long as these are longer than the number of slots. -/
def ReservoirStatement (P : Params) : Prop :=
  ∀ Tl Tr B : ℝ, 0 ≤ Tl → 0 ≤ Tr → ∀ L : ℕ, 2 ≤ L → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ A : ℕ, k + 2 ≤ A → A + L + k + 2 ≤ 2 * ℓ →
    ∀ ν : Measure (Field ℓ), IsProbabilityMeasure ν → (∀ a, Integrable (fun J : Field ℓ => J a) ν) →
      (∀ a, site a ≤ A → ∫ J, P.ω * J a ∂ν = Tl) → (∀ a, A + L < site a → ∫ J, P.ω * J a ∂ν = Tr) →
      (∀ a, inside A L a → 0 ≤ ∫ J, P.ω * J a ∂ν ∧ ∫ J, P.ω * J a ∂ν ≤ B) →
    ∀ x : ZMod ℓ, inside A L (first k x) → inside A L (second k x) →
      |∫ z, leadCurrent P A L k z (first k x) ∂((phases ℓ).prod ν) - (Tl - Tr) * ((P.N - 1) / ((P.N + 1) * L - 2))| ≤ ε

end Osc
