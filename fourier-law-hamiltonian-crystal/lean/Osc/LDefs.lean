import Osc.PulseDefs

/-!
# The chain in which every bond has its own clock: definitions

Units: Boltzmann's constant, the lattice constant and the period of the clocks are 1. The ring has `L` atoms, `L` even or odd, at the sites `x : ZMod L`.
The bond `x` joins the atoms `x` and `x + 1`. Its clock has the angle `θ x`, measured in turns, and the action `I x`. All clocks turn with the speed 1.
An atom has a phase `φ`, measured in turns, and an action `J`. Its energy is `ω J`. The canonical form is `∑ dθ ∧ dI + 2 π ∑ dφ ∧ dJ`.

A clock strikes when its angle passes an integer. Then the contact of its bond begins. It lasts for the time `dur θ x`, which is less than half of the time to the
next strike of each neighbouring bond. So contacts of neighbouring bonds do not overlap. In one period every atom meets both neighbours once.
In this unit of time the diffusion constant is `2 D`, because `D` belongs to the time from one contact of an atom to the next, half a period on average.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc.Loc

variable (P : Params) {L : ℕ}

/-- A real number for every site (or for every bond). -/
abbrev LField (L : ℕ) := ZMod L → ℝ
/-- The state of the atoms: phases (in turns) and actions. -/
abbrev LState (L : ℕ) := LField L × LField L

/-! ## The contact process -/

/-- The contact rule in the frame that rotates with the free atoms: `Osc.contact` without the rotation `ω/2π`. -/
def meetL (p i q j : ℝ) : Pair :=
  let c := digit P p q
  let q' := q - c * lead p q + ((2 * (c : ℝ) + 1) ^ 2 - P.m c) / (4 * P.N) - P.b * (i + j)
  ((Int.fract (q' + P.N * lead p q), share P c i j), (Int.fract q', i + j - share P c i j))

/-- The contact of the bond `x`. -/
def bondMap (x : ZMod L) (z : LState L) : LState L :=
  let w := meetL P (z.1 x) (z.2 x) (z.1 (x + 1)) (z.2 (x + 1))
  (Function.update (Function.update z.1 x w.1.1) (x + 1) w.2.1, Function.update (Function.update z.2 x w.1.2) (x + 1) w.2.2)

/-- The contacts of the bonds in the list `l`, one after the other. The head of the list is the latest contact. -/
def runL : List (ZMod L) → LState L → LState L
  | [] => id
  | x :: l => bondMap P x ∘ runL l

/-- Energy that passes to the right in the contacts of the list `l`, that is, from `x` to `x + 1` in every contact of the bond `x`. -/
def passedL : List (ZMod L) → LState L → ℝ
  | [], _ => 0
  | x :: l, z => passedL l z + P.ω * ((runL P l z).2 x - (runL P (x :: l) z).2 x)

/-- The bond `x` strikes at the times `t x, t x + 1, t x + 2, ...` with `0 < t x < 1`. Neighbouring bonds strike at different times. -/
def Strikes (t : LField L) : Prop := ∀ x, t x ∈ Set.Ioo (0 : ℝ) 1 ∧ t x ≠ t (x + 1)

/-- Every bond `y` has already had `n y` contacts, at the times `t y, ..., t y + n y - 1`. The next contact of the bond `x`, at the time `t x + n x`, comes after the last
and before the next contact of both neighbouring bonds. -/
def Next (t : LField L) (n : ZMod L → ℕ) (x : ZMod L) : Prop :=
  ∀ y, y = x + 1 ∨ y = x - 1 → t y + n y - 1 < t x + n x ∧ t x + n x < t y + n y

/-- `l` is a list of contacts in an order that is possible for the strike times `t`, and `n x` is the number of contacts of the bond `x` in it. Contacts that have no atom in
common commute, so it does not matter that there may be several lists for one `n`. -/
inductive Reach (t : LField L) : (ZMod L → ℕ) → List (ZMod L) → Prop
  | nil : Reach t 0 []
  | cons {n : ZMod L → ℕ} {l : List (ZMod L)} {x : ZMod L} : Reach t n l → Next t n x → Reach t (Function.update n x (n x + 1)) (x :: l)

/-! ## Gibbs states -/

/-- Independent uniform phases of all atoms. -/
def phasesL (L : ℕ) [NeZero L] : Measure (LField L) := Measure.pi fun _ => unif

/-- Independent actions with exponential laws, such that the mean energy of the atom `x` is `t x`. -/
def actionsL [NeZero L] (t : LField L) : Measure (LField L) := Measure.pi fun x => ProbabilityTheory.expMeasure (P.ω / t x)

/-- Place of an atom on the circle of length 1. -/
def placeL (x : ZMod L) : ℝ := (x.val : ℝ) / L

/-- The local Gibbs state with the temperature profile `T₀`. -/
def localGibbsL [NeZero L] (T₀ : ℝ → ℝ) : Measure (LState L) := (phasesL L).prod (actionsL P fun x => T₀ (placeL x))

/-- The energy profile tested with `f`: mean over the atoms of `f(place) * energy`. -/
def profileL [NeZero L] (f : ℝ → ℝ) (J : LField L) : ℝ := (L : ℝ)⁻¹ * ∑ x : ZMod L, f (placeL x) * (P.ω * J x)

/-! ## The Hamiltonian -/

/-- The three pulses of a contact: zero except on one third of `[0,1]` each, integral one. -/
structure LPulses where
  g₁ : ℝ → ℝ
  g₂ : ℝ → ℝ
  g₃ : ℝ → ℝ
  diff₁ : Differentiable ℝ g₁
  diff₂ : Differentiable ℝ g₂
  diff₃ : Differentiable ℝ g₃
  nonneg : ∀ u, 0 ≤ g₁ u ∧ 0 ≤ g₂ u ∧ 0 ≤ g₃ u
  supp₁ : ∀ u, (u ≤ 0 ∨ 1 / 3 ≤ u) → g₁ u = 0
  supp₂ : ∀ u, (u ≤ 1 / 3 ∨ 2 / 3 ≤ u) → g₂ u = 0
  supp₃ : ∀ u, (u ≤ 2 / 3 ∨ 1 ≤ u) → g₃ u = 0
  int₁ : ∫ u in (0 : ℝ)..1, g₁ u = 1
  int₂ : ∫ u in (0 : ℝ)..1, g₂ u = 1
  int₃ : ∫ u in (0 : ℝ)..1, g₃ u = 1

/-- State of atoms and clocks: angles and actions of the clocks, phases and actions of the atoms. -/
@[ext] structure LFull (L : ℕ) where
  θ : LField L
  I : LField L
  φ : LField L
  J : LField L

/-- Duration of the contact of the bond `x`: half of the product of the times from a strike of this bond to the next strikes of its two neighbours. It depends only on the
differences of the angles of neighbouring clocks. -/
def dur (θ : LField L) (x : ZMod L) : ℝ := Int.fract (θ x - θ (x - 1)) * Int.fract (θ x - θ (x + 1)) / 2

/-- Time since the last strike of the bond `x` in units of the duration of its contact. The contact is in progress as long as this is less than one. -/
def elapsed (θ : LField L) (x : ZMod L) : ℝ := Int.fract (θ x) / dur θ x

/-- The pair energy (with the opposite sign) when the fraction `u` of the contact is over. -/
def pairEnergyL (g : LPulses) (u p i q j : ℝ) : ℝ :=
  2 * Real.pi / P.N * P.m (digit P p q) * g.g₁ u * V P.N p i q j + 6 * Real.pi * g.g₂ u * V 1 p i q j + Real.pi * P.b * g.g₃ u * (i + j) ^ 2

/-- **The Hamiltonian with local clocks.** It does not depend on time. The term of the bond `x` contains only the atoms `x` and `x + 1` and the clocks of the bonds
`x - 1`, `x` and `x + 1`. -/
def HL [NeZero L] (g : LPulses) (s : LFull L) : ℝ :=
  ∑ x : ZMod L, (s.I x + P.ω * s.J x) - ∑ x : ZMod L, (dur s.θ x)⁻¹ * pairEnergyL P g (elapsed s.θ x) (s.φ x) (s.J x) (s.φ (x + 1)) (s.J (x + 1))

/-- Hamilton's equations for a function `H` hold for the curve `X` at time `s`: all partial derivatives of `H` exist, and the curve has the derivative that they
prescribe. The form is `∑ dθ ∧ dI + 2 π ∑ dφ ∧ dJ`. -/
def HamiltonAtL (H : LFull L → ℝ) (X : ℝ → LFull L) (s : ℝ) : Prop :=
  ∀ x : ZMod L,
    (∃ a, HasDerivAt (fun v => H { X s with I := Function.update (X s).I x v }) a ((X s).I x) ∧ HasDerivAt (fun r => (X r).θ x) a s) ∧
    (∃ a, HasDerivAt (fun v => H { X s with θ := Function.update (X s).θ x v }) a ((X s).θ x) ∧ HasDerivAt (fun r => (X r).I x) (-a) s) ∧
    (∃ a, HasDerivAt (fun v => H { X s with J := Function.update (X s).J x v }) a ((X s).J x) ∧ HasDerivAt (fun r => (X r).φ x) (a / (2 * Real.pi)) s) ∧
    (∃ a, HasDerivAt (fun v => H { X s with φ := Function.update (X s).φ x v }) a ((X s).φ x) ∧ HasDerivAt (fun r => (X r).J x) (-a / (2 * Real.pi)) s)

/-- A motion of atoms and clocks: a continuous curve on `[0,∞)` that satisfies Hamilton's equations except at countably many times. The exceptional times are those at which
the function `HL` has no derivative along one of the coordinates. -/
def IsMotionL [NeZero L] (g : LPulses) (X : ℝ → LFull L) : Prop :=
  (∀ x, ContinuousOn (fun s => (X s).θ x) (Set.Ici 0) ∧ ContinuousOn (fun s => (X s).I x) (Set.Ici 0) ∧
    ContinuousOn (fun s => (X s).φ x) (Set.Ici 0) ∧ ContinuousOn (fun s => (X s).J x) (Set.Ici 0)) ∧
  ∃ E : Set ℝ, E.Countable ∧ ∀ s, 0 < s → s ∉ E → HamiltonAtL (HL P g) X s

/-- The initial angles `a` of the clocks: between 0 and 1, different for neighbouring clocks, and such that no contact is in progress at the time zero. -/
def Admissible (a : LField L) : Prop := ∀ x, a x ∈ Set.Ioo (0 : ℝ) 1 ∧ a x ≠ a (x + 1) ∧ dur a x ≤ a x

/-- First strike times of clocks with the initial angles `a`. -/
def strike (a : LField L) : LField L := fun x => 1 - a x

/-- The motion starts with the atoms in the state `z` and the clocks at the angles `a`, with some actions of the clocks. -/
def StartsL (X : ℝ → LFull L) (a : LField L) (z : LState L) : Prop := (X 0).θ = a ∧ (X 0).φ = z.1 ∧ (X 0).J = z.2

/-- The initial state is regular: no pair ever starts a contact with a lead on the boundary of an arc or with an atom at rest. Almost every state is regular. -/
def RegularL (z : LState L) : Prop :=
  (∀ x, z.1 x ∈ Set.Ico (0 : ℝ) 1) ∧ (∀ x, 0 < z.2 x) ∧
  ∀ (l : List (ZMod L)) (x : ZMod L) (i : ℤ), (P.N : ℝ) * lead ((runL P l z).1 x) ((runL P l z).1 (x + 1)) ≠ i

/-! ## Law of the actions when the digits are independent and uniform -/

/-- Actions after a contact of the bond `x` with the digit `c`. -/
def bondJ (x : ZMod L) (c : Fin P.N) (J : LField L) : LField L :=
  Function.update (Function.update J x (share P c (J x) (J (x + 1)))) (x + 1) (J x + J (x + 1) - share P c (J x) (J (x + 1)))

/-- Average over a uniform digit `c` of the images of `ν` under `G c`. -/
def avgL {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (G : Fin P.N → α → β) (ν : Measure α) : Measure β :=
  (P.N : ℝ≥0∞)⁻¹ • ∑ c : Fin P.N, Measure.map (G c) ν

/-- Law of the actions after the contacts of the list `l`, when the digits are independent and uniform and `ν` is the law of the actions at the beginning. -/
def lawL (ν : Measure (LField L)) : List (ZMod L) → Measure (LField L)
  | [] => ν
  | x :: l => avgL P (bondJ P x) (lawL ν l)

/-- Joint law of the energy that has passed to the right and of the actions. -/
def lawS (ν : Measure (LField L)) : List (ZMod L) → Measure (ℝ × LField L)
  | [] => Measure.map (fun J => (0, J)) ν
  | x :: l => avgL P (fun c w => (w.1 + P.ω * (w.2 x - bondJ P x c w.2 x), bondJ P x c w.2)) (lawS ν l)

/-! ## Test functions -/

/-- Actions tested with `f`. -/
def QL [NeZero L] (f : ZMod L → ℂ) (J : LField L) : ℂ := ∑ x, f x * (J x : ℂ)

/-- Mean effect of a contact of the bond `x` on a test function. -/
def popL (x : ZMod L) (f : ZMod L → ℂ) : ZMod L → ℂ :=
  Function.update (Function.update f x (((1 - P.σ : ℝ) : ℂ) * f x + (P.σ : ℂ) * f (x + 1))) (x + 1) ((P.σ : ℂ) * f x + ((1 - P.σ : ℝ) : ℂ) * f (x + 1))

/-- The test function pulled back through all contacts of the list, beginning with the latest one. -/
def downL : List (ZMod L) → (ZMod L → ℂ) → (ZMod L → ℂ)
  | [], f => f
  | x :: l, f => downL l (popL P x f)

/-- Sum over the contacts of the squared difference of the test function (pulled back to the time just after the contact) between the two atoms. -/
def gradL : List (ZMod L) → (ZMod L → ℂ) → ℝ≥0∞
  | [], _ => 0
  | x :: l, f => ‖f x - f (x + 1)‖ₑ ^ 2 + gradL l (popL P x f)

/-- The plane wave with the wave number `j`. -/
def waveL (j : ℤ) : ZMod L → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * j * (placeL x : ℝ))

/-! ## Statements that are proved in separate files -/

/-- **The digit of a contact is fresh.** Phases: independent and uniform. `w`: any further random variable that is independent of the phases (actions, past). `κ w` is the
common shift of the phases by the actions, `G c w` is any function of the digit and of `w`. Proved in `LDigits`. -/
def FreshL (P : Params) : Prop :=
  ∀ (L : ℕ) (_ : NeZero L), 2 ≤ L → ∀ (α γ : Type) (_ : MeasurableSpace α) (_ : MeasurableSpace γ) (x : ZMod L) (ν : Measure α), IsFiniteMeasure ν →
    ∀ (i j : α → ℝ), Measurable i → Measurable j → ∀ G : Fin P.N → α → γ, (∀ c, Measurable (G c)) →
    Measure.map (fun w : LField L × α =>
        (Function.update (Function.update w.1 x (meetL P (w.1 x) (i w.2) (w.1 (x + 1)) (j w.2)).1.1) (x + 1) (meetL P (w.1 x) (i w.2) (w.1 (x + 1)) (j w.2)).2.1,
          G ⟨digit P (w.1 x) (w.1 (x + 1)), digit_lt P _ _⟩ w.2)) ((phasesL L).prod ν)
      = (phasesL L).prod (avgL P G ν)

/-- **Pulled back plane waves follow the heat equation**, uniformly in the strike times. `s` is the time in periods. Proved in `LMean`. -/
def WaveStatement (P : Params) : Prop :=
  ∀ (j : ℤ) (S : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (t : LField L), Strikes t → ∀ (n : ZMod L → ℕ) (l : List (ZMod L)), Reach t n l →
    ∀ s : ℝ, 0 ≤ s → 2 * s ≤ S * L ^ 2 → (∀ x, |(n x : ℝ) - s| ≤ 1) →
      (∀ x, ‖downL P l (waveL j) x - Real.exp (-(4 * Real.pi ^ 2 * j ^ 2 * P.D * (2 * s / L ^ 2))) * waveL j x‖ ≤ C / L) ∧
      gradL P l (waveL j) ≤ ENNReal.ofReal (C * L)

/-- Second moments of the actions are bounded as in a Gibbs state with mean actions `B`. -/
def SML (B : ℝ) (ν : Measure (LField L)) : Prop := ∀ x y, ∫⁻ J, ‖J x‖ₑ * ‖J y‖ₑ ∂ν ≤ ENNReal.ofReal ((if x = y then 2 else 1) * B ^ 2)

/-- **Heat equation for the contact process**, uniformly in the strike times and in the order of the contacts. `s` is the time in periods. Proved in `LHeat`. -/
def LocalHeatStatement (P : Params) : Prop :=
  ∀ T : ℝ → ℝ → ℝ, HeatSolution P.D T → (∀ x, 0 < T 0 x) → ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (x + 1) = f x) → ∀ S : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ _ : NeZero L, ∀ t : LField L, Strikes t → ∀ (n : ZMod L → ℕ) (l : List (ZMod L)), Reach t n l →
      ∀ s : ℝ, 0 ≤ s → 2 * s ≤ S * L ^ 2 → (∀ x, |(n x : ℝ) - s| ≤ 1) →
      ∫⁻ z : LState L, ENNReal.ofReal ((profileL P f (runL P l z).2 - ∫ x in (0 : ℝ)..1, f x * T (2 * s / L ^ 2) x) ^ 2) ∂(localGibbsL P (T 0)) ≤ ENNReal.ofReal ε

/-- **Green–Kubo formula for the contact process.** In equilibrium at temperature `T` the mean square of the energy that has passed to the right in `M` contacts is `4 D T² M`, up to
an error of order `√(L M)`, uniformly in `L`, in the strike times and in the order of the contacts. Proved in `LGreenKubo`. -/
def LocalGreenKuboStatement (P : Params) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ (L : ℕ) (_ : NeZero L) (t : LField L), Strikes t → ∀ (n : ZMod L → ℕ) (l : List (ZMod L)), Reach t n l →
    Integrable (fun z : LState L => passedL P l z ^ 2) (localGibbsL P fun _ => T) ∧
    |∫ z : LState L, passedL P l z ^ 2 ∂(localGibbsL P fun _ => T) - 4 * P.D * T ^ 2 * l.length| ≤ C * T ^ 2 * Real.sqrt (L * l.length)

end Osc.Loc
