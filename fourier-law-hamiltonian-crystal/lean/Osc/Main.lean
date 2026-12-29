import Osc.HeatEquation
import Osc.GreenKubo
import Osc.Pulse
import Osc.Ring
import Osc.LocalEquilibrium

/-!
# Fourier's law for the Hamiltonian of the crystal

`HeatEquation` and `GreenKubo` speak about the contact rule `run`. `Pulse` and `Ring` prove that Hamilton's equations of the Hamiltonian `H` in `Defs` produce this rule.
Here both are put together. Every statement is about motions of crystal and clock that satisfy Hamilton's equations. The initial state is random, nothing else is.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-- `X z` is, for almost every initial state `z` of the crystal, a motion of crystal and clock that starts at `z`: it satisfies Hamilton's equations of `H`, and the clock
starts at the angle `0`. -/
def IsFlow (g : Pulses) (μ : Measure (State ℓ)) (X : State ℓ → ℝ → Full ℓ) : Prop := ∀ᵐ z ∂μ, IsMotion P g (X z) ∧ StartsAt (X z) z

/-- The energy of an atom. -/
def energy (s : Full ℓ) (a : Atom ℓ) : ℝ := P.ω * s.J a

/-- Energy that passes in slot `k` from the first to the second atoms of the pairs of this slot, that is, one lattice constant to the right. -/
def passed (X : ℝ → Full ℓ) (k : ℕ) : ℝ := ∑ x : ZMod ℓ, (energy P (X ((k - 1 : ℕ) : ℝ)) (first k x) - energy P (X k) (first k x))

variable {P} {g : Pulses}

/-- The Hamiltonian has a motion from almost every initial state. -/
theorem exists_isFlow (g : Pulses) {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) : ∃ X : State ℓ → ℝ → Full ℓ, IsFlow P g (localGibbs P T₀) X := by
  classical
  have key : ∀ z : State ℓ, ∃ X : ℝ → Full ℓ, Regular P z → IsMotion P g X ∧ StartsAt X z := fun z => by
    by_cases hz : Regular P z
    · obtain ⟨X, h1, h2, -⟩ := exists_motion P pulseExists g hz 0
      exact ⟨X, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => ⟨0, 0, 0, 0⟩, fun h => absurd h hz⟩
  choose X hX using key
  exact ⟨X, (ae_regular P (freshDigits P) h).mono fun z hz => hX z hz⟩

/-- Along a flow the actions after `k` slots are those of the contact rule. -/
theorem IsFlow.J_eq {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) {X : State ℓ → ℝ → Full ℓ} (hX : IsFlow P g (localGibbs P T₀) X) :
    ∀ᵐ z ∂(localGibbs P T₀), ∀ k : ℕ, (X z k).J = (run P k z).2 := by
  filter_upwards [hX, ae_regular P (freshDigits P) h] with z hz hr k
  exact (motion_eq_run P pulseUnique g hr hz.1 hz.2 k).2.2

/-- **Heat equation for the Hamiltonian crystal.** Let `T` be a classical solution of `∂T/∂s = D ∂²T/∂x²` on the circle of length 1 with positive initial values,
`D = (N-1)/(2(N+1))`. Let the ring of `2ℓ` atoms start in the local Gibbs state with the temperature profile `T 0` and move by Hamilton's equations.
Then after `k ≤ S (2ℓ)²` slots the energy profile, tested with a continuous function `f`, is `∫ f T(k/(2ℓ)², ·)` up to an error whose mean square is as small as we like
if the ring is long enough. The heat capacity per atom is 1 (Boltzmann's constant), and the conductivity is `D`. -/
theorem hamiltonian_heatEquation (g : Pulses) {T : ℝ → ℝ → ℝ} (hsol : HeatSolution P.D T) (hpos : ∀ x, 0 < T 0 x)
    {f : ℝ → ℝ} (hf : Continuous f) (hper : ∀ x, f (x + 1) = f x) (S : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ _ : NeZero ℓ, ∀ X : State ℓ → ℝ → Full ℓ, IsFlow P g (localGibbs P (T 0)) X → ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
      ∫⁻ z : State ℓ, ENNReal.ofReal (((2 * (ℓ : ℝ))⁻¹ * ∑ a : Atom ℓ, f (place a) * energy P (X z k) a
          - ∫ x in (0 : ℝ)..1, f x * T (k / (2 * ℓ) ^ 2) x) ^ 2) ∂(localGibbs P (T 0)) ≤ ENNReal.ofReal ε := by
  obtain ⟨ℓ₀, h⟩ := heatEquation P T hsol hpos f hf hper S ε hε
  refine ⟨ℓ₀, fun ℓ hℓ _ X hX k hk => le_of_eq_of_le (lintegral_congr_ae ?_) (h ℓ hℓ inferInstance k hk)⟩
  filter_upwards [hX.J_eq hpos] with z hz
  simp only [profile, energy, hz k]

/-- **Local equilibrium for the Hamiltonian crystal.** Let `T` be a smooth solution of the heat equation with positive initial values, and let the crystal start in the local
Gibbs state with the profile `T 0`. For every time `k ≤ S (2ℓ)²` there is a family `Z` of random variables, one for each atom, such that all phases `φ` (modulo one) and all `Z` are
independent, the phases are uniform, the `Z` are exponential with mean one, and the energy of every atom is `T(k/(2ℓ)², place) * Z` up to a mean square error `C/ℓ`. -/
theorem hamiltonian_localEquilibrium (g : Pulses) {T : ℝ → ℝ → ℝ} (hsol : SmoothSolution P.D T) (hpos : ∀ x, 0 < T 0 x) (S : ℝ) :
    ∃ C : ℝ, ∀ ℓ : ℕ, ∀ _ : NeZero ℓ, ∀ X : State ℓ → ℝ → Full ℓ, IsFlow P g (localGibbs P (T 0)) X → ∀ k : ℕ, (k : ℝ) ≤ S * (2 * ℓ) ^ 2 →
      ∃ Z : State ℓ → Field ℓ,
        Measure.map (fun z : State ℓ => ((fun a => Int.fract ((X z k).φ a), Z z) : Field ℓ × Field ℓ)) (localGibbs P (T 0))
          = (phases ℓ).prod (Measure.pi fun _ => ProbabilityTheory.expMeasure 1) ∧
        ∀ a : Atom ℓ, ∫⁻ z : State ℓ, ENNReal.ofReal ((energy P (X z k) a - T (k / (2 * ℓ) ^ 2) (place a) * Z z a) ^ 2) ∂(localGibbs P (T 0))
          ≤ ENNReal.ofReal (C / ℓ) := by
  obtain ⟨C, hC⟩ := localEquilibrium P T hsol hpos S
  refine ⟨C, fun ℓ _ X hX k hk => ⟨fun z => shadow P (T 0) z k, ?_, fun a => ?_⟩⟩
  · rw [← (hC ℓ inferInstance k hk).1]
    refine Measure.map_congr ?_
    filter_upwards [hX, ae_regular P (freshDigits P) hpos] with z hz hr
    exact Prod.ext (funext (motion_eq_run P pulseUnique g hr hz.1 hz.2 k).2.1) rfl
  · refine le_of_eq_of_le (lintegral_congr_ae ?_) ((hC ℓ inferInstance k hk).2 a)
    filter_upwards [hX.J_eq hpos] with z hz
    simp only [energy, hz k]

/-- Along a flow the energy that passes in a slot is the one of the contact rule. -/
theorem IsFlow.passed_eq {T₀ : ℝ → ℝ} (h : ∀ x, 0 < T₀ x) {X : State ℓ → ℝ → Full ℓ} (hX : IsFlow P g (localGibbs P T₀) X) :
    ∀ᵐ z ∂(localGibbs P T₀), ∀ k : ℕ, passed P (X z) k = current P k z := by
  filter_upwards [hX.J_eq h] with z hz k
  simp only [passed, current, energy, hz, mul_sub]

/-- **Correlations of the current of the Hamiltonian crystal in equilibrium.** At temperature `T` the energy that passes in one slot has the variance `2ℓ T² σ`, and the energies
that pass in two slots have the covariance `2ℓ T² σ² (-1/N)^n`, where `n` is the number of slots between them, `σ = (N-1)/(2N)`. -/
theorem hamiltonian_correlation {T : ℝ} (hT : 0 < T) {X : State ℓ → ℝ → Full ℓ} (hX : IsFlow P g (localGibbs P fun _ => T) X) {j : ℕ} (hj : 1 ≤ j) :
    (∫ z : State ℓ, passed P (X z) j ^ 2 ∂(localGibbs P fun _ => T)) = 2 * ℓ * T ^ 2 * P.σ ∧
    ∀ n : ℕ, (∫ z : State ℓ, passed P (X z) j * passed P (X z) (j + 1 + n) ∂(localGibbs P fun _ => T)) = 2 * ℓ * T ^ 2 * P.σ ^ 2 * (-1 / (P.N : ℝ)) ^ n := by
  obtain ⟨h1, h2⟩ := correlation P (freshDigits P) T hT ℓ inferInstance j hj
  have h := hX.passed_eq (P := P) (g := g) (fun _ => hT)
  refine ⟨h1 ▸ integral_congr_ae ?_, fun n => h2 n ▸ integral_congr_ae ?_⟩ <;> filter_upwards [h] with z hz <;> simp only [hz]

/-- **Green–Kubo formula for the Hamiltonian crystal.** In equilibrium at temperature `T` the sum of the correlations of the current with all later slots, plus half of its variance, is
`2ℓ T² D` with the constant `D` of the heat equation, and the mean square of the energy that has passed in `K` slots, divided by `2 K (2ℓ) T²`, converges to `D`.
This holds for every length of the ring. -/
theorem hamiltonian_greenKubo {T : ℝ} (hT : 0 < T) {X : State ℓ → ℝ → Full ℓ} (hX : IsFlow P g (localGibbs P fun _ => T) X) :
    (∀ j : ℕ, 1 ≤ j → HasSum (fun n : ℕ => ∫ z : State ℓ, passed P (X z) j * passed P (X z) (j + 1 + n) ∂(localGibbs P fun _ => T))
      (2 * ℓ * T ^ 2 * P.D - (∫ z : State ℓ, passed P (X z) j ^ 2 ∂(localGibbs P fun _ => T)) / 2)) ∧
    Filter.Tendsto (fun K : ℕ => (2 * K * (2 * ℓ) * T ^ 2)⁻¹ *
        ∫ z : State ℓ, (∑ k ∈ Finset.Icc 1 K, passed P (X z) k) ^ 2 ∂(localGibbs P fun _ => T))
      Filter.atTop (nhds P.D) := by
  obtain ⟨h1, h2⟩ := greenKubo P (freshDigits P) T hT ℓ inferInstance
  have h := hX.passed_eq (P := P) (g := g) (fun _ => hT)
  refine ⟨fun j hj => ?_, h2.congr fun K => ?_⟩
  · have e1 : ∀ n : ℕ, (∫ z : State ℓ, passed P (X z) j * passed P (X z) (j + 1 + n) ∂(localGibbs P fun _ => T)) =
        ∫ z : State ℓ, current P j z * current P (j + 1 + n) z ∂(localGibbs P fun _ => T) := fun n =>
      integral_congr_ae (by filter_upwards [h] with z hz; simp only [hz])
    have e2 : (∫ z : State ℓ, passed P (X z) j ^ 2 ∂(localGibbs P fun _ => T)) = ∫ z : State ℓ, current P j z ^ 2 ∂(localGibbs P fun _ => T) :=
      integral_congr_ae (by filter_upwards [h] with z hz; simp only [hz])
    simp only [e1, e2]; exact h1 j hj
  · congr 1
    exact integral_congr_ae (by filter_upwards [h] with z hz; simp only [hz])

/-- The simplest crystal: `N = 2`, `m = 1`, `b = 0`. The atom that is ahead doubles its lead and gives half of its energy to the other one. -/
def simplest (ω : ℝ) (hω : 0 < ω) : Params := ⟨2, fun _ => 1, 0, ω, le_rfl, fun _ => rfl, hω⟩

/-- The conductivity of the simplest crystal is `1/6` (in units of `k_B a/τ`), and that of every crystal is positive. -/
theorem conductivity : (∀ (ω : ℝ) (hω : 0 < ω), (simplest ω hω).D = 1 / 6) ∧ ∀ P : Params, 0 < P.D :=
  ⟨fun ω hω => by simp only [Params.D, simplest]; norm_num, fun P => P.D_pos⟩

end Osc
