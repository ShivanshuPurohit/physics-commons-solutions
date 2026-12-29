import Mathlib

/-! The motion on concentric squares that belongs to one pulse, used in `Pulse`.

In the centred coordinates `ξ = w - 1/2`, `η = u - 1/2` Hamilton's equations of the pair are, at the rate `g`,
`ξ' = 2 g η, η' = 0` where `|ξ| < |η|` and `ξ' = 0, η' = -2 g ξ` where `|η| < |ξ|`. On the diagonals the energy has no derivative, except in the centre.
* Existence: `ξ = ρ (tri σ + tri (σ + 1))`, `η = ρ (tri (σ + 1) - tri σ)` with `σ' = g` and a triangular wave `tri` of period 4.
  The corners are passed at integer values of `σ`.
* Uniqueness: the half side `ρ = max |ξ| |η|` is conserved. Where `η < ξ`, that is, on the lower and on the right side with the corner between them,
  `ξ + η` is a coordinate that decreases at the rate `2 g ρ`. The corner does no harm, because a continuous function whose derivative vanishes off a
  countable set is constant. The other sides follow by quarter turns. -/

open MeasureTheory Set Filter Topology

noncomputable section
namespace Osc
namespace PulseAux

/-! ### Calculus -/

/-- A continuous function whose derivative vanishes off a countable set is constant. -/
theorem const_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} {E : Set ℝ} (hf : ContinuousOn f (Icc a b)) (hE : E.Countable)
    (h : ∀ t ∈ Ioo a b, t ∉ E → HasDerivAt f 0 t) : ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have := integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => 0) ht.1 hE (hf.mono (Icc_subset_Icc_right ht.2))
    (fun x hx => h x ⟨hx.1.1, hx.1.2.trans_le ht.2⟩ hx.2) (by simp)
  simp only [intervalIntegral.integral_zero] at this
  linarith

/-- Rewrite the value and the function of a derivative. -/
theorem deriv_congr {f g : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (ha : b = a) (hf : ∀ v, g v = f v := by intro _; rfl) : HasDerivAt g b x := by
  rw [ha, show g = f from funext hf]; exact h

/-- A function that changes at most as much as a function with derivative zero has derivative zero. -/
theorem deriv_zero_of_le {F f : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f 0 x) (h : ∀ y, |F y - F x| ≤ |f y - f x|) : HasDerivAt F 0 x := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  simp only [smul_zero, sub_zero] at hf ⊢
  exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => by simpa using h y)).trans_isLittleO hf

/-- The derivative of the smaller one of two functions: it exists if and only if the active branches agree on it. -/
theorem hasDerivAt_min_iff {A B : ℝ → ℝ} {a₁ a₂ a G x : ℝ} (hA : HasDerivAt A a₁ x) (hB : HasDerivAt B a₂ x) (hG : 0 ≤ G) :
    HasDerivAt (fun v => G * min (A v) (B v)) a x ↔ (A x ≤ B x → a = G * a₁) ∧ (B x ≤ A x → a = G * a₂) := by
  constructor
  · -- if the branch `C` is active at `x`, then `G C - G min A B` has a minimum there
    have key : ∀ {C : ℝ → ℝ} {c : ℝ}, HasDerivAt C c x → (∀ v, min (A v) (B v) ≤ C v) → min (A x) (B x) = C x →
        HasDerivAt (fun v => G * min (A v) (B v)) a x → a = G * c := by
      intro C c hC hle he h
      have h2 : IsLocalMin (fun v => G * C v - G * min (A v) (B v)) x := Eventually.of_forall fun v => by
        have := mul_le_mul_of_nonneg_left (hle v) hG
        simp only [he, sub_self]; linarith
      have := h2.hasDerivAt_eq_zero ((hC.const_mul G).sub h)
      linarith
    exact fun h => ⟨fun hle => key hA (fun v => min_le_left _ _) (min_eq_left hle) h, fun hle => key hB (fun v => min_le_right _ _) (min_eq_right hle) h⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (A x) (B x) with h | h | h
    · rw [h1 h.le]
      refine (hA.const_mul G).congr_of_eventuallyEq ?_
      filter_upwards [hA.continuousAt.eventually_lt hB.continuousAt h] with v hv
      rw [min_eq_left hv.le]
    · -- both branches have the value `a`, and `2 min A B = A + B - |A - B|`
      have e1 := h1 h.le
      have e2 := h2 h.ge
      have h3 : HasDerivAt (fun v => G * A v - G * B v) 0 x := deriv_congr ((hA.const_mul G).sub (hB.const_mul G)) (by rw [← e1, ← e2, sub_self])
      have h4 : HasDerivAt (fun v => |G * A v - G * B v|) 0 x := deriv_zero_of_le h3 fun y => abs_abs_sub_abs_le_abs_sub _ _
      refine deriv_congr ((((hA.const_mul G).add (hB.const_mul G)).sub h4).const_mul (2⁻¹ : ℝ)) (by rw [← e1, ← e2]; ring) fun v => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [mul_min_of_nonneg _ _ hG]
      rcases le_total (G * A v) (G * B v) with h' | h'
      · rw [min_eq_left h', abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h', abs_of_nonneg (by linarith)]; ring
    · rw [h2 h.le]
      refine (hB.const_mul G).congr_of_eventuallyEq ?_
      filter_upwards [hB.continuousAt.eventually_lt hA.continuousAt h] with v hv
      rw [min_eq_right hv.le]

/-- What holds near the left end of an interval holds on a shorter interval. -/
theorem exists_shorter {p : ℝ → Prop} {a b : ℝ} (hab : a < b) (h : ∀ᶠ t in 𝓝[Icc a b] a, p t) : ∃ b', a < b' ∧ b' ≤ b ∧ ∀ t ∈ Icc a b', p t := by
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at h
  obtain ⟨u, hu, hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h
  exact ⟨min u b, lt_min hu hab, min_le_right _ _, fun t ht => hs ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩

/-! ### The triangular wave -/

/-- The triangular wave of period 4 that equals `1 - |σ|` on `[-2, 2]`. -/
def tri (σ : ℝ) : ℝ := 1 - ‖(σ : AddCircle (4 : ℝ))‖

theorem tri_eq {σ : ℝ} (h : |σ| ≤ 2) : tri σ = 1 - |σ| := by
  unfold tri
  rw [(AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).2]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith

theorem tri_lip (x y : ℝ) : |tri x - tri y| ≤ |x - y| := by
  unfold tri
  rw [sub_sub_sub_cancel_left]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, abs_sub_comm x y]
  exact QuotientAddGroup.norm_mk_le_norm.trans (Real.norm_eq_abs _).le

theorem tri_continuous : Continuous tri := by
  unfold tri
  exact continuous_const.sub (continuous_norm.comp (AddCircle.continuous_mk' 4))

theorem tri_add_int (σ : ℝ) (k : ℤ) : tri (σ + 4 * k) = tri σ := by
  unfold tri
  rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (4 : ℝ) (x := 4 * k)).2 ⟨k, by simp [mul_comm]⟩, add_zero]

/-- Every number is a number in `[-2, 2]` plus a multiple of 4. -/
theorem exists_reduce (σ : ℝ) : ∃ (y : ℝ) (k : ℤ), |y| ≤ 2 ∧ σ = y + 4 * k := by
  refine ⟨σ - 4 * round (σ / 4), round (σ / 4), ?_, by ring⟩
  have := abs_sub_round (σ / 4)
  rw [show σ - 4 * round (σ / 4) = 4 * (σ / 4 - round (σ / 4)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem tri_add_two (σ : ℝ) : tri (σ + 2) = -tri σ := by
  obtain ⟨y, k, hy, rfl⟩ := exists_reduce σ
  rw [show y + 4 * (k : ℝ) + 2 = (y + 2) + 4 * k by ring, tri_add_int, tri_add_int, tri_eq hy]
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases le_total y 0 with h | h
  · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos h, abs_of_nonneg (by linarith)]; ring
  · rw [show y + 2 = (y - 2) + 4 * ((1 : ℤ) : ℝ) by push_cast; ring, tri_add_int, tri_eq (abs_le.2 ⟨by linarith, by linarith⟩),
      abs_of_nonneg h, abs_of_nonpos (by linarith)]; ring

/-- The point `(tri σ, tri (σ + 1))` lies on the square `|a| + |b| = 1`. -/
theorem abs_tri_add (σ : ℝ) : |tri σ| + |tri (σ + 1)| = 1 := by
  obtain ⟨y, k, hy, rfl⟩ := exists_reduce σ
  rw [show y + 4 * (k : ℝ) + 1 = (y + 1) + 4 * k by ring, tri_add_int, tri_add_int, tri_eq hy]
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases le_total y 0 with h | h
  · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos h]
    rcases le_total (y + 1) 0 with h' | h'
    · rw [abs_of_nonpos h', abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonneg h', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonneg h]
    rcases le_total y 1 with h' | h'
    · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith : 0 ≤ y + 1), abs_of_nonneg (by linarith),
        abs_of_nonpos (by linarith)]; ring
    · rw [show y + 1 = (y - 3) + 4 * ((1 : ℤ) : ℝ) by push_cast; ring, tri_add_int, tri_eq (abs_le.2 ⟨by linarith, by linarith⟩),
        abs_of_nonpos (by linarith : y - 3 ≤ 0), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Off the integers the wave has the slope `1` or `-1`, and the slope is the sign of the wave shifted by 1. -/
theorem tri_deriv {σ : ℝ} (h : ∀ k : ℤ, σ ≠ k) : (0 < tri (σ + 1) ∧ HasDerivAt tri 1 σ) ∨ (tri (σ + 1) < 0 ∧ HasDerivAt tri (-1) σ) := by
  obtain ⟨y, k, hy, rfl⟩ := exists_reduce σ
  have hz : ∀ z : ℤ, y ≠ z := fun z hz => h (z + 4 * k) (by rw [hz]; push_cast; ring)
  have h1 : -2 < y := lt_of_le_of_ne (abs_le.1 hy).1 fun h => hz (-2) (by push_cast; exact h.symm)
  have h2 : y < 2 := lt_of_le_of_ne (abs_le.1 hy).2 fun h => hz 2 (by push_cast; exact h)
  rw [show y + 4 * (k : ℝ) + 1 = (y + 1) + 4 * k by ring, tri_add_int]
  have hd : ∀ d, HasDerivAt tri d y → HasDerivAt tri d (y + 4 * k) := fun d hd => by
    have hd' : HasDerivAt tri d (y + 4 * k - 4 * k) := by rwa [add_sub_cancel_right]
    exact deriv_congr (hd'.comp_sub_const (y + 4 * k) (4 * k)) rfl fun v => by rw [← tri_add_int (v - 4 * k) k, sub_add_cancel]
  rcases lt_or_gt_of_ne (hz 0) with h0 | h0 <;> push_cast at h0
  · refine Or.inl ⟨?_, hd 1 (((hasDerivAt_id y).const_add 1).congr_of_eventuallyEq ?_)⟩
    · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
      linarith [(abs_lt.2 ⟨by linarith, by linarith⟩ : |y + 1| < 1)]
    · filter_upwards [Ioo_mem_nhds h1 h0] with v hv
      rw [tri_eq (abs_le.2 ⟨hv.1.le, by linarith [hv.2]⟩), abs_of_neg hv.2]; simp
  · refine Or.inr ⟨?_, hd (-1) (((hasDerivAt_id y).const_sub 1).congr_of_eventuallyEq ?_)⟩
    · rcases le_total y 1 with h' | h'
      · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_pos (by linarith)]; linarith
      · rw [show y + 1 = (y - 3) + 4 * ((1 : ℤ) : ℝ) by push_cast; ring, tri_add_int, tri_eq (abs_le.2 ⟨by linarith, by linarith⟩),
          abs_of_neg (by linarith : y - 3 < 0)]; linarith
    · filter_upwards [Ioo_mem_nhds h0 h2] with v hv
      rw [tri_eq (abs_le.2 ⟨by linarith [hv.1], hv.2.le⟩), abs_of_pos hv.1]; simp

/-- Every point of the square `|a| + |b| = 1` is a point of the wave. -/
theorem exists_tri {a b : ℝ} (h : |a| + |b| = 1) : ∃ σ, tri σ = a ∧ tri (σ + 1) = b := by
  obtain ⟨h1, h2⟩ := abs_le.1 (show |a| ≤ 1 by linarith [abs_nonneg b])
  rcases le_total b 0 with hb | hb
  · rw [abs_of_nonpos hb] at h
    refine ⟨1 - a, ?_, ?_⟩
    · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]; ring
    · rcases le_total 0 a with h0 | h0
      · rw [abs_of_nonneg h0] at h
        rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos h0] at h
        rw [show 1 - a + 1 = (-2 - a) + 4 * ((1 : ℤ) : ℝ) by push_cast; ring, tri_add_int, tri_eq (abs_le.2 ⟨by linarith, by linarith⟩),
          abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg hb] at h
    refine ⟨a - 1, ?_, ?_⟩
    · rw [tri_eq (abs_le.2 ⟨by linarith, by linarith⟩), abs_of_nonpos (by linarith)]; ring
    · rw [sub_add_cancel, tri_eq (by linarith)]; linarith

/-! ### The motion on the square -/

/-- The equations of motion at the time `t`: at the rate `g` the point `(ξ, η)` moves clockwise on its concentric square. On the diagonals both lines have to
hold, so there the point is the centre or the rate is zero. -/
def SqODE (g : ℝ) (ξ η : ℝ → ℝ) (t : ℝ) : Prop :=
  (|ξ t| ≤ |η t| → HasDerivAt ξ (2 * g * η t) t ∧ HasDerivAt η 0 t) ∧
  (|η t| ≤ |ξ t| → HasDerivAt ξ 0 t ∧ HasDerivAt η (-(2 * g * ξ t)) t)

/-- A quarter turn of a motion is a motion. -/
theorem SqODE.turn {g t : ℝ} {ξ η : ℝ → ℝ} (h : SqODE g ξ η t) : SqODE g η (fun s => -ξ s) t := by
  refine ⟨fun hle => ?_, fun hle => ?_⟩ <;> rw [abs_neg] at hle
  · obtain ⟨h1, h2⟩ := h.2 hle
    exact ⟨deriv_congr h2 (by ring), deriv_congr h1.neg (by ring)⟩
  · obtain ⟨h1, h2⟩ := h.1 hle
    exact ⟨h2, h1.neg⟩

theorem eq_zero_of_abs_mul_le {ρ x y : ℝ} (hρ : 0 ≤ ρ) (h : |ρ * x| ≤ |ρ * y|) (hxy : |y| < |x|) : ρ = 0 := by
  rw [abs_mul, abs_mul, abs_of_nonneg hρ] at h
  by_contra hne
  have : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hne)
  nlinarith

/-- The explicit motion on the square with the half side `ρ`. The corners are passed when `σ` is an integer. -/
theorem sqODE_tri {ρ g t : ℝ} {σ : ℝ → ℝ} (hρ : 0 ≤ ρ) (hσ : HasDerivAt σ g t) (h : g = 0 ∨ ∀ k : ℤ, σ t ≠ k) :
    SqODE g (fun s => ρ * (tri (σ s) + tri (σ s + 1))) (fun s => ρ * (tri (σ s + 1) - tri (σ s))) t := by
  rcases h with rfl | h
  · -- the point rests, wherever it is
    have d1 : HasDerivAt (fun s => tri (σ s)) 0 t := deriv_zero_of_le hσ fun y => tri_lip _ _
    have d2 : HasDerivAt (fun s => tri (σ s + 1)) 0 t := deriv_zero_of_le hσ fun y => (tri_lip _ _).trans (by rw [add_sub_add_right_eq_sub])
    have hx := (d1.add d2).const_mul ρ
    have hy := (d2.sub d1).const_mul ρ
    exact ⟨fun _ => ⟨deriv_congr hx (by ring), deriv_congr hy (by ring)⟩, fun _ => ⟨deriv_congr hx (by ring), deriv_congr hy (by ring)⟩⟩
  · have h2 := tri_deriv (σ := σ t + 1) fun k hk => h (k - 1) (by push_cast; linarith)
    rw [show σ t + 1 + 1 = σ t + 2 by ring, tri_add_two] at h2
    have hS := abs_tri_add (σ t)
    -- on each of the four sides one line of the equations holds, and the other one is empty or `ρ = 0`
    have key : ∀ ε₁ ε₂ : ℝ, HasDerivAt tri ε₁ (σ t) → HasDerivAt tri ε₂ (σ t + 1) →
        (tri (σ t + 1) - tri (σ t) = (ε₁ + ε₂) / 2 ∧ ε₂ = ε₁ ∧ |tri (σ t) + tri (σ t + 1)| < |tri (σ t + 1) - tri (σ t)| ∨
          tri (σ t) + tri (σ t + 1) = (ε₁ - ε₂) / 2 ∧ ε₂ = -ε₁ ∧ |tri (σ t + 1) - tri (σ t)| < |tri (σ t) + tri (σ t + 1)|) →
        SqODE g (fun s => ρ * (tri (σ s) + tri (σ s + 1))) (fun s => ρ * (tri (σ s + 1) - tri (σ s))) t := by
      intro ε₁ ε₂ h1 h2 hc
      have d1 : HasDerivAt (fun s => tri (σ s)) (ε₁ * g) t := h1.comp t hσ
      have d2 : HasDerivAt (fun s => tri (σ s + 1)) (ε₂ * g) t := HasDerivAt.comp t (h₂ := tri) (h := fun s => σ s + 1) h2 (hσ.add_const 1)
      have hx := (d1.add d2).const_mul ρ
      have hy := (d2.sub d1).const_mul ρ
      rcases hc with ⟨e, rfl, hlt⟩ | ⟨e, rfl, hlt⟩
      · refine ⟨fun _ => ⟨deriv_congr hx (by simp only [e]; ring), deriv_congr hy (by ring)⟩, fun hle => ?_⟩
        obtain rfl := eq_zero_of_abs_mul_le hρ hle hlt
        exact ⟨deriv_congr hx (by ring), deriv_congr hy (by ring)⟩
      · refine ⟨fun hle => ?_, fun _ => ⟨deriv_congr hx (by ring), deriv_congr hy (by simp only [e]; ring)⟩⟩
        obtain rfl := eq_zero_of_abs_mul_le hρ hle hlt
        exact ⟨deriv_congr hx (by ring), deriv_congr hy (by ring)⟩
    rcases tri_deriv h with ⟨s1, d1⟩ | ⟨s1, d1⟩ <;> rcases h2 with ⟨s2, d2⟩ | ⟨s2, d2⟩ <;> refine key _ _ d1 d2 ?_
    · rw [abs_of_neg (by linarith), abs_of_pos s1] at hS
      refine Or.inl ⟨by linarith, rfl, ?_⟩
      rw [abs_of_pos (by linarith : 0 < tri (σ t + 1) - tri (σ t))]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rw [abs_of_pos (by linarith), abs_of_pos s1] at hS
      refine Or.inr ⟨by linarith, rfl, ?_⟩
      rw [abs_of_pos (by linarith : 0 < tri (σ t) + tri (σ t + 1))]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rw [abs_of_neg (by linarith), abs_of_neg s1] at hS
      refine Or.inr ⟨by linarith, by ring, ?_⟩
      rw [abs_of_neg (by linarith : tri (σ t) + tri (σ t + 1) < 0)]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · rw [abs_of_pos (by linarith), abs_of_neg s1] at hS
      refine Or.inl ⟨by linarith, rfl, ?_⟩
      rw [abs_of_neg (by linarith : tri (σ t + 1) - tri (σ t) < 0)]
      exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ### Uniqueness -/

/-- `(ξ, η)` is a motion on the square at the rate `g` for the times in `[a, b]` that are not in `E`. -/
structure Motion (g : ℝ → ℝ) (E : Set ℝ) (a b : ℝ) (ξ η : ℝ → ℝ) : Prop where
  cx : ContinuousOn ξ (Icc a b)
  cy : ContinuousOn η (Icc a b)
  eqn : ∀ t ∈ Ioo a b, t ∉ E → SqODE (g t) ξ η t

variable {g ξ η ξ₁ η₁ ξ₂ η₂ : ℝ → ℝ} {E : Set ℝ} {a b : ℝ}

theorem Motion.turn (h : Motion g E a b ξ η) : Motion g E a b η (fun s => -ξ s) :=
  ⟨h.cy, h.cx.neg, fun t ht htE => (h.eqn t ht htE).turn⟩

theorem Motion.mono (h : Motion g E a b ξ η) {b' : ℝ} (hb : b' ≤ b) : Motion g E a b' ξ η :=
  ⟨h.cx.mono (Icc_subset_Icc_right hb), h.cy.mono (Icc_subset_Icc_right hb), fun t ht htE => h.eqn t ⟨ht.1, ht.2.trans_le hb⟩ htE⟩

/-- The half side of the square is conserved. -/
theorem Motion.radius (hE : E.Countable) (h : Motion g E a b ξ η) : ∀ t ∈ Icc a b, max |ξ t| |η t| = max |ξ a| |η a| := by
  have key : ∀ x y : ℝ, min (-x ^ 2) (-y ^ 2) = -(max |x| |y|) ^ 2 := by
    intro x y
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h, sq_abs, min_eq_right (neg_le_neg (sq_le_sq.2 h))]
    · rw [max_eq_left h, sq_abs, min_eq_left (neg_le_neg (sq_le_sq.2 h))]
  have hc := const_of_deriv_zero (f := fun t => min (-ξ t ^ 2) (-η t ^ 2)) ((h.cx.pow 2).neg.inf (h.cy.pow 2).neg) hE fun t ht htE => by
    obtain ⟨h1, h2⟩ := h.eqn t ht htE
    have hm : ∀ {d₁ d₂ : ℝ}, HasDerivAt ξ d₁ t → HasDerivAt η d₂ t → (|η t| ≤ |ξ t| → d₁ = 0) → (|ξ t| ≤ |η t| → d₂ = 0) →
        HasDerivAt (fun t => min (-ξ t ^ 2) (-η t ^ 2)) 0 t := fun hd1 hd2 e1 e2 =>
      deriv_congr ((hasDerivAt_min_iff (G := 1) (a := 0) (hd1.pow 2).neg (hd2.pow 2).neg zero_le_one).2
        ⟨fun hle => by rw [e1 (sq_le_sq.1 (by simpa using hle))]; ring, fun hle => by rw [e2 (sq_le_sq.1 (by simpa using hle))]; ring⟩) rfl fun v => by simp
    rcases le_total |ξ t| |η t| with hle | hle
    · obtain ⟨d1, d2⟩ := h1 hle
      exact hm d1 d2 (fun hle' => d1.unique (h2 hle').1) fun _ => rfl
    · obtain ⟨d1, d2⟩ := h2 hle
      exact hm d1 d2 (fun _ => rfl) fun hle' => d2.unique (h1 hle').2
  intro t ht
  have h1 := hc t ht
  simp only [key, neg_inj] at h1
  exact (sq_eq_sq₀ (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _))).1 h1

/-- Where `y < x`, the point `(x, y)` is on the lower or on the right side of its square. -/
theorem lower_or_right {x y : ℝ} (hlt : y < x) : (|x| ≤ |y| ∧ y < 0) ∨ (|y| ≤ |x| ∧ 0 < x) := by
  rcases le_total |x| |y| with hle | hle
  · refine Or.inl ⟨hle, not_le.1 fun h => ?_⟩
    rw [abs_of_nonneg h] at hle
    linarith [le_abs_self x]
  · refine Or.inr ⟨hle, not_le.1 fun h => ?_⟩
    rw [abs_of_nonpos h] at hle
    linarith [neg_abs_le y]

/-- On the lower and on the right side `ξ + η` is a coordinate that decreases at the rate `2 g ρ`. -/
theorem SqODE.sum {g t : ℝ} (h : SqODE g ξ η t) (hlt : η t < ξ t) : HasDerivAt (fun s => ξ s + η s) (-(2 * g * max |ξ t| |η t|)) t := by
  rcases lower_or_right hlt with ⟨hle, h0⟩ | ⟨hle, h0⟩
  · rw [max_eq_right hle, abs_of_neg h0]
    exact deriv_congr ((h.1 hle).1.add (h.1 hle).2) (by ring)
  · rw [max_eq_left hle, abs_of_pos h0]
    exact deriv_congr ((h.2 hle).1.add (h.2 hle).2) (by ring)

/-- On the lower and on the right side the half side of the square and `x + y` determine the point. -/
theorem sub_eq_of_lt {x y : ℝ} (hlt : y < x) : x - y = 2 * max |x| |y| - |x + y| := by
  rcases lower_or_right hlt with ⟨hle, h0⟩ | ⟨hle, h0⟩
  · rw [max_eq_right hle]
    rw [abs_of_neg h0] at hle ⊢
    rw [abs_of_nonpos (by linarith [le_abs_self x])]; ring
  · rw [max_eq_left hle]
    rw [abs_of_pos h0] at hle ⊢
    rw [abs_of_nonneg (by linarith [neg_abs_le y])]; ring

/-- Two motions that start at the same point coincide as long as both remain on the lower and right side. -/
theorem Motion.eq_of_lt (hE : E.Countable) (h1 : Motion g E a b ξ₁ η₁) (h2 : Motion g E a b ξ₂ η₂) (e1 : ξ₁ a = ξ₂ a) (e2 : η₁ a = η₂ a)
    (p : ∀ t ∈ Icc a b, η₁ t < ξ₁ t ∧ η₂ t < ξ₂ t) : ∀ t ∈ Icc a b, ξ₁ t = ξ₂ t ∧ η₁ t = η₂ t := by
  have r : ∀ t ∈ Icc a b, max |ξ₁ t| |η₁ t| = max |ξ₂ t| |η₂ t| := fun t ht => by rw [h1.radius hE t ht, h2.radius hE t ht, e1, e2]
  have hc := const_of_deriv_zero (f := fun t => (ξ₁ t + η₁ t) - (ξ₂ t + η₂ t)) ((h1.cx.add h1.cy).sub (h2.cx.add h2.cy)) hE fun t ht htE => by
    have ht' := Ioo_subset_Icc_self ht
    exact deriv_congr (((h1.eqn t ht htE).sum (p t ht').1).sub ((h2.eqn t ht htE).sum (p t ht').2)) (by rw [r t ht']; ring)
  intro t ht
  have h3 : ξ₁ t + η₁ t = ξ₂ t + η₂ t := by have := hc t ht; simp only [e1, e2, sub_self] at this; linarith
  have h4 : ξ₁ t - η₁ t = ξ₂ t - η₂ t := by rw [sub_eq_of_lt (p t ht).1, sub_eq_of_lt (p t ht).2, r t ht, h3]
  exact ⟨by linarith, by linarith⟩

/-- Two motions that coincide at the time `a` coincide for a while. -/
theorem Motion.locally_unique (hab : a < b) (hE : E.Countable) (h1 : Motion g E a b ξ₁ η₁) (h2 : Motion g E a b ξ₂ η₂)
    (e1 : ξ₁ a = ξ₂ a) (e2 : η₁ a = η₂ a) : ∃ b', a < b' ∧ b' ≤ b ∧ ∀ t ∈ Icc a b', ξ₁ t = ξ₂ t ∧ η₁ t = η₂ t := by
  have key : ∀ {x₁ y₁ x₂ y₂ : ℝ → ℝ}, Motion g E a b x₁ y₁ → Motion g E a b x₂ y₂ → x₁ a = x₂ a → y₁ a = y₂ a → y₁ a < x₁ a →
      ∃ b', a < b' ∧ b' ≤ b ∧ ∀ t ∈ Icc a b', x₁ t = x₂ t ∧ y₁ t = y₂ t := by
    intro x₁ y₁ x₂ y₂ h1 h2 e1 e2 hlt
    have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
    obtain ⟨b', h3, h4, h5⟩ := exists_shorter hab
      (((h1.cy a ha).eventually_lt (h1.cx a ha) hlt).and ((h2.cy a ha).eventually_lt (h2.cx a ha) (by rwa [← e1, ← e2])))
    exact ⟨b', h3, h4, (h1.mono h4).eq_of_lt hE (h2.mono h4) e1 e2 h5⟩
  rcases lt_trichotomy (η₁ a) (ξ₁ a) with h | h | h
  · exact key h1 h2 e1 e2 h
  · rcases lt_trichotomy (ξ₁ a) 0 with h0 | h0 | h0
    · -- the lower left corner
      obtain ⟨b', h3, h4, h5⟩ := key h1.turn.turn.turn h2.turn.turn.turn (by simp [e2]) (by simp [e1]) (by simp only [neg_neg]; linarith)
      exact ⟨b', h3, h4, fun t ht => ⟨by simpa using (h5 t ht).2, by simpa using (h5 t ht).1⟩⟩
    · -- the centre
      refine ⟨b, hab, le_rfl, fun t ht => ?_⟩
      have h3 := h1.radius hE t ht
      have h4 := h2.radius hE t ht
      rw [← e1, ← e2] at h4
      rw [h, h0, abs_zero, max_self] at h3 h4
      have h5 : ∀ x y : ℝ, max |x| |y| = 0 → x = 0 ∧ y = 0 := fun x y hm =>
        ⟨abs_nonpos_iff.1 (hm ▸ le_max_left _ _), abs_nonpos_iff.1 (hm ▸ le_max_right _ _)⟩
      rw [(h5 _ _ h3).1, (h5 _ _ h3).2, (h5 _ _ h4).1, (h5 _ _ h4).2]
      exact ⟨rfl, rfl⟩
    · -- the upper right corner
      obtain ⟨b', h3, h4, h5⟩ := key h1.turn h2.turn e2 (by simp [e1]) (by linarith)
      exact ⟨b', h3, h4, fun t ht => ⟨by simpa using (h5 t ht).2, (h5 t ht).1⟩⟩
  · -- the left and the upper side
    obtain ⟨b', h3, h4, h5⟩ := key h1.turn.turn h2.turn.turn (by simp [e1]) (by simp [e2]) (by linarith)
    exact ⟨b', h3, h4, fun t ht => ⟨by simpa using (h5 t ht).1, by simpa using (h5 t ht).2⟩⟩

end PulseAux
end Osc
