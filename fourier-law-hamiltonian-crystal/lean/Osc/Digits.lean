import Osc.Basic

/-! Fresh digits. If the phases are independent and uniform, then the digits of a slot are independent and uniform, and the new phases are again independent and
uniform, and independent of the digits and of everything that was independent of the old phases. So the law of the actions after `k` slots is the law of the
chain with independent uniform digits.

For one pair with the phases `p`, `q` the order of the argument is this. The lead `r = {p - q}` and `q` are independent and uniform. For a given `r` the new
phase `q'` of the second atom is a shift of `q`, hence uniform and independent of `r`. For a given `q'` the arc `c` of `r` is uniform, and the new phase
`p' = {N r + q'}` of the first atom is uniform and independent of `c`. The actions enter only through a shift of both phases by a constant. -/

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace Osc

variable (P : Params) {ℓ : ℕ} [NeZero ℓ]

/-! ### Auxiliary lemmas

They live in the namespace `Osc.DigitsAux`, so that their names cannot collide with those of the other files. -/
namespace DigitsAux

/-! #### The uniform law on `[0,1)` -/

instance isProb_unif : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- Over an interval of length 1 the fractional part is uniform on `[0,1)`. -/
theorem lintegral_fract_Ico (f : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Set.Ico a (a + 1), f (Int.fract t) = ∫⁻ t in Set.Ico (0 : ℝ) 1, f t := by
  have hper : ∀ (g : AddSubgroup.zmultiples (1 : ℝ)) (x : ℝ), f (Int.fract (g +ᵥ x)) = f (Int.fract x) := by
    rintro ⟨_, n, rfl⟩ x
    simp [AddSubgroup.vadd_def]
  calc ∫⁻ t in Set.Ico a (a + 1), f (Int.fract t)
      = ∫⁻ t in Set.Ioc a (a + 1), f (Int.fract t) := setLIntegral_congr Ico_ae_eq_Ioc
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) (0 + 1), f (Int.fract t) :=
        (isAddFundamentalDomain_Ioc one_pos a volume).setLIntegral_eq (isAddFundamentalDomain_Ioc one_pos 0 volume) (fun t => f (Int.fract t)) hper
    _ = ∫⁻ t in Set.Ico (0 : ℝ) 1, f (Int.fract t) := by rw [zero_add]; exact setLIntegral_congr Ico_ae_eq_Ioc.symm
    _ = ∫⁻ t in Set.Ico (0 : ℝ) 1, f t :=
        setLIntegral_congr_fun measurableSet_Ico fun t ht => by simp only [Int.fract_eq_self.mpr ⟨ht.1, ht.2⟩]

/-- The same after a shift by `κ`. -/
theorem lintegral_fract_add_Ico (f : ℝ → ℝ≥0∞) (a κ : ℝ) :
    ∫⁻ t in Set.Ico a (a + 1), f (Int.fract (t + κ)) = ∫⁻ t in Set.Ico (0 : ℝ) 1, f t := by
  rw [← lintegral_fract_Ico f (a + κ), ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_right_eq_self ((Set.Ico (a + κ) (a + κ + 1)).indicator fun t => f (Int.fract t)) κ]
  congr 1 with t
  by_cases h : t ∈ Set.Ico a (a + 1)
  · have h' : t + κ ∈ Set.Ico (a + κ) (a + κ + 1) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : t + κ ∉ Set.Ico (a + κ) (a + κ + 1) := fun h1 => h ⟨by linarith [h1.1], by linarith [h1.2]⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- A uniform phase, shifted by a constant, is uniform. -/
theorem lintegral_unif_shift (f : ℝ → ℝ≥0∞) (κ : ℝ) : ∫⁻ t, f (Int.fract (t + κ)) ∂unif = ∫⁻ t, f t ∂unif := by
  have h := lintegral_fract_add_Ico f 0 κ
  rwa [zero_add] at h

/-- Change of variables `u = n r`. -/
theorem lintegral_scale {n : ℕ} (hn : 0 < n) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ r in Set.Ico (0 : ℝ) 1, h ((n : ℝ) * r) = (n : ℝ≥0∞)⁻¹ * ∫⁻ u in Set.Ico (0 : ℝ) n, h u := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := Real.map_volume_mul_left (a := (n : ℝ)) hn'.ne'
  have h2 : ENNReal.ofReal |((n : ℝ))⁻¹| = (n : ℝ≥0∞)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hn'), ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]
  rw [h2] at h1
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico, ← smul_eq_mul, ← lintegral_smul_measure, ← h1,
    lintegral_map (hh.indicator measurableSet_Ico) (measurable_const_mul _)]
  congr 1 with r
  by_cases hr : r ∈ Set.Ico (0 : ℝ) 1
  · have hr' : (n : ℝ) * r ∈ Set.Ico (0 : ℝ) n := ⟨mul_nonneg hn'.le hr.1, by nlinarith [hr.2]⟩
    rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr']
  · have hr' : (n : ℝ) * r ∉ Set.Ico (0 : ℝ) n := fun h3 =>
      hr ⟨nonneg_of_mul_nonneg_right h3.1 hn', lt_of_mul_lt_mul_left (by simpa using h3.2) hn'.le⟩
    rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr']

/-- Cutting `[0,n)` into unit intervals. -/
theorem lintegral_Ico_nat (n : ℕ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ico (0 : ℝ) n, h u = ∑ i ∈ Finset.range n, ∫⁻ u in Set.Ico (i : ℝ) (i + 1), h u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Set.Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ) = Set.Ico (0 : ℝ) n ∪ Set.Ico (n : ℝ) (n + 1) := by
      rw [Set.Ico_union_Ico_eq_Ico (Nat.cast_nonneg n) (by linarith)]
      push_cast; rfl
    rw [h1, lintegral_union measurableSet_Ico (Set.Ico_disjoint_Ico_same), ih, Finset.sum_range_succ]

/-! #### One pair -/

theorem N_pos : 0 < P.N := lt_of_lt_of_le (by norm_num) P.hN

/-- The arc of a lead `r`. The remainder modulo `N` only makes the definition total. -/
def arc (r : ℝ) : Fin P.N := ⟨⌊(P.N : ℝ) * r⌋₊ % P.N, Nat.mod_lt _ (N_pos P)⟩

/-- The digit of a pair of phases. -/
def dig (w : ℝ × ℝ) : Fin P.N := ⟨digit P w.1 w.2, digit_lt P _ _⟩

/-- The phases of a pair after a contact. The actions `i`, `j` enter through the number `κ = b (i + j)`. -/
def turn (κ : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  let q' := w.2 - digit P w.1 w.2 * lead w.1 w.2 + shift P (digit P w.1 w.2) - κ
  (Int.fract (q' + P.N * lead w.1 w.2), Int.fract q')

/-- The shift of the second phase in a contact with the lead `r`. -/
def back (κ r : ℝ) : ℝ := shift P (arc P r) - (arc P r : ℕ) * r - κ

theorem dig_eq_arc (w : ℝ × ℝ) : dig P w = arc P (lead w.1 w.2) := Fin.ext (Nat.mod_eq_of_lt (digit_lt P w.1 w.2)).symm

/-- In a contact with the lead `r` the second phase is shifted by `back r`, and afterwards the first phase is ahead of it by `N r`. -/
theorem turn_eq (κ : ℝ) (w : ℝ × ℝ) : turn P κ w =
    (Int.fract (P.N * lead w.1 w.2 + Int.fract (w.2 + back P κ (lead w.1 w.2))), Int.fract (w.2 + back P κ (lead w.1 w.2))) := by
  have h1 : ((arc P (lead w.1 w.2) : Fin P.N) : ℕ) = digit P w.1 w.2 := congrArg Fin.val (dig_eq_arc P w).symm
  have h2 : w.2 - digit P w.1 w.2 * lead w.1 w.2 + shift P (digit P w.1 w.2) - κ = w.2 + back P κ (lead w.1 w.2) := by rw [back, h1]; ring
  simp only [turn, h2]
  refine Prod.ext (Int.fract_eq_fract.mpr ⟨⌊w.2 + back P κ (lead w.1 w.2)⌋, ?_⟩) rfl
  rw [Int.fract]; ring

section measurability
variable {α : Type*} [MeasurableSpace α]

@[fun_prop] theorem measurable_lead {p q : α → ℝ} (hp : Measurable p) (hq : Measurable q) : Measurable fun a => lead (p a) (q a) := by
  unfold lead; fun_prop

@[fun_prop] theorem measurable_arc {r : α → ℝ} (hr : Measurable r) : Measurable fun a => arc P (r a) :=
  (measurable_from_top (f := fun n : ℕ => (⟨n % P.N, Nat.mod_lt _ (N_pos P)⟩ : Fin P.N))).comp (Nat.measurable_floor.comp (hr.const_mul _))

@[fun_prop] theorem measurable_dig {w : α → ℝ × ℝ} (hw : Measurable w) : Measurable fun a => dig P (w a) := by
  simp only [dig_eq_arc]; fun_prop

@[fun_prop] theorem measurable_back {κ r : α → ℝ} (hκ : Measurable κ) (hr : Measurable r) : Measurable fun a => back P (κ a) (r a) := by
  unfold back; fun_prop

@[fun_prop] theorem measurable_turn {κ : α → ℝ} {w : α → ℝ × ℝ} (hκ : Measurable κ) (hw : Measurable w) :
    Measurable fun a => turn P (κ a) (w a) := by
  simp only [turn_eq]; fun_prop

end measurability

/-- For a uniform lead `r` the arc is uniform, and `N r + κ` modulo one is uniform and independent of the arc. -/
theorem lintegral_arc (κ : ℝ) (F : Fin P.N → ℝ → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    ∫⁻ r, F (arc P r) (Int.fract ((P.N : ℝ) * r + κ)) ∂unif = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ t, F c t ∂unif := by
  have hF' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  -- the arc as a function of `u = N r`
  let d : ℝ → Fin P.N := fun u => ⟨⌊u⌋₊ % P.N, Nat.mod_lt _ (N_pos P)⟩
  have hd : Measurable d := (measurable_from_top (f := fun n : ℕ => (⟨n % P.N, Nat.mod_lt _ (N_pos P)⟩ : Fin P.N))).comp Nat.measurable_floor
  have hh : Measurable fun u : ℝ => F (d u) (Int.fract (u + κ)) := hF'.comp (show Measurable fun u => (d u, Int.fract (u + κ)) by fun_prop)
  refine (lintegral_scale (N_pos P) (fun u : ℝ => F (d u) (Int.fract (u + κ))) hh).trans ?_
  -- the arc `c` corresponds to the unit interval that begins at `c`
  rw [lintegral_Ico_nat, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold unif
  rw [← lintegral_fract_add_Ico (F c) (c : ℕ) κ]
  refine setLIntegral_congr_fun measurableSet_Ico fun u hu => ?_
  have h1 : ⌊u⌋₊ = (c : ℕ) := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hu.1)).mpr ⟨hu.1, hu.2⟩
  have h2 : d u = c := Fin.ext (by simp only [d, h1]; exact Nat.mod_eq_of_lt c.isLt)
  simp only [h2]

/-- One pair, tested with `F`: the digit and the two new phases are independent and uniform. -/
theorem lintegral_turn (κ : ℝ) (F : Fin P.N → ℝ × ℝ → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    ∫⁻ w, F (dig P w) (turn P κ w) ∂(unif.prod unif) = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ w, F c w ∂(unif.prod unif) := by
  have hF' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  -- the integrand as a function of the lead `r` and the new phase `q` of the second atom
  let K : ℝ → ℝ → ℝ≥0∞ := fun r q => F (arc P r) (Int.fract (P.N * r + q), q)
  have hK : Measurable (Function.uncurry K) :=
    hF'.comp (show Measurable fun y : ℝ × ℝ => (arc P y.1, (Int.fract (P.N * y.1 + y.2), y.2)) by fun_prop)
  have hK' : Measurable (Function.uncurry fun r q : ℝ => K r (Int.fract (q + back P κ r))) :=
    hK.comp (show Measurable fun y : ℝ × ℝ => (y.1, Int.fract (y.2 + back P κ y.1)) by fun_prop)
  have hm : Measurable fun w : ℝ × ℝ => F (dig P w) (turn P κ w) := hF'.comp (show Measurable fun w => (dig P w, turn P κ w) by fun_prop)
  have h0 : ∀ p q : ℝ, F (dig P (p, q)) (turn P κ (p, q)) = K (Int.fract (p + -q)) (Int.fract (q + back P κ (Int.fract (p + -q)))) := fun p q => by
    rw [turn_eq, dig_eq_arc, lead, sub_eq_add_neg]
  calc ∫⁻ w, F (dig P w) (turn P κ w) ∂(unif.prod unif)
      = ∫⁻ q, ∫⁻ p, K (Int.fract (p + -q)) (Int.fract (q + back P κ (Int.fract (p + -q)))) ∂unif ∂unif := by
        rw [lintegral_prod_symm' _ hm]; simp only [h0]
    -- for a given `q` the lead is uniform
    _ = ∫⁻ q, ∫⁻ r, K r (Int.fract (q + back P κ r)) ∂unif ∂unif :=
        lintegral_congr fun q => lintegral_unif_shift (fun r => K r (Int.fract (q + back P κ r))) (-q)
    _ = ∫⁻ r, ∫⁻ q, K r (Int.fract (q + back P κ r)) ∂unif ∂unif := (lintegral_lintegral_swap hK'.aemeasurable).symm
    -- for a given lead the new second phase is uniform
    _ = ∫⁻ r, ∫⁻ q, K r q ∂unif ∂unif := lintegral_congr fun r => lintegral_unif_shift (K r) (back P κ r)
    _ = ∫⁻ q, ∫⁻ r, K r q ∂unif ∂unif := lintegral_lintegral_swap hK.aemeasurable
    -- for a given new second phase the arc and the new first phase are uniform and independent
    _ = ∫⁻ q, (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ p, F c (p, q) ∂unif ∂unif :=
        lintegral_congr fun q => lintegral_arc P q (fun c p => F c (p, q)) fun c => (hF c).comp measurable_prodMk_right
    _ = (P.N : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ w, F c w ∂(unif.prod unif) := by
        have h1 : ∀ c, Measurable fun q => ∫⁻ p, F c (p, q) ∂unif := fun c => (hF c).lintegral_prod_left'
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => h1 c), lintegral_finsetSum _ fun c _ => h1 c]
        simp only [lintegral_prod_symm' _ (hF _)]

/-- The uniform law of a digit. -/
def unifDigit : Measure (Fin P.N) := (P.N : ℝ≥0∞)⁻¹ • Measure.count

instance isFiniteMeasure_unifDigit : IsFiniteMeasure (unifDigit P) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (N_pos P).ne'))

/-- One pair: the digit and the two new phases are independent and uniform. -/
theorem map_turn (κ : ℝ) : Measure.map (fun w : ℝ × ℝ => (dig P w, turn P κ w)) (unif.prod unif) = (unifDigit P).prod (unif.prod unif) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ hf.aemeasurable, unifDigit, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  exact lintegral_turn P κ (fun c w => f (c, w)) fun c => hf.comp measurable_prodMk_left

/-! #### All pairs -/

/-- The phases of all atoms from the phases of the pairs of slot `k`. -/
def join (k : ℕ) (g : ZMod ℓ → ℝ × ℝ) : Field ℓ := fun a => if isFirst k a then (g (pairOf k a)).1 else (g (pairOf k a)).2

/-- The phases of the pairs of slot `k` from the phases of all atoms. -/
def split (k : ℕ) (φ : Field ℓ) : ZMod ℓ → ℝ × ℝ := fun x => (φ (first k x), φ (second k x))

omit [NeZero ℓ] in
theorem split_join (k : ℕ) (g : ZMod ℓ → ℝ × ℝ) : split k (join k g) = g := by funext x; simp [split, join]

omit [NeZero ℓ] in
@[fun_prop] theorem measurable_join (k : ℕ) : Measurable (join k : (ZMod ℓ → ℝ × ℝ) → Field ℓ) := by
  refine measurable_pi_lambda _ fun a => ?_
  unfold join
  split_ifs <;> fun_prop

omit [NeZero ℓ] in
@[fun_prop] theorem measurable_split (k : ℕ) : Measurable (split k : Field ℓ → ZMod ℓ → ℝ × ℝ) := by unfold split; fun_prop

/-- A product over the atoms is a product over the pairs of slot `k`. -/
theorem prod_pairs (k : ℕ) (f : Atom ℓ → ℝ≥0∞) : ∏ a, f a = ∏ x : ZMod ℓ, f (first k x) * f (second k x) := by
  rw [← (pairEquiv (ℓ := ℓ) k).prod_comp f, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [pairEquiv, mul_comm]

/-- Independent uniform phases of all pairs are independent uniform phases of all atoms. -/
theorem map_join (k : ℕ) : Measure.map (join k) (Measure.pi fun _ : ZMod ℓ => unif.prod unif) = phases ℓ := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  -- the preimage of a box is a box
  have h : join k ⁻¹' (Set.univ.pi s) = Set.univ.pi fun x : ZMod ℓ => s (first k x) ×ˢ s (second k x) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h x => ⟨by simpa [join] using h (first k x), by simpa [join] using h (second k x)⟩, fun h a => ?_⟩
    by_cases ha : isFirst k a
    · have e : a = first k (pairOf k a) := ha
      rw [e]; simpa [join] using (h (pairOf k a)).1
    · rw [eq_second_of_not_isFirst k ha]; simpa [join] using (h (pairOf k a)).2
  rw [Measure.map_apply (measurable_join k) (MeasurableSet.univ_pi hs), h, Measure.pi_pi]
  simp only [Measure.prod_prod]
  exact (prod_pairs k fun a => unif (s a)).symm

/-- The product of the uniform laws of the digits is the uniform law on the digit vectors. -/
theorem pi_unifDigit : (Measure.pi fun _ : ZMod ℓ => unifDigit P) = ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ • Measure.count := by
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.pi_singleton]
  simp [unifDigit, ZMod.card, ENNReal.inv_pow]

/-- All pairs with fixed `κ`: the digits and the new phases are independent and uniform. -/
theorem map_turns (κ : ZMod ℓ → ℝ) :
    Measure.map (fun g : ZMod ℓ → ℝ × ℝ => (fun x => dig P (g x), fun x => turn P (κ x) (g x))) (Measure.pi fun _ => unif.prod unif) =
      (((P.N : ℝ≥0∞) ^ ℓ)⁻¹ • (Measure.count : Measure (ZMod ℓ → Fin P.N))).prod (Measure.pi fun _ => unif.prod unif) := by
  -- the pairs are independent, so that `map_turn` can be used for each of them
  have h1 : Measure.map (fun (g : ZMod ℓ → ℝ × ℝ) x => (dig P (g x), turn P (κ x) (g x))) (Measure.pi fun _ => unif.prod unif) =
      Measure.pi fun _ : ZMod ℓ => (unifDigit P).prod (unif.prod unif) := by
    have : ∀ x : ZMod ℓ, SigmaFinite (Measure.map (fun w : ℝ × ℝ => (dig P w, turn P (κ x) w)) (unif.prod unif)) := fun x => by
      rw [map_turn]; infer_instance
    rw [Measure.pi_map_pi (f := fun (x : ZMod ℓ) (w : ℝ × ℝ) => (dig P w, turn P (κ x) w)) fun x => by fun_prop]
    simp only [map_turn]
  -- a vector of pairs is a pair of vectors
  have h2 : (fun g : ZMod ℓ → ℝ × ℝ => ((fun x => dig P (g x), fun x => turn P (κ x) (g x)) : (ZMod ℓ → Fin P.N) × (ZMod ℓ → ℝ × ℝ))) =
      MeasurableEquiv.arrowProdEquivProdArrow (Fin P.N) (ℝ × ℝ) (ZMod ℓ) ∘ fun g x => (dig P (g x), turn P (κ x) (g x)) := rfl
  rw [h2, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), h1,
    (measurePreserving_arrowProdEquivProdArrow (Fin P.N) (ℝ × ℝ) (ZMod ℓ) _ _).map_eq, pi_unifDigit]

/-- The new phases of all atoms in slot `k`, if the actions shift the phases of the pair `x` by `-κ x`. -/
def turns (k : ℕ) (κ : ZMod ℓ → ℝ) (φ : Field ℓ) : Field ℓ := join k fun x => turn P (κ x) (split k φ x)

omit [NeZero ℓ] in
@[fun_prop] theorem measurable_digits (k : ℕ) : Measurable (digits P k : Field ℓ → ZMod ℓ → Fin P.N) :=
  show Measurable fun φ x => dig P (split k φ x) by fun_prop

omit [NeZero ℓ] in
@[fun_prop] theorem measurable_turns {α : Type*} [MeasurableSpace α] (k : ℕ) {κ : α → ZMod ℓ → ℝ} {φ : α → Field ℓ} (hκ : Measurable κ) (hφ : Measurable φ) :
    Measurable fun a => turns P k (κ a) (φ a) := by unfold turns; fun_prop

/-- `map_turns` for the atoms, tested with `F`. -/
theorem lintegral_turns (k : ℕ) (κ : ZMod ℓ → ℝ) (F : (ZMod ℓ → Fin P.N) → Field ℓ → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    ∫⁻ φ, F (digits P k φ) (turns P k κ φ) ∂(phases ℓ) = ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c, ∫⁻ φ, F c φ ∂(phases ℓ) := by
  have hF' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  have hm : Measurable fun φ : Field ℓ => F (digits P k φ) (turns P k κ φ) :=
    hF'.comp (show Measurable fun φ => (digits P k φ, turns P k κ φ) by fun_prop)
  have hj : Measurable (Function.uncurry fun c g => F c (join k g)) := measurable_from_prod_countable_right fun c => (hF c).comp (measurable_join k)
  have h := lintegral_map (μ := Measure.pi fun _ : ZMod ℓ => unif.prod unif) hj
    (show Measurable fun g : ZMod ℓ → ℝ × ℝ => (fun x => dig P (g x), fun x => turn P (κ x) (g x)) by fun_prop)
  rw [map_turns, lintegral_prod _ hj.aemeasurable, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul] at h
  rw [← map_join k, lintegral_map hm (measurable_join k)]
  simp only [lintegral_map (hF _) (measurable_join k)]
  refine Eq.trans (lintegral_congr fun g => ?_) h.symm
  show F (fun x => dig P (split k (join k g) x)) (join k fun x => turn P (κ x) (split k (join k g) x)) = _
  rw [split_join]
  rfl

/-! #### One slot -/

theorem isFiniteMeasure_avg {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (G : (ZMod ℓ → Fin P.N) → α → γ) (ν : Measure α) [IsFiniteMeasure ν] :
    IsFiniteMeasure (avg P G ν) :=
  Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (N_pos P).ne')))

/-- The digits, applied to `v`, and the new phases are measurable. -/
theorem measurable_fresh {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (k : ℕ) {κ : α → ZMod ℓ → ℝ} (hκ : Measurable κ)
    {G : (ZMod ℓ → Fin P.N) → α → γ} (hG : ∀ c, Measurable (G c)) :
    Measurable fun w : Field ℓ × α => (turns P k (κ w.2) w.1, G (digits P k w.1) w.2) := by
  have hG' : Measurable (Function.uncurry G) := measurable_from_prod_countable_right hG
  have h : Measurable fun w : Field ℓ × α => G (digits P k w.1) w.2 := hG'.comp (show Measurable fun w : Field ℓ × α => (digits P k w.1, w.2) by fun_prop)
  fun_prop

/-- The shift of the phases of the pairs by the actions. -/
def push (k : ℕ) (J : Field ℓ) (x : ZMod ℓ) : ℝ := P.b * (J (first k x) + J (second k x))

omit [NeZero ℓ] in
theorem measurable_push (k : ℕ) : Measurable (push P k : Field ℓ → ZMod ℓ → ℝ) := by unfold push; fun_prop

omit [NeZero ℓ] in
theorem slotMap_eq (k : ℕ) : (slotMap P k : State ℓ → State ℓ) = fun z => (turns P k (push P k z.2) z.1, slotJ P k (digits P k z.1) z.2) :=
  funext fun z => Prod.ext rfl (slotMap_snd P k z)

end DigitsAux

open DigitsAux

/-! ### Results -/

/-- The law of the phases is a probability law. -/
theorem isProb_phases : IsProbabilityMeasure (phases ℓ) := by unfold phases; infer_instance

/-- General form of `FreshDigits`. A random element `v` of any space, independent of the uniform phases, decides how far the phases are shifted (`κ v x`).
The digits are then uniform and independent of `v`, and the new phases are uniform and independent of `v` and the digits. -/
theorem DigitsAux.map_fresh {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] (k : ℕ) (ν : Measure α) [IsFiniteMeasure ν]
    (κ : α → ZMod ℓ → ℝ) (hκ : Measurable κ) (G : (ZMod ℓ → Fin P.N) → α → γ) (hG : ∀ c, Measurable (G c)) :
    Measure.map (fun w : Field ℓ × α => (turns P k (κ w.2) w.1, G (digits P k w.1) w.2)) ((phases ℓ).prod ν) = (phases ℓ).prod (avg P G ν) := by
  have := isProb_phases (ℓ := ℓ)
  have := isFiniteMeasure_avg P G ν
  have hm := measurable_fresh P k hκ hG
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun w : Field ℓ × α => f (turns P k (κ w.2) w.1, G (digits P k w.1) w.2) := hf.comp hm
  have h1 : Measurable fun v : γ => ∫⁻ φ, f (φ, v) ∂(phases ℓ) := hf.lintegral_prod_left'
  have h2 : ∀ c, Measurable fun v : α => ∫⁻ φ, f (φ, G c v) ∂(phases ℓ) := fun c => h1.comp (hG c)
  -- integrate over the phases first, for a given `v`
  rw [lintegral_map hf hm, lintegral_prod_symm' _ hfm, lintegral_prod_symm' _ hf]
  calc ∫⁻ v, ∫⁻ φ, f (turns P k (κ v) φ, G (digits P k φ) v) ∂(phases ℓ) ∂ν
      = ∫⁻ v, ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c, ∫⁻ φ, f (φ, G c v) ∂(phases ℓ) ∂ν :=
        lintegral_congr fun v => lintegral_turns P k (κ v) (fun c φ => f (φ, G c v)) fun c => hf.comp measurable_prodMk_right
    _ = ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c, ∫⁻ v, ∫⁻ φ, f (φ, G c v) ∂(phases ℓ) ∂ν := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => h2 c), lintegral_finsetSum _ fun c _ => h2 c]
    _ = ((P.N : ℝ≥0∞) ^ ℓ)⁻¹ * ∑ c, ∫⁻ v, ∫⁻ φ, f (φ, v) ∂(phases ℓ) ∂(Measure.map (G c) ν) := by
        simp only [lintegral_map h1 (hG _)]
    _ = ∫⁻ v, ∫⁻ φ, f (φ, v) ∂(phases ℓ) ∂(avg P G ν) := by
        rw [avg, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]

set_option linter.unusedSectionVars false in
/-- For given digits the new actions are a measurable function of the old ones. -/
theorem measurable_slotJ (k : ℕ) (c : ZMod ℓ → Fin P.N) : Measurable (slotJ P k c : Field ℓ → Field ℓ) := by
  refine measurable_pi_lambda _ fun a => ?_
  unfold slotJ share
  split_ifs <;> fun_prop

/-- One slot is a measurable map. -/
theorem measurable_slotMap (k : ℕ) : Measurable (slotMap P k : State ℓ → State ℓ) := by
  rw [slotMap_eq]
  exact measurable_fresh P k (measurable_push P k) (measurable_slotJ P k)

/-- The first `k` slots are a measurable map. -/
theorem measurable_run (k : ℕ) : Measurable (run P k : State ℓ → State ℓ) := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact (measurable_slotMap P (k + 1)).comp ih

/-- **The digits of a slot are fresh.** After a slot the phases are again independent and uniform, and independent of the new actions and of everything that was
independent of the old phases; the new actions arise from the old ones by independent uniform digits. -/
theorem freshDigits : FreshDigits P := by
  intro ℓ _ β _ k ν _
  refine ⟨measurable_slotMap P k, ?_⟩
  simp only [slotMap_eq]
  exact map_fresh P k ν (fun v => push P k v.2) ((measurable_push P k).comp measurable_snd) (fun c v => (v.1, slotJ P k c v.2))
    fun c => measurable_fst.prodMk ((measurable_slotJ P k c).comp measurable_snd)

/-- One slot, without a further random variable. -/
theorem DigitsAux.map_slotMap (ν : Measure (Field ℓ)) [IsFiniteMeasure ν] (k : ℕ) :
    Measure.map (slotMap P k) ((phases ℓ).prod ν) = (phases ℓ).prod (avg P (slotJ P k) ν) := by
  rw [slotMap_eq]
  exact map_fresh P k ν (push P k) (measurable_push P k) (slotJ P k) (measurable_slotJ P k)

/-- The law of the actions after `k` slots is finite. -/
theorem isFiniteMeasure_law (ν : Measure (Field ℓ)) [IsFiniteMeasure ν] (k : ℕ) : IsFiniteMeasure (law P ν k) := by
  induction k with
  | zero => assumption
  | succ k ih => exact isFiniteMeasure_avg P _ _

/-- **The crystal and the chain with independent digits.** If the phases are independent and uniform and independent of the actions, then after `k` slots the
phases are again independent and uniform and independent of the actions, and the actions have the law of the chain with independent uniform digits. -/
theorem map_run (ν : Measure (Field ℓ)) [IsFiniteMeasure ν] (k : ℕ) : Measure.map (run P k) ((phases ℓ).prod ν) = (phases ℓ).prod (law P ν k) := by
  induction k with
  | zero => exact Measure.map_id
  | succ k ih =>
    have := isFiniteMeasure_law P ν k
    have h : (run P (k + 1) : State ℓ → State ℓ) = slotMap P (k + 1) ∘ run P k := rfl
    rw [h, ← Measure.map_map (measurable_slotMap P (k + 1)) (measurable_run P k), ih, map_slotMap]
    rfl

/-- Expectations of functions of the actions after `k` slots. -/
theorem lintegral_run (ν : Measure (Field ℓ)) [IsFiniteMeasure ν] (k : ℕ) (F : Field ℓ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (run P k z).2 ∂((phases ℓ).prod ν) = ∫⁻ J, F J ∂(law P ν k) := by
  have := isProb_phases (ℓ := ℓ)
  have := isFiniteMeasure_law P ν k
  have hF1 : Measurable fun y : State ℓ => F y.2 := hF.comp measurable_snd
  have h := lintegral_map (μ := (phases ℓ).prod ν) hF1 (measurable_run P k)
  rw [map_run, lintegral_prod_symm' _ hF1] at h
  rw [← h]
  simp

end Osc
