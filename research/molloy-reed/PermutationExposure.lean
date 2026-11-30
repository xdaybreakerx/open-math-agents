import RandomClassColors
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Finite swap couplings for palette exposure in the Molloy–Reed coloring
argument. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory ProbabilityTheory

/-- Any bijection of a finite state space preserves its uniform law. -/
theorem map_uniformOfFintype_equiv {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (e : Equiv.Perm S) :
    (PMF.uniformOfFintype S).toMeasure.map e = (PMF.uniformOfFintype S).toMeasure := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hPre : (e : S → S) ⁻¹' {x} = {e.symm x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply _).symm),
      fun h => (congrArg e h).trans (e.apply_symm_apply _)⟩
  rw [hPre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

/-- Uniformly colored slots can be restriction of a uniform full injection
on a larger finite set of slots. -/
theorem map_uniformInjection_restrict {I A C : Type*} [Fintype I] [Fintype C]
    [Fintype (A ↪ C)] [Nonempty (A ↪ C)] [Fintype (I ↪ C)] [Nonempty (I ↪ C)]
    [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]
    [MeasurableSpace (I ↪ C)] [MeasurableSingletonClass (I ↪ C)] (sites : I ↪ A) :
    (uniformInjection A C).map (fun f => sites.trans f) = uniformInjection I C := by
  apply Measure.ext_of_singleton
  intro p
  have hMeas : Measurable (fun f : A ↪ C => sites.trans f) := measurable_of_countable _
  have hPre : (fun f : A ↪ C => sites.trans f) ⁻¹' {p} = {f | ∀ i, f (sites i) = p i} := by
    ext f
    exact ⟨fun h i => congrArg (fun g : I ↪ C => g i) (Set.mem_singleton_iff.mp h),
      fun h => Set.mem_singleton_iff.mpr (Function.Embedding.ext h)⟩
  rw [Measure.map_apply hMeas (measurableSet_singleton _), hPre]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (uniformInjection A C).real {f | ∀ i, f (sites i) = p i} =
    (uniformInjection I C).real {p}
  rw [measureReal_prescribed_injection, uniformInjection, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_embedding_eq, one_div]

/-- Restrict each group assignment to its designated slots. -/
def restrictGroups {J : Type*} {A B C : J → Type*} (sites : ∀ j, A j ↪ B j)
    (f : ∀ j, B j ↪ C j) (j : J) : A j ↪ C j :=
  (sites j).trans (f j)

/-- Restricting each independent uniform assignment preserves the product
of uniform laws on the designated slots. -/
theorem map_uniformGroups_restrict {J : Type*} [Fintype J] {A B C : J → Type*}
    [∀ j, Fintype (A j)] [∀ j, Fintype (C j)]
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, Fintype (B j ↪ C j)] [∀ j, Nonempty (B j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    [∀ j, MeasurableSpace (B j ↪ C j)] [∀ j, MeasurableSingletonClass (B j ↪ C j)]
    (sites : ∀ j, A j ↪ B j) : (uniformGroups B C).map (restrictGroups sites) = uniformGroups A C := by
  let restrict (j : J) (f : B j ↪ C j) := (sites j).trans f
  have hMap (j : J) : (uniformInjection (B j) (C j)).map (restrict j) = uniformInjection (A j) (C j) :=
    map_uniformInjection_restrict (sites j)
  let _ : ∀ j, SigmaFinite ((uniformInjection (B j) (C j)).map (restrict j)) := fun j => by
    rw [hMap j]
    infer_instance
  unfold uniformGroups
  change (Measure.pi (fun j => uniformInjection (B j) (C j))).map (fun f j => restrict j (f j)) = _
  rw [Measure.pi_map_pi (fun j => (measurable_of_countable (restrict j)).aemeasurable)]
  simp only [hMap]

/-- The arithmetic mean over a finite type. -/
noncomputable def finiteAverage {D : Type*} [Fintype D] (stat : D → ℝ) : ℝ :=
  (∑ x, stat x) / (Fintype.card D : ℝ)

theorem finiteAverage_comp_equiv {D E : Type*} [Fintype D] [Fintype E]
    (stat : E → ℝ) (e : D ≃ E) :
    finiteAverage (fun x => stat (e x)) = finiteAverage stat := by
  unfold finiteAverage
  rw [e.bijective.sum_comp stat, Fintype.card_congr e]

theorem finiteAverage_prod {D E : Type*} [Fintype D] [Fintype E] (stat : D × E → ℝ) :
    finiteAverage stat = finiteAverage (fun x => finiteAverage (fun y => stat (x, y))) := by
  unfold finiteAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, ← Finset.sum_mul, mul_assoc]

theorem finiteAverage_const {D : Type*} [Fintype D] [Nonempty D] (x : ℝ) :
    finiteAverage (fun _ : D => x) = x := by
  have hCard : (Fintype.card D : ℝ) ≠ 0 := by positivity
  simp [finiteAverage, mul_div_cancel_left₀, hCard]

theorem finiteAverage_mono {D : Type*} [Fintype D] {f g : D → ℝ} (h : ∀ x, f x ≤ g x) :
    finiteAverage f ≤ finiteAverage g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem finiteAverage_add {D : Type*} [Fintype D] (f g : D → ℝ) :
    finiteAverage (fun x => f x + g x) = finiteAverage f + finiteAverage g := by
  simp only [finiteAverage, Finset.sum_add_distrib, add_div]

theorem finiteAverage_sum {D I : Type*} [Fintype D] (indices : Finset I) (f : I → D → ℝ) :
    finiteAverage (fun x => ∑ i ∈ indices, f i x) = ∑ i ∈ indices, finiteAverage (f i) := by
  simp only [finiteAverage, Finset.sum_div]
  exact Finset.sum_comm

theorem finiteAverage_prod_mul {D E : Type*} [Fintype D] [Fintype E] (f : D → ℝ) (g : E → ℝ) :
    finiteAverage (fun p : D × E => f p.1 * g p.2) = finiteAverage f * finiteAverage g := by
  rw [finiteAverage_prod]
  unfold finiteAverage
  simp only [← Finset.mul_sum, mul_div_assoc, ← Finset.sum_mul]
  ring

/-- The arithmetic mean is the expectation for uniform sampling. -/
theorem integral_uniformOfFintype_eq_average {D : Type*} [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (stat : D → ℝ) :
    (∫ x, stat x ∂(PMF.uniformOfFintype D).toMeasure) = finiteAverage stat := by
  rw [integral_fintype Integrable.of_finite]
  have hMass (x : D) : (PMF.uniformOfFintype D).toMeasure.real {x} = (Fintype.card D : ℝ)⁻¹ := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [hMass, smul_eq_mul, ← Finset.mul_sum, finiteAverage, div_eq_mul_inv]
  exact mul_comm _ _

/-- The product of the uniform group assignments is the uniform law on
the joint assignment space. -/
theorem uniformGroups_eq_uniformOfFintype {J : Type*} [Fintype J] [DecidableEq J] (A C : J → Type*)
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)] :
    uniformGroups A C = (PMF.uniformOfFintype (∀ j, A j ↪ C j)).toMeasure := by
  apply Measure.ext_of_singleton
  intro f
  have hEvent : ({f} : Set (∀ j, A j ↪ C j)) = Set.univ.pi (fun j => {f j}) := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies, funext_iff]
  have hMass (j : J) : uniformInjection (A j) (C j) {f j} = (Fintype.card (A j ↪ C j) : ENNReal)⁻¹ := by
    rw [uniformInjection, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
  rw [hEvent, uniformGroups, Measure.pi_pi]
  simp_rw [hMass]
  rw [← hEvent, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
    Fintype.card_pi, Nat.cast_prod, ENNReal.prod_inv_distrib]
  intro i _ j _ _
  exact Or.inr (ENNReal.natCast_ne_top _)

/-- Coupling two finite uniform samples bounds the difference of their
means by the mean absolute difference under the coupling. -/
theorem abs_finiteAverage_sub_le {D D' : Type*} [Fintype D] [Fintype D']
    (stat : D → ℝ) (stat' : D' → ℝ) (e : D ≃ D') :
    |finiteAverage stat - finiteAverage stat'| ≤ finiteAverage (fun x => |stat x - stat' (e x)|) := by
  have hSum : (∑ x, stat' (e x)) = ∑ y, stat' y := e.bijective.sum_comp stat'
  have hCard : Fintype.card D = Fintype.card D' := Fintype.card_congr e
  unfold finiteAverage
  have hNonneg : (0 : ℝ) ≤ Fintype.card D := by positivity
  rw [← hSum, ← hCard, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg hNonneg]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNonneg

section Swaps

variable {A C : Type*} [DecidableEq C]

/-- Swap two allowed colors throughout an injective assignment. -/
def swapColors (a b : C) : Equiv.Perm (A ↪ C) :=
  Equiv.embeddingCongr (Equiv.refl A) (Equiv.swap a b)

@[simp] theorem swapColors_apply (a b : C) (f : A ↪ C) (v : A) :
    swapColors a b f v = Equiv.swap a b (f v) := rfl

@[simp] theorem swapColors_involutive (a b : C) (f : A ↪ C) :
    swapColors a b (swapColors a b f) = f := by
  ext v
  simp

/-- Swapping the colors used at two slots equals transposing those slots. -/
theorem swapColors_eq_precompose [DecidableEq A] (f : A ↪ C) (u v : A) :
    swapColors (f u) (f v) f = (Equiv.swap u v).toEmbedding.trans f := by
  ext w
  change Equiv.swap (f u) (f v) (f w) = f (Equiv.swap u v w)
  simp only [Equiv.swap_apply_def, f.apply_eq_iff_eq, apply_ite f]

/-- Assign the requested color at a slot by exchanging it with the old color. -/
def forceColor (f : A ↪ C) (v : A) (a : C) : A ↪ C :=
  swapColors (f v) a f

@[simp] theorem forceColor_apply_self (f : A ↪ C) (v : A) (a : C) :
    forceColor f v a v = a := by simp [forceColor]

/-- Away from the forced slot, the assignment changes only where the
requested color was previously used. -/
theorem forceColor_apply_of_ne (f : A ↪ C) {v w : A} (h : w ≠ v) (a : C) :
    forceColor f v a w = if a = f w then f v else f w := by
  have hColor : f w ≠ f v := fun he => h (f.injective he)
  by_cases ha : a = f w
  · simp [forceColor, ha]
  · simp [forceColor, ha, Equiv.swap_apply_of_ne_of_ne hColor (Ne.symm ha)]

/-- The conditional frequency of a specified color after one force step
with an independent uniform request and a fixed initial assignment. -/
theorem finiteAverage_forceColor_indicator [Fintype C] (f : A ↪ C) (v w : A) (a : C)
    [DecidableEq A] :
    finiteAverage (fun r : C => if forceColor f v r w = a then (1 : ℝ) else 0) =
      if w = v then (Fintype.card C : ℝ)⁻¹
      else (1 - (Fintype.card C : ℝ)⁻¹) * (if f w = a then 1 else 0) +
        (Fintype.card C : ℝ)⁻¹ * (if f v = a then 1 else 0) := by
  let _ : Nonempty C := ⟨a⟩
  by_cases hw : w = v
  · subst w
    simp [finiteAverage]
  have hColor : f w ≠ f v := fun he => hw (f.injective he)
  simp only [hw, if_false, forceColor_apply_of_ne f hw]
  by_cases ha : f w = a
  · have hva : f v ≠ a := fun he => hColor (ha.trans he.symm)
    have hSum : (∑ r : C, (if r = f w then (0 : ℝ) else 1)) = (Fintype.card C : ℝ) - 1 := by
      have hCard : 1 ≤ Fintype.card C := Fintype.card_pos
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem, Nat.cast_sub hCard]
    have hIndicator (r : C) : (if (if r = f w then f v else f w) = a then (1 : ℝ) else 0) =
        if r = f w then 0 else 1 := by
      by_cases hr : r = f w <;> simp [hr, ha, hva]
    unfold finiteAverage
    rw [Finset.sum_congr rfl (fun r _ => hIndicator r), hSum, sub_div,
      div_self (by positivity : (Fintype.card C : ℝ) ≠ 0), one_div]
    simp [ha, hva]
  by_cases hva : f v = a
  · simp only [apply_ite (fun c => c = a), ha, hva, if_false, if_true, mul_one, mul_zero, zero_add]
    simp [finiteAverage]
  · simp [apply_ite (fun c => c = a), finiteAverage, ha, hva]

/-- An independent uniform request puts any fixed color at the forced
slot with probability `q`. At other slots the new marginal is a mixture
of the two old marginals. -/
theorem finiteAverage_forceColor_prod_indicator {D : Type*} [Fintype D] [Nonempty D]
    [Fintype C] [DecidableEq A] (f : D → A ↪ C) (v w : A) (a : C) :
    let q := (Fintype.card C : ℝ)⁻¹
    let prior (x : A) := finiteAverage (fun d => if f d x = a then (1 : ℝ) else 0)
    finiteAverage (fun p : D × C => if forceColor (f p.1) v p.2 w = a then (1 : ℝ) else 0) =
      if w = v then q else (1 - q) * prior w + q * prior v := by
  dsimp only
  rw [finiteAverage_prod]
  simp_rw [finiteAverage_forceColor_indicator]
  split_ifs with hw
  · exact finiteAverage_const _
  · unfold finiteAverage
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- Apply one requested color at each listed slot, starting at the end
of the list. The tuple supplies one independent request per step. -/
def forceColorSequence (f : A ↪ C) : (slots : List A) → (Fin slots.length → C) → A ↪ C
  | [], _ => f
  | v :: rest, requests => forceColor (forceColorSequence f rest (Fin.tail requests)) v (requests 0)

/-- The probability of a fixed color at a slot over independent uniform
requests in a sequence, with the initial assignment held fixed. -/
noncomputable def recoloredMarginal [Fintype C] (f : A ↪ C) (slots : List A) (w : A) (a : C) : ℝ :=
  finiteAverage (fun requests : Fin slots.length → C =>
    if forceColorSequence f slots requests w = a then 1 else 0)

theorem recoloredMarginal_cons [Fintype C] [DecidableEq A] (f : A ↪ C) (v w : A)
    (rest : List A) (a : C) :
    let q := (Fintype.card C : ℝ)⁻¹
    recoloredMarginal f (v :: rest) w a = if w = v then q
      else (1 - q) * recoloredMarginal f rest w a + q * recoloredMarginal f rest v a := by
  let _ : Nonempty C := ⟨a⟩
  let e : ((Fin rest.length → C) × C) ≃ (Fin (v :: rest).length → C) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => C)
  have hSplit : recoloredMarginal f (v :: rest) w a =
      finiteAverage (fun p : (Fin rest.length → C) × C =>
        if forceColor (forceColorSequence f rest p.1) v p.2 w = a then (1 : ℝ) else 0) := by
    unfold recoloredMarginal
    rw [← finiteAverage_comp_equiv _ e]
    congr 1
  rw [hSplit]
  exact finiteAverage_forceColor_prod_indicator (forceColorSequence f rest) v w a

private theorem recoloredMarginal_nil [Fintype C] (f : A ↪ C) (w : A) (a : C) :
    recoloredMarginal f [] w a = if f w = a then 1 else 0 := by
  let _ : Nonempty C := ⟨a⟩
  exact finiteAverage_const (D := Fin ([] : List A).length → C) _

private theorem weighted_marginal_le {q x y z : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : x ≤ z) (hy : y ≤ z) : (1 - q) * x + q * y ≤ z := calc
  _ ≤ (1 - q) * z + q * z :=
    add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq1)) (mul_le_mul_of_nonneg_left hy hq0)
  _ = z := by ring

private theorem recoloredMarginal_le_aux [Fintype C] [DecidableEq A] (f : A ↪ C)
    (a : C) (origin : A) (hOrigin : ∀ w, w ≠ origin → f w ≠ a) (slots : List A) (w : A) :
    let q := (Fintype.card C : ℝ)⁻¹
    recoloredMarginal f slots w a ≤ if origin ∈ slots then 2 * q else if w = origin then 1 else q := by
  let _ : Nonempty C := ⟨a⟩
  let q := (Fintype.card C : ℝ)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have hCard : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
    exact inv_le_one_of_one_le₀ hCard
  induction slots generalizing w with
  | nil =>
      rw [recoloredMarginal_nil]
      by_cases hw : w = origin
      · simp only [List.not_mem_nil, if_false, if_pos hw]
        split_ifs <;> norm_num
      · simp [hw, hOrigin w hw, hq0, q]
  | cons v rest ih =>
      rw [recoloredMarginal_cons]
      change (if w = v then q else (1 - q) * recoloredMarginal f rest w a +
        q * recoloredMarginal f rest v a) ≤
        if origin ∈ v :: rest then 2 * q else if w = origin then 1 else q
      by_cases hRest : origin ∈ rest
      · have hb (u : A) : recoloredMarginal f rest u a ≤ 2 * q := by simpa [hRest, q] using ih u
        rw [if_pos (List.mem_cons_of_mem _ hRest)]
        split_ifs
        · linarith
        · exact weighted_marginal_le hq0 hq1 (hb _) (hb _)
      by_cases hv : v = origin
      · subst v
        rw [if_pos (List.mem_cons_self ..)]
        split_ifs with hw
        · linarith
        · have hx : recoloredMarginal f rest w a ≤ q := by simpa [hRest, hw, q] using ih w
          have hy : recoloredMarginal f rest origin a ≤ 1 := by simpa [hRest] using ih origin
          calc
            _ ≤ (1 - q) * q + q * 1 := add_le_add
              (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hq1)) (mul_le_mul_of_nonneg_left hy hq0)
            _ ≤ _ := by nlinarith [sq_nonneg q]
      have hNot : origin ∉ v :: rest := fun h => (List.mem_cons.mp h).elim (fun h' => hv h'.symm) hRest
      have hy : recoloredMarginal f rest v a ≤ q := by simpa [hRest, hv, q] using ih v
      rw [if_neg hNot]
      by_cases hw : w = origin
      · rw [if_pos hw, if_neg (hw.trans_ne (Ne.symm hv))]
        have hx : recoloredMarginal f rest w a ≤ 1 := by simpa [hRest, hw] using ih w
        exact weighted_marginal_le hq0 hq1 hx (hy.trans hq1)
      · rw [if_neg hw]
        have hx : recoloredMarginal f rest w a ≤ q := by simpa [hRest, hw, q] using ih w
        split_ifs
        · exact le_rfl
        · exact weighted_marginal_le hq0 hq1 hx hy

/-- Every resampled slot has probability at most `2 / |C|` of ending
with a specified color, uniformly over the initial injection. -/
theorem recoloredMarginal_le [Fintype C] [DecidableEq A] (f : A ↪ C) (slots : List A)
    (w : A) (a : C) (hMem : w ∈ slots) :
    recoloredMarginal f slots w a ≤ 2 / (Fintype.card C : ℝ) := by
  obtain ⟨origin, hOrigin⟩ : ∃ origin : A, ∀ u, u ≠ origin → f u ≠ a := by
    by_cases h : ∃ origin, f origin = a
    · obtain ⟨origin, hColor⟩ := h
      exact ⟨origin, fun u hu hUa => hu (f.injective (hUa.trans hColor.symm))⟩
    · exact ⟨w, fun u _ hu => h ⟨u, hu⟩⟩
  apply (recoloredMarginal_le_aux f a origin hOrigin slots w).trans
  rw [div_eq_mul_inv]
  split_ifs with hOriginMem heq
  · exact le_rfl
  · exact (hOriginMem (heq ▸ hMem)).elim
  · have hNonneg : 0 ≤ (Fintype.card C : ℝ)⁻¹ := by positivity
    linarith

section IndependentPair

variable {B E P D : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq P]
variable [Fintype C] [Fintype E] [Fintype D] [Nonempty D]

/-- Two slots in independent recoloring groups have probability at most
`(2 / |C|) * (2 / |E|)` of both ending with a specified global color. The
target color may depend arbitrarily on a third, independent group. -/
theorem finiteAverage_recoloredPair_eq_target_le
    (colorA : C ↪ P) (colorB : E ↪ P) (f : A ↪ C) (g : B ↪ E)
    (slotsA : List A) (slotsB : List B) (u : A) (v : B) (hu : u ∈ slotsA) (hv : v ∈ slotsB)
    (target : D → P) :
    finiteAverage (fun p : D × ((Fin slotsA.length → C) × (Fin slotsB.length → E)) =>
      if colorA (forceColorSequence f slotsA p.2.1 u) = target p.1 ∧
        colorB (forceColorSequence g slotsB p.2.2 v) = target p.1 then (1 : ℝ) else 0) ≤
      (2 / (Fintype.card C : ℝ)) * (2 / (Fintype.card E : ℝ)) := by
  rw [finiteAverage_prod]
  refine (finiteAverage_mono (g := fun _ => _) fun d => ?_).trans_eq (finiteAverage_const _)
  by_cases ha : ∃ a, colorA a = target d
  · obtain ⟨a, ha⟩ := ha
    by_cases hb : ∃ b, colorB b = target d
    · obtain ⟨b, hb⟩ := hb
      have hIndicator (p : (Fin slotsA.length → C) × (Fin slotsB.length → E)) :
          (if colorA (forceColorSequence f slotsA p.1 u) = target d ∧
              colorB (forceColorSequence g slotsB p.2 v) = target d then (1 : ℝ) else 0) =
            (if forceColorSequence f slotsA p.1 u = a then 1 else 0) *
            (if forceColorSequence g slotsB p.2 v = b then 1 else 0) := by
        have hLeft : colorA (forceColorSequence f slotsA p.1 u) = target d ↔
            forceColorSequence f slotsA p.1 u = a := by rw [← ha, colorA.apply_eq_iff_eq]
        have hRight : colorB (forceColorSequence g slotsB p.2 v) = target d ↔
            forceColorSequence g slotsB p.2 v = b := by rw [← hb, colorB.apply_eq_iff_eq]
        simp only [hLeft, hRight]
        by_cases hL : forceColorSequence f slotsA p.1 u = a <;>
          by_cases hR : forceColorSequence g slotsB p.2 v = b <;> simp [hL, hR]
      simp_rw [hIndicator]
      rw [finiteAverage_prod_mul (fun r => if forceColorSequence f slotsA r u = a then (1 : ℝ) else 0)
        (fun r => if forceColorSequence g slotsB r v = b then (1 : ℝ) else 0)]
      have hNonneg : 0 ≤ recoloredMarginal g slotsB v b := by
        unfold recoloredMarginal finiteAverage
        exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
      exact mul_le_mul (recoloredMarginal_le f slotsA u a hu) (recoloredMarginal_le g slotsB v b hv)
        hNonneg (by positivity)
    · have hb' (b : E) : colorB b ≠ target d := fun he => hb ⟨b, he⟩
      simpa [hb', finiteAverage] using (by positivity :
        0 ≤ (2 / (Fintype.card C : ℝ)) * (2 / (Fintype.card E : ℝ)))
  · have ha' (a : C) : colorA a ≠ target d := fun he => ha ⟨a, he⟩
    simpa [ha', finiteAverage] using (by positivity :
      0 ≤ (2 / (Fintype.card C : ℝ)) * (2 / (Fintype.card E : ℝ)))

end IndependentPair

/-- A slot permutation fixing the resampled slot commutes with assigning
the same requested color on both sides. -/
theorem forceColor_precompose (f : A ↪ C) (σ : Equiv.Perm A) (v : A) (a : C)
    (fixed : σ v = v) :
    forceColor (σ.toEmbedding.trans f) v a = σ.toEmbedding.trans (forceColor f v a) := by
  ext w
  change Equiv.swap (f (σ v)) a (f (σ w)) = Equiv.swap (f v) a (f (σ w))
  rw [fixed]

/-- Coupled recoloring of fixed slots preserves the relation between the
two assignments at every step. -/
theorem forceColorSequence_precompose (f : A ↪ C) (σ : Equiv.Perm A) (slots : List A)
    (requests : Fin slots.length → C) (fixed : ∀ v ∈ slots, σ v = v) :
    forceColorSequence (σ.toEmbedding.trans f) slots requests =
      σ.toEmbedding.trans (forceColorSequence f slots requests) := by
  induction slots with
  | nil => rfl
  | cons v rest ih =>
      simp only [forceColorSequence]
      rw [ih (Fin.tail requests) (fun w hw => fixed w (List.mem_cons_of_mem _ hw))]
      exact forceColor_precompose _ σ v (requests 0) (fixed v (List.mem_cons_self ..))

private theorem swap_force_request_left (a b c : C) :
    ∃ x y, ∀ t, Equiv.swap (Equiv.swap a b c) a (Equiv.swap a b t) =
      Equiv.swap x y (Equiv.swap c a t) := by
  by_cases hab : a = b
  · subst b
    exact ⟨a, a, by simp⟩
  by_cases hca : c = a
  · subst c
    exact ⟨a, a, by simp [Equiv.swap_comm b a]⟩
  by_cases hcb : c = b
  · subst c
    exact ⟨a, a, by simp [Equiv.swap_comm b a]⟩
  refine ⟨c, b, fun t => ?_⟩
  grind

/-- Coupling the same request on assignments related by a color swap
leaves their outputs related by a color swap, possibly the identity. -/
theorem forceColor_swapColors (f : A ↪ C) (v : A) (r a b : C) :
    ∃ x y, forceColor (swapColors a b f) v r = swapColors x y (forceColor f v r) := by
  have h (c : C) : ∃ x y, ∀ t, Equiv.swap (Equiv.swap a b c) r (Equiv.swap a b t) =
      Equiv.swap x y (Equiv.swap c r t) := by
    by_cases hra : r = a
    · subst r
      exact swap_force_request_left a b c
    by_cases hrb : r = b
    · subst r
      simpa only [Equiv.swap_comm b a] using swap_force_request_left b a c
    refine ⟨a, b, fun t => ?_⟩
    grind
  obtain ⟨x, y, hx⟩ := h (f v)
  exact ⟨x, y, Function.Embedding.ext fun w => hx (f w)⟩

/-- Uniform requests can be coupled across a swap at arbitrary slots,
with a single color swap still relating the resulting assignments. -/
theorem forceColorSequence_swapColors (f : A ↪ C) (slots : List A)
    (requests : Fin slots.length → C) (a b : C) :
    ∃ x y, forceColorSequence (swapColors a b f) slots requests =
      swapColors x y (forceColorSequence f slots requests) := by
  induction slots with
  | nil => exact ⟨a, b, rfl⟩
  | cons v rest ih =>
      obtain ⟨x, y, h⟩ := ih (Fin.tail requests)
      simp only [forceColorSequence, h]
      exact forceColor_swapColors _ v (requests 0) x y

/-- Changing one request changes the resulting assignment by at most two
color transpositions, even after all later requests have been applied. -/
theorem forceColorSequence_update (f : A ↪ C) (slots : List A) (requests : Fin slots.length → C)
    (i : Fin slots.length) (a : C) :
    ∃ x y z w, forceColorSequence f slots (Function.update requests i a) =
      swapColors x y (swapColors z w (forceColorSequence f slots requests)) := by
  induction slots with
  | nil => exact Fin.elim0 i
  | cons v rest ih =>
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [forceColorSequence, Fin.tail_update_zero, Function.update_self]
        let g := forceColorSequence f rest (Fin.tail requests)
        exact ⟨g v, a, g v, requests 0, by simp [forceColor, g]⟩
      · simp only [forceColorSequence, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
        let g := forceColorSequence f rest (Fin.tail requests)
        obtain ⟨x, y, z, w, h⟩ := ih (Fin.tail requests) i
        rw [h]
        obtain ⟨x', y', hFirst⟩ := forceColor_swapColors (swapColors z w g) v (requests 0) x y
        obtain ⟨z', w', hSecond⟩ := forceColor_swapColors g v (requests 0) z w
        exact ⟨x', y', z', w', hFirst.trans (congrArg (swapColors x' y') hSecond)⟩

/-- Recolor a slot by swapping its old color with the requested new color.
Recording the old color makes the update invertible on assignments and
requests. -/
def resampleColor (v : A) : Equiv.Perm ((A ↪ C) × C) :=
  Function.Involutive.toPerm (fun p => (forceColor p.1 v p.2, p.1 v)) <| by
    intro p
    let f := p.1
    let a := p.2
    have hp : swapColors (f v) a f v = a := by simp
    apply Prod.ext
    · change swapColors (swapColors (f v) a f v) (f v) (swapColors (f v) a f) = f
      rw [hp]
      ext w
      simp only [swapColors_apply]
      rw [Equiv.swap_comm a (f v)]
      simp
    · exact hp

/-- Record the old slot color at each request. The resulting operation is
a permutation of the assignment together with the complete request tuple. -/
def forceColorSequencePerm : (slots : List A) → Equiv.Perm ((A ↪ C) × (Fin slots.length → C))
  | [] => Equiv.refl _
  | v :: rest =>
      let B := A ↪ C
      let R := Fin rest.length → C
      let split : B × (Fin (v :: rest).length → C) ≃ (B × R) × C :=
        ((Equiv.refl B).prodCongr ((Fin.consEquiv fun _ => C).symm.trans (Equiv.prodComm C R))).trans
          (Equiv.prodAssoc B R C).symm
      let rearrange : (B × R) × C ≃ (B × C) × R :=
        ((Equiv.prodAssoc B R C).trans ((Equiv.refl B).prodCongr (Equiv.prodComm R C))).trans
          (Equiv.prodAssoc B C R).symm
      split.trans ((forceColorSequencePerm rest).prodCongr (Equiv.refl C)) |>.trans rearrange |>.trans
        ((resampleColor v).prodCongr (Equiv.refl R)) |>.trans rearrange.symm |>.trans split.symm

@[simp] theorem forceColorSequencePerm_fst (slots : List A) (f : A ↪ C) (requests : Fin slots.length → C) :
    ((forceColorSequencePerm slots) (f, requests)).1 = forceColorSequence f slots requests := by
  induction slots generalizing f with
  | nil => rfl
  | cons v rest ih =>
      change forceColor ((forceColorSequencePerm rest) (f, Fin.tail requests)).1 v (requests 0) =
        forceColor (forceColorSequence f rest (Fin.tail requests)) v (requests 0)
      exact congrArg (fun g => forceColor g v (requests 0)) (ih f (Fin.tail requests))

/-- The swap update preserves the uniform distribution of the assignment
together with an independent uniform color request. -/
theorem map_uniform_resampleColor [Fintype ((A ↪ C) × C)] [Nonempty ((A ↪ C) × C)]
    [MeasurableSpace ((A ↪ C) × C)] [MeasurableSingletonClass ((A ↪ C) × C)] (v : A) :
    (PMF.uniformOfFintype ((A ↪ C) × C)).toMeasure.map (resampleColor v) =
      (PMF.uniformOfFintype ((A ↪ C) × C)).toMeasure :=
  map_uniformOfFintype_equiv (resampleColor v)

/-- Averaging a statistic after an independent request preserves its mean
under the uniform injection law. -/
theorem finiteAverage_forceColor_preserves [Fintype (A ↪ C)] [Fintype C] [Nonempty C]
    (v : A) (stat : (A ↪ C) → ℝ) :
    finiteAverage (fun p : (A ↪ C) × C => stat (forceColor p.1 v p.2)) = finiteAverage stat := calc
  _ = finiteAverage (fun p : (A ↪ C) × C => stat p.1) :=
    finiteAverage_comp_equiv (fun p => stat p.1) (resampleColor v)
  _ = _ := by
    rw [finiteAverage_prod]
    simp only [finiteAverage_const]

/-- Resampling any sequence of slots by independent uniform requests
leaves a uniform starting assignment uniform. -/
theorem finiteAverage_forceColorSequence_preserves [Fintype (A ↪ C)] [Fintype C] [Nonempty C]
    (slots : List A) (stat : (A ↪ C) → ℝ) :
    finiteAverage (fun p : (A ↪ C) × (Fin slots.length → C) =>
      stat (forceColorSequence p.1 slots p.2)) = finiteAverage stat := by
  have h := finiteAverage_comp_equiv (fun p : (A ↪ C) × (Fin slots.length → C) => stat p.1)
    (forceColorSequencePerm slots)
  have hFst (p : (A ↪ C) × (Fin slots.length → C)) : (forceColorSequencePerm slots p).1 =
      forceColorSequence p.1 slots p.2 := forceColorSequencePerm_fst slots p.1 p.2
  calc
    _ = finiteAverage (fun p : (A ↪ C) × (Fin slots.length → C) => stat p.1) := by simpa only [hFst] using h
    _ = _ := by
      rw [finiteAverage_prod]
      simp only [finiteAverage_const]

/-- All completions with a fixed exposed assignment and one prescribed
value at the slot currently being exposed. -/
def exposureFiber (prior : Finset A) (known : A → C) (v : A) (a : C) : Set (A ↪ C) :=
  {f | (∀ w ∈ prior, f w = known w) ∧ f v = a}

private theorem swap_mem_exposureFiber (prior : Finset A) (known : A → C) (v : A)
    (a b : C) (unusedA : ∀ w ∈ prior, known w ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    {f : A ↪ C} (hf : f ∈ exposureFiber prior known v a) :
    swapColors a b f ∈ exposureFiber prior known v b := by
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [swapColors_apply, hf.1 w hw, Equiv.swap_apply_of_ne_of_ne (unusedA w hw) (unusedB w hw)]
  · rw [swapColors_apply, hf.2, Equiv.swap_apply_left]

/-- The completions for two possible next colors are paired by swapping
those colors. Every previously exposed value is preserved. -/
def exposureSwap (prior : Finset A) (known : A → C) (v : A) (a b : C)
    (unusedA : ∀ w ∈ prior, known w ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b) :
    ↥(exposureFiber prior known v a) ≃ ↥(exposureFiber prior known v b) :=
  (swapColors a b).subtypeEquiv fun f => by
    constructor
    · exact swap_mem_exposureFiber prior known v a b unusedA unusedB
    · intro hf
      have h := swap_mem_exposureFiber prior known v b a unusedB unusedA hf
      have hBack : swapColors b a (swapColors a b f) = f := by
        ext w
        simp only [swapColors_apply]
        rw [Equiv.swap_comm b a]
        simp
      rwa [hBack] at h

/-- Conditional mean on the completions of an exposure history. -/
noncomputable def exposureAverage [Fintype (A ↪ C)] (prior : Finset A) (known : A → C)
    (v : A) (a : C) (stat : (A ↪ C) → ℝ) : ℝ :=
  let _ : Fintype ↥(exposureFiber prior known v a) := Fintype.ofFinite _
  finiteAverage fun f : ↥(exposureFiber prior known v a) => stat f.val

/-- The difference between exposing either of two colors is controlled by
the average change under their completion-preserving swap. -/
theorem abs_exposureAverage_sub_le [Fintype (A ↪ C)] (prior : Finset A) (known : A → C)
    (v : A) (a b : C) (unusedA : ∀ w ∈ prior, known w ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    (stat : (A ↪ C) → ℝ) :
    |exposureAverage prior known v a stat - exposureAverage prior known v b stat| ≤
      exposureAverage prior known v a (fun f => |stat f - stat (swapColors a b f)|) := by
  let _ : Fintype ↥(exposureFiber prior known v a) := Fintype.ofFinite _
  let _ : Fintype ↥(exposureFiber prior known v b) := Fintype.ofFinite _
  unfold exposureAverage
  exact abs_finiteAverage_sub_le _ _ (exposureSwap prior known v a b unusedA unusedB)

/-- A pointwise bound on the effect of the completion swap bounds the
difference of the two conditional means. -/
theorem abs_exposureAverage_sub_le_of_swapBound [Fintype (A ↪ C)] (prior : Finset A) (known : A → C)
    (v : A) (a b : C) (unusedA : ∀ w ∈ prior, known w ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    (f₀ : ↥(exposureFiber prior known v a)) (stat : (A ↪ C) → ℝ) (bound : ℝ)
    (swapBound : ∀ f : ↥(exposureFiber prior known v a), |stat f.val - stat (swapColors a b f.val)| ≤ bound) :
    |exposureAverage prior known v a stat - exposureAverage prior known v b stat| ≤ bound := by
  refine (abs_exposureAverage_sub_le prior known v a b unusedA unusedB stat).trans ?_
  let F := ↥(exposureFiber prior known v a)
  let _ : Fintype F := Fintype.ofFinite _
  let _ : Nonempty F := ⟨f₀⟩
  change finiteAverage (fun f : F => |stat f.val - stat (swapColors a b f.val)|) ≤ bound
  exact (finiteAverage_mono (g := fun _ => bound) swapBound).trans_eq (finiteAverage_const bound)

end Swaps

section Partner

variable {A C : Type*}

/-- The slots free to hold another color once the current slot is fixed. -/
abbrev RemainingSlots (prior : Finset A) (v : A) := {w : A // w ∉ prior ∧ w ≠ v}

variable (prior : Finset A) (known : A → C) (v : A) (a b : C)

/-- Find the slot of a different, previously unexposed color in a full assignment. -/
noncomputable def exposurePartner (full : ∀ f : A ↪ C, Function.Surjective f)
    (hab : b ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    (f : ↥(exposureFiber prior known v a)) : RemainingSlots prior v := by
  let w := (full f.val b).choose
  have hColor : f.val w = b := (full f.val b).choose_spec
  refine ⟨w, ?_, ?_⟩
  · exact fun hw => unusedB _ hw ((f.property.1 _ hw).symm.trans hColor)
  · intro hw
    have ha : f.val w = a := by
      rw [hw]
      exact f.property.2
    exact hab (hColor.symm.trans ha)

theorem exposurePartner_apply (full : ∀ f : A ↪ C, Function.Surjective f)
    (hab : b ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    (f : ↥(exposureFiber prior known v a)) :
    f.val (exposurePartner prior known v a b full hab unusedB f).val = b :=
  (full f.val b).choose_spec

variable [DecidableEq A]

/-- A transposition of two remaining slots fixes every exposed value. -/
def swapExposureSlots (u w : RemainingSlots prior v) : Equiv.Perm ↥(exposureFiber prior known v a) :=
  Function.Involutive.toPerm (fun f => ⟨(Equiv.swap u.val w.val).toEmbedding.trans f.val, by
    refine ⟨fun z hz => ?_, ?_⟩
    · change f.val (Equiv.swap u.val w.val z) = known z
      have hu : z ≠ u.val := fun h => u.property.1 (h ▸ hz)
      have hw : z ≠ w.val := fun h => w.property.1 (h ▸ hz)
      rw [Equiv.swap_apply_of_ne_of_ne hu hw]
      exact f.property.1 z hz
    · change f.val (Equiv.swap u.val w.val v) = a
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm u.property.2) (Ne.symm w.property.2)]
      exact f.property.2⟩) (by
    intro f
    apply Subtype.ext
    ext x
    exact congrArg f.val (Equiv.swap_apply_self u.val w.val x))

@[simp] theorem swapExposureSlots_apply (u w : RemainingSlots prior v)
    (f : ↥(exposureFiber prior known v a)) (x : A) :
    (swapExposureSlots prior known v a u w f).val x = f.val (Equiv.swap u.val w.val x) := rfl

theorem swapExposureSlots_involutive (u w : RemainingSlots prior v) :
    Function.Involutive (swapExposureSlots prior known v a u w) := by
  intro f
  apply Subtype.ext
  ext x
  simp

/-- Every choice of a partner has the same completions, via a transposition
with a fixed reference slot. -/
noncomputable def exposurePartnerEquiv (full : ∀ f : A ↪ C, Function.Surjective f)
    (hab : b ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b) (anchor : RemainingSlots prior v) :
    ↥(exposureFiber prior known v a) ≃ RemainingSlots prior v ×
      {f : ↥(exposureFiber prior known v a) // f.val anchor.val = b} where
  toFun f :=
    let w := exposurePartner prior known v a b full hab unusedB f
    ⟨w, ⟨swapExposureSlots prior known v a anchor w f, by
      simp only [swapExposureSlots_apply, Equiv.swap_apply_left, w]
      exact exposurePartner_apply prior known v a b full hab unusedB f⟩⟩
  invFun p := swapExposureSlots prior known v a anchor p.1 p.2.val
  left_inv f := swapExposureSlots_involutive prior known v a anchor _ f
  right_inv p := by
    let g := swapExposureSlots prior known v a anchor p.1 p.2.val
    have hPos : exposurePartner prior known v a b full hab unusedB g = p.1 := by
      apply Subtype.ext
      apply g.val.injective
      rw [exposurePartner_apply]
      symm
      simpa only [g, swapExposureSlots_apply, Equiv.swap_apply_right] using p.2.property
    apply Prod.ext
    · exact hPos
    · apply Subtype.ext
      change swapExposureSlots prior known v a anchor (exposurePartner prior known v a b full hab unusedB g) g =
        p.2.val
      rw [hPos]
      exact swapExposureSlots_involutive prior known v a anchor p.1 p.2.val

/-- Given the exposed assignment and the current color, the location of
another available color is uniform among the remaining slots. -/
theorem finiteAverage_exposurePartner [Fintype A] [Fintype (A ↪ C)]
    (full : ∀ f : A ↪ C, Function.Surjective f) (hab : b ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b)
    (f₀ : ↥(exposureFiber prior known v a)) (stat : RemainingSlots prior v → ℝ) :
    let _ : Fintype ↥(exposureFiber prior known v a) := Fintype.ofFinite _
    finiteAverage (fun f : ↥(exposureFiber prior known v a) =>
      stat (exposurePartner prior known v a b full hab unusedB f)) = finiteAverage stat := by
  let _ : Fintype ↥(exposureFiber prior known v a) := Fintype.ofFinite _
  let anchor := exposurePartner prior known v a b full hab unusedB f₀
  let F := {f : ↥(exposureFiber prior known v a) // f.val anchor.val = b}
  let _ : Fintype F := Fintype.ofFinite _
  let e : ↥(exposureFiber prior known v a) ≃ RemainingSlots prior v × F :=
    exposurePartnerEquiv prior known v a b full hab unusedB anchor
  let _ : Nonempty F := ⟨(e f₀).2⟩
  change finiteAverage (fun f => (fun p : RemainingSlots prior v × F => stat p.1) (e f)) = finiteAverage stat
  rw [finiteAverage_comp_equiv (fun p : RemainingSlots prior v × F => stat p.1) e, finiteAverage_prod]
  simp only [finiteAverage_const]

end Partner

end MolloyReed.RandomClassColors
