import InitialClassSelection
import FiniteExposureMartingale

/-! Reveal the inverse permutation at the endpoints of eligible pairs.
The number of such observations is bounded by the neighborhood size. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

section Labels

variable {J : Type*} {A : J → Type*} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

private noncomputable def classPermutation {S : Type*} [Fintype S] (f : S ↪ S) : Equiv.Perm S :=
  Equiv.ofBijective f f.injective.bijective_of_finite

/-- Inverting all the independent class permutations preserves their
joint law. In the inverse representation the label at a class gives
its omission status. -/
noncomputable def invertClassPermutations : Equiv.Perm (∀ j, A j ↪ A j) :=
  Function.Involutive.toPerm (fun f j => (classPermutation (f j)).symm.toEmbedding) (by
    intro f
    funext j
    ext w
    let e := classPermutation (f j)
    change (classPermutation e.symm.toEmbedding).symm w = e w
    have h : classPermutation e.symm.toEmbedding = e.symm := by
      ext z
      rfl
    rw [h, Equiv.symm_symm])

private theorem mem_classesAfterOmission_iff_inverse (seed : ∀ j, Finset (A j))
    (perm : ∀ j, A j ↪ A j) (j : J) (w : A j) :
    w ∈ classesAfterOmission seed perm j ↔ (invertClassPermutations perm j) w ∉ seed j := by
  simp only [classesAfterOmission, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map]
  let e := classPermutation (perm j)
  change (¬ ∃ u ∈ seed j, e u = w) ↔ e.symm w ∉ seed j
  constructor
  · intro h hw
    exact h ⟨e.symm w, hw, e.apply_symm_apply _⟩
  · rintro h ⟨u, hu, hw⟩
    have he := congrArg e.symm hw
    rw [e.symm_apply_apply] at he
    exact h (he ▸ hu)

def omissionLabel (f : ∀ j, A j ↪ A j) (p : Sigma A) : A p.1 := f p.1 p.2

noncomputable def pairsRetainedByLabels (seed : ∀ j, Finset (A j)) (pairs : Finset (Sigma A × Sigma A))
    (f : ∀ j, A j ↪ A j) : Finset (Sigma A × Sigma A) :=
  pairs.filter fun p => omissionLabel f p.1 ∉ seed p.1.1 ∧ omissionLabel f p.2 ∉ seed p.2.1

theorem pairsRetainedByLabels_inverse (seed : ∀ j, Finset (A j)) (pairs : Finset (Sigma A × Sigma A))
    (perm : ∀ j, A j ↪ A j) : pairsRetainedByLabels seed pairs (invertClassPermutations perm) =
      pairsAfterOmission seed pairs perm := by
  ext p
  simp only [pairsRetainedByLabels, pairsAfterOmission, Finset.mem_filter, omissionLabel,
    mem_classesAfterOmission_iff_inverse]
  exact Finset.mem_filter

variable [DecidableEq J]

omit [∀ j, Fintype (A j)] in
private theorem abs_card_pairsRetainedByLabels_sub_le (seed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (neighbors changed : Finset (Sigma A))
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors) (f g : ∀ j, A j ↪ A j)
    (agree : ∀ w ∉ changed, omissionLabel f w ∉ seed w.1 ↔ omissionLabel g w ∉ seed w.1) :
    |((pairsRetainedByLabels seed pairs f).card : ℝ) - (pairsRetainedByLabels seed pairs g).card| ≤
      2 * (changed.card : ℝ) * (neighbors.card : ℝ) := by
  classical
  let left := pairsRetainedByLabels seed pairs f
  let right := pairsRetainedByLabels seed pairs g
  let affected := (changed ×ˢ neighbors) ∪ (neighbors ×ˢ changed)
  have hAffected (p : Sigma A × Sigma A) (hp : p ∈ pairs) (h : p ∉ affected) : p ∈ left ↔ p ∈ right := by
    obtain ⟨hLeft, hRight⟩ := endpoints p hp
    have hNotLeft : p.1 ∉ changed := fun hm => h (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hm, hRight⟩))
    have hNotRight : p.2 ∉ changed := fun hm => h (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hLeft, hm⟩))
    simp only [left, right, pairsRetainedByLabels, Finset.mem_filter, hp, true_and]
    exact and_congr (agree _ hNotLeft) (agree _ hNotRight)
  have hLeft : left \ right ⊆ affected := by
    intro p hp
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hp
    by_contra h
    exact hout ((hAffected p (Finset.mem_filter.mp hin).1 h).mp hin)
  have hRight : right \ left ⊆ affected := by
    intro p hp
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hp
    by_contra h
    exact hout ((hAffected p (Finset.mem_filter.mp hin).1 h).mpr hin)
  refine (abs_card_sub_le_of_sdiff_subset hLeft hRight).trans ?_
  have hCard : affected.card ≤ 2 * changed.card * neighbors.card := by
    have h := Finset.card_union_le (changed ×ˢ neighbors) (neighbors ×ˢ changed)
    simp only [Finset.card_product] at h
    simpa only [affected, Nat.mul_comm neighbors.card, ← two_mul, mul_assoc] using h
  exact_mod_cast hCard

private def swapOmissionLabels (j : J) (a b : A j) : Equiv.Perm (∀ k, A k ↪ A k) :=
  Function.Involutive.toPerm (fun f => Function.update f j (swapColors a b (f j))) (by
    intro f
    simp only [Function.update_self, swapColors_involutive, Function.update_idem, Function.update_eq_self])

private theorem abs_card_pairsRetainedByLabels_swap_le (seed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (neighbors : Finset (Sigma A))
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (f : ∀ j, A j ↪ A j) (j : J) (a b : A j) :
    |((pairsRetainedByLabels seed pairs f).card : ℝ) -
      (pairsRetainedByLabels seed pairs (swapOmissionLabels j a b f)).card| ≤ 4 * neighbors.card := by
  let x := (classPermutation (f j)).symm a
  let y := (classPermutation (f j)).symm b
  let changed : Finset (Sigma A) := {⟨j, x⟩, ⟨j, y⟩}
  have hx : f j x = a := (classPermutation (f j)).apply_symm_apply a
  have hy : f j y = b := (classPermutation (f j)).apply_symm_apply b
  have hAgree (w : Sigma A) (hw : w ∉ changed) :
      omissionLabel f w ∉ seed w.1 ↔ omissionLabel (swapOmissionLabels j a b f) w ∉ seed w.1 := by
    obtain ⟨k, v⟩ := w
    by_cases h : k = j
    · subst k
      have hvx : v ≠ x := fun he => hw (he ▸ Finset.mem_insert_self _ _)
      have hvy : v ≠ y := fun he => hw (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have ha : f j v ≠ a := fun he => hvx ((f j).injective (he.trans hx.symm))
      have hb : f j v ≠ b := fun he => hvy ((f j).injective (he.trans hy.symm))
      change f j v ∉ seed j ↔ Function.update f j (swapColors a b (f j)) j v ∉ seed j
      rw [Function.update_self, swapColors_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
    · change f k v ∉ seed k ↔ Function.update f j (swapColors a b (f j)) k v ∉ seed k
      rw [Function.update_of_ne h]
  have hCard : (changed.card : ℝ) ≤ 2 := by
    exact_mod_cast (show changed.card ≤ 2 from Finset.card_le_two)
  refine (abs_card_pairsRetainedByLabels_sub_le seed pairs neighbors changed endpoints _ _ hAgree).trans ?_
  have hBound : 2 * (changed.card : ℝ) * (neighbors.card : ℝ) ≤ 2 * 2 * (neighbors.card : ℝ) := by
    gcongr
  exact hBound.trans_eq (by ring)

omit [∀ j, Fintype (A j)] in
private theorem swapOmissionLabels_comm (j : J) (a b : A j) :
    swapOmissionLabels j a b = swapOmissionLabels j b a := by
  apply Equiv.ext
  intro f
  change Function.update f j (swapColors a b (f j)) = Function.update f j (swapColors b a (f j))
  have h : swapColors a b (f j) = swapColors b a (f j) := by
    ext v
    rw [swapColors_apply, swapColors_apply, Equiv.swap_comm a b]
  rw [h]

omit [∀ j, Fintype (A j)] in
private theorem swapOmissionLabels_apply_apply (j : J) (a b : A j) (f : ∀ k, A k ↪ A k) :
    swapOmissionLabels j a b (swapOmissionLabels j a b f) = f := by
  let g := Function.update f j (swapColors a b (f j))
  change Function.update g j (swapColors a b (g j)) = f
  simp only [g, Function.update_self, swapColors_involutive, Function.update_idem, Function.update_eq_self]

omit [∀ j, Fintype (A j)] in
private theorem swapOmissionLabels_moves_history (prior : Finset (Sigma A)) (j : J) (w : A j)
    (fresh : (⟨j, w⟩ : Sigma A) ∉ prior) (x y z : ∀ k, A k ↪ A k)
    (same : ∀ p ∈ prior, omissionLabel x p = omissionLabel y p)
    (before : ∀ p ∈ insert ⟨j, w⟩ prior, omissionLabel z p = omissionLabel x p) :
    ∀ p ∈ insert ⟨j, w⟩ prior, omissionLabel (swapOmissionLabels j (x j w) (y j w) z) p =
      omissionLabel y p := by
  intro p hp
  rcases Finset.mem_insert.mp hp with he | hp
  · subst p
    have hz : z j w = x j w := before ⟨j, w⟩ (Finset.mem_insert_self _ _)
    change Function.update z j (swapColors (x j w) (y j w) (z j)) j w = y j w
    rw [Function.update_self, swapColors_apply, hz, Equiv.swap_apply_left]
  · have hz := before p (Finset.mem_insert_of_mem hp)
    have hy := same p hp
    obtain ⟨k, v⟩ := p
    by_cases hk : k = j
    · subst k
      have hvw : v ≠ w := fun h => fresh (h ▸ hp)
      have ha : z j v ≠ x j w := fun h => hvw ((x j).injective (hz.symm.trans h))
      have hb : z j v ≠ y j w := fun h => hvw ((y j).injective ((hz.trans hy).symm.trans h))
      change Function.update z j (swapColors (x j w) (y j w) (z j)) j v = y j v
      rw [Function.update_self, swapColors_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
      exact hz.trans hy
    · change Function.update z j (swapColors (x j w) (y j w) (z j)) k v = y k v
      rw [Function.update_of_ne hk]
      exact hz.trans hy

variable [Fintype J] [∀ j, Fintype (A j ↪ A j)]

/-- Swapping the two candidate labels at a fresh endpoint identifies the
two completion sets and affects the score through at most two classes. -/
private theorem abs_historyAverage_pairsRetainedByLabels_sub_le (seed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (neighbors : Finset (Sigma A))
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (prior : Finset (Sigma A)) (j : J) (w : A j) (fresh : (⟨j, w⟩ : Sigma A) ∉ prior)
    (x y : ∀ k, A k ↪ A k) (same : ∀ p ∈ prior, omissionLabel x p = omissionLabel y p) :
    let history := observedValues omissionLabel (insert ⟨j, w⟩ prior)
    let score := fun f => ((pairsRetainedByLabels seed pairs f).card : ℝ)
    |historyAverage history score x - historyAverage history score y| ≤ 4 * neighbors.card := by
  dsimp only
  refine abs_historyAverage_sub_le_of_coupling _ _ x y (swapOmissionLabels j (x j w) (y j w)) ?_ _
    (fun z _ => abs_card_pairsRetainedByLabels_swap_le seed pairs neighbors endpoints z j (x j w) (y j w))
  intro z
  rw [observedValues_eq_iff, observedValues_eq_iff]
  constructor
  · exact swapOmissionLabels_moves_history prior j w fresh x y z same
  · intro h
    have hBack := swapOmissionLabels_moves_history prior j w fresh y x
      (swapOmissionLabels j (x j w) (y j w) z) (fun p hp => (same p hp).symm) h
    rwa [swapOmissionLabels_comm j (y j w) (x j w), swapOmissionLabels_apply_apply] at hBack

variable [∀ j, Nonempty (A j ↪ A j)]

private theorem finiteAverage_pairsRetainedByLabels_low_le (seed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (neighbors : Finset (Sigma A)) (d : ℕ)
    (nonemptyPairs : pairs.Nonempty)
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors) (hSize : neighbors.card ≤ d)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score := fun f => ((pairsRetainedByLabels seed pairs f).card : ℝ)
    (open Classical in finiteAverage (fun f => if threshold ≤ finiteAverage score - score f then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (32 * (d : ℝ) ^ 3)) := by
  let sites := pairs.image Prod.fst ∪ pairs.image Prod.snd
  let order := sites.toList
  let score := fun f => ((pairsRetainedByLabels seed pairs f).card : ℝ)
  let bound : ℕ → ℝ := fun _ => 4 * (d : ℝ)
  have hSites : sites ⊆ neighbors := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (endpoints p hp).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (endpoints p hp).2
  have hLength : order.length ≤ d := by
    simpa only [order, Finset.length_toList] using (Finset.card_le_card hSites).trans hSize
  have hPos : 0 < order.length := by
    obtain ⟨p, hp⟩ := nonemptyPairs
    rw [show order.length = sites.card from Finset.length_toList _]
    exact Finset.card_pos.mpr ⟨p.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩
  have determinesScore (x y : ∀ j, A j ↪ A j)
      (same : ∀ q ∈ order.toFinset, omissionLabel x q = omissionLabel y q) : score x = score y := by
    have hOrder : order.toFinset = sites := Finset.toList_toFinset sites
    rw [hOrder] at same
    have hPairs : pairsRetainedByLabels seed pairs x = pairsRetainedByLabels seed pairs y := by
      ext p
      simp only [pairsRetainedByLabels, Finset.mem_filter]
      by_cases hp : p ∈ pairs
      · have hLeft := same p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
        have hRight := same p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        simp only [hLeft, hRight]
      · simp [hp]
    exact congrArg (fun s : Finset (Sigma A × Sigma A) => (s.card : ℝ)) hPairs
  have pairwise (i : ℕ) (hi : i < order.length) (x y : ∀ j, A j ↪ A j)
      (same : ∀ q ∈ (order.take i).toFinset, omissionLabel x q = omissionLabel y q) :
      let history := observedValues omissionLabel (order.take (i + 1)).toFinset
      |historyAverage history score x - historyAverage history score y| ≤ bound i := by
    dsimp only
    rw [take_succ_toFinset_eq_insert hi]
    have fresh := getElem_not_mem_take_toFinset hi (Finset.nodup_toList sites)
    generalize he : order[i] = q at fresh ⊢
    obtain ⟨j, w⟩ := q
    refine (abs_historyAverage_pairsRetainedByLabels_sub_le seed pairs neighbors endpoints _ j w fresh x y same).trans ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hSize) (by norm_num)
  refine (finiteAverage_score_low_le_of_observationOrder omissionLabel order score bound threshold
    hThreshold determinesScore pairwise).trans ?_
  have hd : (0 : ℝ) < d := by exact_mod_cast hPos.trans_le hLength
  have hLengthReal : (order.length : ℝ) ≤ d := by exact_mod_cast hLength
  have hLengthPos : (0 : ℝ) < order.length := by exact_mod_cast hPos
  simp only [bound, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  apply neg_le_neg
  apply div_le_div_of_nonneg_left (sq_nonneg threshold) (by positivity)
  calc
    2 * ((order.length : ℝ) * (4 * (d : ℝ)) ^ 2) ≤ 2 * ((d : ℝ) * (4 * (d : ℝ)) ^ 2) := by gcongr
    _ = 32 * (d : ℝ) ^ 3 := by ring

theorem finiteAverage_indicator_eq_measureReal_uniformOfFintype {D : Type*} [Fintype D] [Nonempty D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (event : Set D) :
    (open Classical in finiteAverage (fun f => if f ∈ event then (1 : ℝ) else 0)) =
      (PMF.uniformOfFintype D).toMeasure.real event := by
  classical
  have h := integral_uniformOfFintype_eq_average (event.indicator (1 : D → ℝ))
  rw [integral_indicator_one (Set.to_countable event).measurableSet] at h
  calc
    _ = finiteAverage (event.indicator (1 : D → ℝ)) := rfl
    _ = _ := h.symm

variable [∀ j, MeasurableSpace (A j ↪ A j)] [∀ j, MeasurableSingletonClass (A j ↪ A j)]

/-- The count of retained pairs in the original omission law has a
lower tail controlled by the degree bound. -/
theorem measureReal_pairsAfterOmission_low_le (seed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (neighbors : Finset (Sigma A)) (d : ℕ)
    (nonemptyPairs : pairs.Nonempty)
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors) (hSize : neighbors.card ≤ d)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let law := uniformGroups A A
    let score := fun f => ((pairsAfterOmission seed pairs f).card : ℝ)
    law.real {f | threshold ≤ (∫ p, score p ∂law) - score f} ≤
      Real.exp (-(threshold ^ 2) / (32 * (d : ℝ) ^ 3)) := by
  classical
  dsimp only
  let e := invertClassPermutations (A := A)
  let score := fun f => ((pairsRetainedByLabels seed pairs f).card : ℝ)
  let forward := fun f => ((pairsAfterOmission seed pairs f).card : ℝ)
  let law := uniformGroups A A
  have hScore (f : ∀ j, A j ↪ A j) : score (e f) = forward f := by
    dsimp only [score, e, forward]
    rw [pairsRetainedByLabels_inverse]
  have hMean : (∫ f, forward f ∂law) = finiteAverage score := by
    rw [show law = (PMF.uniformOfFintype _).toMeasure from uniformGroups_eq_uniformOfFintype A A,
      integral_uniformOfFintype_eq_average]
    simpa only [hScore] using finiteAverage_comp_equiv score e
  let event := {f | threshold ≤ (∫ p, forward p ∂law) - forward f}
  change law.real event ≤ _
  calc
    _ = finiteAverage (fun f => if f ∈ event then (1 : ℝ) else 0) := by
      exact (congrArg (fun μ => μ.real event) (uniformGroups_eq_uniformOfFintype A A)).trans
        (finiteAverage_indicator_eq_measureReal_uniformOfFintype event).symm
    _ = finiteAverage (fun f => if threshold ≤ finiteAverage score - score f then (1 : ℝ) else 0) := by
      simpa only [hScore, event, Set.mem_ofPred_eq, hMean] using
        finiteAverage_comp_equiv (fun f => if threshold ≤ finiteAverage score - score f then (1 : ℝ) else 0) e
    _ ≤ _ := finiteAverage_pairsRetainedByLabels_low_le seed pairs neighbors d nonemptyPairs endpoints hSize
      threshold hThreshold

/-- The initial omission step leaves at least half the eligible pairs
except with the stated exponentially small probability. -/
theorem measureReal_pairsAfterOmission_fewer_than_half_le (seed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (neighbors : Finset (Sigma A)) (d : ℕ) (hd : 0 < d)
    (nonemptyPairs : pairs.Nonempty)
    (endpoints : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors) (hSize : neighbors.card ≤ d)
    (limit : ∀ j, (seed j).card ≤ d / 5000)
    (dense : ∀ j, (seed j).Nonempty → d ≤ 2 * Fintype.card (A j)) :
    (uniformGroups A A).real {f | 2 * (pairsAfterOmission seed pairs f).card < pairs.card} ≤
      Real.exp (-((pairs.card : ℝ) ^ 2) / (512 * (d : ℝ) ^ 3)) := by
  let law := uniformGroups A A
  let score := fun f => ((pairsAfterOmission seed pairs f).card : ℝ)
  let mean := ∫ f, score f ∂law
  have hMean : (1249 / 1250 : ℝ) * (pairs.card : ℝ) ≤ mean :=
    integral_pairsAfterOmission_card_ge_dense_selection seed pairs d hd limit dense
  have hSubset : {f | 2 * (pairsAfterOmission seed pairs f).card < pairs.card} ⊆
      {f | (pairs.card : ℝ) / 4 ≤ mean - score f} := by
    intro f hf
    change 2 * (pairsAfterOmission seed pairs f).card < pairs.card at hf
    have hLow : 2 * score f < (pairs.card : ℝ) := by
      dsimp only [score]
      exact_mod_cast hf
    change (pairs.card : ℝ) / 4 ≤ mean - score f
    linarith [Nat.cast_nonneg (α := ℝ) pairs.card]
  have hTail := measureReal_pairsAfterOmission_low_le seed pairs neighbors d nonemptyPairs endpoints hSize
    ((pairs.card : ℝ) / 4) (by positivity)
  refine ((measureReal_mono hSubset (measure_ne_top law _)).trans hTail).trans_eq ?_
  congr 1
  ring

end Labels

end MolloyReed.RandomClassColors
