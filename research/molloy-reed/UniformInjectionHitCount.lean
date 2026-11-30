import InitialClassSelectionConcentration

/-! The number of marked colors in the image of a fixed set of slots
under a uniform injection. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

section Measure

variable {A C : Type*} [DecidableEq A] [DecidableEq C] [Fintype C]
variable [Fintype (A ↪ C)] [Nonempty (A ↪ C)]
variable [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]

omit [DecidableEq C] in
theorem measureReal_color_in_injection_image (sites : Finset A) (c : C) :
    (uniformInjection A C).real {f | c ∈ sites.map f} = (sites.card : ℝ) / Fintype.card C := by
  let avoid : Set (A ↪ C) := {f | ∀ w ∈ sites, f w ≠ c}
  have hEvent : {f : A ↪ C | c ∈ sites.map f} = avoidᶜ := by
    ext f
    simp only [avoid, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_map]
    push Not
    rfl
  rw [hEvent, probReal_compl_eq_one_sub (Set.to_countable avoid).measurableSet]
  change 1 - (uniformInjection A C).real {f | ∀ w ∈ sites, f w ≠ c} = _
  rw [measureReal_avoid_color_eq]
  ring

/-- Each marked color has the same marginal chance of occurring in the
image of the specified slots. -/
theorem integral_injection_image_inter_card (sites : Finset A) (marked : Finset C) :
    (∫ f, (((sites.map f) ∩ marked).card : ℝ) ∂(uniformInjection A C)) =
      (marked.card : ℝ) * ((sites.card : ℝ) / Fintype.card C) := by
  classical
  let events (c : C) : Set (A ↪ C) := {f | c ∈ sites.map f}
  have hCount (f : A ↪ C) : (((sites.map f) ∩ marked).card : ℝ) =
      ∑ c ∈ marked, (events c).indicator (1 : (A ↪ C) → ℝ) f := by
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    have hFilter : (marked.filter fun c => f ∈ events c) = (sites.map f) ∩ marked := by
      ext c
      simp [events, and_comm]
    rw [hFilter]
  simp_rw [hCount]
  rw [integral_finsetSum]
  · simp_rw [integral_indicator_one (Set.to_countable (events _)).measurableSet]
    simp only [events, measureReal_color_in_injection_image, Finset.sum_const, nsmul_eq_mul]
  · exact fun c _ => (integrable_const (1 : ℝ)).indicator (Set.to_countable (events c)).measurableSet

end Measure

section Exposure

variable {A C : Type*} [DecidableEq A] [DecidableEq C]
variable [Fintype (A ↪ C)]

omit [DecidableEq A] [Fintype (A ↪ C)] in
private theorem abs_card_image_inter_sub_le_swap (sites : Finset A) (marked : Finset C) (f : A ↪ C)
    (a b : C) :
    |(((sites.map f) ∩ marked).card : ℝ) - ((sites.map (swapColors a b f)) ∩ marked).card| ≤ 2 := by
  let left := (sites.map f) ∩ marked
  let right := (sites.map (swapColors a b f)) ∩ marked
  let changed : Finset C := {a, b}
  have hFixed (c : C) (hc : c ∉ changed) : c ∈ left ↔ c ∈ right := by
    have ha : c ≠ a := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hb : c ≠ b := fun h => hc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hSwap : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne ha hb
    simp only [left, right, Finset.mem_inter, Finset.mem_map, swapColors_apply]
    refine and_congr_left fun _ => ?_
    exact exists_congr fun x => and_congr_right fun _ =>
      ⟨fun h => by rw [h, hSwap], fun h => (Equiv.swap a b).injective (h.trans hSwap.symm)⟩
  have hLeft : left \ right ⊆ changed := by
    intro c hc
    obtain ⟨hl, hr⟩ := Finset.mem_sdiff.mp hc
    by_contra hn
    exact hr ((hFixed c hn).mp hl)
  have hRight : right \ left ⊆ changed := by
    intro c hc
    obtain ⟨hr, hl⟩ := Finset.mem_sdiff.mp hc
    by_contra hn
    exact hl ((hFixed c hn).mpr hr)
  exact (abs_card_sub_le_of_sdiff_subset hLeft hRight).trans
    (by exact_mod_cast (show changed.card ≤ 2 from Finset.card_le_two))

variable [Fintype A]

private theorem historyAverage_insert_eq_exposureAverage (prior : Finset A) (known : A → C) (v : A)
    (f : A ↪ C) (priorValues : ∀ w ∈ prior, f w = known w) (score : (A ↪ C) → ℝ) :
    historyAverage (observedValues (fun (g : A ↪ C) w => g w) (insert v prior)) score f =
      exposureAverage prior known v (f v) score := by
  classical
  rw [← historyAverage_injection_eq_exposureAverage prior known v f priorValues score]
  let read (g : A ↪ C) (w : A) := g w
  let hist (g : A ↪ C) := ((fun w : prior => g w.val), g v)
  have hFiber :
      (Finset.univ.filter fun g => observedValues read (insert v prior) g = observedValues read (insert v prior) f) =
        (Finset.univ.filter fun g => hist g = hist f) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, observedValues_eq_iff]
    constructor
    · intro h
      apply Prod.ext
      · funext w
        exact h w.val (Finset.mem_insert_of_mem w.property)
      · exact h v (Finset.mem_insert_self _ _)
    · intro h w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact congrArg Prod.snd h
      · exact congrFun (congrArg Prod.fst h) ⟨w, hw⟩
  change historyAverage (observedValues read (insert v prior)) score f = historyAverage hist score f
  unfold historyAverage
  rw [hFiber]

variable [Fintype C] [Nonempty (A ↪ C)]

private theorem finiteAverage_neg_image_inter_card_low_le (sites : Finset A) (marked : Finset C)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score (f : A ↪ C) := -(((sites.map f) ∩ marked).card : ℝ)
    (open Classical in finiteAverage (fun f => if threshold ≤ finiteAverage score - score f then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (8 * (sites.card : ℝ))) := by
  classical
  let score (f : A ↪ C) := -(((sites.map f) ∩ marked).card : ℝ)
  let read (f : A ↪ C) (w : A) := f w
  let order := sites.toList
  have hDetermine (x y : A ↪ C) (same : ∀ w ∈ order.toFinset, read x w = read y w) : score x = score y := by
    have hSites : order.toFinset = sites := Finset.toList_toFinset _
    rw [hSites] at same
    have hMap : sites.map x = sites.map y := by
      ext c
      simp only [Finset.mem_map]
      exact exists_congr fun w => and_congr_right fun hw => by
        rw [show x w = y w from same w hw]
    simp only [score, hMap]
  have hEach (i : ℕ) (hi : i < order.length) (x y : A ↪ C)
      (same : ∀ w ∈ (order.take i).toFinset, read x w = read y w) :
      |historyAverage (observedValues read (order.take (i + 1)).toFinset) score x -
        historyAverage (observedValues read (order.take (i + 1)).toFinset) score y| ≤ 2 := by
    let prior := (order.take i).toFinset
    let v := order[i]
    have hFresh : v ∉ prior := getElem_not_mem_take_toFinset hi (Finset.nodup_toList sites)
    rw [take_succ_toFinset_eq_insert hi]
    change |historyAverage (observedValues (fun (g : A ↪ C) w => g w) (insert v prior)) score x -
      historyAverage (observedValues (fun (g : A ↪ C) w => g w) (insert v prior)) score y| ≤ 2
    rw [historyAverage_insert_eq_exposureAverage prior x v x (fun _ _ => rfl) score,
      historyAverage_insert_eq_exposureAverage prior x v y (fun w hw => (same w hw).symm) score]
    have ha : ∀ w ∈ prior, x w ≠ x v := fun w hw h => hFresh (x.injective h ▸ hw)
    have hb : ∀ w ∈ prior, x w ≠ y v := fun w hw h => hFresh (y.injective ((same w hw).symm.trans h) ▸ hw)
    refine abs_exposureAverage_sub_le_of_swapBound prior x v (x v) (y v) ha hb ⟨x, fun _ _ => rfl, rfl⟩ score 2 ?_
    intro f
    simpa only [score, neg_sub_neg, abs_sub_comm] using
      abs_card_image_inter_sub_le_swap sites marked f.val (x v) (y v)
  have h := finiteAverage_score_low_le_of_observationOrder read order score (fun _ => 2) threshold
    hThreshold hDetermine hEach
  have hDen : 2 * (∑ i ∈ Finset.range order.length, (2 : ℝ) ^ 2) = 8 * (sites.card : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, order, Finset.length_toList]
    ring
  rwa [hDen] at h

variable [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]

/-- The upper tail for the number of marked colors in the image of a
fixed slot set, obtained by exposing only those slots. -/
theorem measureReal_injection_image_inter_card_upper_le (sites : Finset A) (marked : Finset C)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    (uniformInjection A C).real {f | (marked.card : ℝ) * ((sites.card : ℝ) / Fintype.card C) + threshold ≤
      (((sites.map f) ∩ marked).card : ℝ)} ≤ Real.exp (-(threshold ^ 2) / (8 * (sites.card : ℝ))) := by
  classical
  let score (f : A ↪ C) := -(((sites.map f) ∩ marked).card : ℝ)
  let mean := (marked.card : ℝ) * ((sites.card : ℝ) / Fintype.card C)
  let event : Set (A ↪ C) := {f | mean + threshold ≤ (((sites.map f) ∩ marked).card : ℝ)}
  have hMean : finiteAverage score = -mean := by
    rw [← integral_uniformOfFintype_eq_average]
    change (∫ f, -(((sites.map f) ∩ marked).card : ℝ) ∂(uniformInjection A C)) = -mean
    rw [integral_neg, integral_injection_image_inter_card]
  have hEvent : (fun f : A ↪ C => if f ∈ event then (1 : ℝ) else 0) =
      (fun f => if threshold ≤ finiteAverage score - score f then (1 : ℝ) else 0) := by
    funext f
    have h : (f ∈ event) ↔ threshold ≤ finiteAverage score - score f := by
      change mean + threshold ≤ (((sites.map f) ∩ marked).card : ℝ) ↔ _
      rw [hMean]
      dsimp only [score]
      constructor <;> intro h <;> linarith
    exact if_congr h rfl rfl
  change (uniformInjection A C).real event ≤ _
  rw [show (uniformInjection A C).real event = _ from
    (finiteAverage_indicator_eq_measureReal_uniformOfFintype event).symm, hEvent]
  exact finiteAverage_neg_image_inter_card_low_le sites marked threshold hThreshold

end Exposure

end MolloyReed.RandomClassColors
