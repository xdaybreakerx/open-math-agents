import InitialUncoloredClasses
import UniformInjectionHitCount

/-! A potential reject for the next dense-group coloring step joins the
center to an uncolored slot and has an unused sampled color. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

def neighborsInSlots (P : InitialClassPartition G d) {j : P.Group}
    (slots : Finset (P.Slot j)) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun v => P.classOf v ∈ slots.map (Function.Embedding.sigmaMk j)

/-- The neighbors whose edges can cause a reject at the center when the
specified slots are assigned the specified colors. -/
def potentialRejectNeighbors (P : InitialClassPartition G d) {j : P.Group}
    (label : V → V → Fin (d + 1)) (slots : Finset (P.Slot j))
    (colors : Finset (Fin (d + 1))) (x : V) : Finset V :=
  (P.neighborsInSlots slots x).filter fun v => label x v ∈ colors

private theorem card_neighborsInSlots_le_sum (P : InitialClassPartition G d) {j : P.Group}
    (slots : Finset (P.Slot j)) (x : V) :
    (P.neighborsInSlots slots x).card ≤ ∑ w ∈ slots, (P.vertices ⟨j, w⟩).card := by
  have hSubset : P.neighborsInSlots slots x ⊆ slots.biUnion (fun w => P.vertices ⟨j, w⟩) := by
    intro v hv
    obtain ⟨w, hw, he⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hv).2
    change Sigma.mk j w = P.classOf v at he
    exact Finset.mem_biUnion.mpr ⟨w, hw, he.symm ▸ P.cover v⟩
  exact (Finset.card_le_card hSubset).trans Finset.card_biUnion_le

theorem card_neighborsInSlots_le_twice (P : InitialClassPartition G d) {j : P.Group}
    (slots : Finset (P.Slot j)) (x : V) :
    (P.neighborsInSlots slots x).card ≤ 2 * slots.card := by
  calc
    _ ≤ ∑ w ∈ slots, (P.vertices ⟨j, w⟩).card := P.card_neighborsInSlots_le_sum slots x
    _ ≤ ∑ _ ∈ slots, 2 := Finset.sum_le_sum fun w _ => (P.class_properties ⟨j, w⟩).1
    _ = _ := by simp [Nat.mul_comm]

/-- The stronger bound on omitted endpoints uses the cap on two-vertex
classes in a dense group. -/
theorem card_neighborsInSlots_le_of_dense (P : InitialClassPartition G d) {j : P.Group}
    (hj : P.dense j) (slots : Finset (P.Slot j)) (x : V) :
    (P.neighborsInSlots slots x).card ≤ slots.card + d / 100000 := by
  classical
  obtain ⟨data, hClasses⟩ := P.denseData j hj
  let doubled := slots.filter fun w => 1 < (P.vertices ⟨j, w⟩).card
  have hTo : doubled.image Subtype.val ⊆ data.matching.image pairVertices := by
    intro C hC
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    have hwClass : w.val ∈ matchingClasses (P.block j) data.matching := hClasses ▸ w.property
    rcases Finset.mem_union.mp hwClass with hm | hs
    · exact hm
    · obtain ⟨v, _, he⟩ := Finset.mem_image.mp hs
      have hwLarge := (Finset.mem_filter.mp hw).2
      change 1 < w.val.card at hwLarge
      rw [← he, Finset.card_singleton] at hwLarge
      omega
  have hDoubled : doubled.card ≤ d / 100000 := by
    rw [← Finset.card_image_of_injective doubled Subtype.val_injective]
    exact (Finset.card_le_card hTo).trans (Finset.card_image_le.trans data.cap)
  have hCount (w : P.Slot j) :
      (P.vertices ⟨j, w⟩).card ≤ 1 + (if 1 < (P.vertices ⟨j, w⟩).card then 1 else 0) := by
    have hSize := (P.class_properties ⟨j, w⟩).1
    split_ifs <;> omega
  calc
    _ ≤ ∑ w ∈ slots, (P.vertices ⟨j, w⟩).card := P.card_neighborsInSlots_le_sum slots x
    _ ≤ ∑ w ∈ slots, (1 + if 1 < (P.vertices ⟨j, w⟩).card then 1 else 0) :=
      Finset.sum_le_sum fun w _ => hCount w
    _ = slots.card + doubled.card := by
      rw [Finset.sum_add_distrib, Finset.sum_boole]
      simp [doubled]
    _ ≤ _ := Nat.add_le_add_left hDoubled _

/-- Adding slots creates at most two new potential rejects per added
slot. Adding colors creates at most one per added color. -/
theorem card_potentialRejectNeighbors_union_le (P : InitialClassPartition G d) {j : P.Group}
    (label : V → V → Fin (d + 1)) (slots extra : Finset (P.Slot j))
    (colors newColors : Finset (Fin (d + 1))) (x : V)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) :
    (P.potentialRejectNeighbors label (slots ∪ extra) (colors ∪ newColors) x).card ≤
      (P.potentialRejectNeighbors label slots colors x).card + 2 * extra.card + newColors.card := by
  let fromExtra := P.neighborsInSlots extra x
  let withNewColor := (G.neighborFinset x).filter fun v => label x v ∈ newColors
  let base := P.potentialRejectNeighbors label slots colors x
  have hSubset : P.potentialRejectNeighbors label (slots ∪ extra) (colors ∪ newColors) x ⊆
      (base ∪ fromExtra) ∪ withNewColor := by
    intro u hu
    obtain ⟨huSlots, huColor⟩ := Finset.mem_filter.mp hu
    obtain ⟨huNear, huClass⟩ := Finset.mem_filter.mp huSlots
    rw [Finset.map_union] at huClass
    by_cases huNew : label x u ∈ newColors
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huNear, huNew⟩)
    apply Finset.mem_union_left _
    rcases Finset.mem_union.mp huClass with huBase | huExtra
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huNear, huBase⟩,
        (Finset.mem_union.mp huColor).resolve_right huNew⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huNear, huExtra⟩)
  have hColors : withNewColor.card ≤ newColors.card := by
    apply Finset.card_le_card_of_injOn (label x)
    · exact fun _ hv => (Finset.mem_filter.mp hv).2
    · intro u hu v hv he
      by_contra hne
      exact proper x u v ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1)
        ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv).1) hne he
  calc
    _ ≤ ((base ∪ fromExtra) ∪ withNewColor).card := Finset.card_le_card hSubset
    _ ≤ base.card + fromExtra.card + withNewColor.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (P.card_neighborsInSlots_le_twice extra x) _) hColors

/-- Potential rejects if only the initial omissions had been made. -/
def potentialRejectsFromOmission (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (x : V) : Finset V :=
  let omitted := (seed j).map (sample.1 j)
  P.potentialRejectNeighbors label omitted (omitted.map (P.sampledColorEmbedding label gap limit sample j)) x

theorem potentialRejectsFromOmission_eq_of_group_agree (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (left right : P.InitialSample label gap limit) (j : P.Group) (x : V)
    (sameOmission : left.1 j = right.1 j) (samePalette : left.2 j = right.2 j) :
    P.potentialRejectsFromOmission label gap limit seed left j x =
      P.potentialRejectsFromOmission label gap limit seed right j x := by
  simp only [potentialRejectsFromOmission, sampledColorEmbedding, sameOmission, samePalette]

/-- Potential rejects at the start of the next dense-group coloring step. -/
noncomputable def initialPotentialRejects (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (x : V) : Finset V :=
  P.potentialRejectNeighbors label (P.uncoloredGroupClasses label gap limit F seed sample j)
    (P.unusedSampledColors label gap limit F seed sample j) x

/-- Each erased class adds at most three to the potential-reject count. -/
theorem card_initialPotentialRejects_le (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (x : V)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) :
    (P.initialPotentialRejects label gap limit F seed sample j x).card ≤
      (P.potentialRejectsFromOmission label gap limit seed sample j x).card +
        3 * (priorInGroup (P.prunedByInitialRejects label gap limit F seed sample) j).card := by
  classical
  let omitted := (seed j).map (sample.1 j)
  let erased := priorInGroup (P.prunedByInitialRejects label gap limit F seed sample) j
  let color := P.sampledColorEmbedding label gap limit sample j
  have hUncolored : P.uncoloredGroupClasses label gap limit F seed sample j = omitted ∪ erased := by
    simp only [uncoloredGroupClasses, classesAfterOmission, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
      omitted, erased]
  have hUnused : P.unusedSampledColors label gap limit F seed sample j = omitted.map color ∪ erased.map color := by
    rw [unusedSampledColors, hUncolored, Finset.map_union]
  have h := P.card_potentialRejectNeighbors_union_le label omitted erased (omitted.map color)
    (erased.map color) x proper
  rw [initialPotentialRejects, hUncolored, hUnused]
  rw [Finset.card_map] at h
  change _ ≤ (P.potentialRejectNeighbors label omitted (omitted.map color) x).card + 3 * erased.card
  omega

attribute [local instance] InitialClassPartition.groupFintype

/-- Conditional on the omitted slots, the unused colors from those slots
are the image of a fixed set under the uniform palette injection. -/
theorem measureReal_potentialRejectsFromOmission_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (j : P.Group) (hj : P.dense j) (x : V)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (margin cutoff : ℝ) (hMargin : 0 ≤ margin)
    (hCutoff : (((seed j).card + d / 100000 : ℕ) : ℝ) *
      ((seed j).card / (Fintype.card (P.Palette label gap limit j) : ℝ)) + margin ≤ cutoff) :
    (P.initialLaw label gap limit fit).real
      {s | cutoff ≤ ((P.potentialRejectsFromOmission label gap limit seed s j x).card : ℝ)} ≤
        Real.exp (-(margin ^ 2) / (8 * ((seed j).card : ℝ))) := by
  classical
  let permutationNonempty (k : P.Group) : Nonempty (P.Slot k ↪ P.Slot k) := ⟨Function.Embedding.refl _⟩
  let assignmentNonempty (k : P.Group) : Nonempty (P.Slot k ↪ P.Palette label gap limit k) :=
    Function.Embedding.nonempty_of_card_le (fit k)
  let μ := uniformGroups P.Slot P.Slot
  let ν := uniformGroups P.Slot (P.Palette label gap limit)
  let event : Set (P.InitialSample label gap limit) :=
    {s | cutoff ≤ ((P.potentialRejectsFromOmission label gap limit seed s j x).card : ℝ)}
  let β := Real.exp (-(margin ^ 2) / (8 * ((seed j).card : ℝ)))
  change (μ.prod ν).real event ≤ β
  have hConditional (perm : ∀ k, P.Slot k ↪ P.Slot k) : ν.real (Prod.mk perm ⁻¹' event) ≤ β := by
    let sites := (seed j).map (perm j)
    let nearby := P.neighborsInSlots sites x
    let color := P.paletteEmbedding label gap limit j
    let marked : Finset (P.Palette label gap limit j) := Finset.univ.filter fun c => color c ∈ nearby.image (label x)
    let eval (f : ∀ k, P.Slot k ↪ P.Palette label gap limit k) := f j
    let hit := {f : P.Slot j ↪ P.Palette label gap limit j |
      (marked.card : ℝ) * ((sites.card : ℝ) / Fintype.card (P.Palette label gap limit j)) + margin ≤
        (((sites.map f) ∩ marked).card : ℝ)}
    have hs : sites.card = (seed j).card := Finset.card_map _
    have hMarked : marked.card ≤ (seed j).card + d / 100000 := calc
      _ ≤ (nearby.image (label x)).card := Finset.card_le_card_of_injOn color
        (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ _ _ h => color.injective h)
      _ ≤ nearby.card := Finset.card_image_le
      _ ≤ _ := hs ▸ P.card_neighborsInSlots_le_of_dense hj sites x
    have hMean : (marked.card : ℝ) * ((sites.card : ℝ) / Fintype.card (P.Palette label gap limit j)) + margin ≤
        cutoff := by
      rw [hs]
      have hReal : (marked.card : ℝ) ≤ (((seed j).card + d / 100000 : ℕ) : ℝ) := by
        exact_mod_cast hMarked
      exact (add_le_add (mul_le_mul_of_nonneg_right hReal (by positivity)) (le_refl margin)).trans hCutoff
    have hSubset : Prod.mk perm ⁻¹' event ⊆ eval ⁻¹' hit := by
      intro f hf
      have hCount : (P.potentialRejectsFromOmission label gap limit seed (perm, f) j x).card ≤
          (((sites.map (eval f)) ∩ marked).card) := by
        let matchedColors := ((sites.map (eval f)) ∩ marked).map color
        rw [← show matchedColors.card = ((sites.map (eval f)) ∩ marked).card from Finset.card_map _]
        apply Finset.card_le_card_of_injOn (label x)
        · intro u hu
          obtain ⟨huNear, huLabel⟩ := Finset.mem_filter.mp hu
          obtain ⟨w, hw, hColor⟩ := Finset.mem_map.mp huLabel
          change color (eval f w) = label x u at hColor
          refine Finset.mem_map.mpr ⟨eval f w, Finset.mem_inter.mpr
            ⟨Finset.mem_map.mpr ⟨w, hw, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hColor⟩
          rw [hColor]
          exact Finset.mem_image_of_mem _ huNear
        · intro u hu v hv he
          by_contra hne
          have hNear (w : V) (hw : w ∈ P.potentialRejectsFromOmission label gap limit seed (perm, f) j x) :
              G.Adj x w := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
          exact proper x u v (hNear _ hu) (hNear _ hv) hne he
      exact hMean.trans (hf.trans (by exact_mod_cast hCount))
    have hMap : ν.map eval = uniformInjection (P.Slot j) (P.Palette label gap limit j) :=
      (measurePreserving_eval (μ := fun k => uniformInjection (P.Slot k) (P.Palette label gap limit k)) j).map_eq
    refine (measureReal_mono hSubset (measure_ne_top ν _)).trans ?_
    rw [Measure.real, ← Measure.map_apply (measurable_of_countable eval) (Set.to_countable hit).measurableSet]
    change (ν.map eval).real hit ≤ β
    rw [hMap]
    calc
      _ ≤ Real.exp (-(margin ^ 2) / (8 * (sites.card : ℝ))) :=
        measureReal_injection_image_inter_card_upper_le sites marked margin hMargin
      _ = β := by rw [hs]
  simpa only [measureReal_empty, zero_add] using
    measureReal_prod_le_of_conditional μ ν ∅ event β (by positivity) (fun p _ => hConditional p)

/-- For the dense-group omission count, at most twice the square of the
omission count divided by the degree is needed, with an exponentially
small upper-tail probability. -/
theorem measureReal_potentialRejectsFromOmission_dense_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (j : P.Group) (hj : P.dense j) (x : V) (large : 10000 ≤ d)
    (hSeed : (seed j).card = d / 5000)
    (palette : d - (d / 250000 + d / 100000) ≤ Fintype.card (P.Palette label gap limit j))
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) :
    let m : ℝ := (seed j).card
    (P.initialLaw label gap limit fit).real
      {s | 2 * m ^ 2 / (d : ℝ) ≤ ((P.potentialRejectsFromOmission label gap limit seed s j x).card : ℝ)} ≤
        Real.exp (-(d : ℝ) / 32000000000000) := by
  let m : ℝ := (seed j).card
  let C : ℝ := Fintype.card (P.Palette label gap limit j)
  let margin := m ^ 2 / (2 * (d : ℝ))
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast (show 0 < (seed j).card by omega)
  have hPalette : 9 * (d : ℝ) / 10 ≤ C := by
    have hn : 9 * d ≤ 10 * Fintype.card (P.Palette label gap limit j) := by omega
    have hr : 9 * (d : ℝ) ≤ 10 * C := by dsimp only [C]; exact_mod_cast hn
    linarith
  have hSlots : (((seed j).card + d / 100000 : ℕ) : ℝ) ≤ 11 * m / 10 := by
    have hn : 10 * ((seed j).card + d / 100000) ≤ 11 * (seed j).card := by omega
    have hr : 10 * (((seed j).card + d / 100000 : ℕ) : ℝ) ≤ 11 * m := by
      dsimp only [m]
      exact_mod_cast hn
    linarith
  have hHit : m / C ≤ m / (9 * (d : ℝ) / 10) :=
    div_le_div_of_nonneg_left hm.le (by positivity) hPalette
  have hCutoff : (((seed j).card + d / 100000 : ℕ) : ℝ) * (m / C) + margin ≤
      2 * m ^ 2 / (d : ℝ) := calc
    _ ≤ (11 * m / 10) * (m / (9 * (d : ℝ) / 10)) + margin := by gcongr
    _ = (11 / 9 : ℝ) * (m ^ 2 / (d : ℝ)) + margin := by ring
    _ = (11 / 9 + 1 / 2 : ℝ) * (m ^ 2 / (d : ℝ)) := by dsimp only [margin]; ring
    _ ≤ 2 * (m ^ 2 / (d : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring
  have hMargin : 0 ≤ margin := div_nonneg (sq_nonneg _) (by positivity)
  have hMain := P.measureReal_potentialRejectsFromOmission_le label gap limit seed fit j hj x proper
    margin (2 * m ^ 2 / (d : ℝ)) hMargin hCutoff
  refine hMain.trans ?_
  have hmLower : (d : ℝ) / 10000 ≤ m := by
    have hn : d ≤ 10000 * (seed j).card := by omega
    have hr : (d : ℝ) ≤ 10000 * m := by dsimp only [m]; exact_mod_cast hn
    linarith
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  apply neg_le_neg
  change (d : ℝ) / 32000000000000 ≤ margin ^ 2 / (8 * m)
  calc
    _ = ((d : ℝ) / 10000) ^ 3 / (32 * (d : ℝ) ^ 2) := by
      field_simp [hd.ne']
      ring
    _ ≤ m ^ 3 / (32 * (d : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmLower 3) (by positivity)
    _ = _ := by
      dsimp only [margin]
      field_simp [hd.ne', hm.ne']
      ring

/-- Once the omission bound and uncolored-class bound hold, the full
potential-reject count is below three times the square of the omission
count divided by the degree. -/
theorem card_initialPotentialRejects_lt_of_bounds (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (x : V) (n : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (small : (P.uncoloredGroupClasses label gap limit F seed sample j).card < (seed j).card + n)
    (omissionBound : ((P.potentialRejectsFromOmission label gap limit seed sample j x).card : ℝ) <
      2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ))
    (lossBudget : 3 * (n : ℝ) ≤ ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    ((P.initialPotentialRejects label gap limit F seed sample j x).card : ℝ) <
      3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) := by
  let base := P.potentialRejectsFromOmission label gap limit seed sample j x
  let erased := priorInGroup (P.prunedByInitialRejects label gap limit F seed sample) j
  have hErased : erased.card < n := by
    rw [P.card_uncoloredGroupClasses_eq_add_pruned] at small
    exact Nat.lt_of_add_lt_add_left small
  have hErasedReal : (erased.card : ℝ) < n := by exact_mod_cast hErased
  have hFull : ((P.initialPotentialRejects label gap limit F seed sample j x).card : ℝ) ≤
      (base.card : ℝ) + 3 * (erased.card : ℝ) := by
    exact_mod_cast P.card_initialPotentialRejects_le label gap limit F seed sample j x proper
  calc
    _ ≤ _ := hFull
    _ < 2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) + 3 * (n : ℝ) :=
      add_lt_add omissionBound (mul_lt_mul_of_pos_left hErasedReal (by norm_num))
    _ ≤ 2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) + ((seed j).card : ℝ) ^ 2 / (d : ℝ) :=
      add_le_add (le_refl _) lossBudget
    _ = _ := by ring

end MolloyReed.RandomClassColors.InitialClassPartition
