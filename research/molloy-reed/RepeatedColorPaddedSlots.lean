import RepeatedColorGraphTail

/-! Extend the slot sets to full palettes and transfer the initial
repeated-color bound back to the original uniform injections. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

section Transport

variable {J P : Type*} {A B C : J → Type*}

def embedSites (sites : ∀ j, A j ↪ B j) : Sigma A ↪ Sigma B :=
  (Function.Embedding.refl J).sigmaMap sites

def embedSitePairs (sites : ∀ j, A j ↪ B j) : Sigma A × Sigma A ↪ Sigma B × Sigma B :=
  (embedSites sites).prodMap (embedSites sites)

noncomputable def extendBlocked (sites : ∀ j, A j ↪ B j)
    (blocked : (Sigma A × Sigma A) → ∀ j, Finset (A j)) : (Sigma B × Sigma B) → ∀ j, Finset (B j) :=
  Function.extend (embedSitePairs sites) (fun p j => (blocked p j).map (sites j)) (fun _ _ => ∅)

@[simp] theorem extendBlocked_embedSitePairs (sites : ∀ j, A j ↪ B j)
    (blocked : (Sigma A × Sigma A) → ∀ j, Finset (A j)) (p : Sigma A × Sigma A) :
    extendBlocked sites blocked (embedSitePairs sites p) = fun j => (blocked p j).map (sites j) :=
  (embedSitePairs sites).injective.extend_apply _ _ p

noncomputable def extendCommon (sites : ∀ j, A j ↪ B j)
    (common : (Sigma A × Sigma A) → Finset P) : (Sigma B × Sigma B) → Finset P :=
  Function.extend (embedSitePairs sites) common (fun _ => ∅)

@[simp] theorem extendCommon_embedSitePairs (sites : ∀ j, A j ↪ B j)
    (common : (Sigma A × Sigma A) → Finset P) (p : Sigma A × Sigma A) :
    extendCommon sites common (embedSitePairs sites p) = common p :=
  (embedSitePairs sites).injective.extend_apply _ _ p

private theorem mem_cleanPair_map_slots (sites : ∀ j, A j ↪ B j) (color : ∀ j, C j ↪ P)
    {i j : J} (s : A i) (t : A j) (blocked : ∀ k, Finset (A k)) (a : P) (f : ∀ k, B k ↪ C k) :
    f ∈ cleanPair color (sites i s) (sites j t) (fun k => (blocked k).map (sites k)) a ↔
      restrictGroups sites f ∈ cleanPair color s t blocked a := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun k hi hj w hw => h.2.2 k hi hj (sites k w) (Finset.mem_map_of_mem (sites k) hw)⟩
  · intro h
    refine ⟨h.1, h.2.1, fun k hi hj w hw => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
    exact h.2.2 k hi hj z hz

/-- Unused slots do not affect the set of clean repeated colors. -/
theorem cleanRepeatedColors_embedSites [DecidableEq P] (sites : ∀ j, A j ↪ B j)
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (f : ∀ j, B j ↪ C j) :
    cleanRepeatedColors color (pairs.map (embedSitePairs sites)) (extendBlocked sites blocked)
      (extendCommon sites common) f = cleanRepeatedColors color pairs blocked common (restrictGroups sites f) := by
  ext a
  rw [mem_cleanRepeatedColors, mem_cleanRepeatedColors]
  constructor
  · rintro ⟨q, hq, hCommon, hClean⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    rw [extendCommon_embedSitePairs] at hCommon
    rw [extendBlocked_embedSitePairs] at hClean
    exact ⟨p, hp, hCommon, (mem_cleanPair_map_slots sites color p.1.2 p.2.2 (blocked p) a f).mp hClean⟩
  · rintro ⟨p, hp, hCommon, hClean⟩
    refine ⟨embedSitePairs sites p, Finset.mem_map_of_mem _ hp, ?_, ?_⟩
    · rwa [extendCommon_embedSitePairs]
    · rw [extendBlocked_embedSitePairs]
      exact (mem_cleanPair_map_slots sites color p.1.2 p.2.2 (blocked p) a f).mpr hClean

variable [Fintype J] [∀ j, Fintype (A j)] [∀ j, Fintype (C j)]
variable [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, Fintype (B j ↪ C j)] [∀ j, Nonempty (B j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
variable [∀ j, MeasurableSpace (B j ↪ C j)] [∀ j, MeasurableSingletonClass (B j ↪ C j)]

/-- The lower-tail event, including its centering mean, is preserved by
extending the slot sets. -/
theorem measureReal_cleanRepeatedColors_low_embedSites [DecidableEq P] (sites : ∀ j, A j ↪ B j)
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (threshold : ℝ) :
    let score (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
    let extended (f : ∀ j, B j ↪ C j) : ℝ := (cleanRepeatedColors color (pairs.map (embedSitePairs sites))
      (extendBlocked sites blocked) (extendCommon sites common) f).card
    (uniformGroups A C).real {f | threshold ≤ (∫ x, score x ∂(uniformGroups A C)) - score f} =
      (uniformGroups B C).real {f | threshold ≤ (∫ x, extended x ∂(uniformGroups B C)) - extended f} := by
  let g := restrictGroups (C := C) sites
  let small := uniformGroups A C
  let large := uniformGroups B C
  let score (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
  let extended (f : ∀ j, B j ↪ C j) : ℝ := (cleanRepeatedColors color (pairs.map (embedSitePairs sites))
    (extendBlocked sites blocked) (extendCommon sites common) f).card
  let E := {f | threshold ≤ (∫ x, score x ∂small) - score f}
  let E' := {f | threshold ≤ (∫ x, extended x ∂large) - extended f}
  change small.real E = large.real E'
  have hLaw : large.map g = small := map_uniformGroups_restrict sites
  have hMeas : Measurable g := measurable_of_countable _
  have hScore (f : ∀ j, B j ↪ C j) : extended f = score (g f) := by
    simp only [extended, score, g, cleanRepeatedColors_embedSites]
  have hMean : (∫ x, score x ∂small) = ∫ x, extended x ∂large := calc
    _ = ∫ x, score x ∂large.map g := by rw [hLaw]
    _ = ∫ x, score (g x) ∂large := integral_map hMeas.aemeasurable (measurable_of_countable score).aestronglyMeasurable
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun x => (hScore x).symm))
  have hEvent : g ⁻¹' E = E' := by
    ext f
    simp only [E, E', Set.mem_preimage, Set.mem_ofPred_eq, hMean, hScore]
  calc
    _ = (large.map g).real E := by rw [hLaw]
    _ = _ := by rw [Measure.real, Measure.map_apply hMeas (Set.to_countable E).measurableSet, hEvent, Measure.real]

end Transport

section Padding

/-- Fill the unused palette slots with extra positions that carry no vertices. -/
abbrev FullPaletteSlots (A C : Type*) [Fintype A] [Fintype C] := A ⊕ Fin (Fintype.card C - Fintype.card A)

theorem card_fullPaletteSlots (A C : Type*) [Fintype A] [Fintype C] (h : Fintype.card A ≤ Fintype.card C) :
    Fintype.card (FullPaletteSlots A C) = Fintype.card C := by
  simp only [FullPaletteSlots, Fintype.card_sum, Fintype.card_fin]
  omega

section Graph

variable {J : Type*} {A C : J → Type*} {P : Type*} [Fintype J] [DecidableEq J] [DecidableEq P]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
variable [∀ j, Nonempty (C j)] [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

set_option maxHeartbeats 1000000 in
/-- The graph tail applies to ordinary uniform injections into palettes
of any sufficient size. Extra slots carry no vertices and no constraints. -/
theorem measureReal_cleanRepeatedColors_low_le_of_graph_of_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w)
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (neighbors : Finset (Sigma A))
    (d : ℕ) (hd : 0 < d) (degree : ∀ v, G.degree v ≤ d)
    (classSize : ∀ v ∈ neighbors, (vertices v).card ≤ 2)
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (enough : ∀ j, Fintype.card (A j) ≤ Fintype.card (C j))
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (neighborCount : neighbors.card ≤ d) (requestCount : (∑ j, (slots j).length) ≤ d)
    (blockedAdjacent : ∀ p ∈ pairs, ∀ j w, w ∉ slots j → w ∈ blocked p j →
      (∃ u ∈ vertices ⟨j, w⟩, ∃ v ∈ vertices p.1, G.Adj u v) ∨
      (∃ u ∈ vertices ⟨j, w⟩, ∃ v ∈ vertices p.2, G.Adj u v))
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
    (uniformGroups A C).real {f | threshold ≤ (∫ x, score x ∂(uniformGroups A C)) - score f} ≤
      Real.exp (-(threshold ^ 2) / (131144 * (d : ℝ))) := by
  classical
  let B (j : J) := FullPaletteSlots (A j) (C j)
  let _ : ∀ j, Fintype (B j) := fun j => inferInstanceAs (Fintype (FullPaletteSlots (A j) (C j)))
  let equivalence (j : J) : B j ≃ C j := Fintype.equivOfCardEq (card_fullPaletteSlots (A j) (C j) (enough j))
  let _ : ∀ j, Fintype (B j ↪ C j) := fun j => Fintype.ofFinite _
  let _ : ∀ j, Nonempty (B j ↪ C j) := fun j => ⟨(equivalence j).toEmbedding⟩
  let _ : ∀ j, MeasurableSpace (B j ↪ C j) := fun _ => ⊤
  let _ : ∀ j, MeasurableSingletonClass (B j ↪ C j) := fun _ => ⟨fun _ => trivial⟩
  let sites (j : J) : A j ↪ B j := Function.Embedding.inl
  let e := embedSites sites
  let ep := embedSitePairs sites
  let vertices' : Sigma B → Finset V := Function.extend e vertices (fun _ => ∅)
  let pairs' := pairs.map ep
  let slots' (j : J) := (slots j).map (sites j)
  let neighbors' := neighbors.map e
  have hV (w : Sigma A) : vertices' (e w) = vertices w := e.injective.extend_apply _ _ w
  have hBelongs (w : Sigma B) (v : V) (h : v ∈ vertices' w) : (e ∘ classOf) v = w := by
    by_cases hw : ∃ z : Sigma A, e z = w
    · obtain ⟨z, rfl⟩ := hw
      rw [hV] at h
      exact congrArg e (belongs z v h)
    · have hEmpty : vertices' w = ∅ := Function.extend_apply' _ _ _ hw
      exact (Finset.notMem_empty v (hEmpty ▸ h)).elim
  have hFull (j : J) (f : B j ↪ C j) : Function.Surjective f :=
    f.injective.surjective_of_finite (equivalence j)
  have hPair : pairs'.Nonempty := hasPair.map
  have hDifferent : ∀ p ∈ pairs', p.1.1 ≠ p.2.1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact different p hp
  have hEndpoints : ∀ p ∈ pairs', p.1.2 ∈ slots' p.1.1 ∧ p.2.2 ∈ slots' p.2.1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨hLeft, hRight⟩ := endpoints p hp
    exact ⟨List.mem_map_of_mem hLeft, List.mem_map_of_mem hRight⟩
  have hNeighbors : ∀ p ∈ pairs', p.1 ∈ neighbors' ∧ p.2 ∈ neighbors' := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨Finset.mem_map_of_mem _ (inNeighbors p hp).1, Finset.mem_map_of_mem _ (inNeighbors p hp).2⟩
  have hClassSize : ∀ p ∈ neighbors', (vertices' p).card ≤ 2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    rw [hV]
    exact classSize p hp
  have hNeighborCount : neighbors'.card ≤ d := (Finset.card_map e).le.trans neighborCount
  have hRequests : (∑ j, (slots' j).length) ≤ d := by
    simpa only [slots', List.length_map] using requestCount
  have hAdjacent : ∀ p ∈ pairs', ∀ j w, w ∉ slots' j → w ∈ extendBlocked sites blocked p j →
      (∃ u ∈ vertices' ⟨j, w⟩, ∃ v ∈ vertices' p.1, G.Adj u v) ∨
      (∃ u ∈ vertices' ⟨j, w⟩, ∃ v ∈ vertices' p.2, G.Adj u v) := by
    intro q hq j w hw hBlocked
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    change w ∈ extendBlocked sites blocked (embedSitePairs sites p) j at hBlocked
    rw [extendBlocked_embedSitePairs] at hBlocked
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hBlocked
    have hv' : v ∉ slots j := fun h => hw (List.mem_map_of_mem h)
    change (∃ u ∈ vertices' (e ⟨j, v⟩), ∃ w ∈ vertices' (e p.1), G.Adj u w) ∨
      (∃ u ∈ vertices' (e ⟨j, v⟩), ∃ w ∈ vertices' (e p.2), G.Adj u w)
    simp only [hV]
    exact blockedAdjacent p hp j v hv' hv
  dsimp only
  rw [measureReal_cleanRepeatedColors_low_embedSites sites color pairs blocked common threshold]
  exact measureReal_cleanRepeatedColors_low_le_of_graph G vertices' (e ∘ classOf) hBelongs color pairs'
    (extendBlocked sites blocked) (extendCommon sites common) slots' neighbors' d hd degree hClassSize palette
    hFull hPair hDifferent hEndpoints hNeighbors hNeighborCount hRequests hAdjacent threshold hThreshold

end Graph

end Padding

end MolloyReed.RandomClassColors
