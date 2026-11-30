import RepeatedColorPaddedSlots
import InitialRejects
import DenseColorClasses
import StronglyNonadjacent

/-! The clean witnesses for repeated colors in an actual neighborhood,
and their survival under the initial reject removal. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

section Neighborhood

variable {J V : Type*} {A : J → Type*}

/-- Two classes are adjacent if there is an edge between their vertices. -/
def ClassAdjacent (G : SimpleGraph V) (vertices : Sigma A → Finset V) (p q : Sigma A) : Prop :=
  ∃ u ∈ vertices p, ∃ v ∈ vertices q, G.Adj u v

theorem ClassAdjacent.symm {G : SimpleGraph V} {vertices : Sigma A → Finset V} {p q : Sigma A}
    (h : ClassAdjacent G vertices p q) : ClassAdjacent G vertices q p := by
  obtain ⟨u, hu, v, hv, hAdj⟩ := h
  exact ⟨v, hv, u, hu, hAdj.symm⟩

/-- Ordered pairs of strongly nonadjacent neighborhood classes in
different groups can serve as witnesses to a repeated color. -/
noncomputable def stronglyNonadjacentNeighborhoodPairs (G : SimpleGraph V) (vertices : Sigma A → Finset V)
    (neighbors : Finset (Sigma A)) : Finset (Sigma A × Sigma A) :=
  open Classical in
  (neighbors ×ˢ neighbors).filter fun p => p.1.1 ≠ p.2.1 ∧ ¬ ClassAdjacent G vertices p.1 p.2

theorem mem_stronglyNonadjacentNeighborhoodPairs {G : SimpleGraph V} {vertices : Sigma A → Finset V}
    {neighbors : Finset (Sigma A)} {p : Sigma A × Sigma A} :
    p ∈ stronglyNonadjacentNeighborhoodPairs G vertices neighbors ↔
      p.1 ∈ neighbors ∧ p.2 ∈ neighbors ∧ p.1.1 ≠ p.2.1 ∧ ¬ ClassAdjacent G vertices p.1 p.2 := by
  simp only [stronglyNonadjacentNeighborhoodPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The common colors of the two endpoint palettes, restricted to the
colors that are counted in the neighborhood. -/
def sharedPairColors {C : J → Type*} {P : Type*} [DecidableEq P] [∀ j, Fintype (C j)]
    (color : ∀ j, C j ↪ P) (U : Finset P) (p : Sigma A × Sigma A) : Finset P :=
  U ∩ (Finset.univ.map (color p.1.1) ∩ Finset.univ.map (color p.2.1))

@[simp] theorem mem_sharedPairColors {C : J → Type*} {P : Type*} [DecidableEq P] [∀ j, Fintype (C j)]
    {color : ∀ j, C j ↪ P} {U : Finset P} {p : Sigma A × Sigma A} {a : P} :
    a ∈ sharedPairColors color U p ↔ a ∈ U ∧
      (∃ c : C p.1.1, color p.1.1 c = a) ∧ ∃ c : C p.2.1, color p.2.1 c = a := by
  simp [sharedPairColors]

/-- Two palettes drawn from the same ambient palette share at least the
sum of their sizes minus the ambient size. -/
theorem card_sharedPairColors_ge {C : J → Type*} {P : Type*} [DecidableEq P] [∀ j, Fintype (C j)]
    (color : ∀ j, C j ↪ P) (U : Finset P) (p : Sigma A × Sigma A)
    (inPalette : ∀ j c, color j c ∈ U) :
    Fintype.card (C p.1.1) + Fintype.card (C p.2.1) ≤ U.card + (sharedPairColors color U p).card := by
  let left := Finset.univ.map (color p.1.1)
  let right := Finset.univ.map (color p.2.1)
  have hLeft : left ⊆ U := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp ha
    exact inPalette _ c
  have hRight : right ⊆ U := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp ha
    exact inPalette _ c
  have hCount := Finset.card_le_card (Finset.union_subset hLeft hRight)
  have hSum := Finset.card_union_add_card_inter left right
  have hInter : sharedPairColors color U p = left ∩ right :=
    Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans hLeft)
  have hL : left.card = Fintype.card (C p.1.1) := by simp [left]
  have hR : right.card = Fintype.card (C p.2.1) := by simp [right]
  rw [hInter, ← hL, ← hR]
  omega

/-- Passing from pairs of vertices to pairs of their classes loses at
most a factor of four when each class contains at most two vertices. -/
theorem card_vertexPairs_le_four_classPairs [DecidableEq V] [DecidableEq (Sigma A)]
    (G : SimpleGraph V) (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (cover : ∀ v, v ∈ vertices (classOf v)) (classSize : ∀ p, (vertices p).card ≤ 2)
    (N : Finset V) (vertexPairs : Finset (V × V))
    (endpoints : ∀ p ∈ vertexPairs, p.1 ∈ N ∧ p.2 ∈ N)
    (different : ∀ p ∈ vertexPairs, (classOf p.1).1 ≠ (classOf p.2).1)
    (strong : ∀ p ∈ vertexPairs, ¬ ClassAdjacent G vertices (classOf p.1) (classOf p.2)) :
    vertexPairs.card ≤ 4 * (stronglyNonadjacentNeighborhoodPairs G vertices (N.image classOf)).card := by
  classical
  let pairs := stronglyNonadjacentNeighborhoodPairs G vertices (N.image classOf)
  let toClasses (p : V × V) := (classOf p.1, classOf p.2)
  have hMap (p : V × V) (hp : p ∈ vertexPairs) : toClasses p ∈ pairs := by
    obtain ⟨hu, hv⟩ := endpoints p hp
    exact mem_stronglyNonadjacentNeighborhoodPairs.mpr ⟨Finset.mem_image_of_mem _ hu,
      Finset.mem_image_of_mem _ hv, different p hp, strong p hp⟩
  have hFiber (p : Sigma A × Sigma A) : (vertexPairs.filter fun q => toClasses q = p).card ≤ 4 := by
    have hSub : vertexPairs.filter (fun q => toClasses q = p) ⊆ vertices p.1 ×ˢ vertices p.2 := by
      intro q hq
      have he := (Finset.mem_filter.mp hq).2
      exact Finset.mem_product.mpr ⟨congrArg Prod.fst he ▸ cover q.1, congrArg Prod.snd he ▸ cover q.2⟩
    apply (Finset.card_le_card hSub).trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul (classSize p.1) (classSize p.2)
  calc
    _ = ∑ p ∈ pairs, (vertexPairs.filter fun q => toClasses q = p).card := Finset.card_eq_sum_card_fiberwise hMap
    _ ≤ ∑ _ ∈ pairs, 4 := Finset.sum_le_sum fun p _ => hFiber p
    _ = _ := by simp [pairs, Nat.mul_comm]

/-- A dense cluster with many external neighbors supplies enough
eligible class pairs for the initial repeated-color estimate. -/
theorem card_stronglyNonadjacentNeighborhoodPairs_of_dense_cluster
    [Fintype V] [DecidableEq V] [DecidableEq (Sigma A)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w u, u ∈ vertices w → classOf u = w) (cover : ∀ u, u ∈ vertices (classOf u))
    (classSize : ∀ w, (vertices w).card ≤ 2)
    (d : ℕ) {center v : V} {S : Finset V} (hCenter : IsDenseCenter G d 2000000 center)
    (hCluster : DenseCluster G d center S) (hv : v ∈ S)
    (hExternal : d ≤ 10000 * (G.neighborFinset v \ S).card)
    (groupTogether : ∀ u w, (classOf u).1 = (classOf w).1 → (u ∈ S ↔ w ∈ S)) :
    d ^ 2 ≤ 80000 * (stronglyNonadjacentNeighborhoodPairs G vertices
      ((G.neighborFinset v).image classOf)).card := by
  classical
  let N := G.neighborFinset v
  let colorClass := vertices ∘ classOf
  let pairs := ((N ∩ S) ×ˢ (N \ S)).filter fun p => StronglyNonadjacent G colorClass p.1 p.2
  have hTogether (u w : V) (hu : u ∈ colorClass w) : u ∈ S ↔ w ∈ S :=
    groupTogether u w (congrArg Sigma.fst (belongs (classOf w) u hu))
  have hInside (w : V) (hw : w ∈ N ∩ S) : colorClass w ⊆ S := by
    intro u hu
    exact (hTogether u w hu).mpr (Finset.mem_inter.mp hw).2
  have hOutside (w : V) (hw : w ∈ N \ S) : colorClass w ⊆ Sᶜ := by
    intro u hu
    exact Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp hw).2 ((hTogether u w hu).mp h))
  have hSymm {u w : V} (hu : u ∈ colorClass w) : w ∈ colorClass u := by
    change w ∈ vertices (classOf u)
    rw [belongs (classOf w) u hu]
    exact cover w
  have hVertex : d ^ 2 ≤ 20000 * pairs.card :=
    stronglyNonadjacent_denseCluster_card G colorClass d hCenter hCluster hv hExternal hInside hOutside
      hSymm (fun w => classSize (classOf w))
  have hClass := card_vertexPairs_le_four_classPairs G vertices classOf cover classSize N pairs
    (by
      intro p hp
      obtain ⟨hpLeft, hpRight⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact ⟨(Finset.mem_inter.mp hpLeft).1, (Finset.mem_sdiff.mp hpRight).1⟩)
    (by
      intro p hp he
      obtain ⟨hpLeft, hpRight⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact (Finset.mem_sdiff.mp hpRight).2 ((groupTogether _ _ he).mp (Finset.mem_inter.mp hpLeft).2))
    (by
      intro p hp ⟨u, hu, w, hw, he⟩
      exact (Finset.mem_filter.mp hp).2 u hu w hw he)
  exact hVertex.trans (by
    simpa only [← Nat.mul_assoc, show (20000 : ℕ) * 4 = 80000 by decide] using
      Nat.mul_le_mul_left 20000 hClass)

/-- The Phase 1 neighborhoods that need repeated colors have a common
quadratic lower bound on the number of eligible class pairs. -/
theorem card_stronglyNonadjacentNeighborhoodPairs_of_sparse_or_external
    [Fintype V] [DecidableEq V] [DecidableEq (Sigma A)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w u, u ∈ vertices w → classOf u = w) (cover : ∀ u, u ∈ vertices (classOf u))
    (classSize : ∀ w, (vertices w).card ≤ 2)
    (block : J → Finset V) (dense : J → Prop)
    (block_mem : ∀ j u, u ∈ block j ↔ (classOf u).1 = j)
    (sparseSingle : ∀ w, ¬dense (classOf w).1 → ∀ u, (classOf u).1 = (classOf w).1 → u = w)
    (d : ℕ) (large : 4000000 ≤ d) (reg : G.IsRegularOfDegree d)
    (clusterData : ∀ j, dense j → ∃ center, IsDenseCenter G d 2000000 center ∧
      DenseCluster G d center (block j))
    (denseCovered : ∀ w, IsDenseCenter G d 2000000 w → dense (classOf w).1)
    (classBudget : ∀ w, dense (classOf w).1 →
      3 * (((vertices (classOf w)).biUnion (fun u => G.neighborFinset u)) \ block (classOf w).1).card ≤ d)
    (x : V) (eligible : ¬dense (classOf x).1 ∨ d ≤ 10000 * outsideDegree G (block (classOf x).1) x) :
    d ^ 2 ≤ 144000000 * (stronglyNonadjacentNeighborhoodPairs G vertices
      ((G.neighborFinset x).image classOf)).card := by
  classical
  let N := G.neighborFinset x
  let groupOf (w : V) := (classOf w).1
  by_cases hDense : dense (groupOf x)
  · obtain ⟨center, hCenter, hCluster⟩ := clusterData _ hDense
    have hx : x ∈ block (groupOf x) := (block_mem _ _).mpr rfl
    have hOut : d ≤ 10000 * (N \ block (groupOf x)).card :=
      eligible.resolve_left (not_not_intro hDense)
    have hGroup (u w : V) (he : groupOf u = groupOf w) :
        u ∈ block (groupOf x) ↔ w ∈ block (groupOf x) := by
      rw [block_mem, block_mem]
      change groupOf u = groupOf x ↔ groupOf w = groupOf x
      rw [he]
    have hPairs := card_stronglyNonadjacentNeighborhoodPairs_of_dense_cluster G vertices classOf
      belongs cover classSize d hCenter hCluster hx hOut hGroup
    omega
  · let colorClass := vertices ∘ classOf
    let pairs := (N ×ˢ N).filter fun p =>
      groupOf p.1 ≠ groupOf p.2 ∧ StronglyNonadjacent G colorClass p.1 p.2
    have hGroup (w u : V) (hu : u ∈ colorClass w) : groupOf u = groupOf w :=
      congrArg Sigma.fst (belongs _ _ hu)
    have hSymm {u w : V} (hu : u ∈ colorClass w) : w ∈ colorClass u := by
      change w ∈ vertices (classOf u)
      rw [belongs (classOf w) u hu]
      exact cover w
    have hCut (j : J) (hj : dense j) : 2000000 * cutSize G (block j) ≤ 9 * d ^ 2 := by
      obtain ⟨center, hCenter, hCluster⟩ := clusterData j hj
      unfold IsDenseCenter at hCenter
      have hClusterCut := hCluster.cut_le
      omega
    have hOutside (j : J) (hj : dense j) : d ≤ 4 * (N \ block j).card := by
      obtain ⟨_, _, hCluster⟩ := clusterData j hj
      have hx : x ∉ block j := by
        intro h
        have he : groupOf x = j := (block_mem _ _).mp h
        exact hDense (he.symm ▸ hj)
      have hInside := hCluster.outside x hx
      have hTotal := insideDegree_add_outsideDegree G (block j) x
      rw [reg.degree_eq] at hTotal
      change d ≤ 4 * outsideDegree G (block j) x
      omega
    have hSparse : ¬ IsDenseCenter G d 2000000 x := fun h => hDense (denseCovered x h)
    have hVertex : d ^ 2 ≤ 36000000 * pairs.card :=
      stronglyNonadjacent_sparse_neighborhood_card G groupOf colorClass block dense block_mem hGroup
        hSymm (fun w => classSize (classOf w)) sparseSingle d large reg x hSparse hCut hOutside classBudget
    have hClass := card_vertexPairs_le_four_classPairs G vertices classOf cover classSize N pairs
      (fun _ hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
      (by
        intro p hp ⟨u, hu, w, hw, he⟩
        exact (Finset.mem_filter.mp hp).2.2 u hu w hw he)
    change d ^ 2 ≤ 144000000 * (stronglyNonadjacentNeighborhoodPairs G vertices (N.image classOf)).card
    omega

variable [DecidableEq J] [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- The slots in a neighborhood, listed once per class within each group. -/
noncomputable def neighborhoodSlots (neighbors : Finset (Sigma A)) (j : J) : List (A j) :=
  (priorInGroup neighbors j).toList

@[simp] theorem mem_neighborhoodSlots {neighbors : Finset (Sigma A)} {j : J} {w : A j} :
    w ∈ neighborhoodSlots neighbors j ↔ Sigma.mk j w ∈ neighbors := by
  simp [neighborhoodSlots]

theorem sum_length_neighborhoodSlots [Fintype J] (neighbors : Finset (Sigma A)) :
    (∑ j, (neighborhoodSlots neighbors j).length) = neighbors.card := by
  have h : (Finset.univ : Finset (Sigma A)).filter (fun p => p.2 ∈ neighborhoodSlots neighbors p.1) = neighbors := by
    ext p
    obtain ⟨j, w⟩ := p
    simp
  have hCard := card_neighborhoodSlots (neighborhoodSlots neighbors)
  rw [h] at hCard
  simpa only [neighborhoodSlots, Finset.toList_toFinset, Finset.length_toList] using hCard.symm

/-- Block all other neighborhood slots and every class that could create
a same-color conflict with an endpoint of the pair. -/
noncomputable def neighborhoodBlocked (G : SimpleGraph V) (vertices : Sigma A → Finset V)
    (neighbors : Finset (Sigma A)) (p : Sigma A × Sigma A) (j : J) : Finset (A j) :=
  open Classical in
  Finset.univ.filter fun w => Sigma.mk j w ∈ neighbors ∨
    ClassAdjacent G vertices ⟨j, w⟩ p.1 ∨ ClassAdjacent G vertices ⟨j, w⟩ p.2

@[simp] theorem mem_neighborhoodBlocked {G : SimpleGraph V} {vertices : Sigma A → Finset V}
    {neighbors : Finset (Sigma A)} {p : Sigma A × Sigma A} {j : J} {w : A j} :
    w ∈ neighborhoodBlocked G vertices neighbors p j ↔ Sigma.mk j w ∈ neighbors ∨
      ClassAdjacent G vertices ⟨j, w⟩ p.1 ∨ ClassAdjacent G vertices ⟨j, w⟩ p.2 := by
  simp [neighborhoodBlocked]

/-- Only retained classes can prevent a repeated color from appearing. -/
noncomputable def activeNeighborhoodBlocked (G : SimpleGraph V) (vertices : Sigma A → Finset V)
    (neighbors : Finset (Sigma A)) (kept : ∀ j, Finset (A j))
    (p : Sigma A × Sigma A) (j : J) : Finset (A j) :=
  neighborhoodBlocked G vertices neighbors p j ∩ kept j

@[simp] theorem mem_activeNeighborhoodBlocked {G : SimpleGraph V} {vertices : Sigma A → Finset V}
    {neighbors : Finset (Sigma A)} {kept : ∀ j, Finset (A j)} {p : Sigma A × Sigma A} {j : J} {w : A j} :
    w ∈ activeNeighborhoodBlocked G vertices neighbors kept p j ↔
      w ∈ neighborhoodBlocked G vertices neighbors p j ∧ w ∈ kept j := Finset.mem_inter

end Neighborhood

section BlockerCounts

variable {J V : Type*} {A : J → Type*} [DecidableEq J] [DecidableEq V]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
variable (G : SimpleGraph V) [G.LocallyFinite]

/-- Vertices witnessing all the canonical blockers for a pair. -/
def blockerVertices (vertices : Sigma A → Finset V) (N : Finset V) (p : Sigma A × Sigma A) : Finset V :=
  N ∪ ((vertices p.1).biUnion fun v => G.neighborFinset v) ∪ ((vertices p.2).biUnion fun v => G.neighborFinset v)

private theorem exists_blockerVertex (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ q v, v ∈ vertices q → classOf v = q)
    (N : Finset V) (p : Sigma A × Sigma A) {j : J} {w : A j}
    (hw : w ∈ neighborhoodBlocked G vertices (N.image classOf) p j) :
    ∃ v ∈ blockerVertices G vertices N p, classOf v = ⟨j, w⟩ := by
  rcases mem_neighborhoodBlocked.mp hw with h | h | h
  · obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h
    exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_left _ hv), he⟩
  · obtain ⟨v, hv, u, hu, hAdj⟩ := h
    have hNear : v ∈ (vertices p.1).biUnion (fun z => G.neighborFinset z) :=
      Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr hAdj.symm⟩
    exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ hNear), belongs _ v hv⟩
  · obtain ⟨v, hv, u, hu, hAdj⟩ := h
    exact ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_neighborFinset u v).mpr hAdj.symm⟩),
      belongs _ v hv⟩

/-- Within one group, each blocked slot accounts for at least one
distinct vertex in the blocker set. -/
theorem card_neighborhoodBlocked_le_group (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ q v, v ∈ vertices q → classOf v = q)
    (N : Finset V) (p : Sigma A × Sigma A) (j : J) :
    (neighborhoodBlocked G vertices (N.image classOf) p j).card ≤
      ((blockerVertices G vertices N p).filter fun v => (classOf v).1 = j).card := by
  let e : A j ↪ Sigma A := ⟨Sigma.mk j, sigma_mk_injective⟩
  let candidates := (blockerVertices G vertices N p).filter fun v => (classOf v).1 = j
  have hSub : (neighborhoodBlocked G vertices (N.image classOf) p j).map e ⊆ candidates.image classOf := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨v, hv, he⟩ := exists_blockerVertex G vertices classOf belongs N p hw
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, congrArg Sigma.fst he⟩, he⟩
  rw [← Finset.card_map e]
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

variable [Fintype J]

/-- The total blocker count is at most the neighborhood size plus the
degrees of the at most four vertices in the two endpoint classes. -/
theorem sum_card_neighborhoodBlocked_le (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ q v, v ∈ vertices q → classOf v = q)
    (N : Finset V) (p : Sigma A × Sigma A) (d : ℕ)
    (degree : ∀ v, G.degree v ≤ d) (neighborCount : N.card ≤ d)
    (leftSize : (vertices p.1).card ≤ 2) (rightSize : (vertices p.2).card ≤ 2) :
    (∑ j, (neighborhoodBlocked G vertices (N.image classOf) p j).card) ≤ 5 * d := by
  let pool := blockerVertices G vertices N p
  have hBound (M : Finset V) (hM : M.card ≤ 2) : (M.biUnion fun z => G.neighborFinset z).card ≤ 2 * d := calc
    _ ≤ ∑ z ∈ M, (G.neighborFinset z).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ M, d := Finset.sum_le_sum fun z _ => degree z
    _ = M.card * d := by simp
    _ ≤ _ := Nat.mul_le_mul_right d hM
  have hPool : pool.card ≤ 5 * d := by
    have hLeft := hBound (vertices p.1) leftSize
    have hRight := hBound (vertices p.2) rightSize
    have hUnion := Finset.card_union_le N ((vertices p.1).biUnion fun z => G.neighborFinset z)
    have hUnion' := Finset.card_union_le (N ∪ (vertices p.1).biUnion (fun z => G.neighborFinset z))
      ((vertices p.2).biUnion fun z => G.neighborFinset z)
    dsimp only [pool, blockerVertices]
    omega
  calc
    _ ≤ ∑ j, (pool.filter fun v => (classOf v).1 = j).card :=
      Finset.sum_le_sum fun j _ => card_neighborhoodBlocked_le_group G vertices classOf belongs N p j
    _ = pool.card := (Finset.card_eq_sum_card_fiberwise
      (f := fun v => (classOf v).1) (fun _ _ => Finset.mem_univ _)).symm
    _ ≤ _ := hPool

/-- Palettes of size at least half the degree give a total blocking ratio
at most ten for every pair of classes of size at most two. -/
theorem sum_neighborhoodBlocked_ratio_le (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ q v, v ∈ vertices q → classOf v = q)
    (N : Finset V) (p : Sigma A × Sigma A) (d : ℕ) (hd : 0 < d)
    (degree : ∀ v, G.degree v ≤ d) (neighborCount : N.card ≤ d)
    (leftSize : (vertices p.1).card ≤ 2) (rightSize : (vertices p.2).card ≤ 2)
    (C : J → Type*) [∀ j, Fintype (C j)] (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ)) :
    (∑ j ∈ (Finset.univ.erase p.1.1).erase p.2.1,
      ((neighborhoodBlocked G vertices (N.image classOf) p j).card : ℝ) / (Fintype.card (C j) : ℝ)) ≤ 10 := by
  let groups := (Finset.univ.erase p.1.1).erase p.2.1
  let b (j : J) := ((neighborhoodBlocked G vertices (N.image classOf) p j).card : ℝ)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb (j : J) : 0 ≤ b j := by
    dsimp only [b]
    positivity
  have hAll : (∑ j, b j) ≤ 5 * (d : ℝ) := by
    dsimp only [b]
    exact_mod_cast sum_card_neighborhoodBlocked_le G vertices classOf belongs N p d degree neighborCount leftSize rightSize
  calc
    _ ≤ ∑ j ∈ groups, (2 / (d : ℝ)) * b j := by
      apply Finset.sum_le_sum
      intro j _
      apply (div_le_div_of_nonneg_left (hb j) (by positivity) (palette j)).trans_eq
      ring
    _ = (2 / (d : ℝ)) * (∑ j ∈ groups, b j) := by rw [Finset.mul_sum]
    _ ≤ (2 / (d : ℝ)) * (5 * d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hb j)).trans hAll
    _ = _ := by
      field_simp
      norm_num

end BlockerCounts

section GraphTail

variable {J V P : Type*} {A C : J → Type*} [Fintype J] [DecidableEq J] [DecidableEq V] [DecidableEq P]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
variable [∀ j, Nonempty (C j)] [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

omit [DecidableEq V] [∀ j, DecidableEq (C j)] in
/-- The expectation calculation for the same neighborhood blockers used
in the concentration and reject-removal arguments. -/
theorem integral_cleanRepeatedColors_neighborhood_ge
    (G : SimpleGraph V) (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (color : ∀ j, C j ↪ P) (N : Finset V) (pairs : Finset (Sigma A × Sigma A))
    (kept : ∀ j, Finset (A j)) (common : (Sigma A × Sigma A) → Finset P)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ N.image classOf ∧ p.2 ∈ N.image classOf)
    (activeEndpoints : ∀ p ∈ pairs, p.1.2 ∈ kept p.1.1 ∧ p.2.2 ∈ kept p.2.1)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (available : ∀ p ∈ pairs, ∀ a ∈ common p,
      (∃ ci : C p.1.1, color p.1.1 ci = a) ∧ ∃ cj : C p.2.1, color p.2.1 cj = a)
    (lower upper : ℕ) (hLower : ∀ p ∈ pairs, lower ≤ (common p).card)
    (hUpper : ∀ j, Fintype.card (C j) ≤ upper) (slack budget : ℝ) (hSlack : 0 < slack) (half : slack ≤ 1 / 2)
    (hcap : ∀ p ∈ pairs, ∀ j, j ≠ p.1.1 → j ≠ p.2.1 →
      ((activeNeighborhoodBlocked G vertices (N.image classOf) kept p j).card : ℝ) / (Fintype.card (C j) : ℝ) ≤ 1 - slack)
    (hbudget : ∀ p ∈ pairs, (∑ j ∈ (Finset.univ.erase p.1.1).erase p.2.1,
      ((activeNeighborhoodBlocked G vertices (N.image classOf) kept p j).card : ℝ) / (Fintype.card (C j) : ℝ)) ≤ budget) :
    (pairs.card : ℝ) * ((lower : ℝ) * (Real.exp (-((-2 * Real.log slack) * budget)) / (upper : ℝ) ^ 2)) / 2 ≤
      ∫ f, ((cleanRepeatedColors color pairs (activeNeighborhoodBlocked G vertices (N.image classOf) kept) common f).card : ℝ)
        ∂(uniformGroups A C) := by
  let active := (N.image classOf).filter fun p => p.2 ∈ kept p.1
  refine integral_cleanRepeatedColors_card_ge color active pairs
    (activeNeighborhoodBlocked G vertices (N.image classOf) kept) common ?_ different ?_
    available lower upper hLower hUpper slack budget hSlack half hcap hbudget
  · intro p hp
    obtain ⟨hLeft, hRight⟩ := inNeighbors p hp
    obtain ⟨hLeftKept, hRightKept⟩ := activeEndpoints p hp
    exact ⟨Finset.mem_filter.mpr ⟨hLeft, hLeftKept⟩, Finset.mem_filter.mpr ⟨hRight, hRightKept⟩⟩
  · intro _ _ w hw _ _
    obtain ⟨j, v⟩ := w
    obtain ⟨hNbr, hKept⟩ := Finset.mem_filter.mp hw
    exact mem_activeNeighborhoodBlocked.mpr ⟨mem_neighborhoodBlocked.mpr (Or.inl hNbr), hKept⟩

/-- The initial neighborhood statistic with its blockers and request list
constructed directly from the vertices and their classes. -/
theorem measureReal_cleanRepeatedColors_low_le_neighborhood
    (G : SimpleGraph V) [G.LocallyFinite] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w)
    (color : ∀ j, C j ↪ P) (N : Finset V) (pairs : Finset (Sigma A × Sigma A))
    (kept : ∀ j, Finset (A j)) (common : (Sigma A × Sigma A) → Finset P)
    (d : ℕ) (hd : 0 < d) (degree : ∀ v, G.degree v ≤ d) (neighborCount : N.card ≤ d)
    (classSize : ∀ w ∈ N.image classOf, (vertices w).card ≤ 2)
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (enough : ∀ j, Fintype.card (A j) ≤ Fintype.card (C j))
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ N.image classOf ∧ p.2 ∈ N.image classOf)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let blocked := activeNeighborhoodBlocked G vertices (N.image classOf) kept
    let score (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
    (uniformGroups A C).real {f | threshold ≤ (∫ x, score x ∂(uniformGroups A C)) - score f} ≤
      Real.exp (-(threshold ^ 2) / (131144 * (d : ℝ))) := by
  let neighbors := N.image classOf
  let slots := neighborhoodSlots neighbors
  have hCount : neighbors.card ≤ d := Finset.card_image_le.trans neighborCount
  dsimp only
  refine measureReal_cleanRepeatedColors_low_le_of_graph_of_card_le G vertices classOf belongs color pairs
    (activeNeighborhoodBlocked G vertices neighbors kept) common slots neighbors d hd degree classSize palette enough
    hasPair different ?_ inNeighbors hCount ?_ ?_ threshold hThreshold
  · intro p hp
    exact ⟨mem_neighborhoodSlots.mpr (inNeighbors p hp).1, mem_neighborhoodSlots.mpr (inNeighbors p hp).2⟩
  · rw [sum_length_neighborhoodSlots]
    exact hCount
  · intro p _ j w hw hBlocked
    exact (mem_neighborhoodBlocked.mp (mem_activeNeighborhoodBlocked.mp hBlocked).1).resolve_left
      (fun h => hw (mem_neighborhoodSlots.mpr h))

end GraphTail

section Witnesses

variable {J V P : Type*} {A C : J → Type*} [DecidableEq J]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

def assignedClassColor (color : ∀ j, C j ↪ P) (f : ∀ j, A j ↪ C j) (w : Sigma A) : P :=
  color w.1 (f w.1 w.2)

def initialClassPaint (kept : ∀ j, Finset (A j)) (color : ∀ j, C j ↪ P)
    (f : ∀ j, A j ↪ C j) (w : Sigma A) : Option P :=
  if w.2 ∈ kept w.1 then some (assignedClassColor color f w) else none

/-- A successful strongly nonadjacent pair has no same-color adjacency
at either endpoint. Thus both endpoint classes are eligible to retain
their color as a true color. -/
theorem cleanPair_endpoints_conflictFree (G : SimpleGraph V) (vertices : Sigma A → Finset V)
    (neighbors : Finset (Sigma A)) (kept : ∀ j, Finset (A j)) (color : ∀ j, C j ↪ P) (p : Sigma A × Sigma A)
    (independent : ∀ q, ¬ ClassAdjacent G vertices q q) (strong : ¬ ClassAdjacent G vertices p.1 p.2)
    (f : ∀ j, A j ↪ C j) (a : P)
    (clean : f ∈ cleanPair color p.1.2 p.2.2 (activeNeighborhoodBlocked G vertices neighbors kept p) a) :
    (∀ q, q.2 ∈ kept q.1 → ClassAdjacent G vertices p.1 q → assignedClassColor color f q ≠ assignedClassColor color f p.1) ∧
    (∀ q, q.2 ∈ kept q.1 → ClassAdjacent G vertices p.2 q → assignedClassColor color f q ≠ assignedClassColor color f p.2) := by
  have hFirst : assignedClassColor color f p.1 = a := clean.1
  have hSecond : assignedClassColor color f p.2 = a := clean.2.1
  have onlyEndpoints (q : Sigma A) (hActive : q.2 ∈ kept q.1)
      (hAdj : ClassAdjacent G vertices q p.1 ∨ ClassAdjacent G vertices q p.2)
      (hue : assignedClassColor color f q = a) : q = p.1 ∨ q = p.2 := by
    apply cleanPair_unique_neighbor_sites color clean q _ hue
    intro _ _
    exact mem_activeNeighborhoodBlocked.mpr ⟨mem_neighborhoodBlocked.mpr (Or.inr hAdj), hActive⟩
  constructor
  · intro q hActive hAdj hHue
    rcases onlyEndpoints q hActive (Or.inl hAdj.symm) (hHue.trans hFirst) with h | h
    · exact independent p.1 (h ▸ hAdj)
    · exact strong (h ▸ hAdj)
  · intro q hActive hAdj hHue
    rcases onlyEndpoints q hActive (Or.inr hAdj.symm) (hHue.trans hSecond) with h | h
    · exact strong (h ▸ hAdj.symm)
    · exact independent p.2 (h ▸ hAdj)

variable [Fintype V] [DecidableEq V] [DecidableEq P]

/-- The colors certified to be true after pruning. Conflicts are checked
against the initial colors. The reject test also uses the initial colors,
which conservatively includes rejects before any conflict is erased. -/
noncomputable def truePaintAfterInitialPruning (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : Sigma A → Finset V) (classOf : V → Sigma A) (label : V → V → P)
    (kept : ∀ j, Finset (A j)) (color : ∀ j, C j ↪ P) (limit : ℕ) (f : ∀ j, A j ↪ C j) (w : Sigma A) : Option P := by
  classical
  exact if ∀ q, q.2 ∈ kept q.1 → ClassAdjacent G vertices w q → assignedClassColor color f q ≠ assignedClassColor color f w then
    InitialRejects.prunePaint (initialClassPaint kept color) (InitialRejects.graphRejectArcs G)
      (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) limit f w
  else none

/-- Every clean repeated color that escapes reject erasure still has two
distinct vertices carrying it as a true color. -/
theorem card_cleanRepeatedColors_sub_erased_le_trueRepeated (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertices : Sigma A → Finset V) (classOf : V → Sigma A) (label : V → V → P)
    (color : ∀ j, C j ↪ P) (N : Finset V) (U : Finset P) (pairs : Finset (Sigma A × Sigma A))
    (kept : ∀ j, Finset (A j)) (common : (Sigma A × Sigma A) → Finset P) (limit : ℕ) (f : ∀ j, A j ↪ C j)
    (independent : ∀ q, ¬ ClassAdjacent G vertices q q)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (strong : ∀ p ∈ pairs, ¬ ClassAdjacent G vertices p.1 p.2)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ N.image classOf ∧ p.2 ∈ N.image classOf)
    (activeEndpoints : ∀ p ∈ pairs, p.1.2 ∈ kept p.1.1 ∧ p.2.2 ∈ kept p.2.1)
    (inPalette : ∀ p ∈ pairs, common p ⊆ U) :
    let repeated := cleanRepeatedColors color pairs (activeNeighborhoodBlocked G vertices (N.image classOf) kept) common f
    let erased := InitialRejects.erasedColors (initialClassPaint kept color) (InitialRejects.graphRejectArcs G)
      (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) limit (N.image classOf) U f
    repeated.card - erased.card ≤ (InitialRejects.repeatedColorsIn
      (fun v => truePaintAfterInitialPruning G vertices classOf label kept color limit f (classOf v)) N U).card := by
  classical
  let Y := N.image classOf
  let block := activeNeighborhoodBlocked G vertices Y kept
  let repeated := cleanRepeatedColors color pairs block common f
  let erased := InitialRejects.erasedColors (initialClassPaint kept color) (InitialRejects.graphRejectArcs G)
    (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) limit Y U f
  let after := InitialRejects.repeatedColorsIn
    (fun v => truePaintAfterInitialPruning G vertices classOf label kept color limit f (classOf v)) N U
  have hSub : repeated \ erased ⊆ after := by
    intro a ha
    obtain ⟨haRepeated, haKept⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨p, hp, hCommon, hClean⟩ := (mem_cleanRepeatedColors color pairs block common f a).mp haRepeated
    have hPalette := inPalette p hp hCommon
    obtain ⟨hLeft, hRight⟩ := inNeighbors p hp
    obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp hLeft
    obtain ⟨v, hv, hcv⟩ := Finset.mem_image.mp hRight
    have hDistinct : u ≠ v := fun h => different p hp (congrArg Sigma.fst (hcu.symm.trans
      ((congrArg classOf h).trans hcv)))
    obtain ⟨hSafeLeft, hSafeRight⟩ := cleanPair_endpoints_conflictFree G vertices Y kept color p independent (strong p hp) f a hClean
    obtain ⟨hKeptLeft, hKeptRight⟩ := activeEndpoints p hp
    have survives (w : Sigma A) (hw : w ∈ Y) (hActive : w.2 ∈ kept w.1) (hue : assignedClassColor color f w = a)
        (safe : ∀ q, q.2 ∈ kept q.1 → ClassAdjacent G vertices w q → assignedClassColor color f q ≠ assignedClassColor color f w) :
        truePaintAfterInitialPruning G vertices classOf label kept color limit f w = some a := by
      have hPaint : initialClassPaint kept color f w = some a := by
        unfold initialClassPaint
        rw [if_pos hActive, hue]
      have hNot : w ∉ InitialRejects.prunedClasses (initialClassPaint kept color) (InitialRejects.graphRejectArcs G)
          (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) limit f := by
        intro h
        exact haKept (Finset.mem_filter.mpr ⟨hPalette, w, hw, h, hPaint⟩)
      unfold truePaintAfterInitialPruning
      rw [if_pos safe]
      unfold InitialRejects.prunePaint
      rw [if_neg hNot]
      exact hPaint
    change a ∈ U.filter _
    refine Finset.mem_filter.mpr ⟨hPalette, u, hu, v, hv, hDistinct, ?_, ?_⟩
    · change truePaintAfterInitialPruning G vertices classOf label kept color limit f (classOf u) = some a
      rw [hcu]
      exact survives p.1 hLeft hKeptLeft hClean.1 hSafeLeft
    · change truePaintAfterInitialPruning G vertices classOf label kept color limit f (classOf v) = some a
      rw [hcv]
      exact survives p.2 hRight hKeptRight hClean.2.1 hSafeRight
  change repeated.card - erased.card ≤ after.card
  have h := Finset.card_sdiff_add_card_inter repeated erased
  have hInter : (repeated ∩ erased).card ≤ erased.card := Finset.card_le_card Finset.inter_subset_right
  have hSurvive := Finset.card_le_card hSub
  omega

end Witnesses

section PruningTail

variable {J V P : Type*} {A C : J → Type*} [Fintype J] [∀ j, Fintype (C j)] [∀ j, DecidableEq (A j)]
variable [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

/-- Palettes of size at least half the degree give the prescription bound
needed for the initial reject-erasure estimate. -/
theorem prescriptionBound_initialClassPaint (kept : ∀ j, Finset (A j)) (color : ∀ j, C j ↪ P) (d : ℕ) (hd : 0 < d)
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ)) :
    InitialRejects.PrescriptionBound (uniformGroups A C) (initialClassPaint kept color) (6 / (d : ℝ)) := by
  let lower := (d + 1) / 2
  have hPos : 0 < lower := by dsimp only [lower]; omega
  have hLower (j : J) : lower ≤ Fintype.card (C j) := by
    have h : (d : ℝ) ≤ 2 * (Fintype.card (C j) : ℝ) := by linarith [palette j]
    have hn : d ≤ 2 * Fintype.card (C j) := by exact_mod_cast h
    dsimp only [lower]
    omega
  have hScale : (d : ℝ) / 2 ≤ (lower : ℝ) := by
    have h : d ≤ 2 * lower := by dsimp only [lower]; omega
    have hr : (d : ℝ) ≤ 2 * (lower : ℝ) := by exact_mod_cast h
    linarith
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hBase : InitialRejects.PrescriptionBound (uniformGroups A C) (initialClassPaint kept color) (3 / (lower : ℝ)) := by
    change InitialRejects.PrescriptionBound (uniformGroups A C)
      (fun (f : ∀ j, A j ↪ C j) (c : Sigma A) => if c.2 ∈ kept c.1 then some (color c.1 (f c.1 c.2)) else none)
      (3 / (lower : ℝ))
    simpa only [decide_eq_true_eq] using
      InitialRejects.prescriptionBound_uniformGroups color (fun _ c => decide (c.2 ∈ kept c.1)) lower hPos hLower
  apply hBase.mono (by positivity)
  calc
    _ ≤ 3 / ((d : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hScale
    _ = _ := by ring

variable [Fintype V] [DecidableEq V] [DecidableEq J] [DecidableEq P] [Inhabited P]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (C j)] [∀ j, Nonempty (C j)]

set_option maxHeartbeats 1000000 in
/-- The probability of too few certified true repeated colors after
Phase 1 reject removal is bounded by the initial concentration tail
and the probability of erasing many distinct colors. -/
theorem measureReal_few_trueRepeated_after_initial_pruning_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w) (cover : ∀ v, v ∈ vertices (classOf v))
    (classSize : ∀ w, (vertices w).card ≤ 2) (independent : ∀ w, ¬ ClassAdjacent G vertices w w)
    (label : V → V → P)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (color : ∀ j, C j ↪ P) (N : Finset V) (U : Finset P) (pairs : Finset (Sigma A × Sigma A))
    (kept : ∀ j, Finset (A j)) (common : (Sigma A × Sigma A) → Finset P)
    (d F n t : ℕ) (hd : 0 < d) (hF : 0 < F) (degree : ∀ v, G.degree v ≤ d) (neighborCount : N.card ≤ d)
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (enough : ∀ j, Fintype.card (A j) ≤ Fintype.card (C j))
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (strong : ∀ p ∈ pairs, ¬ ClassAdjacent G vertices p.1 p.2)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ N.image classOf ∧ p.2 ∈ N.image classOf)
    (activeEndpoints : ∀ p ∈ pairs, p.1.2 ∈ kept p.1.1 ∧ p.2.2 ∈ kept p.2.1)
    (inPalette : ∀ p ∈ pairs, common p ⊆ U) (paletteCount : U.card ≤ 2 * d) (fraction : U.card ≤ F * n)
    (available : ∀ p ∈ pairs, ∀ a ∈ common p,
      (∃ ci : C p.1.1, color p.1.1 ci = a) ∧ ∃ cj : C p.2.1, color p.2.1 cj = a)
    (lower upper : ℕ) (hLower : ∀ p ∈ pairs, lower ≤ (common p).card)
    (hUpper : ∀ j, Fintype.card (C j) ≤ upper)
    (slack : ℝ) (hSlack : 0 < slack) (half : slack ≤ 1 / 2)
    (keptSize : ∀ j, ((kept j).card : ℝ) ≤ (1 - slack) * (Fintype.card (C j) : ℝ))
    (targetBound : 2 * (t : ℝ) ≤
      (pairs.card : ℝ) * ((lower : ℝ) * (Real.exp (20 * Real.log slack) / (upper : ℝ) ^ 2)) / 2) :
    let limit := 2 * (101 + F) * (20000 * F ^ 2)
    (uniformGroups A C).real {f | (InitialRejects.repeatedColorsIn
      (fun v => truePaintAfterInitialPruning G vertices classOf label kept color limit f (classOf v)) N U).card < t - n} ≤
      Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n := by
  let law := uniformGroups A C
  let Y := N.image classOf
  let limit := 2 * (101 + F) * (20000 * F ^ 2)
  let before (f : ∀ j, A j ↪ C j) := cleanRepeatedColors color pairs (activeNeighborhoodBlocked G vertices Y kept) common f
  let mean := ∫ f, ((before f).card : ℝ) ∂law
  let erased (f : ∀ j, A j ↪ C j) := InitialRejects.erasedColors (initialClassPaint kept color)
    (InitialRejects.graphRejectArcs G) (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) limit Y U f
  let after (f : ∀ j, A j ↪ C j) := InitialRejects.repeatedColorsIn
    (fun v => truePaintAfterInitialPruning G vertices classOf label kept color limit f (classOf v)) N U
  have hCap : ∀ p ∈ pairs, ∀ j, j ≠ p.1.1 → j ≠ p.2.1 →
      ((activeNeighborhoodBlocked G vertices Y kept p j).card : ℝ) / (Fintype.card (C j) : ℝ) ≤ 1 - slack := by
    intro p _ j _ _
    apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (C j) : ℝ))).mpr
    have h : ((activeNeighborhoodBlocked G vertices Y kept p j).card : ℝ) ≤ (kept j).card := by
      exact_mod_cast Finset.card_le_card (s := activeNeighborhoodBlocked G vertices Y kept p j) Finset.inter_subset_right
    exact h.trans (keptSize j)
  have hBudget : ∀ p ∈ pairs, (∑ j ∈ (Finset.univ.erase p.1.1).erase p.2.1,
      ((activeNeighborhoodBlocked G vertices Y kept p j).card : ℝ) / (Fintype.card (C j) : ℝ)) ≤ 10 := by
    intro p _
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans
      (sum_neighborhoodBlocked_ratio_le G vertices classOf belongs N p d hd degree neighborCount
        (classSize p.1) (classSize p.2) C palette)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (s := activeNeighborhoodBlocked G vertices Y kept p j) Finset.inter_subset_left
  have hMean := integral_cleanRepeatedColors_neighborhood_ge G vertices classOf color N pairs kept common
    inNeighbors activeEndpoints different available lower upper hLower hUpper slack 10 hSlack half hCap hBudget
  have hMeanBound : 2 * (t : ℝ) ≤ mean := targetBound.trans (by
    simpa only [show -((-2 * Real.log slack) * 10) = 20 * Real.log slack by ring] using hMean)
  have hInitial : law.real {f | (t : ℝ) ≤ mean - (before f).card} ≤
      Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) :=
    measureReal_cleanRepeatedColors_low_le_neighborhood G vertices classOf belongs color N pairs kept common d hd degree
      neighborCount (fun w _ => classSize w) palette enough hasPair different inNeighbors t (by positivity)
  have hFiber (q : Sigma A) : ((Finset.univ : Finset V).filter fun v => classOf v = q).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans (classSize q)
    intro v hv
    exact (Finset.mem_filter.mp hv).2 ▸ cover v
  have hErased : law.real {f | n ≤ (erased f).card} ≤ 2 * (3 / 4 : ℝ) ^ n :=
    InitialRejects.measureReal_graph_many_colors_erased_le G law (initialClassPaint kept color) classOf label
      hFiber proper symmetric Y U d F n hd hF degree (Finset.card_image_le.trans neighborCount)
      paletteCount fraction (prescriptionBound_initialClassPaint kept color d hd palette)
  have hSub : {f | (after f).card < t - n} ⊆
      {f | (t : ℝ) ≤ mean - (before f).card} ∪ {f | n ≤ (erased f).card} := by
    intro f hf
    by_cases hBefore : (before f).card < t
    · left
      change (t : ℝ) ≤ mean - (before f).card
      have hr : ((before f).card : ℝ) < t := by exact_mod_cast hBefore
      linarith [hMeanBound]
    by_cases hErase : n ≤ (erased f).card
    · exact Or.inr hErase
    have hKeep : (before f).card - (erased f).card ≤ (after f).card :=
      card_cleanRepeatedColors_sub_erased_le_trueRepeated G vertices classOf label color N U pairs kept common limit f
        independent different strong inNeighbors activeEndpoints inPalette
    change (after f).card < t - n at hf
    omega
  exact ((measureReal_mono hSub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add hInitial hErased)

end PruningTail

section SelectionBounds

/-- Omitting `⌊d / 5000⌋` classes leaves `1 / 10000` of the full allowed
palette unused, uniformly over the actual choice of omitted classes. -/
theorem card_retainedClasses_le_of_omitting {S : Type*} [Fintype S] [DecidableEq S]
    (d paletteSize : ℕ) (large : 10000 ≤ d) (fits : Fintype.card S ≤ paletteSize)
    (paletteUpper : paletteSize ≤ d + 1) (omitted : Finset S) (count : omitted.card = d / 5000) :
    (((Finset.univ : Finset S) \ omitted).card : ℝ) ≤ (1 - 1 / 10000 : ℝ) * paletteSize := by
  have hCard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ omitted)
  rw [Finset.card_univ] at hCard
  have hCount : (paletteSize : ℝ) / 10000 ≤ (omitted.card : ℝ) := by
    have h : paletteSize ≤ 10000 * omitted.card := by omega
    have hr : (paletteSize : ℝ) ≤ 10000 * (omitted.card : ℝ) := by exact_mod_cast h
    linarith
  have hCardReal : (((Finset.univ : Finset S) \ omitted).card : ℝ) + (omitted.card : ℝ) = Fintype.card S := by
    exact_mod_cast hCard
  have hFits : (Fintype.card S : ℝ) ≤ paletteSize := by exact_mod_cast fits
  linarith

/-- A singleton group with at least two allowed colors has the same
unused fraction even when its only class is retained. -/
theorem card_singletonGroup_retained_le {S : Type*} [Fintype S]
    (isSingleton : Fintype.card S ≤ 1) (paletteSize : ℕ) (paletteLower : 2 ≤ paletteSize) (kept : Finset S) :
    (kept.card : ℝ) ≤ (1 - 1 / 10000 : ℝ) * paletteSize := by
  have hKept : (kept.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_univ kept).trans isSingleton
  have hLower : (2 : ℝ) ≤ paletteSize := by exact_mod_cast paletteLower
  linarith

/-- The Phase 1 selection size is available for the dense-cluster
matching, and every such choice has the required palette slack. -/
theorem denseMatching_initialSelection_bounds {V : Type*} [DecidableEq V]
    (d : ℕ) (large : 10000 ≤ d) (S : Finset V) (M : Finset (V × V))
    (classLower : d - (d / 250000 + d / 100000) ≤ (matchingClasses S M).card)
    (forbidden : Finset (Fin (d + 1))) (fits : (matchingClasses S M).card + forbidden.card ≤ d + 1) :
    let classes := ↥(matchingClasses S M)
    let available := (Finset.univ : Finset (Fin (d + 1))) \ forbidden
    (d - (d / 250000 + d / 100000) ≤ available.card) ∧
    (∃ omitted : Finset classes, omitted.card = d / 5000) ∧
    ∀ omitted : Finset classes, omitted.card = d / 5000 →
      (((Finset.univ : Finset classes) \ omitted).card : ℝ) ≤ (1 - 1 / 10000 : ℝ) * available.card := by
  let classes := ↥(matchingClasses S M)
  let available := (Finset.univ : Finset (Fin (d + 1))) \ forbidden
  have hAvail : available.card + forbidden.card = d + 1 := by
    simpa only [available, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forbidden)
  have hFits : Fintype.card classes ≤ available.card := by
    simp only [classes, Fintype.card_coe]
    omega
  have hOmit : d / 5000 ≤ (Finset.univ : Finset classes).card := by
    simp only [Finset.card_univ, classes, Fintype.card_coe]
    omega
  obtain ⟨omitted, _, hOmitted⟩ := Finset.exists_subset_card_eq hOmit
  refine ⟨?_, ⟨omitted, hOmitted⟩, ?_⟩
  · change d - (d / 250000 + d / 100000) ≤ available.card
    exact classLower.trans (by simpa only [classes, Fintype.card_coe] using hFits)
  · intro omitted count
    exact card_retainedClasses_le_of_omitting d available.card large hFits (by omega) omitted count

/-- Palettes at least as large as the dense-cluster matching classes
share at least half the degree in colors. -/
theorem card_sharedPairColors_half_degree {J : Type*} {A C : J → Type*} [∀ j, Fintype (C j)]
    (d : ℕ) (large : 10000 ≤ d) (color : ∀ j, C j ↪ Fin (d + 1))
    (lower : ∀ j, d - (d / 250000 + d / 100000) ≤ Fintype.card (C j))
    (p : Sigma A × Sigma A) : d / 2 ≤ (sharedPairColors color Finset.univ p).card := by
  have h := card_sharedPairColors_ge color Finset.univ p (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hLeft := lower p.1.1
  have hRight := lower p.2.1
  omega

end SelectionBounds

end MolloyReed.RandomClassColors
