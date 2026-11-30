import InitialPhaseRepeatedColors
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The class and group indices for Phase 1 are realized by disjoint
dense clusters together with one group for each remaining vertex. -/

namespace MolloyReed.RandomClassColors

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The matching and quantitative bounds attached to a dense group. -/
structure InitialDenseGroup (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (block : Finset V) where
  center : V
  matching : Finset (V × V)
  denseCenter : IsDenseCenter G d 2000000 center
  cluster : DenseCluster G d center block
  isMatching : IsComplementMatching G block matching
  cap : matching.card ≤ d / 100000
  classLower : d - (d / 250000 + d / 100000) ≤ (matchingClasses block matching).card
  classUpper : (matchingClasses block matching).card ≤ d + 1
  cappedOrMaximum : matching.card = d / 100000 ∨
    ∀ M : Finset (V × V), IsComplementMatching G block M → M.card ≤ matching.card
  lightEndpoint : ∀ p ∈ matching, 250 * outsideDegree G block p.1 < d ∨ 250 * outsideDegree G block p.2 < d

/-- A partition into groups and independent classes, with the
distinguished cluster data available for the dense groups. -/
structure InitialClassPartition (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) where
  Group : Type u
  groupFintype : Fintype Group
  groupDecidableEq : DecidableEq Group
  block : Group → Finset V
  classes : Group → Finset (Finset V)
  dense : Group → Prop
  classOf : V → Sigma (fun j => ↥(classes j))
  belongs : ∀ q : Sigma (fun j => ↥(classes j)), ∀ v ∈ q.2.val, classOf v = q
  cover : ∀ v, v ∈ (classOf v).2.val
  memBlock : ∀ j v, v ∈ block j ↔ (classOf v).1 = j
  denseCovered : ∀ v, IsDenseCenter G d 2000000 v → dense (classOf v).1
  denseData : ∀ j, dense j →
    ∃ data : InitialDenseGroup G d (block j), classes j = matchingClasses (block j) data.matching
  sparseData : ∀ j, ¬dense j → ∃ v, block j = {v} ∧ classes j = {{v}}

namespace InitialClassPartition

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

abbrev Slot (P : InitialClassPartition G d) (j : P.Group) := ↥(P.classes j)

def vertices (P : InitialClassPartition G d) (q : Sigma P.Slot) : Finset V := q.2.val

/-- The partition comes from choosing dense clusters and their
complement matchings. Every vertex outside those clusters forms its own
group and class. -/
theorem exists_of_regular (d : ℕ) (hd : 0 < d) (reg : G.IsRegularOfDegree d) :
    Nonempty (InitialClassPartition G d) := by
  classical
  obtain ⟨centers, cluster, hClusters, hDisjoint, hDenseCovered⟩ :=
    exists_dense_partition G d 2000000 hd (by decide) reg
  have hMatch (j : ↥centers) : Nonempty (InitialDenseGroup G d (cluster j.val)) := by
    obtain ⟨hCenter, hCluster⟩ := hClusters j.val j.property
    obtain ⟨M, hM, cap, lower, upper, maximal, light⟩ :=
      exists_denseCluster_class_matching_with_small_external_degree G d hd reg hCenter hCluster
    exact ⟨⟨j.val, M, hCenter, hCluster, hM, cap, lower, upper, maximal, light⟩⟩
  let data (j : ↥centers) := Classical.choice (hMatch j)
  let outside := (Finset.univ : Finset V) \ centers.biUnion cluster
  let J := Sum ↥centers ↥outside
  let block : J → Finset V
    | .inl j => cluster j.val
    | .inr v => {v.val}
  let classes : J → Finset (Finset V)
    | .inl j => matchingClasses (cluster j.val) (data j).matching
    | .inr v => {{v.val}}
  let dense (j : J) : Prop := j.isLeft = true
  have hBlocks (v : V) : ∃ j, v ∈ block j := by
    by_cases hv : v ∈ centers.biUnion cluster
    · obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp hv
      exact ⟨.inl ⟨j, hj⟩, hv⟩
    · exact ⟨.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩, Finset.mem_singleton_self v⟩
  have hBlockUnique {j k : J} {v : V} (hj : v ∈ block j) (hk : v ∈ block k) : j = k := by
    cases j with
    | inl j =>
      cases k with
      | inl k =>
        by_contra hne
        have hjk : j.val ≠ k.val := fun h => hne (congrArg Sum.inl (Subtype.ext h))
        exact Finset.disjoint_left.mp (hDisjoint j.val j.property k.val k.property hjk) hj hk
      | inr k =>
        have hk' : v = k.val := Finset.mem_singleton.mp hk
        exact False.elim ((Finset.mem_sdiff.mp k.property).2
          (hk' ▸ Finset.mem_biUnion.mpr ⟨j.val, j.property, hj⟩))
    | inr j =>
      cases k with
      | inl k =>
        have hj' : v = j.val := Finset.mem_singleton.mp hj
        exact False.elim ((Finset.mem_sdiff.mp j.property).2
          (hj' ▸ Finset.mem_biUnion.mpr ⟨k.val, k.property, hk⟩))
      | inr k =>
        exact congrArg Sum.inr (Subtype.ext ((Finset.mem_singleton.mp hj).symm.trans (Finset.mem_singleton.mp hk)))
  have hClassCover (j : J) : (classes j).biUnion id = block j := by
    cases j with
    | inl j => exact (data j).isMatching.classes_cover
    | inr v => ext u; simp [classes, block]
  have hClassUnique (j : J) {a b : ↥(classes j)} {v : V} (ha : v ∈ a.val) (hb : v ∈ b.val) : a = b := by
    cases j with
    | inl j =>
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp ((data j).isMatching.classes_disjoint a.property b.property hne) ha hb
    | inr w =>
      apply Subtype.ext
      exact (Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp b.property).symm
  have hSites (v : V) : ∃ q : Sigma (fun j => ↥(classes j)), v ∈ q.2.val := by
    obtain ⟨j, hj⟩ := hBlocks v
    rw [← hClassCover j] at hj
    obtain ⟨C, hC, hv⟩ := Finset.mem_biUnion.mp hj
    exact ⟨⟨j, ⟨C, hC⟩⟩, hv⟩
  choose classOf hCover using hSites
  have hSlotBlock (q : Sigma (fun j => ↥(classes j))) (v : V) (hv : v ∈ q.2.val) : v ∈ block q.1 := by
    rw [← hClassCover q.1]
    exact Finset.mem_biUnion.mpr ⟨q.2.val, q.2.property, hv⟩
  have hBelongs (q : Sigma (fun j => ↥(classes j))) (v : V) (hv : v ∈ q.2.val) : classOf v = q := by
    let r := classOf v
    have hr : v ∈ r.2.val := hCover v
    have he := hBlockUnique (hSlotBlock r v hr) (hSlotBlock q v hv)
    change r = q
    obtain ⟨j, a⟩ := r
    obtain ⟨k, b⟩ := q
    change j = k at he
    subst k
    exact congrArg (Sigma.mk j) (hClassUnique j hr hv)
  refine ⟨{
    Group := J
    groupFintype := inferInstanceAs (Fintype (Sum ↥centers ↥outside))
    groupDecidableEq := inferInstanceAs (DecidableEq (Sum ↥centers ↥outside))
    block := block
    classes := classes
    dense := dense
    classOf := classOf
    belongs := hBelongs
    cover := hCover
    memBlock := ?_
    denseCovered := ?_
    denseData := ?_
    sparseData := ?_ }⟩
  · intro j v
    constructor
    · exact hBlockUnique (hSlotBlock (classOf v) v (hCover v))
    · intro he
      exact he ▸ hSlotBlock (classOf v) v (hCover v)
  · intro v hv
    obtain ⟨j, hj, hMem⟩ := hDenseCovered v hv
    have hLoc : (classOf v).1 = Sum.inl ⟨j, hj⟩ :=
      hBlockUnique (hSlotBlock (classOf v) v (hCover v)) hMem
    rw [hLoc]
    rfl
  · intro j hj
    cases j with
    | inl j => exact ⟨data j, rfl⟩
    | inr v => cases hj
  · intro j hj
    cases j with
    | inl j => exact (hj rfl).elim
    | inr v => exact ⟨v.val, rfl, rfl⟩

theorem class_properties (P : InitialClassPartition G d) (q : Sigma P.Slot) :
    (P.vertices q).card ≤ 2 ∧ ¬ ClassAdjacent G P.vertices q q := by
  by_cases hDense : P.dense q.1
  · obtain ⟨data, hClasses⟩ := P.denseData q.1 hDense
    have hMem : P.vertices q ∈ matchingClasses (P.block q.1) data.matching :=
      hClasses ▸ q.2.property
    obtain ⟨_, hCard, hIndependent⟩ := data.isMatching.class_properties hMem
    exact ⟨hCard, fun ⟨u, hu, v, hv, he⟩ => hIndependent u hu v hv he⟩
  · obtain ⟨v, _, hClasses⟩ := P.sparseData q.1 hDense
    have hSame : P.vertices q = {v} := Finset.mem_singleton.mp (hClasses ▸ q.2.property)
    refine ⟨by simp [hSame], ?_⟩
    rintro ⟨x, hx, y, hy, he⟩
    rw [hSame, Finset.mem_singleton] at hx hy
    subst x
    subst y
    exact G.irrefl he

theorem sparse_group_single (P : InitialClassPartition G d) (w : V)
    (hSparse : ¬ P.dense (P.classOf w).1) (v : V) (he : (P.classOf v).1 = (P.classOf w).1) : v = w := by
  obtain ⟨u, hBlock, _⟩ := P.sparseData (P.classOf w).1 hSparse
  have hw := (P.memBlock (P.classOf w).1 w).mpr rfl
  have hv := (P.memBlock (P.classOf w).1 v).mpr he
  rw [hBlock, Finset.mem_singleton] at hw hv
  exact hv.trans hw.symm

/-- Every group has diameter at most two. Dense groups have enough
internal neighbors for any two members to share a neighbor. -/
theorem edist_le_two_of_same_group (P : InitialClassPartition G d) (large : 10000 ≤ d) {u w : V}
    (he : (P.classOf u).1 = (P.classOf w).1) : G.edist u w ≤ 2 := by
  let j := (P.classOf w).1
  by_cases hDense : P.dense j
  · obtain ⟨data, _⟩ := P.denseData j hDense
    let S := P.block j
    have hu : u ∈ S := (P.memBlock j u).mpr he
    have hw : w ∈ S := (P.memBlock j w).mpr rfl
    let X := G.neighborFinset u ∩ S
    let Y := G.neighborFinset w ∩ S
    have hX : 3 * d ≤ 4 * X.card := data.cluster.inside u hu
    have hY : 3 * d ≤ 4 * Y.card := data.cluster.inside w hw
    have hClasses := data.isMatching.card_classes
    have hUpper := data.classUpper
    have hCap := data.cap
    have hSize : S.card ≤ d + 1 + d / 100000 := by
      change (P.block j).card ≤ _
      omega
    have hCommon : (X ∩ Y).Nonempty := by
      by_contra h
      have hDisjoint : Disjoint X Y := by
        by_contra hd
        exact h (Finset.not_disjoint_iff_nonempty_inter.mp hd)
      have hSub : X ∪ Y ⊆ S := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hCard := Finset.card_le_card hSub
      rw [Finset.card_union_of_disjoint hDisjoint] at hCard
      omega
    obtain ⟨v, hv⟩ := hCommon
    obtain ⟨hvX, hvY⟩ := Finset.mem_inter.mp hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvX).1
    have hvw : G.Adj v w := ((G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hvY).1).symm
    simpa only [(G.edist_eq_one_iff_adj.mpr huv), (G.edist_eq_one_iff_adj.mpr hvw), one_add_one_eq_two] using
      (G.edist_triangle (u := u) (v := v) (w := w))
  · obtain rfl := P.sparse_group_single w hDense u he
    simp

/-- These are the vertices that need a linear number of repeated
colors in their neighborhoods after initial pruning. -/
def needsRepeatedColors (P : InitialClassPartition G d) (x : V) : Prop :=
  ¬ P.dense (P.classOf x).1 ∨ d ≤ 10000 * outsideDegree G (P.block (P.classOf x).1) x

noncomputable def neighborhoodPairs (P : InitialClassPartition G d) (x : V) :
    Finset (Sigma P.Slot × Sigma P.Slot) := by
  classical
  exact stronglyNonadjacentNeighborhoodPairs G P.vertices ((G.neighborFinset x).image P.classOf)

/-- The regular-graph construction supplies the eligible pairs used in
the Phase 1 repeated-color estimates. -/
theorem card_neighborhoodPairs (P : InitialClassPartition G d) (reg : G.IsRegularOfDegree d)
    (large : 4000000 ≤ d) (x : V) (hx : P.needsRepeatedColors x) :
    d ^ 2 ≤ 144000000 * (P.neighborhoodPairs x).card := by
  classical
  refine card_stronglyNonadjacentNeighborhoodPairs_of_sparse_or_external G P.vertices P.classOf
    P.belongs P.cover (fun q => (P.class_properties q).1) P.block P.dense P.memBlock P.sparse_group_single
    d large reg ?_ P.denseCovered ?_ x hx
  · intro j hj
    obtain ⟨data, _⟩ := P.denseData j hj
    exact ⟨data.center, data.denseCenter, data.cluster⟩
  · intro w hw
    obtain ⟨data, hClasses⟩ := P.denseData (P.classOf w).1 hw
    have hMem : P.vertices (P.classOf w) ∈ matchingClasses (P.block (P.classOf w).1) data.matching :=
      hClasses ▸ (P.classOf w).2.property
    exact IsComplementMatching.class_externalNeighbors_le_third G d reg data.cluster data.isMatching
      data.lightEndpoint hMem

end InitialClassPartition

end MolloyReed.RandomClassColors
