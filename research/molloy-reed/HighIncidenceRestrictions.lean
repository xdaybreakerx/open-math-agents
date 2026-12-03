import InitialClassPartition
import OrnerySets
import SparsificationRounds

/-! The size and locality of the extra coloring restrictions for near-full blocks. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- Outside vertices whose neighborhoods in the target exceed the coverage cutoff. -/
def highIncidenceSources (G : SimpleGraph V) [DecidableRel G.Adj]
    (target : Finset V) (b : ℕ) : Finset V :=
  (Finset.univ \ target).filter fun w => b < insideDegree G target w

theorem mem_highIncidenceSources (target : Finset V) (b : ℕ) (v : V) :
    v ∈ highIncidenceSources G target b ↔ v ∉ target ∧ b < insideDegree G target v := by
  simp [highIncidenceSources]

/-- Each high-incidence source uses at least `b + 1` edges of the cut. -/
theorem card_highIncidenceSources_mul_le_cut (target : Finset V) (b : ℕ) :
    (highIncidenceSources G target b).card * (b + 1) ≤ cutSize G target := by
  calc
    _ = ∑ _ ∈ highIncidenceSources G target b, (b + 1) := by simp
    _ ≤ ∑ v ∈ highIncidenceSources G target b, insideDegree G target v :=
      Finset.sum_le_sum fun v hv => (mem_highIncidenceSources target b v).mp hv |>.2
    _ ≤ ∑ v ∈ targetᶜ, insideDegree G target v :=
      Finset.sum_le_sum_of_subset fun v hv =>
        Finset.mem_compl.mpr ((mem_highIncidenceSources target b v).mp hv).1
    _ = _ := (cutSize_eq_sum_outside G target).symm

/-- The selected blocks for which `v` is a high-incidence outside vertex. -/
def highIncidenceBlocks (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b : ℕ) (v : V) : Finset P.Group :=
  blocks.filter fun j => v ∈ highIncidenceSources G (P.block j) b

theorem card_highIncidenceBlocks_mul_le_degree (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b : ℕ) (v : V) : (P.highIncidenceBlocks blocks b v).card * (b + 1) ≤ G.degree v := by
  classical
  let neighbors (j : P.Group) := G.neighborFinset v ∩ P.block j
  have hDisjoint : ((P.highIncidenceBlocks blocks b v : Finset P.Group) : Set P.Group).PairwiseDisjoint
      neighbors := by
    intro i _ j _ hNe
    apply Finset.disjoint_left.mpr
    intro w hi hj
    exact hNe (((P.memBlock i w).mp (Finset.mem_inter.mp hi).2).symm.trans
      ((P.memBlock j w).mp (Finset.mem_inter.mp hj).2))
  calc
    _ = ∑ _ ∈ P.highIncidenceBlocks blocks b v, (b + 1) := by simp
    _ ≤ ∑ j ∈ P.highIncidenceBlocks blocks b v, (neighbors j).card :=
      Finset.sum_le_sum fun j hj =>
        ((mem_highIncidenceSources (P.block j) b v).mp (Finset.mem_filter.mp hj).2).2
    _ = ((P.highIncidenceBlocks blocks b v).biUnion neighbors).card := (Finset.card_biUnion hDisjoint).symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card (by
      intro w hw
      obtain ⟨_, _, hW⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_inter.mp hW).1)
    _ = _ := G.card_neighborFinset_eq_degree v

/-- Vertices sharing a high-incidence block with `v` must use another
color if they belong to a different class. -/
def highIncidencePeers (P : InitialClassPartition G d) (blocks : Finset P.Group) (b : ℕ) (v : V) :
    Finset V :=
  ((P.highIncidenceBlocks blocks b v).biUnion fun j => highIncidenceSources G (P.block j) b).filter
    fun w => P.classOf v ≠ P.classOf w

theorem card_highIncidencePeers_le (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b cut : ℕ) (hCut : ∀ j ∈ blocks, cutSize G (P.block j) ≤ cut) (v : V) :
    (P.highIncidencePeers blocks b v).card ≤ G.degree v / (b + 1) * (cut / (b + 1)) := by
  have hBlocks := (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mpr
    (P.card_highIncidenceBlocks_mul_le_degree blocks b v)
  have hSources (j : P.Group) (hj : j ∈ P.highIncidenceBlocks blocks b v) :
      (highIncidenceSources G (P.block j) b).card ≤ cut / (b + 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mpr
      ((card_highIncidenceSources_mul_le_cut (G := G) (P.block j) b).trans (hCut j (Finset.mem_filter.mp hj).1))
  exact (Finset.card_filter_le _ _).trans <|
    (Finset.card_biUnion_le_card_mul _ _ _ hSources).trans (Nat.mul_le_mul_right _ hBlocks)

/-- Crossing-edge colors of sufficient frequency in a high-incidence
block are unavailable to the participating outside vertex. -/
def highIncidenceBannedColors (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (v : V) : Finset (Fin (d + 1)) :=
  (P.highIncidenceBlocks blocks b v).biUnion fun j => overusedColors G (P.block j) label minLabelUse

theorem card_highIncidenceBannedColors_le (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse cut : ℕ) (hMin : 0 < minLabelUse)
    (hCut : ∀ j ∈ blocks, cutSize G (P.block j) ≤ cut) (v : V) :
    (P.highIncidenceBannedColors blocks label b minLabelUse v).card ≤ G.degree v / (b + 1) * (cut / minLabelUse) := by
  apply (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans
  · apply Nat.mul_le_mul_right
    exact (Nat.le_div_iff_mul_le (by omega : 0 < b + 1)).mpr
      (P.card_highIncidenceBlocks_mul_le_degree blocks b v)
  · intro j hj
    apply (Nat.le_div_iff_mul_le hMin).mpr
    rw [Nat.mul_comm]
    exact (threshold_mul_card_overusedColors_le_cut G (P.block j) label minLabelUse).trans
      (hCut j (Finset.mem_filter.mp hj).1)

theorem mem_highIncidencePeers (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b : ℕ) (v w : V) : w ∈ P.highIncidencePeers blocks b v ↔
      (∃ j ∈ blocks, v ∈ highIncidenceSources G (P.block j) b ∧
        w ∈ highIncidenceSources G (P.block j) b) ∧ P.classOf v ≠ P.classOf w := by
  simp only [highIncidencePeers, Finset.mem_filter, Finset.mem_biUnion, highIncidenceBlocks, and_assoc]

theorem mem_highIncidencePeers_comm (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b : ℕ) (v w : V) : w ∈ P.highIncidencePeers blocks b v ↔ v ∈ P.highIncidencePeers blocks b w := by
  rw [P.mem_highIncidencePeers, P.mem_highIncidencePeers, ne_comm]
  simp only [and_comm (a := v ∈ highIncidenceSources G _ b)]

/-- A color must avoid the crossing-edge bans and agree with no colored
vertex from a different class at the same high-incidence block. -/
def highIncidenceColorSafe (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (paint : V → Option (Fin (d + 1)))
    (v : V) (c : Fin (d + 1)) : Prop :=
  c ∉ P.highIncidenceBannedColors blocks label b minLabelUse v ∧
    ∀ w ∈ P.highIncidencePeers blocks b v, paint w ≠ some c

def HighIncidenceProper (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (paint : V → Option (Fin (d + 1))) : Prop :=
  ∀ v c, paint v = some c → P.highIncidenceColorSafe blocks label b minLabelUse paint v c

/-- Among high-incidence sources, a color can appear in only one class. -/
theorem class_eq_of_highIncidenceProper (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (paint : V → Option (Fin (d + 1)))
    (hSafe : P.HighIncidenceProper blocks label b minLabelUse paint)
    (j : P.Group) (hj : j ∈ blocks) (u v : V)
    (hu : u ∈ highIncidenceSources G (P.block j) b) (hv : v ∈ highIncidenceSources G (P.block j) b)
    (c : Fin (d + 1)) (hUColor : paint u = some c) (hVColor : paint v = some c) :
    P.classOf u = P.classOf v := by
  by_contra hNe
  have hPeer := (P.mem_highIncidencePeers blocks b u v).mpr ⟨⟨j, hj, hu, hv⟩, hNe⟩
  exact (hSafe u c hUColor).2 v hPeer hVColor

/-- A high-incidence source cannot use a color whose edge-label
frequency reaches the minimum for its target block. -/
theorem ne_some_of_highIncidenceProper (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (paint : V → Option (Fin (d + 1)))
    (hSafe : P.HighIncidenceProper blocks label b minLabelUse paint)
    (j : P.Group) (hj : j ∈ blocks) (v : V) (hv : v ∈ highIncidenceSources G (P.block j) b)
    (c : Fin (d + 1)) (hc : c ∈ overusedColors G (P.block j) label minLabelUse) :
    paint v ≠ some c := by
  intro hPaint
  have hBanned : c ∈ P.highIncidenceBannedColors blocks label b minLabelUse v :=
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hv⟩, hc⟩
  exact (hSafe v c hPaint).1 hBanned

/-- The high-incidence pruning tests only new colors and keeps earlier true colors. -/
noncomputable def pruneHighIncidence (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1)))
    (v : V) : Option (Fin (d + 1)) :=
  open Classical in
  if old v = none then
    (paint v).filter fun c => decide (P.highIncidenceColorSafe blocks label b minLabelUse paint v c)
  else old v

theorem pruneHighIncidence_extends (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1))) :
    Extends old (P.pruneHighIncidence blocks label b minLabelUse old paint) := by
  intro v c hc
  simp [pruneHighIncidence, hc]

theorem extends_of_pruneHighIncidence (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1)))
    (hExtends : Extends old paint) :
    Extends (P.pruneHighIncidence blocks label b minLabelUse old paint) paint := by
  intro v c hc
  by_cases hNone : old v = none
  · rw [pruneHighIncidence, if_pos hNone, Option.filter_eq_some_iff] at hc
    exact hc.1
  · rw [pruneHighIncidence, if_neg hNone] at hc
    exact hExtends v c hc

/-- Pruning enforces both restrictions while preserving an already safe paint. -/
theorem highIncidenceProper_pruneHighIncidence (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1)))
    (hExtends : Extends old paint) (hOld : P.HighIncidenceProper blocks label b minLabelUse old) :
    P.HighIncidenceProper blocks label b minLabelUse (P.pruneHighIncidence blocks label b minLabelUse old paint) := by
  let after := P.pruneHighIncidence blocks label b minLabelUse old paint
  have hSub : Extends after paint := P.extends_of_pruneHighIncidence blocks label b minLabelUse old paint hExtends
  have hNew (v : V) (c : Fin (d + 1)) (hn : old v = none) (hc : after v = some c) :
      P.highIncidenceColorSafe blocks label b minLabelUse paint v c := by
    simp only [after, pruneHighIncidence, if_pos hn, Option.filter_eq_some_iff, decide_eq_true_eq] at hc
    exact hc.2
  intro v c hc
  by_cases hv : old v = none
  · have hs := hNew v c hv hc
    exact ⟨hs.1, fun w hw hwc => hs.2 w hw (hSub w c hwc)⟩
  · have hvColor : old v = some c := by simpa only [after, pruneHighIncidence, if_neg hv] using hc
    have hs := hOld v c hvColor
    refine ⟨hs.1, fun w hw hwc => ?_⟩
    by_cases hwNone : old w = none
    · exact (hNew w c hwNone hwc).2 v ((P.mem_highIncidencePeers_comm blocks b v w).mp hw) (hSub v c hc)
    · exact hs.2 w hw (by simpa only [after, pruneHighIncidence, if_neg hwNone] using hwc)

theorem highIncidenceBlocks_eq_empty_of_outsideDegree_le (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (b : ℕ) (v : V)
    (hDegree : outsideDegree G (P.block (P.classOf v).1) v ≤ b) :
    P.highIncidenceBlocks blocks b v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hOut, hBig⟩ := (mem_highIncidenceSources (P.block j) b v).mp (Finset.mem_filter.mp hj).2
  have hNe : (P.classOf v).1 ≠ j := fun h => hOut ((P.memBlock j v).mpr h)
  have hSmall : insideDegree G (P.block j) v ≤ outsideDegree G (P.block (P.classOf v).1) v := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hAdj, hW⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_sdiff.mpr ⟨hAdj, fun hIn =>
      hNe (((P.memBlock _ w).mp hIn).symm.trans ((P.memBlock j w).mp hW))⟩
  exact (not_lt_of_ge (hSmall.trans hDegree)) hBig

/-- Enforcing the new rules creates no extra uncolored vertices at or
below the external-degree cutoff. -/
theorem pruneHighIncidence_of_outsideDegree_le (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1)))
    (hExtends : Extends old paint) (v : V) (hDegree : outsideDegree G (P.block (P.classOf v).1) v ≤ b) :
    P.pruneHighIncidence blocks label b minLabelUse old paint v = paint v := by
  have hBlocks := P.highIncidenceBlocks_eq_empty_of_outsideDegree_le blocks b v hDegree
  have hSafe (c : Fin (d + 1)) : P.highIncidenceColorSafe blocks label b minLabelUse paint v c := by
    simp [highIncidenceColorSafe, highIncidenceBannedColors, highIncidencePeers, hBlocks]
  cases hOld : old v with
  | none => cases hPaint : paint v <;> simp [pruneHighIncidence, hOld, hPaint, hSafe]
  | some c =>
    rw [pruneHighIncidence, if_neg fun h => Option.some_ne_none c (hOld.symm.trans h), hExtends v c hOld, hOld]

theorem uncoloredBelowCutoff_pruneHighIncidence (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1)))
    (hExtends : Extends old paint) (j : P.Group) (a : ℕ) (ha : a ≤ b) :
    ((P.block j).filter fun v => outsideDegree G (P.block j) v ≤ a ∧
      P.pruneHighIncidence blocks label b minLabelUse old paint v = none) =
    ((P.block j).filter fun v => outsideDegree G (P.block j) v ≤ a ∧ paint v = none) := by
  ext v
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hV
  apply and_congr_right
  intro hDegree
  have hBound : outsideDegree G (P.block (P.classOf v).1) v ≤ b := by
    rw [(P.memBlock j v).mp hV]
    exact hDegree.trans ha
  rw [P.pruneHighIncidence_of_outsideDegree_le blocks label b minLabelUse old paint hExtends v hBound]

/-- The pruning takes a subcoloring, so it preserves propriety and cannot
increase the incoming reject count. -/
theorem proper_and_rejects_pruneHighIncidence (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (old paint : V → Option (Fin (d + 1)))
    (hExtends : Extends old paint) (hProper : Proper G paint) :
    let after := P.pruneHighIncidence blocks label b minLabelUse old paint
    Proper G after ∧ ∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card := by
  let after := P.pruneHighIncidence blocks label b minLabelUse old paint
  have hSub : Extends after paint :=
    P.extends_of_pruneHighIncidence blocks label b minLabelUse old paint hExtends
  refine ⟨fun u v c hAdj hu hv => hProper u v c hAdj (hSub u c hu) (hSub v c hv), fun u => ?_⟩
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hAdj, hColor⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hAdj, hSub v (label u v) hColor⟩

end MolloyReed.RandomClassColors.InitialClassPartition
