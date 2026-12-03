import FinishPartialColoring
import PhaseTwoOrderedHandoff

/-! Fill low-external-degree vertices in blocks that have enough spare colors. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- Fill the selected low-degree vertices from the spare colors. Each
new color avoids external rejects, and incoming rejects increase by at
most one at each vertex. -/
theorem exists_lowDegree_extension_of_spareColors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (active : Finset V) (a : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hProper : Proper G paint) (hUncolored : ∀ v ∈ active, paint v = none)
    (hDegree : ∀ v ∈ active, outsideDegree G (P.block (P.classOf v).1) v ≤ a)
    (hSpare : ∀ v ∈ active, 2 * (P.block (P.classOf v).1 ∩ active).card + 4 * a <
      (P.blockSpareColors paint (P.classOf v).1).card) :
    ∃ after : V → Option (Fin (d + 1)),
      Extends paint after ∧ Proper G after ∧
      (∀ v ∈ active, after v ≠ none) ∧ (∀ v ∉ active, after v = paint v) ∧
      (∀ v ∈ active, ∀ u, G.Adj u v → (P.classOf v).1 ≠ (P.classOf u).1 →
        after v ≠ some (label u v)) ∧
      ∀ u, (incomingRejects G label after u).card ≤ (incomingRejects G label paint u).card + 1 := by
  classical
  let group := fun v => (P.classOf v).1
  let exterior := externalNeighborFinset G group
  let available (v : V) := P.blockSpareColors paint (group v) \ externalColorList G group label paint v
  let nearby (v : V) := (P.block (group v) ∩ active) ∪ exterior v
  let centers (v w : V) (b : Fin (d + 1)) :=
    (G.neighborFinset w).filter fun u => G.Adj u v ∧ group u = group v ∧ group u = group w ∧ b = label u w
  let blocked (v w : V) (b : Fin (d + 1)) :=
    (if G.Adj v w then {b} else ∅) ∪ (centers v w b).image fun u => label u v
  have hBlocked (v w : V) (c b : Fin (d + 1)) : c ∈ blocked v w b ↔
      (G.Adj v w ∧ c = b) ∨
        ∃ u, G.Adj u v ∧ G.Adj u w ∧ group u = group v ∧ group u = group w ∧
          c = label u v ∧ b = label u w := by
    simp only [blocked, Finset.mem_union, Finset.mem_image, centers, Finset.mem_filter,
      G.mem_neighborFinset]
    rw [show c ∈ (if G.Adj v w then {b} else ∅ : Finset (Fin (d + 1))) ↔ G.Adj v w ∧ c = b by
      by_cases h : G.Adj v w <;> simp [h]]
    apply or_congr_right
    constructor
    · rintro ⟨u, ⟨hwu, huv, hv, hw, hb⟩, hc⟩
      exact ⟨u, huv, hwu.symm, hv, hw, hc.symm, hb⟩
    · rintro ⟨u, huv, huw, hv, hw, hc, hb⟩
      exact ⟨u, ⟨huw.symm, huv, hv, hw, hb⟩, hc.symm⟩
  have hSymm (v w : V) (c b : Fin (d + 1)) : c ∈ blocked v w b ↔ b ∈ blocked w v c := by
    rw [hBlocked, hBlocked]
    constructor <;> rintro (⟨hAdj, he⟩ | ⟨u, huv, huw, hv, hw, hc, hb⟩)
    all_goals first | exact Or.inl ⟨hAdj.symm, he.symm⟩ |
      exact Or.inr ⟨u, huw, huv, hw, hv, hb, hc⟩
  have hPair (v w : V) (b : Fin (d + 1)) : (blocked v w b).card ≤ 2 := by
    have hCenters : (centers v w b).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu z hz
      obtain ⟨hwu, _, _, _, hLabelU⟩ := Finset.mem_filter.mp hu
      obtain ⟨hwz, _, _, _, hLabelZ⟩ := Finset.mem_filter.mp hz
      by_contra hNe
      apply proper w u z ((G.mem_neighborFinset _ _).mp hwu) ((G.mem_neighborFinset _ _).mp hwz) hNe
      rw [symmetric w u ((G.mem_neighborFinset _ _).mp hwu),
        symmetric w z ((G.mem_neighborFinset _ _).mp hwz)]
      exact hLabelU.symm.trans hLabelZ
    have hAdj : (if G.Adj v w then {b} else ∅ : Finset (Fin (d + 1))).card ≤ 1 := by
      by_cases h : G.Adj v w <;> simp [h]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add hAdj (Finset.card_image_le.trans hCenters))
  have hFar (v : V) (_ : v ∈ active) (w : V) (hw : w ∈ active) (_ : v ≠ w)
      (b : Fin (d + 1)) (hAway : w ∉ nearby v) : blocked v w b = ∅ := by
    have hDiff : group w ≠ group v := fun he =>
      hAway (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(P.memBlock _ _).mpr he, hw⟩))
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    rcases (hBlocked v w c b).mp hc with ⟨hAdj, _⟩ | ⟨u, _, _, huv, huw, _, _⟩
    · apply hAway
      apply Finset.mem_union_right
      change w ∈ externalNeighborFinset G group v
      simp only [externalNeighborFinset, Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨hAdj, Ne.symm hDiff⟩
    · exact hDiff (huw.symm.trans huv)
  have hAvailable (v : V) (hv : v ∈ active) : 2 * (nearby v).card < (available v).card := by
    have hExt : exterior v = G.neighborFinset v \ P.block (group v) := by
      ext w
      simp only [exterior, externalNeighborFinset, Finset.mem_filter, Finset.mem_sdiff, P.memBlock, group, ne_comm]
    have hDegree' := hDegree v hv
    change outsideDegree G (P.block (group v)) v ≤ a at hDegree'
    have hExtCard : (exterior v).card ≤ a := by
      rw [hExt]
      exact hDegree'
    have hNear : (nearby v).card ≤ (P.block (group v) ∩ active).card + a :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hExtCard _)
    have hList := P.card_externalColorList_le_outsideDegree label paint (group v) v ((P.memBlock _ _).mpr rfl)
    change (externalColorList G group label paint v).card ≤ outsideDegree G (P.block (group v)) v * 2 at hList
    have hLen := Finset.card_sdiff_add_card_inter (P.blockSpareColors paint (group v))
      (externalColorList G group label paint v)
    have hInter := Finset.card_le_card (Finset.inter_subset_right :
      P.blockSpareColors paint (group v) ∩ externalColorList G group label paint v ⊆
        externalColorList G group label paint v)
    change (available v).card + _ = _ at hLen
    have hSpare' := hSpare v hv
    change 2 * (P.block (group v) ∩ active).card + 4 * a <
      (P.blockSpareColors paint (group v)).card at hSpare'
    omega
  obtain ⟨colors, hChosen, hCompatible⟩ :=
    MolloyReed.choose_compatible active available nearby blocked hSymm hFar hPair hAvailable
  let after (v : V) := if v ∈ active then some (colors v) else paint v
  have hOn (v : V) (hv : v ∈ active) : after v = some (colors v) := if_pos hv
  have hOff (v : V) (hv : v ∉ active) : after v = paint v := if_neg hv
  have hFresh (v : V) (hv : v ∈ active) (w : V) (hAdj : G.Adj v w) : paint w ≠ some (colors v) := by
    have ⟨hUnused, hSafe⟩ := Finset.mem_sdiff.mp (hChosen v hv)
    by_cases hSame : group v = group w
    · exact (P.mem_blockSpareColors paint (group v) (colors v)).mp hUnused w ((P.memBlock _ _).mpr hSame.symm)
    · exact ((externalColorSafe_iff_notMem_externalColorList G group label paint v (colors v)).mpr
        hSafe w hAdj hSame).1
  have hNewInternal (v u : V) (hv : v ∈ active) (hAdj : G.Adj u v) (hc : colors v = label u v) :
      group u = group v := by
    by_contra hDiff
    have hSafe := (Finset.mem_sdiff.mp (hChosen v hv)).2
    exact hSafe ((mem_externalColorList G group label paint v (colors v)).mpr
      ⟨u, hAdj.symm, Ne.symm hDiff, Or.inl hc⟩)
  refine ⟨after, ?_, ?_, fun v hv => by rw [hOn v hv]; simp, hOff, ?_, ?_⟩
  · intro v c h
    exact (hOff v (fun hv => by rw [hUncolored v hv] at h; cases h)).trans h
  · intro v w c hAdj hv hw
    by_cases hvActive : v ∈ active
    · rw [hOn v hvActive] at hv
      have hvc := Option.some.inj hv
      by_cases hwActive : w ∈ active
      · rw [hOn w hwActive] at hw
        exact hCompatible v hvActive w hwActive hAdj.ne ((hBlocked v w _ _).mpr
          (Or.inl ⟨hAdj, hvc.trans (Option.some.inj hw).symm⟩))
      · exact hFresh v hvActive w hAdj ((hOff w hwActive).symm.trans hw |>.trans (congrArg some hvc.symm))
    · rw [hOff v hvActive] at hv
      by_cases hwActive : w ∈ active
      · rw [hOn w hwActive] at hw
        exact hFresh w hwActive v hAdj.symm (hv.trans (congrArg some (Option.some.inj hw).symm))
      · exact hProper v w c hAdj hv ((hOff w hwActive).symm.trans hw)
  · intro v hv u hAdj hDiff hc
    rw [hOn v hv] at hc
    exact hDiff (hNewInternal v u hv hAdj (Option.some.inj hc)).symm
  · intro u
    let fresh := (incomingRejects G label after u).filter fun v => v ∈ active
    have hFreshCount : fresh.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv w hw
      by_contra hNe
      obtain ⟨hvIncoming, hvActive⟩ := Finset.mem_filter.mp hv
      obtain ⟨hwIncoming, hwActive⟩ := Finset.mem_filter.mp hw
      obtain ⟨hvAdj, hvColor⟩ := Finset.mem_filter.mp hvIncoming
      obtain ⟨hwAdj, hwColor⟩ := Finset.mem_filter.mp hwIncoming
      rw [G.mem_neighborFinset] at hvAdj hwAdj
      rw [hOn v hvActive] at hvColor
      rw [hOn w hwActive] at hwColor
      have hvColor' := Option.some.inj hvColor
      have hwColor' := Option.some.inj hwColor
      exact hCompatible v hvActive w hwActive hNe ((hBlocked v w _ _).mpr
        (Or.inr ⟨u, hvAdj, hwAdj, hNewInternal v u hvActive hvAdj hvColor',
          hNewInternal w u hwActive hwAdj hwColor', hvColor', hwColor'⟩))
    have hSubset : incomingRejects G label after u ⊆ incomingRejects G label paint u ∪ fresh := by
      intro v hv
      by_cases hActive : v ∈ active
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hActive⟩)
      · obtain ⟨hAdj, hc⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAdj, (hOff v hActive).symm.trans hc⟩)
    exact (Finset.card_le_card hSubset).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hFreshCount _))

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- After the ordered Phase 2 handoff, fill the uncolored low-degree vertices
in all dense blocks whose class deficit exceeds the spare-color requirement. -/
theorem exists_uniform_lowDegree_phaseThree_extension :
    ∃ K D C : ℕ, 0 < K ∧ 2 * K ≤ D ∧ 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
        ∀ (label : V → V → Fin (d + 1)) (gap limit a : ℕ),
          2000000 * gap ≤ d → 2 * limit ≤ d → 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d →
          Nat.clog 2 (d + 1) ≤ a → a ≤ d →
          (∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) →
          (∀ v u, G.Adj v u → label v u = label u v) →
          ∃ (P : InitialClassPartition G d) (paint : V → Option (Fin (d + 1))),
            Proper G paint ∧ (∀ v, (incomingRejects G label paint v).card < C) ∧
            (∀ p : V → Option (Fin (d + 1)), Extends paint p → ∀ x, P.needsRepeatedColors x →
              d / K ≤ {c : Fin (d + 1) | ∀ v, G.Adj x v → p v ≠ some c}.ncard) ∧
            ∀ v, paint v = none → P.dense (P.classOf v).1 →
              outsideDegree G (P.block (P.classOf v).1) v ≤ a →
              d + 1 ≤ (P.classes (P.classOf v).1).card + (2 * orderedPhaseTwoUncoloredBudget d a + 4 * a) := by
  obtain ⟨K, D, C, hK, hD, hC, hHandoff⟩ := exists_uniform_ordered_phaseTwo_handoff
  refine ⟨K, D, C + 1, hK, hD, by omega, ?_⟩
  intro V _ _ G _ d hd reg label gap limit a smallGap smallLimit enough ha had proper symmetric
  obtain ⟨P, paint, hProper, hRejects, hReserve, hSpare, hUncolored, _⟩ :=
    hHandoff G d hd reg label gap limit smallGap smallLimit enough proper symmetric
  let group := fun v => (P.classOf v).1
  let need := 2 * orderedPhaseTwoUncoloredBudget d a + 4 * a
  let active := Finset.univ.filter fun v => paint v = none ∧ P.dense (group v) ∧
    outsideDegree G (P.block (group v)) v ≤ a ∧ need < d + 1 - (P.classes (group v)).card
  have hActive v (hv : v ∈ active) :
      paint v = none ∧ P.dense (group v) ∧ outsideDegree G (P.block (group v)) v ≤ a ∧
        need < d + 1 - (P.classes (group v)).card :=
    (Finset.mem_filter.mp hv).2
  have hRequired (v : V) (hv : v ∈ active) :
      2 * (P.block (group v) ∩ active).card + 4 * a < (P.blockSpareColors paint (group v)).card := by
    have hSub : P.block (group v) ∩ active ⊆ (P.block (group v)).filter
        (fun w => outsideDegree G (P.block (group v)) w ≤ a ∧ paint w = none) := by
      intro w hw
      obtain ⟨hBlock, hwActive⟩ := Finset.mem_inter.mp hw
      have hG : group w = group v := (P.memBlock _ _).mp hBlock
      have hDegreeW := (hActive w hwActive).2.2.1
      rw [hG] at hDegreeW
      exact Finset.mem_filter.mpr ⟨hBlock, hDegreeW, (hActive w hwActive).1⟩
    have hCount := (Finset.card_le_card hSub).trans (hUncolored (group v) (hActive v hv).2.1 a ha had)
    exact ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hCount) _).trans_lt
      (hActive v hv).2.2.2).trans_le (hSpare (group v))
  obtain ⟨after, hExtends, hProperAfter, hFilled, hUnchanged, _, hBound⟩ :=
    P.exists_lowDegree_extension_of_spareColors label paint active a proper symmetric hProper
      (fun v hv => (hActive v hv).1) (fun v hv => (hActive v hv).2.2.1) hRequired
  refine ⟨P, after, hProperAfter, fun v => (hBound v).trans_lt (Nat.add_lt_add_right (hRejects v) 1),
    fun p hp x hx => hReserve p (fun v c hv => hp v c (hExtends v c hv)) x hx, ?_⟩
  intro v hNone hj hv
  have hNotActive : v ∉ active := fun h => hFilled v h hNone
  have hOldNone : paint v = none := (hUnchanged v hNotActive).symm.trans hNone
  have hNoDeficit : ¬ need < d + 1 - (P.classes (group v)).card :=
    fun hDef => hNotActive (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOldNone, hj, hv, hDef⟩)
  change d + 1 ≤ (P.classes (group v)).card + need
  omega

end MolloyReed.RandomClassColors.InitialClassPartition
