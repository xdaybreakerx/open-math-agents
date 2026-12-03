import InitialRepeatedColorThreshold
import PhaseTwoOrderedAssembly
import PhaseTwoRawCompletion

/-! Counts, spare colors, and the raw assignment after the ordered Phase 2 assembly. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- Colors unused by the current true paint in the block. -/
def blockSpareColors (P : InitialClassPartition G d) (paint : V → Option (Fin (d + 1))) (j : P.Group) :
    Finset (Fin (d + 1)) :=
  Finset.univ \ (P.block j).biUnion (fun v => (paint v).toFinset)

theorem mem_blockSpareColors (P : InitialClassPartition G d) (paint : V → Option (Fin (d + 1)))
    (j : P.Group) (c : Fin (d + 1)) :
    c ∈ P.blockSpareColors paint j ↔ ∀ v ∈ P.block j, paint v ≠ some c := by
  simp [blockSpareColors, Option.mem_def]

/-- A paint contained in the raw class assignment uses at most one color per slot. -/
theorem card_blockSpareColors_ge_classDeficit (P : InitialClassPartition G d)
    (state : ∀ j, P.DenseState j) (paint : V → Option (Fin (d + 1)))
    (hRaw : Extends paint (P.assembledDensePaint state)) (j : P.Group) :
    d + 1 - (P.classes j).card ≤ (P.blockSpareColors paint j).card := by
  classical
  let used := (P.block j).biUnion (fun v => (paint v).toFinset)
  let slotColors := (Finset.univ : Finset (P.Slot j)).biUnion (fun w => ((state j).paint w).toFinset)
  have hSubset : used ⊆ slotColors := by
    intro c hc
    obtain ⟨v, hv, hColor⟩ := Finset.mem_biUnion.mp hc
    have hRawColor := hRaw v c (Option.mem_def.mp (Option.mem_toFinset.mp hColor))
    have hGroup := (P.memBlock j v).mp hv
    generalize hClass : P.classOf v = q at hGroup
    obtain ⟨i, w⟩ := q
    change i = j at hGroup
    subst i
    have hSlot := (P.assembledDensePaint_of_class state hClass.symm).symm.trans hRawColor
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, Option.mem_toFinset.mpr (Option.mem_def.mpr hSlot)⟩
  have hCount : slotColors.card ≤ (P.classes j).card := by
    calc
      _ ≤ (Finset.univ : Finset (P.Slot j)).card * 1 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun w _ => by
          cases (state j).paint w <;> simp
      _ = _ := by simp
  have hUsed := (Finset.card_le_card hSubset).trans hCount
  change d + 1 - (P.classes j).card ≤ (Finset.univ \ used).card
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_le_sub_left hUsed _

/-- The allowance comprises Phase 1 temporary colors, unmatched classes,
and new external conflicts in Phase 2. -/
noncomputable def orderedPhaseTwoUncoloredBudget (d a : ℕ) : ℕ :=
  144 * a + denseRoundStoppingSize (d + 1) (2 * (d + 1)) 1601 * 2 + 16 * (Nat.clog 2 d + 1) * a

private theorem denseRoundStoppingSize_le_of_pool_vertices {p n p' n' t : ℕ}
    (hp : p ≤ p') (hn : n ≤ n') :
    denseRoundStoppingSize p n t ≤ denseRoundStoppingSize p' n' t := by
  have hpR : (p : ℝ) ≤ p' := Nat.cast_le.mpr hp
  have hnR : (n : ℝ) ≤ n' := Nat.cast_le.mpr hn
  have hLog : Real.log (8 * (2 + (n : ℝ) + 4 * (p : ℝ))) ≤
      Real.log (8 * (2 + (n' : ℝ) + 4 * (p' : ℝ))) :=
    Real.log_le_log (by positivity) (by linarith only [hpR, hnR])
  have hScale : denseRoundLogScale p n t ≤ denseRoundLogScale p' n' t := by
    unfold denseRoundLogScale
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog (by norm_num)))
      (by positivity)
  apply max_le_max le_rfl
  apply Nat.ceil_mono
  exact pow_le_pow_left₀ (by unfold denseRoundLogScale; positivity)
    (mul_le_mul_of_nonneg_left hScale (by norm_num)) _

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- One ordered Phase 2 outcome extends the vertex-level Phase 1 paint,
preserves the persistent reserve and bounds the uncolored vertices and
spare colors in every dense block. -/
theorem exists_uniform_ordered_phaseTwo_handoff :
    ∃ K D C : ℕ, 0 < K ∧ 2 * K ≤ D ∧ 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → G.IsRegularOfDegree d →
        ∀ (label : V → V → Fin (d + 1)) (gap limit : ℕ),
          2000000 * gap ≤ d → 2 * limit ≤ d → 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d →
          (∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) →
          (∀ v u, G.Adj v u → label v u = label u v) →
          ∃ (P : InitialClassPartition G d) (paint : V → Option (Fin (d + 1))),
            Proper G paint ∧ (∀ v, (incomingRejects G label paint v).card < C) ∧
            (∀ p : V → Option (Fin (d + 1)), Extends paint p → ∀ x, P.needsRepeatedColors x →
              d / K ≤ {a : Fin (d + 1) | ∀ v, G.Adj x v → p v ≠ some a}.ncard) ∧
            (∀ j, d + 1 - (P.classes j).card ≤ (P.blockSpareColors paint j).card) ∧
            (∀ j, P.dense j → ∀ a, Nat.clog 2 (d + 1) ≤ a → a ≤ d →
              ((P.block j).filter (fun v => outsideDegree G (P.block j) v ≤ a ∧ paint v = none)).card ≤
                orderedPhaseTwoUncoloredBudget d a) ∧
            ∃ full : ∀ j, P.Slot j ↪ Fin (d + 1),
              Extends paint (some ∘ P.classAssignmentVertexColor full) ∧
              ∀ j w, full j w ∈ P.allowedColors label gap limit j := by
  obtain ⟨K, D, _, hK, hD, _, hSelect⟩ := exists_uniform_repeatedColors_and_externalColorBounds
  let C := 2 * (101 + 4 * K) * (20000 * (4 * K) ^ 2) + 1601
  refine ⟨K, D, C, hK, hD, by dsimp [C]; omega, ?_⟩
  intro V _ _ G _ d hd reg label gap limit smallGap smallLimit enough proper symmetric
  have hdPos : 0 < d := by omega
  have hF : 0 < 4 * K := by omega
  obtain ⟨P, seed, hSeed, sample, _, _, _, hReserve, _, hPotential, _, _, hTemporary⟩ :=
    hSelect G d hd reg label gap limit smallGap smallLimit enough proper symmetric (fun _ => 1) (by simp)
  let order := Fintype.equivFin P.Group
  let rank := fun j => (order j).val
  let groups := fun v => (P.classOf v).1
  let initial := P.initialDenseState label gap limit (4 * K) seed sample
  let oldTrue := P.initialVertexTruePaint label gap limit (4 * K) seed sample
  let before := P.initialPrunedVertexPaint label gap limit (4 * K) seed sample
  have hBefore : Extends oldTrue before :=
    P.initialVertexTruePaint_extends_to_pruned label gap limit (4 * K) seed sample
  have hOldProper : Proper G oldTrue :=
    (P.initialVertexTruePaint_proper_and_bounded label gap limit (4 * K) hF symmetric seed sample).1
  have hSeed' (j : P.Group) (hj : P.dense j) : (seed j).card = d / 5000 := by
    simpa only [if_pos hj] using hSeed j
  have hCap (j : P.Group) (hj : P.dense j) (v : V) (hv : v ∈ P.block j) :
      ((P.initialPotentialRejects label gap limit (4 * K) seed sample j v).card : ℝ) <
        3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ) := by
    have hGroup := (P.memBlock j v).mp hv
    have h := hPotential v (hGroup.symm ▸ hj)
    rwa [hGroup] at h
  obtain ⟨state, hOutcome, hExtends, hProper, hRejects, hNew⟩ :=
    P.exists_ordered_phaseTwoTruePaint_with_dyadic_external_budgets_of_initialPaint
      label gap limit (4 * K) seed sample 1601 order oldTrue hBefore hOldProper
      proper symmetric le_rfl hdPos hF hSeed' hCap
  let after := P.assembledDensePaint state
  let paint := orderedPhaseTwoTruePaint G groups rank label oldTrue before after
  have hAfter : Extends before after := fun v c h => (hOutcome (groups v)).2.1 (P.classOf v).2 c h
  have hRaw : Extends paint after := fun _ _ h =>
    orderedPhaseTwoTruePaint_assigns G groups rank label oldTrue before after hBefore hAfter h
  refine ⟨P, paint, hProper, hRejects, ?_, P.card_blockSpareColors_ge_classDeficit state paint hRaw, ?_, ?_⟩
  · intro p hp x hx
    have hVertex := P.initialTruePaint_extends_to_initialVertexTruePaint label gap limit (4 * K) seed sample
    exact hReserve p (fun v c h => hp v c (hExtends v c (hVertex v c h))) x hx
  · intro j hj a ha had
    obtain ⟨data, hClasses⟩ := P.denseData j hj
    have hCenter := (P.memBlock j data.center).mp data.cluster.center_mem
    have hTemporary' := hTemporary data.center a ha had
    rw [hCenter] at hTemporary'
    have hSlots : (initial j).colors.card ≤ d + 1 := by
      rw [← (P.initialDenseState_valid label gap limit (4 * K) seed sample j 1601 (by decide)).card_eq]
      exact (Finset.card_le_univ _).trans (by simpa only [InitialClassPartition.Slot, Fintype.card_coe, hClasses]
        using data.classUpper)
    have hBlock : (P.block j).card ≤ 2 * (d + 1) := by
      have hCount := data.isMatching.card_classes
      have hUpper := data.classUpper
      have hMatch := data.cap
      omega
    have hUnmatched := ((hOutcome j).2.2.1 hj).le.trans (denseRoundStoppingSize_le_of_pool_vertices hSlots hBlock)
    have hA : 0 < a := (Nat.clog_pos (by decide) (by omega)).trans_le ha
    have hCount := P.card_uncolored_orderedPhaseTwoTruePaint_le_of_initialPaint label gap limit (4 * K) seed
      sample 1601 rank oldTrue state hOutcome j a
    have hBound := Nat.add_le_add (Nat.add_le_add hTemporary'.le (Nat.mul_le_mul_right 2 hUnmatched))
      (hNew j hj a hA had)
    exact hCount.trans hBound
  · obtain ⟨full, hFull, _, hAllowed⟩ :=
      P.exists_phaseTwoRawCompletion label gap limit (4 * K) seed sample 1601 state hOutcome paint hRaw
    exact ⟨full, hFull, hAllowed⟩

end MolloyReed.RandomClassColors.InitialClassPartition
