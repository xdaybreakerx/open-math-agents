import InitialPotentialRejects
import DenseRoundPotentialSensitivity
import DenseRoundTrackedConcentration

/-! Connect the Phase 1 output to the internal arcs and matchings used
in the dense-group coloring rounds. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring
open scoped MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- An oriented edge whose two endpoints belong to this dense group. -/
abbrev InternalArc (P : InitialClassPartition G d) (j : P.Group) :=
  {e : V × V // G.Adj e.1 e.2 ∧ e.1 ∈ P.block j ∧ e.2 ∈ P.block j}

private theorem sigma_mk_transport {I : Type*} {S : I → Type*} {j : I}
    (q : Sigma S) (h : q.1 = j) : Sigma.mk j (h ▸ q.2) = q := by
  cases q
  subst j
  rfl

def internalArcSource (P : InitialClassPartition G d) (j : P.Group) (e : P.InternalArc j) : P.Slot j :=
  ((P.memBlock j e.val.1).mp e.property.2.1) ▸ (P.classOf e.val.1).2

theorem internalArcSource_eq_classOf (P : InitialClassPartition G d) (j : P.Group)
    (e : P.InternalArc j) : Sigma.mk j (P.internalArcSource j e) = P.classOf e.val.1 :=
  sigma_mk_transport (P.classOf e.val.1) ((P.memBlock j e.val.1).mp e.property.2.1)

/-- The unused colors and the uncolored slots can be paired bijectively. -/
noncomputable def initialDenseMatching (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) :
    ↥(P.uncoloredGroupClasses label gap limit F seed sample j) ≃
      ↥(P.unusedSampledColors label gap limit F seed sample j) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, P.card_unusedSampledColors])

/-- Phase 1 gives the slot and color invariants needed to start a round
in a dense group. -/
theorem initialDensePaint_ready (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) :
    let paint (w : P.Slot j) := P.initialClassPaintAfterRejects label gap limit F seed sample ⟨j, w⟩
    let W := P.uncoloredGroupClasses label gap limit F seed sample j
    let U := P.unusedSampledColors label gap limit F seed sample j
    (∀ w, paint w = none ↔ w ∈ W) ∧
    (∀ w z c, paint w = some c → paint z = some c → w = z) ∧
    (∀ w c, paint w = some c → c ∉ U) := by
  let paint (w : P.Slot j) := P.initialClassPaintAfterRejects label gap limit F seed sample ⟨j, w⟩
  let W := P.uncoloredGroupClasses label gap limit F seed sample j
  let U := P.unusedSampledColors label gap limit F seed sample j
  let color := P.sampledColorEmbedding label gap limit sample j
  have hNone (w : P.Slot j) : paint w = none ↔ w ∈ W :=
    (P.mem_uncoloredGroupClasses label gap limit F seed sample j w).symm
  have hColor (w : P.Slot j) {c : Fin (d + 1)} (hw : paint w = some c) : color w = c := by
    unfold paint initialClassPaintAfterRejects initialClassPaint at hw
    split_ifs at hw
    exact Option.some.inj hw
  refine ⟨hNone, ?_, ?_⟩
  · intro w z _ hw hz
    exact color.injective ((hColor w hw).trans (hColor z hz).symm)
  · intro w c hw hc
    obtain ⟨z, hz, hcz⟩ := Finset.mem_map.mp hc
    have he : z = w := color.injective (hcz.trans (hColor w hw).symm)
    have hEmpty := (hNone w).mpr (he ▸ hz)
    have hPaint : paint w = some c := hw
    rw [hPaint] at hEmpty
    cases hEmpty

/-- At a fixed target, every active internal arc comes from a distinct
potential reject neighbor. -/
theorem card_potentialRoundArcs_le_potentialRejectNeighbors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (v : V) :
    ((potentialRoundArcs W U (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v).card ≤
      (P.potentialRejectNeighbors label W U v).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun e : P.InternalArc j => e.val.1)
  · intro e he
    obtain ⟨hPotential, hTarget⟩ := Finset.mem_filter.mp he
    obtain ⟨_, hSlot, hLabel⟩ := Finset.mem_filter.mp hPotential
    have hNear : e.val.1 ∈ G.neighborFinset v :=
      (G.mem_neighborFinset _ _).mpr (hTarget ▸ e.property.1.symm)
    have hColor : label v e.val.1 ∈ U := hTarget ▸ hLabel
    have hClass : P.classOf e.val.1 ∈ W.map (Function.Embedding.sigmaMk j) :=
      Finset.mem_map.mpr ⟨_, hSlot, P.internalArcSource_eq_classOf j e⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hNear, hClass⟩, hColor⟩
  · intro e he f hf hSource
    apply Subtype.ext
    exact Prod.ext hSource ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

/-- For a target inside the dense group, every potential reject neighbor
is represented by its oriented internal arc. -/
theorem card_potentialRoundArcs_eq_potentialRejectNeighbors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (v : V) (hv : v ∈ P.block j) :
    ((potentialRoundArcs W U (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v).card =
      (P.potentialRejectNeighbors label W U v).card := by
  apply (P.card_potentialRoundArcs_le_potentialRejectNeighbors label j v).antisymm
  apply Finset.card_le_card_of_surjOn (fun e : P.InternalArc j => e.val.1)
  intro u hu
  obtain ⟨hNeighbors, hc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
  obtain ⟨hNear, hSlot⟩ := Finset.mem_filter.mp hNeighbors
  obtain ⟨w, hw, hClass⟩ := Finset.mem_map.mp hSlot
  have huBlock : u ∈ P.block j := (P.memBlock j u).mpr ((congrArg Sigma.fst hClass).symm)
  let e : P.InternalArc j := ⟨(u, v), ((G.mem_neighborFinset _ _).mp hNear).symm, huBlock, hv⟩
  have heSource : P.internalArcSource j e = w :=
    sigma_mk_injective ((P.internalArcSource_eq_classOf j e).trans hClass.symm)
  have heSlot : P.internalArcSource j e ∈ W := heSource.symm ▸ hw
  exact ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heSlot, hc⟩, rfl⟩), rfl⟩

theorem card_potentialRoundArcs_le_of_cap_on_block (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (cap : ℕ) (hCap : ∀ v ∈ P.block j, (P.potentialRejectNeighbors label W U v).card ≤ cap) (v : V) :
    ((potentialRoundArcs W U (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v).card ≤ cap := by
  by_cases h : v ∈ P.block j
  · rw [P.card_potentialRoundArcs_eq_potentialRejectNeighbors label j v h]
    exact hCap v h
  · have hEmpty : ((potentialRoundArcs W U (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
        (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun e he => h ((Finset.mem_filter.mp he).2 ▸ e.property.2.2)
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _

/-- Any reject proposed by a matching is one of the potential rejects
of the current uncolored slots and unused colors. -/
theorem card_proposedRejects_le_potentialRejectNeighbors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (matching : W ≃ U) (v : V) :
    ((proposedRejects matching (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v).card ≤
      (P.potentialRejectNeighbors label W U v).card := by
  apply Nat.le_trans ?_ (P.card_potentialRoundArcs_le_potentialRejectNeighbors label j v)
  exact Finset.card_le_card (Finset.filter_subset_filter _ (proposedRejects_subset_potentialRoundArcs matching
    Finset.univ (P.internalArcSource j) (fun e => label e.val.2 e.val.1)))

/-- The potential-reject cap limits the first round before any thinning
or reject screening is applied. -/
theorem card_initialDenseProposedRejects_lt (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (v : V)
    (matching : ↥(P.uncoloredGroupClasses label gap limit F seed sample j) ≃
      ↥(P.unusedSampledColors label gap limit F seed sample j))
    (cap : ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
      3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :
    (((proposedRejects matching (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v).card : ℝ) <
      3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ) := by
  apply lt_of_le_of_lt _ cap
  exact_mod_cast P.card_proposedRejects_le_potentialRejectNeighbors label j matching v

private theorem internalArc_target_color_injective (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w) :
    Set.InjOn (fun (e : P.InternalArc j) => (e.val.2, label e.val.2 e.val.1))
      (Finset.univ : Finset (P.InternalArc j)) := by
  intro e _ f _ he
  have hv : e.val.2 = f.val.2 := congrArg Prod.fst he
  have hl : label e.val.2 e.val.1 = label f.val.2 f.val.1 := congrArg Prod.snd he
  have hu : e.val.1 = f.val.1 := by
    by_contra hn
    apply proper e.val.2 e.val.1 f.val.1 e.property.1.symm (by rw [hv]; exact f.property.1.symm) hn
    rw [hv] at hl
    rw [hv]
    exact hl
  exact Subtype.ext (Prod.ext hu hv)

private theorem card_potentialArcs_at_target_fibers_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (W : Finset (P.Slot j)) (U : Finset (Fin (d + 1))) (v : V) :
    let active := (potentialRoundArcs W U (Finset.univ : Finset (P.InternalArc j))
      (P.internalArcSource j) (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v
    (∀ w, (active.filter fun e => P.internalArcSource j e = w).card ≤ 2) ∧
    (∀ c, (active.filter fun e => label e.val.2 e.val.1 = c).card ≤ 1) := by
  classical
  dsimp only
  constructor
  · intro w
    refine (Finset.card_le_card_of_injOn (t := P.vertices ⟨j, w⟩) (fun e : P.InternalArc j => e.val.1)
      ?_ ?_).trans (P.class_properties ⟨j, w⟩).1
    · intro e he
      have hSlot := (Finset.mem_filter.mp he).2
      have hSource : Sigma.mk j w = P.classOf e.val.1 := by
        rw [← hSlot]
        exact P.internalArcSource_eq_classOf j e
      exact hSource.symm ▸ P.cover e.val.1
    · intro e he f hf hu
      have heAt := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hfAt := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      exact Subtype.ext (Prod.ext hu (heAt.trans hfAt.symm))
  · intro c
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨he', heColor⟩ := Finset.mem_filter.mp he
    obtain ⟨hf', hfColor⟩ := Finset.mem_filter.mp hf
    exact P.internalArc_target_color_injective label j proper (Finset.mem_univ _) (Finset.mem_univ _)
      (Prod.ext ((Finset.mem_filter.mp he').2.trans (Finset.mem_filter.mp hf').2.symm)
        (heColor.trans hfColor.symm))

theorem card_internalArcs_from_class_color_le_two (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (w : P.Slot j) (c : Fin (d + 1)) :
    ((Finset.univ : Finset (P.InternalArc j)).filter fun e =>
      P.internalArcSource j e = w ∧ label e.val.2 e.val.1 = c).card ≤ 2 := by
  classical
  refine (Finset.card_le_card_of_injOn (t := P.vertices ⟨j, w⟩) (fun e : P.InternalArc j => e.val.1)
    ?_ ?_).trans (P.class_properties ⟨j, w⟩).1
  · intro e he
    have hSlot := (Finset.mem_filter.mp he).2.1
    have hSource : Sigma.mk j w = P.classOf e.val.1 := by
      rw [← hSlot]
      exact P.internalArcSource_eq_classOf j e
    exact hSource.symm ▸ P.cover e.val.1
  · intro e he f hf hu
    change e.val.1 = f.val.1 at hu
    have heColor : label e.val.1 e.val.2 = c :=
      (symmetric _ _ e.property.1).trans (Finset.mem_filter.mp he).2.2
    have hfColor : label f.val.1 f.val.2 = c :=
      (symmetric _ _ f.property.1).trans (Finset.mem_filter.mp hf).2.2
    have hv : e.val.2 = f.val.2 := by
      by_contra hn
      apply proper e.val.1 e.val.2 f.val.2 e.property.1 (by rw [hu]; exact f.property.1) hn
      exact heColor.trans (by rw [hu]; exact hfColor.symm)
    exact Subtype.ext (Prod.ext hu hv)

/-- The graph hypotheses give the one-arc-per-target-color and
two-arcs-per-class-color bounds used in the random dense round. -/
theorem dense_selected_overload_probability_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (reference : W ≃ U) (w : W) (c : U) (threshold : ℕ)
    (hThreshold : 2 ≤ threshold) (hSize : 2 ≤ U.card) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let μ := uniformMatching reference
    (μ.real {f | f w = c ∧ ∃ e ∈ arcs, P.internalArcSource j e = w.val ∧ arcColor e = c.val ∧
      threshold ≤ ((proposedRejects f arcs (P.internalArcSource j) arcColor).filter
        fun r => target r = target e).card}) / μ.real {f | f w = c} ≤ 4 / ((threshold - 1 : ℕ) : ℝ) := by
  classical
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  exact selected_overload_probability_le reference arcs (P.internalArcSource j) target arcColor
    (P.internalArc_target_color_injective label j proper) w c threshold hThreshold hSize
    (P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)

/-- For each allowed class–color match in an internal round, an independent
coin gives the common conditional retention probability `199 / 200`. -/
theorem exists_dense_selected_retention_coin (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (reference : W ≃ U) (w : W) (c : U) (threshold : ℕ)
    (hThreshold : 1601 ≤ threshold) (hSize : 2 ≤ U.card) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let μ := uniformMatching reference
    let chosen : Set (W ≃ U) := {f | f w = c}
    let bad : Set (W ≃ U) := {f | f w = c ∧ ∃ e ∈ arcs, P.internalArcSource j e = w.val ∧ arcColor e = c.val ∧
      threshold ≤ ((proposedRejects f arcs (P.internalArcSource j) arcColor).filter
        fun r => target r = target e).card}
    ∃ p : unitInterval, (μ.prod (ProbabilityTheory.bernoulliMeasure true false p)).real
      ((chosen \ bad) ×ˢ {true}) / μ.real chosen = 199 / 200 := by
  classical
  exact exists_selected_retention_coin reference (Finset.univ : Finset (P.InternalArc j))
    (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1)
    (P.internalArc_target_color_injective label j proper) w c threshold hThreshold hSize
    (P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)

/-- With balanced allowed rows, an internal round has a joint coin law
and the same exact expectation for the slots and colors left over. -/
theorem exists_balanced_dense_round (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (hThreshold : 1601 ≤ threshold) (hSize : 2 ≤ U.card)
    (hForbidden : ∀ e : P.InternalArc j, e.val.2 ∈ priorRejects.image (fun r => r.val.2) →
      label e.val.2 e.val.1 ∈ forbidden (P.internalArcSource j e))
    (m : ℕ) (balance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = m) :
    let kept := roundKeptSlots (W := W) (U := U) (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    ∃ p : W → U → unitInterval,
      (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
        (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) ∧
      (∫ out, ((W \ usedSlots (kept out)).card : ℝ) ∂(roundLaw reference p)) = (W.card : ℝ) - (199 / 200 : ℝ) * m ∧
      (∫ out, ((U \ usedColors out.1 (kept out)).card : ℝ) ∂(roundLaw reference p)) =
        (W.card : ℝ) - (199 / 200 : ℝ) * m := by
  classical
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  obtain ⟨p, hProb⟩ := exists_round_coins reference arcs source target arcColor
    (P.internalArc_target_color_injective label j proper) priorRejects threshold forbidden hThreshold hSize
    (fun w c => P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)
    (fun e _ => hForbidden e)
  exact ⟨p, hProb, integral_remaining_cards_of_balanced_rows reference p arcs source target arcColor
    priorRejects threshold forbidden m (by omega) balance hProb⟩

/-- For a balanced round on an actual dense group, the same choice of
coins gives the specified retention marginals and a lower-tail bound on
the number kept, stated here as an upper tail for the number left. -/
theorem exists_balanced_dense_round_with_tail (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (hThreshold : 1601 ≤ threshold) (hSize : 2 ≤ U.card)
    (hForbidden : ∀ e : P.InternalArc j, e.val.2 ∈ priorRejects.image (fun r => r.val.2) →
      label e.val.2 e.val.1 ∈ forbidden (P.internalArcSource j e))
    (m : ℕ) (balance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = m) :
    let kept := roundKeptSlots (W := W) (U := U) (Finset.univ : Finset (P.InternalArc j))
      (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1)
      priorRejects threshold forbidden
    let cost : ℝ := (2 + 4 * (threshold - 1) : ℕ)
    ∃ p : W → U → unitInterval,
      (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
        (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) ∧
      ∀ matchingDev coinDev : ℝ, 0 ≤ matchingDev → 0 ≤ coinDev →
        (roundLaw reference p).real {out | (W.card : ℝ) - (199 / 200 : ℝ) * m + matchingDev + coinDev ≤
          ((W \ usedSlots (kept out)).card : ℝ)} ≤
          Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
          Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (1 / 4)))) := by
  classical
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
  obtain ⟨p, hProb, _, _⟩ := P.exists_balanced_dense_round label j proper symmetric reference
    priorRejects threshold forbidden hThreshold hSize hForbidden m balance
  refine ⟨p, hProb, ?_⟩
  intro matchingDev coinDev hMatching hCoin
  have hMean := integral_card_roundKeptSlots_of_balanced_rows reference p arcs source target arcColor
    priorRejects threshold forbidden m (by omega) balance hProb
  have hTail := measureReal_roundKeptSlots_below_mean_le reference p arcs source target arcColor
    priorRejects threshold forbidden
    (fun w c => P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)
    matchingDev coinDev hMatching hCoin
  dsimp only at hTail
  rw [hMean] at hTail
  have hEvent :
      {out | (W.card : ℝ) - (199 / 200 : ℝ) * m + matchingDev + coinDev ≤
        ((W \ usedSlots (kept out)).card : ℝ)} =
      {out | matchingDev + coinDev ≤ (199 / 200 : ℝ) * m - ((kept out).card : ℝ)} := by
    ext out
    have hSub : usedSlots (kept out) ⊆ W := by
      intro w hw
      obtain ⟨s, _, rfl⟩ := mem_usedSlots.mp hw
      exact s.property
    change ((W.card : ℝ) - (199 / 200 : ℝ) * m + matchingDev + coinDev ≤
      ((W \ usedSlots (kept out)).card : ℝ)) ↔
        matchingDev + coinDev ≤ (199 / 200 : ℝ) * m - ((kept out).card : ℝ)
    rw [Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub),
      usedSlots, Finset.card_map]
    constructor <;> intro h <;> linarith
  rw [hEvent]
  exact hTail

/-- Small forbidden degrees suffice to choose a balanced adjustment and
run a round. The adjustment preserves every old exclusion and balances
the number of allowed partners for unused colors as well as classes. -/
theorem exists_adjusted_dense_round_with_tail (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (hThreshold : 1601 ≤ threshold) (hSize : 2 ≤ U.card)
    (hForbidden : ∀ e : P.InternalArc j, e.val.2 ∈ priorRejects.image (fun r => r.val.2) →
      label e.val.2 e.val.1 ∈ forbidden (P.internalArcSource j e))
    (t : ℕ) (hSparse : 9 * t ≤ W.card)
    (hRows : ∀ w : W, (roundForbiddenColors (U := U) forbidden w).card ≤ t)
    (hCols : ∀ c : U, (roundForbiddenSlots (W := W) forbidden c).card ≤ t) :
    let cost : ℝ := (2 + 4 * (threshold - 1) : ℕ)
    ∃ adjusted : P.Slot j → Finset (Fin (d + 1)),
      let kept := roundKeptSlots (W := W) (U := U) (Finset.univ : Finset (P.InternalArc j))
        (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1)
        priorRejects threshold adjusted
      (∀ w, forbidden w ⊆ adjusted w) ∧
      (∀ w : W, (roundAllowedColors (U := U) adjusted w).card = U.card - 2 * t) ∧
      (∀ c : U, (roundAllowedSlots (W := W) adjusted c).card = W.card - 2 * t) ∧
      ∃ p : W → U → unitInterval,
        (∀ (w : W) (c : U), c.val ∉ adjusted w.val →
          (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) ∧
        ∀ matchingDev coinDev : ℝ, 0 ≤ matchingDev → 0 ≤ coinDev →
          (roundLaw reference p).real
            {out | (W.card : ℝ) - (199 / 200 : ℝ) * ((U.card - 2 * t : ℕ) : ℝ) +
              matchingDev + coinDev ≤ ((W \ usedSlots (kept out)).card : ℝ)} ≤
            Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
            Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (1 / 4)))) := by
  obtain ⟨adjusted, hExtend, hRowBalance, hColBalance⟩ :=
    exists_balanced_forbidden reference forbidden t hSparse hRows hCols
  exact ⟨adjusted, hExtend, hRowBalance, hColBalance,
    P.exists_balanced_dense_round_with_tail label j proper symmetric reference priorRejects threshold
      adjusted hThreshold hSize (fun e he => hExtend _ (hForbidden e he)) _ hRowBalance⟩

/-- The active potential reject bound of a dense group controls the
expected contribution of newly activated targets to each forbidden degree. -/
theorem integral_internal_new_forbidden_degrees_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (p : W → U → unitInterval) (priorRejects : Finset (P.InternalArc j))
    (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (potentialCap : ℕ) (hSize : 0 < U.card)
    (cap : ∀ v, (P.potentialRejectNeighbors label W U v).card ≤ potentialCap) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
    let active := potentialRoundArcs W U arcs source arcColor
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target arcColor priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) →
    (∀ w : W, (∫ out, ((rejectTargetShadow (active.filter fun e => source e = w.val) target arcColor
      (fresh out)).card : ℝ) ∂(roundLaw reference p)) ≤ (199 / 100 : ℝ) * potentialCap) ∧
    (∀ c : U, (∫ out, ((rejectTargetShadow (active.filter fun e => arcColor e = c.val) target source
      (fresh out)).card : ℝ) ∂(roundLaw reference p)) ≤ (199 / 100 : ℝ) * potentialCap) := by
  dsimp only
  intro keptPair
  exact integral_new_forbidden_degrees_le reference p Finset.univ (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden potentialCap hSize
    (fun w c => P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)
    (fun v => (P.card_potentialRoundArcs_le_potentialRejectNeighbors label j v).trans (cap v)) keptPair

/-- The expected next forbidden degrees on a dense group are controlled
by the unadjusted degrees and the current potential reject cap. -/
theorem integral_internal_next_forbidden_degrees_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (p : W → U → unitInterval) (priorRejects : Finset (P.InternalArc j))
    (threshold : ℕ) (old adjusted : P.Slot j → Finset (Fin (d + 1)))
    (potentialCap m : ℕ) (hSize : 0 < U.card)
    (cap : ∀ v, (P.potentialRejectNeighbors label W U v).card ≤ potentialCap)
    (hForbidden : ∀ e : P.InternalArc j, e.val.2 ∈ priorRejects.image (fun r => r.val.2) →
      label e.val.2 e.val.1 ∈ old (P.internalArcSource j e))
    (rowBalance : ∀ w : W, (roundAllowedColors (U := U) adjusted w).card = m)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) adjusted c).card = m) :
    let μ := roundLaw reference p
    let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold adjusted
    let nextArcs (out : RoundOutcome W U) := potentialRoundArcs (W \ usedSlots (kept out))
      (U \ usedColors out.1 (kept out)) arcs source arcColor
    let nextRejects (out : RoundOutcome W U) := priorRejects ∪
      roundAcceptedRejects arcs source target arcColor priorRejects threshold adjusted out
    (∀ (w : W) (c : U), c.val ∉ adjusted w.val →
      μ.real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    (∀ w : W, (∫ out,
      ((rejectTargetShadow ((nextArcs out).filter fun e => source e = w.val) target arcColor
        (nextRejects out)).card : ℝ) ∂μ) ≤
      ((roundForbiddenColors (U := U) old w).card : ℝ) * survival + (199 / 100 : ℝ) * potentialCap) ∧
    (∀ c : U, (∫ out,
      ((rejectTargetShadow ((nextArcs out).filter fun e => arcColor e = c.val) target source
        (nextRejects out)).card : ℝ) ∂μ) ≤
      ((roundForbiddenSlots (W := W) old c).card : ℝ) * survival + (199 / 100 : ℝ) * potentialCap) := by
  dsimp only
  intro keptPair
  exact integral_next_forbidden_degrees_le reference p Finset.univ (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold old adjusted
    potentialCap m hSize (fun e _ => hForbidden e) rowBalance colBalance
    (fun w c => P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)
    (fun v => (P.card_potentialRoundArcs_le_potentialRejectNeighbors label j v).trans (cap v)) keptPair

/-- With the balanced forbidden degree, the expected potential reject
count of each target in the group drops by at least a factor of seventy. -/
theorem integral_potentialRejectNeighbors_after_round_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (p : W → U → unitInterval) (priorRejects : Finset (P.InternalArc j))
    (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1))) (t : ℕ)
    (hPadding : denseRoundPaddingAdmissible U.card t)
    (rowBalance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = U.card - 2 * t)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) forbidden c).card = W.card - 2 * t)
    (v : V) (hv : v ∈ P.block j) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    (∫ out, ((P.potentialRejectNeighbors label (W \ usedSlots (kept out))
      (U \ usedColors out.1 (kept out)) v).card : ℝ) ∂(roundLaw reference p)) ≤
      ((P.potentialRejectNeighbors label W U v).card : ℝ) / 70 := by
  dsimp only
  intro keptPair
  have hCard : W.card = U.card := by simpa only [Fintype.card_coe] using Fintype.card_congr reference
  have hRows (w : W) : (roundForbiddenColors (U := U) forbidden w).card = 2 * t := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U))
      (fun c => c.val ∈ forbidden w.val)
    change (roundForbiddenColors (U := U) forbidden w).card + (roundAllowedColors (U := U) forbidden w).card = _ at h
    rw [rowBalance w, Finset.card_univ, Fintype.card_coe] at h
    rcases hPadding with ⟨_, hSmall⟩ | ⟨_, hLarge⟩ <;> omega
  have hCols (c : U) : (roundForbiddenSlots (W := W) forbidden c).card = 2 * t := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (fun w => c.val ∈ forbidden w.val)
    change (roundForbiddenSlots (W := W) forbidden c).card + (roundAllowedSlots (W := W) forbidden c).card = _ at h
    rw [colBalance c, Finset.card_univ, Fintype.card_coe, hCard] at h
    rcases hPadding with ⟨_, hSmall⟩ | ⟨_, hLarge⟩ <;> omega
  have h := integral_card_remaining_potentialRoundArcs_le reference p
    (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j) (fun e => e.val.2)
    (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden v (fun w c => by
      rw [hRows w, hCols c]
      rcases hPadding with ⟨hn, ht⟩ | ⟨hn, ht⟩
      · exact Or.inl ⟨hn, by omega, by omega⟩
      · exact Or.inr ⟨hn, by omega, by omega⟩) keptPair
  dsimp only at h
  simp_rw [P.card_potentialRoundArcs_eq_potentialRejectNeighbors label j v hv] at h
  exact h

private theorem card_survivingArcs_eq_potentialRejectNeighbors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (f : W ≃ U) (kept : Finset W)
    (v : V) (hv : v ∈ P.block j) :
    let active := (potentialRoundArcs W U (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => label e.val.2 e.val.1)).filter fun e => e.val.2 = v
    (survivingArcs active (P.internalArcSource j) (fun e => label e.val.2 e.val.1) f kept).card =
      (P.potentialRejectNeighbors label (W \ usedSlots kept) (U \ usedColors f kept) v).card := by
  dsimp only
  rw [survivingArcs_potentialRoundArcs_eq]
  exact P.card_potentialRoundArcs_eq_potentialRejectNeighbors label j v hv

/-- The potential reject count at an internal vertex has a uniform
matching-swap bound for every coin table. -/
theorem abs_potentialRejectNeighbors_after_round_sub_swap_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (matching : W ≃ U)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (v : V) (hv : v ∈ P.block j) (a b : W) (bits : W × U → Bool) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let kept := roundKeptSlots (W := W) (U := U) arcs (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    let count (out : RoundOutcome W U) : ℝ :=
      (P.potentialRejectNeighbors label (W \ usedSlots (kept out)) (U \ usedColors out.1 (kept out)) v).card
    |count (matching, bits) - count ((Equiv.swap a b).trans matching, bits)| ≤
      (3 * (2 + 4 * (threshold - 1)) + 2 : ℕ) := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let active := (potentialRoundArcs W U arcs source arcColor).filter fun e => target e = v
  obtain ⟨hRows, hCols⟩ := P.card_potentialArcs_at_target_fibers_le label j proper W U v
  have h := abs_card_survivingArcs_sub_swap_le active arcs source target arcColor priorRejects threshold
    forbidden matching a b bits
    (fun w c => P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val) hRows hCols
  have hCount (f : W ≃ U) (kept : Finset W) :
      (survivingArcs active source arcColor f kept).card =
        (P.potentialRejectNeighbors label (W \ usedSlots kept) (U \ usedColors f kept) v).card :=
    P.card_survivingArcs_eq_potentialRejectNeighbors label j f kept v hv
  dsimp only at h
  simp_rw [hCount] at h
  exact h

/-- With a fixed matching, one slot's coin changes at most three
potential rejects at an internal vertex. -/
theorem abs_potentialRejectNeighbors_after_round_sub_coin_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (matching : W ≃ U)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (v : V) (hv : v ∈ P.block j) (w : W) (firstBits secondBits : W × U → Bool)
    (hAgree : ∀ z : W, z ≠ w → firstBits (z, matching z) = secondBits (z, matching z)) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let kept := roundKeptSlots (W := W) (U := U) arcs (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    let count (bits : W × U → Bool) : ℝ :=
      (P.potentialRejectNeighbors label (W \ usedSlots (kept (matching, bits)))
        (U \ usedColors matching (kept (matching, bits))) v).card
    |count firstBits - count secondBits| ≤ 3 := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let active := (potentialRoundArcs W U arcs source arcColor).filter fun e => target e = v
  obtain ⟨hRows, hCols⟩ := P.card_potentialArcs_at_target_fibers_le label j proper W U v
  have h := abs_card_survivingArcs_sub_coin_le active arcs source target arcColor priorRejects threshold
    forbidden matching w firstBits secondBits hAgree hRows hCols
  have hCount (kept : Finset W) :
      (survivingArcs active source arcColor matching kept).card =
        (P.potentialRejectNeighbors label (W \ usedSlots kept) (U \ usedColors matching kept) v).card :=
    P.card_survivingArcs_eq_potentialRejectNeighbors label j matching kept v hv
  dsimp only at h
  simp_rw [hCount] at h
  exact h

/-- The probability of exceeding the one-round potential-reject
expectation bound by the sum of two deviations is exponentially small. -/
theorem measureReal_potentialRejectNeighbors_after_round_ge_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (p : W → U → unitInterval) (priorRejects : Finset (P.InternalArc j))
    (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1))) (t : ℕ)
    (hPadding : denseRoundPaddingAdmissible U.card t)
    (rowBalance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = U.card - 2 * t)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) forbidden c).card = W.card - 2 * t)
    (v : V) (hv : v ∈ P.block j) (matchingDev coinDev : ℝ)
    (hMatching : 0 ≤ matchingDev) (hCoin : 0 ≤ coinDev) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let kept := roundKeptSlots (W := W) (U := U) arcs (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    let count (out : RoundOutcome W U) : ℝ :=
      (P.potentialRejectNeighbors label (W \ usedSlots (kept out)) (U \ usedColors out.1 (kept out)) v).card
    let cost : ℝ := (3 * (2 + 4 * (threshold - 1)) + 2 : ℕ)
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    (roundLaw reference p).real {out | ((P.potentialRejectNeighbors label W U v).card : ℝ) / 70 +
      (matchingDev + coinDev) ≤ count out} ≤
      Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
        Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (3 / 2) ^ 2))) := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
  let count (out : RoundOutcome W U) : ℝ :=
    (P.potentialRejectNeighbors label (W \ usedSlots (kept out)) (U \ usedColors out.1 (kept out)) v).card
  let cost : ℝ := (3 * (2 + 4 * (threshold - 1)) + 2 : ℕ)
  let coinBound := Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (3 / 2) ^ 2)))
  let μ := roundLaw reference p
  dsimp only
  intro keptPair
  have hSwap (f : W ≃ U) (a b : W) (bits : W × U → Bool) :
      |count (f, bits) - count ((Equiv.swap a b).trans f, bits)| ≤ cost :=
    P.abs_potentialRejectNeighbors_after_round_sub_swap_le label j proper symmetric f priorRejects threshold
      forbidden v hv a b bits
  have hCoinTail (f : W ≃ U) :
      (roundCoinLaw p).real {bits | coinDev ≤ count (f, bits) -
        (∫ other, count (f, other) ∂(roundCoinLaw p))} ≤ coinBound := by
    have hDepends (first second : W × U → Bool)
        (h : ∀ w : W, first (w, f w) = second (w, f w)) :
        count (f, first) = count (f, second) := by
      have hKept : kept (f, first) = kept (f, second) :=
        roundKeptSlots_eq_of_selectedCoins_eq arcs source target arcColor priorRejects threshold forbidden
          f first second h
      change ((P.potentialRejectNeighbors label (W \ usedSlots (kept (f, first)))
        (U \ usedColors f (kept (f, first))) v).card : ℝ) = _
      rw [hKept]
    have hDiff (w : W) (first second : W × U → Bool)
        (h : ∀ z : W, z ≠ w → first (z, f z) = second (z, f z)) :
        |count (f, first) - count (f, second)| ≤ (3 : ℝ) :=
      P.abs_potentialRejectNeighbors_after_round_sub_coin_le label j proper f priorRejects threshold
        forbidden v hv w first second h
    have hMGF := hasSubgaussianMGF_roundCoin_score p f (fun bits => count (f, bits)) 3 hDepends hDiff
    have h := hMGF.measure_ge_le hCoin
    simpa only [coinBound, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      NNReal.coe_natCast] using h
  have hMean : (∫ out, count out ∂μ) ≤ ((P.potentialRejectNeighbors label W U v).card : ℝ) / 70 :=
    P.integral_potentialRejectNeighbors_after_round_le label j reference p priorRejects threshold forbidden
      t hPadding rowBalance colBalance v hv keptPair
  refine (measureReal_mono (s₂ := {out | matchingDev + coinDev ≤ count out - (∫ o, count o ∂μ)})
    ?_ (measure_ne_top μ _)).trans
      (measureReal_round_score_above_mean_le reference p count cost matchingDev coinDev coinBound
        hMatching hSwap hCoinTail)
  intro out hOut
  change ((P.potentialRejectNeighbors label W U v).card : ℝ) / 70 +
    (matchingDev + coinDev) ≤ count out at hOut
  change matchingDev + coinDev ≤ count out - (∫ o, count o ∂μ)
  linarith

/-- Both a class row and a color column have exponential upper tails
for the number of freshly forbidden partners. -/
theorem measureReal_internal_new_forbidden_degrees_ge_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (p : W → U → unitInterval) (priorRejects : Finset (P.InternalArc j))
    (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (potentialCap : ℕ) (hSize : 0 < U.card)
    (cap : ∀ v ∈ P.block j, (P.potentialRejectNeighbors label W U v).card ≤ potentialCap)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
    let active := potentialRoundArcs W U arcs source arcColor
    let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 * 2 : ℕ)
    let bound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * matchingCost ^ 2)) +
      Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (2 : ℝ) ^ 2)))
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target arcColor priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) →
    (∀ w : W, (roundLaw reference p).real {out | (199 / 100 : ℝ) * potentialCap + (x + y) ≤
      ((rejectTargetShadow (active.filter fun e => source e = w.val) target arcColor (fresh out)).card : ℝ)}
        ≤ bound) ∧
    (∀ c : U, (roundLaw reference p).real {out | (199 / 100 : ℝ) * potentialCap + (x + y) ≤
      ((rejectTargetShadow (active.filter fun e => arcColor e = c.val) target source (fresh out)).card : ℝ)}
        ≤ bound) := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let active := potentialRoundArcs W U arcs source arcColor
  dsimp only
  intro keptPair
  have hPairs (w : W) (c : U) : (arcs.filter fun e => source e = w.val ∧ arcColor e = c.val).card ≤ 2 :=
    P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val
  obtain ⟨hRows, hCols⟩ := card_potentialRoundArcs_row_col_le arcs source arcColor hPairs
  have hPotential (v : V) : (active.filter fun e => target e = v).card ≤ potentialCap :=
    P.card_potentialRoundArcs_le_of_cap_on_block label j potentialCap cap v
  have hCard : W.card = U.card := by simpa only [Fintype.card_coe] using Fintype.card_congr reference
  constructor
  · intro w
    have hFiber (v : V) : ((active.filter fun e => source e = w.val).filter fun e => target e = v).card ≤ 2 := by
      have h := (P.card_potentialArcs_at_target_fibers_le label j proper W U v).1 w.val
      simpa only [active, source, target, arcColor, arcs, Finset.filter_filter, and_comm] using h
    exact measureReal_newForbiddenShadow_after_round_ge_le arcs source target arcColor priorRejects threshold forbidden
      reference p (active.filter fun e => source e = w.val) arcColor 2 potentialCap hSize (hRows w) hFiber
      hPotential hPairs keptPair x y hx hy
  · intro c
    have hFiber (v : V) : ((active.filter fun e => arcColor e = c.val).filter fun e => target e = v).card ≤ 2 := by
      have h := (P.card_potentialArcs_at_target_fibers_le label j proper W U v).2 c.val
      have hOne : ((active.filter fun e => arcColor e = c.val).filter fun e => target e = v).card ≤ 1 := by
        simpa only [active, source, target, arcColor, arcs, Finset.filter_filter, and_comm] using h
      exact hOne.trans (by decide)
    exact measureReal_newForbiddenShadow_after_round_ge_le arcs source target arcColor priorRejects threshold forbidden
      reference p (active.filter fun e => arcColor e = c.val) source 2 potentialCap hSize (hCard ▸ hCols c) hFiber
      hPotential hPairs keptPair x y hx hy

/-- The next forbidden rows and columns obey the same exponential recurrence. -/
theorem measureReal_internal_next_forbidden_degrees_ge_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U)
    (p : W → U → unitInterval) (priorRejects : Finset (P.InternalArc j))
    (threshold : ℕ) (old adjusted : P.Slot j → Finset (Fin (d + 1)))
    (potentialCap m : ℕ) (hSize : 0 < U.card)
    (cap : ∀ v ∈ P.block j, (P.potentialRejectNeighbors label W U v).card ≤ potentialCap)
    (hForbidden : ∀ e : P.InternalArc j, e.val.2 ∈ priorRejects.image (fun r => r.val.2) →
      label e.val.2 e.val.1 ∈ old (P.internalArcSource j e))
    (rowBalance : ∀ w : W, (roundAllowedColors (U := U) adjusted w).card = m)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) adjusted c).card = m)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let μ := roundLaw reference p
    let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold adjusted
    let nextArcs (out : RoundOutcome W U) := potentialRoundArcs (W \ usedSlots (kept out))
      (U \ usedColors out.1 (kept out)) arcs source arcColor
    let nextRejects (out : RoundOutcome W U) := priorRejects ∪
      roundAcceptedRejects arcs source target arcColor priorRejects threshold adjusted out
    let oldCost : ℝ := (4 + 4 * (threshold - 1) : ℕ)
    let newCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 * 2 : ℕ)
    let oldBound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * oldCost ^ 2)) +
      Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (1 / 4))))
    let newBound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * newCost ^ 2)) +
      Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (2 : ℝ) ^ 2)))
    (∀ (w : W) (c : U), c.val ∉ adjusted w.val →
      μ.real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    (∀ w : W, μ.real {out |
        (((roundForbiddenColors (U := U) old w).card : ℝ) * survival + (x + y)) +
          ((199 / 100 : ℝ) * potentialCap + (x + y)) ≤
        ((rejectTargetShadow ((nextArcs out).filter fun e => source e = w.val) target arcColor
          (nextRejects out)).card : ℝ)} ≤ oldBound + newBound) ∧
    (∀ c : U, μ.real {out |
        (((roundForbiddenSlots (W := W) old c).card : ℝ) * survival + (x + y)) +
          ((199 / 100 : ℝ) * potentialCap + (x + y)) ≤
        ((rejectTargetShadow ((nextArcs out).filter fun e => arcColor e = c.val) target source
          (nextRejects out)).card : ℝ)} ≤ oldBound + newBound) := by
  let arcs := (Finset.univ : Finset (P.InternalArc j))
  let source := P.internalArcSource j
  let target (e : P.InternalArc j) := e.val.2
  let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
  let μ := roundLaw reference p
  let active := potentialRoundArcs W U arcs source arcColor
  let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold adjusted
  let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target arcColor priorRejects threshold adjusted
  let leftSlots (out : RoundOutcome W U) := W \ usedSlots (kept out)
  let leftColors (out : RoundOutcome W U) := U \ usedColors out.1 (kept out)
  let nextArcs (out : RoundOutcome W U) := potentialRoundArcs (leftSlots out) (leftColors out) arcs source arcColor
  let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
  let oldCost : ℝ := (4 + 4 * (threshold - 1) : ℕ)
  let newCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 * 2 : ℕ)
  let oldBound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * oldCost ^ 2)) +
    Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (1 / 4))))
  let newBound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * newCost ^ 2)) +
    Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (2 : ℝ) ^ 2)))
  let newLimit := (199 / 100 : ℝ) * potentialCap + (x + y)
  have hSmaller (out : RoundOutcome W U) : nextArcs out ⊆ active := by
    intro e he
    obtain ⟨heArc, heLeft, heColor⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heArc, (Finset.mem_sdiff.mp heLeft).1, (Finset.mem_sdiff.mp heColor).1⟩
  dsimp only
  intro keptPair
  have hPairs (w : W) (c : U) : (arcs.filter fun e => source e = w.val ∧ arcColor e = c.val).card ≤ 2 :=
    P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val
  obtain ⟨hFreshRows, hFreshCols⟩ := P.measureReal_internal_new_forbidden_degrees_ge_le label j proper symmetric
    reference p priorRejects threshold adjusted potentialCap hSize cap x y hx hy keptPair
  constructor
  · intro w
    let tracked := active.filter fun e => source e = w.val
    let remaining (out : RoundOutcome W U) := (nextArcs out).filter fun e => source e = w.val
    let oldColors := roundForbiddenColors (U := U) old w
    have hOldRow : Set.SurjOn Subtype.val (oldColors : Set U)
        (rejectTargetShadow tracked target arcColor priorRejects : Set (Fin (d + 1))) := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
      obtain ⟨heTracked, hePrior⟩ := Finset.mem_filter.mp he
      obtain ⟨heActive, heSource⟩ := Finset.mem_filter.mp heTracked
      obtain ⟨_, _, heColor⟩ := Finset.mem_filter.mp heActive
      refine ⟨⟨arcColor e, heColor⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
      exact heSource ▸ hForbidden e hePrior
    let oldScore (out : RoundOutcome W U) : ℝ := (oldColors.filter fun c => c.val ∈ leftColors out).card
    let newScore (out : RoundOutcome W U) : ℝ := (rejectTargetShadow tracked target arcColor (fresh out)).card
    let nextScore (out : RoundOutcome W U) : ℝ :=
      (rejectTargetShadow (remaining out) target arcColor (priorRejects ∪ fresh out)).card
    let oldLimit := (oldColors.card : ℝ) * survival + (x + y)
    have hOldTail : μ.real {out | oldLimit ≤ oldScore out} ≤ oldBound :=
      (measureReal_trackedSurvivors_of_balanced_round_ge_le reference p arcs source target arcColor
      priorRejects threshold adjusted m rowBalance colBalance keptPair hPairs ∅ oldColors x y hx hy).2
    have hNewTail : μ.real {out | newLimit ≤ newScore out} ≤ newBound := hFreshRows w
    have hDom (out : RoundOutcome W U) : nextScore out ≤ oldScore out + newScore out := by
      dsimp only [nextScore, oldScore, newScore]
      exact_mod_cast card_rejectTargetShadow_transition_le tracked (remaining out) target arcColor priorRejects
        (fresh out) (leftColors out) Subtype.val oldColors (Finset.filter_subset_filter _ (hSmaller out))
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2) hOldRow
    exact measureReal_ge_le_of_pointwise_add μ nextScore oldScore newScore oldLimit newLimit
      oldBound newBound hDom hOldTail hNewTail
  · intro c
    let tracked := active.filter fun e => arcColor e = c.val
    let remaining (out : RoundOutcome W U) := (nextArcs out).filter fun e => arcColor e = c.val
    let oldSlots := roundForbiddenSlots (W := W) old c
    have hOldCol : Set.SurjOn Subtype.val (oldSlots : Set W)
        (rejectTargetShadow tracked target source priorRejects : Set (P.Slot j)) := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      obtain ⟨heTracked, hePrior⟩ := Finset.mem_filter.mp he
      obtain ⟨heActive, heColor⟩ := Finset.mem_filter.mp heTracked
      obtain ⟨_, heSource, _⟩ := Finset.mem_filter.mp heActive
      refine ⟨⟨source e, heSource⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
      exact heColor ▸ hForbidden e hePrior
    let oldScore (out : RoundOutcome W U) : ℝ := (oldSlots.filter fun w => w.val ∈ leftSlots out).card
    let newScore (out : RoundOutcome W U) : ℝ := (rejectTargetShadow tracked target source (fresh out)).card
    let nextScore (out : RoundOutcome W U) : ℝ :=
      (rejectTargetShadow (remaining out) target source (priorRejects ∪ fresh out)).card
    let oldLimit := (oldSlots.card : ℝ) * survival + (x + y)
    have hOldTail : μ.real {out | oldLimit ≤ oldScore out} ≤ oldBound :=
      (measureReal_trackedSurvivors_of_balanced_round_ge_le reference p arcs source target arcColor
      priorRejects threshold adjusted m rowBalance colBalance keptPair hPairs oldSlots ∅ x y hx hy).1
    have hNewTail : μ.real {out | newLimit ≤ newScore out} ≤ newBound := hFreshCols c
    have hDom (out : RoundOutcome W U) : nextScore out ≤ oldScore out + newScore out := by
      dsimp only [nextScore, oldScore, newScore]
      exact_mod_cast card_rejectTargetShadow_transition_le tracked (remaining out) target source priorRejects
        (fresh out) (leftSlots out) Subtype.val oldSlots (Finset.filter_subset_filter _ (hSmaller out))
        (fun _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1) hOldCol
    exact measureReal_ge_le_of_pointwise_add μ nextScore oldScore newScore oldLimit newLimit
      oldBound newBound hDom hOldTail hNewTail

end MolloyReed.RandomClassColors.InitialClassPartition
