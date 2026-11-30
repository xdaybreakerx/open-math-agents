import InitialPotentialRejects
import DenseRoundConcentration
import DenseRoundNewForbidden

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

private theorem card_internalArcs_from_class_color_le_two (P : InitialClassPartition G d)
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

end MolloyReed.RandomClassColors.InitialClassPartition
