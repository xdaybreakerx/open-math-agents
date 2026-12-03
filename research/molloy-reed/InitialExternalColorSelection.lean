import InitialExternalColorLoad
import InitialRepeatedColorLocalLemma
import InitialTemporaryTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Select the Phase 1 sample with external color coverage and the reserve and reject bounds. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring MolloyReed.Sparsification
open scoped MolloyReed.RandomClassColors.InitialClassPartition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- A source meeting a block lies within distance three of each member
of that block, so its group is already in the Phase 1 event support. -/
theorem externalColorGroups_block_subset_initialEventGroups (P : InitialClassPartition G d)
    (hd : 10000 ≤ d) (x : V) (sources : Finset V) :
    P.externalColorGroups (P.block (P.classOf x).1) sources ⊆ P.initialEventGroups x := by
  intro j hj
  obtain ⟨w, hw, hGroup⟩ := Finset.mem_image.mp hj
  obtain ⟨_, v, hv, hAdj⟩ := Finset.mem_filter.mp hw
  have hNear : G.edist x v ≤ 2 :=
    P.edist_le_two_of_same_group hd ((P.memBlock _ _).mp hv).symm
  have hEdge : G.edist v w ≤ 1 := (G.edist_eq_one_iff_adj.mpr hAdj).le
  have hDist : G.edist x w ≤ 2 + 1 := G.edist_triangle.trans (add_le_add hNear hEdge)
  have hBall : w ∈ closedBall G 5 x :=
    (mem_closedBall G).mpr (hDist.trans (by decide))
  exact Finset.mem_image.mpr ⟨w, hBall, hGroup⟩

/-- The coverage allowance includes the cut contribution and the logarithmic
penalty for all colors and the Phase 1 dependency radius. -/
noncomputable def initialBlockExternalAllowance (G : SimpleGraph V) [DecidableRel G.Adj]
    (d b : ℕ) (target : Finset V) : ℝ :=
  (Real.exp 1 - 1) * ((1 / ((d / 2 : ℕ) : ℝ)) * (cutSize G target : ℝ)) +
    2 * (b : ℝ) * Real.log ((d + 1 : ℝ) * (8 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)))

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- One Phase 1 sample meets the reserve and reject bounds, external
coverage allowance, and temporary-color bounds across logarithmic cutoffs. -/
theorem exists_seed_and_sample_with_externalColorBounds_and_events (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (reg : G.IsRegularOfDegree d)
    (large : 4000000 ≤ d) (hd : 0 < d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (F n t : ℕ) (hF : 0 < F) (fraction : d + 1 ≤ F * n)
    (targetSize : 4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
      (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2)
    (lossBudget : 3 * (n : ℝ) ≤ ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ))
    (b : V → ℕ) (hb : ∀ x, 0 < b x)
    (additional : V → Set (P.InitialGroupChoices label gap limit))
    (hAdditionalLocal : ∀ x, DependsOn (fun s => s ∈ additional x) (P.initialEventGroups x : Set P.Group))
    (additionalBudget : ℝ)
    (hAdditional : ∀ x, (Measure.pi (P.groupSampleLaw label gap limit
      (fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).1))).real
        (additional x) ≤ additionalBudget)
    (smallProb : initialPhaseFailureBound d n t + additionalBudget ≤
      1 / (16 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1))) :
    let target (x : V) := P.block (P.classOf x).1
    let sources (x : V) := (Finset.univ \ target x).filter (fun w => insideDegree G (target x) w ≤ b x)
    ∃ seed : ∀ j, Finset (P.Slot j),
      (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
      ∃ sample : P.InitialSample label gap limit,
        (∀ x, P.needsRepeatedColors x →
          t - n ≤ (InitialRejects.repeatedColorsIn (P.initialTruePaint label gap limit F seed sample)
            (G.neighborFinset x) Finset.univ).card) ∧
        (∀ j, P.dense j →
          (P.uncoloredGroupClasses label gap limit F seed sample j).card < (seed j).card + n) ∧
        (∀ x, P.dense (P.classOf x).1 →
          ((P.initialPotentialRejects label gap limit F seed sample (P.classOf x).1 x).card : ℝ) <
            3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) ∧
        (∀ x c, ((externalColorNeighbors G (target x) (sources x)
          (P.initialTruePaint label gap limit F seed sample) c).card : ℝ) <
            initialBlockExternalAllowance G d (b x) (target x)) ∧
        (∀ x c, ((externalColorNeighbors G (target x) (sources x)
          (P.initialVertexTruePaint label gap limit F seed sample) c).card : ℝ) <
            initialBlockExternalAllowance G d (b x) (target x)) ∧
        (∀ x a, Nat.clog 2 (d + 1) ≤ a → a ≤ d →
          (P.initialVertexTemporary label gap limit F seed sample (P.classOf x).1 a).card < 144 * a) ∧
        ∀ x, (P.groupSampleEquiv label gap limit).symm sample ∉ additional x := by
  classical
  let fit := fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).1
  let μ := Measure.pi (P.groupSampleLaw label gap limit fit)
  let target (x : V) := P.block (P.classOf x).1
  let sources (x : V) := (Finset.univ \ target x).filter (fun w => insideDegree G (target x) w ≤ b x)
  let scale := 8 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)
  let allowance (x : V) := initialBlockExternalAllowance G d (b x) (target x)
  let Ω := ∀ j, P.GroupSample label gap limit j
  let covered (x : V) (c : Fin (d + 1)) (s : Ω) :=
    P.newExternalColorNeighbors (target x) (sources x) (fun _ => Finset.univ) c
      (fun j => P.initialRawGroupColors label gap limit j (s j))
  let event (x : V) (c : Fin (d + 1)) : Set Ω := {s | allowance x ≤ ((covered x c s).card : ℝ)}
  let colorBad (x : V) := ⋃ c, event x c
  let minimum := Nat.clog 2 (d + 1)
  let tempBad := P.badInitialTemporaryHits label gap limit minimum
  let extra (x : V) := (colorBad x ∪ tempBad x) ∪ additional x
  have hColorLocal (x : V) : DependsOn (fun s => s ∈ colorBad x) (P.initialEventGroups x : Set P.Group) := by
    intro left right agree
    have hColor (c : Fin (d + 1)) : (left ∈ event x c) ↔ (right ∈ event x c) := by
      have hCovered : covered x c left = covered x c right :=
        P.initialRawExternalColorNeighbors_dependsOn label gap limit (target x) (sources x) c
          (fun j hj => agree j (P.externalColorGroups_block_subset_initialEventGroups
            (by omega) x (sources x) hj))
      exact Iff.of_eq (congrArg (fun z : Finset V => allowance x ≤ (z.card : ℝ)) hCovered)
    simpa only [colorBad, Set.mem_iUnion] using congrArg Exists (funext fun c => propext (hColor c))
  have hLocal (x : V) : DependsOn (fun s => s ∈ extra x) (P.initialEventGroups x : Set P.Group) := by
    intro left right agree
    exact congrArg₂ Or
      (congrArg₂ Or (hColorLocal x agree)
        (P.badInitialTemporaryHits_dependsOn label gap limit minimum (by omega) x agree))
      (hAdditionalLocal x agree)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hColorScale : 0 < (d + 1 : ℝ) * scale := by positivity
  have hTail (x : V) (c : Fin (d + 1)) : μ.real (event x c) ≤ 1 / ((d + 1 : ℝ) * scale) := by
    have hPalette (j : P.Group) : d / 2 ≤ Fintype.card (P.Palette label gap limit j) := by
      have hSize := (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).2.1
      omega
    have hApart : Disjoint (target x) (sources x) :=
      Finset.disjoint_left.mpr fun w hTarget hSource =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hSource).1).2 hTarget
    refine (P.measureReal_initialRawExternalColorNeighbors_ge_le label gap limit fit (d / 2)
      (by omega) hPalette (target x) (sources x) hApart (b x) (hb x)
      (fun _ hw => (Finset.mem_filter.mp hw).2) c (allowance x)).trans ?_
    have hPos : 0 < (b x : ℝ) := Nat.cast_pos.mpr (hb x)
    have hArg : ((Real.exp 1 - 1) * ((1 / ((d / 2 : ℕ) : ℝ)) * (cutSize G (target x) : ℝ)) -
        allowance x) / (2 * (b x : ℝ)) = -Real.log ((d + 1 : ℝ) * scale) := by
      dsimp only [allowance, initialBlockExternalAllowance, scale]
      field_simp [hPos.ne']
      ring
    rw [hArg, Real.exp_neg, Real.exp_log hColorScale, one_div]
  have hColorBound (x : V) : μ.real (colorBad x) ≤ 1 / scale := by
    calc
      _ ≤ ∑ c, μ.real (event x c) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin (d + 1), 1 / ((d + 1 : ℝ) * scale) :=
        Finset.sum_le_sum fun c _ => hTail x c
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        field_simp
  have hTempBound (x : V) : μ.real (tempBad x) ≤ 1 / (2 * scale) := by
    have hPalette : 0 < Fintype.card (P.Palette label gap limit (P.classOf x).1) := by
      have hSize := (P.palette_bounds label gap limit hd reg smallGap smallLimit enough (P.classOf x).1).2.1
      omega
    refine (P.measureReal_badInitialTemporaryHits_le label gap limit fit minimum x hPalette).trans ?_
    calc
      _ ≤ 1 / (16 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)) := initialTemporaryTail_fits_budget d hd
      _ = _ := by dsimp only [scale]; ring
  have hExtra (x : V) : μ.real (extra x) ≤ (1 / scale + 1 / (2 * scale)) + additionalBudget :=
    (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (hColorBound x) (hTempBound x))) (hAdditional x))
  have hCombined : initialPhaseFailureBound d n t + ((1 / scale + 1 / (2 * scale)) + additionalBudget) ≤
      1 / (4 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)) := by
    rw [add_left_comm]
    refine (add_le_add_right smallProb _).trans_eq ?_
    dsimp only [scale]
    field_simp (disch := positivity)
    ring
  obtain ⟨seed, hSeed, sample, hRepeat, hClasses, hPotential, hAvoid⟩ :=
    P.exists_seed_and_sample_avoiding label gap limit reg large hd smallGap smallLimit enough
      proper symmetric F n t hF fraction targetSize lossBudget extra hLocal
      ((1 / scale + 1 / (2 * scale)) + additionalBudget) hExtra hCombined
  let s := (P.groupSampleEquiv label gap limit).symm sample
  have hs : P.groupSampleEquiv label gap limit s = sample := Equiv.apply_symm_apply _ _
  have hCoverage (paint : V → Option (Fin (d + 1)))
      (hAssigned : ∀ v c, paint v = some c →
        assignedClassColor (P.paletteEmbedding label gap limit) sample.2 (P.classOf v) = c)
      (x : V) (c : Fin (d + 1)) :
      ((externalColorNeighbors G (target x) (sources x) paint c).card : ℝ) < allowance x := by
    have hRaw : ((covered x c s).card : ℝ) < allowance x :=
      lt_of_not_ge fun h => hAvoid x (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨c, h⟩)))
    have hCard := P.card_externalColorNeighbors_le_initialRaw label gap limit s paint
      (fun v c h => by
        change assignedClassColor (P.paletteEmbedding label gap limit)
          (P.groupSampleEquiv label gap limit s).2 (P.classOf v) = c
        rw [hs]
        exact hAssigned v c h) (target x) (sources x) c
    exact (Nat.cast_le.mpr hCard).trans_lt hRaw
  refine ⟨seed, hSeed, sample, hRepeat, hClasses, hPotential,
    hCoverage _ (fun v _ h => P.assignedClassColor_of_initialTruePaint label gap limit F seed sample v h),
    hCoverage _ (fun v c h => ?_), ?_, fun x h => hAvoid x (Or.inr h)⟩
  · exact (P.assignedClassColor_of_initialUnprunedVertexPaint label gap limit seed sample
      (P.initialPrunedVertexPaint_extends_to_unpruned label gap limit F seed sample v c
        (P.initialVertexTruePaint_extends_to_pruned label gap limit F seed sample v c h))).2
  · intro x a ha had
    have hHits : (P.initialTemporaryHits label gap limit s (P.classOf x).1 a).card < 72 * a :=
      lt_of_not_ge fun h => hAvoid x (Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨ha, had⟩, h⟩⟩)))
    have hCard := P.card_initialVertexTemporary_le_hits label gap limit F seed s (P.classOf x).1 a
    rw [hs] at hCard
    omega

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- The Phase 1 sample without any additional bad events. -/
theorem exists_seed_and_sample_with_externalColorBounds (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (reg : G.IsRegularOfDegree d)
    (large : 4000000 ≤ d) (hd : 0 < d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (F n t : ℕ) (hF : 0 < F) (fraction : d + 1 ≤ F * n)
    (targetSize : 4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
      (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2)
    (lossBudget : 3 * (n : ℝ) ≤ ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ))
    (smallProb : initialPhaseFailureBound d n t ≤ 1 / (16 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1)))
    (b : V → ℕ) (hb : ∀ x, 0 < b x) :
    let target (x : V) := P.block (P.classOf x).1
    let sources (x : V) := (Finset.univ \ target x).filter (fun w => insideDegree G (target x) w ≤ b x)
    ∃ seed : ∀ j, Finset (P.Slot j),
      (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
      ∃ sample : P.InitialSample label gap limit,
        (∀ x, P.needsRepeatedColors x →
          t - n ≤ (InitialRejects.repeatedColorsIn (P.initialTruePaint label gap limit F seed sample)
            (G.neighborFinset x) Finset.univ).card) ∧
        (∀ j, P.dense j →
          (P.uncoloredGroupClasses label gap limit F seed sample j).card < (seed j).card + n) ∧
        (∀ x, P.dense (P.classOf x).1 →
          ((P.initialPotentialRejects label gap limit F seed sample (P.classOf x).1 x).card : ℝ) <
            3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ)) ∧
        (∀ x c, ((externalColorNeighbors G (target x) (sources x)
          (P.initialTruePaint label gap limit F seed sample) c).card : ℝ) <
            initialBlockExternalAllowance G d (b x) (target x)) ∧
        (∀ x c, ((externalColorNeighbors G (target x) (sources x)
          (P.initialVertexTruePaint label gap limit F seed sample) c).card : ℝ) <
            initialBlockExternalAllowance G d (b x) (target x)) ∧
        ∀ x a, Nat.clog 2 (d + 1) ≤ a → a ≤ d →
          (P.initialVertexTemporary label gap limit F seed sample (P.classOf x).1 a).card < 144 * a := by
  obtain ⟨seed, hSeed, sample, hRepeat, hClasses, hPotential, hCoverage, hVertex, hTemp, _⟩ :=
    P.exists_seed_and_sample_with_externalColorBounds_and_events label gap limit reg large hd smallGap smallLimit
      enough proper symmetric F n t hF fraction targetSize lossBudget b hb (fun _ => ∅)
      (fun _ _ _ _ => rfl) 0 (by simp) (by simpa using smallProb)
  exact ⟨seed, hSeed, sample, hRepeat, hClasses, hPotential, hCoverage, hVertex, hTemp⟩

open scoped MolloyReed.DenseColoring Classical in
/-- A Phase 1 sample with the baseline coverage bound extends to a proper
Phase 2 coloring with absolute coverage bounds for every block and color. -/
theorem exists_phaseTwo_absolute_externalColorBounds (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 10000 ≤ d) (hF : 0 < F)
    (hDegree : ∀ v, G.degree v ≤ d)
    (hSeed : ∀ j, P.dense j → (seed j).card = d / 5000)
    (hCap : ∀ j, P.dense j → ∀ v ∈ P.block j,
      ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
        3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ))
    (b : V → ℕ) (hb : ∀ v, 0 < b v)
    (hBaseline : ∀ v c,
      let target := P.block (P.classOf v).1
      let sources := (Finset.univ \ target).filter (fun w => insideDegree G target w ≤ b v)
      ((externalColorNeighbors G target sources (P.initialTruePaint label gap limit F seed sample) c).card : ℝ) <
        initialBlockExternalAllowance G d (b v) target) :
    ∃ state : ∀ j, P.DenseState j,
      let before := P.initialPrunedVertexPaint label gap limit F seed sample
      let oldTrue := P.initialTruePaint label gap limit F seed sample
      let paint := phaseTwoTruePaint G (fun v => (P.classOf v).1) label oldTrue before
        (P.assembledDensePaint state)
      (∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j)) ∧
      Extends oldTrue paint ∧ Proper G paint ∧
      (∀ v, (incomingRejects G label paint v).card < 2 * (101 + F) * (20000 * F ^ 2) + threshold) ∧
      ∀ v c,
        let target := P.block (P.classOf v).1
        let sources := (Finset.univ \ target).filter (fun w => insideDegree G target w ≤ b v)
        ((externalColorNeighbors G target sources paint c).card : ℝ) <
          initialBlockExternalAllowance G d (b v) target + phaseTwoBlockExternalAllowance G d (b v) target := by
  obtain ⟨state, hOutcome, hExternal⟩ := P.exists_phaseTwo_block_externalColorBounds label gap limit F seed
    sample threshold proper symmetric hThreshold hd hDegree hSeed hCap b hb
  let groups := fun v => (P.classOf v).1
  let before := P.initialPrunedVertexPaint label gap limit F seed sample
  let oldTrue := P.initialTruePaint label gap limit F seed sample
  let after := P.assembledDensePaint state
  have hBefore : Extends oldTrue before :=
    P.initialTruePaint_extends_to_initialPrunedVertexPaint label gap limit F seed sample
  have hAfter : Extends before after :=
    fun v c h => (hOutcome (groups v)).2.1 (P.classOf v).2 c h
  have hProper := (P.initialTruePaint_proper_and_bounded label gap limit F hF symmetric seed sample).1
  have hInternal := P.assembledDensePaint_internal_proper state
    (fun j _ _ _ h h' => (hOutcome j).1.injective h h')
  refine ⟨state, hOutcome, phaseTwoTruePaint_extends G groups label oldTrue before after hBefore,
    phaseTwoTruePaint_proper G groups label oldTrue before after hBefore hAfter hProper hInternal, ?_, ?_⟩
  · intro v
    exact (card_incomingRejects_phaseTwoTruePaint_le G groups label oldTrue before after hBefore hAfter v).trans_lt
      (Nat.add_lt_add
        (P.card_incomingRejects_initialPrunedVertexPaint_lt label gap limit F hF symmetric seed sample v)
        (P.card_phaseTwoInternalNewRejects_assembledDensePaint_lt label gap limit F seed sample
          state threshold (fun j => (hOutcome j).1) v))
  · intro v c
    exact (hExternal v c).trans (add_lt_add_left (hBaseline v c) _)

/-- The combined coverage allowance for a block with a small external cut. -/
theorem externalAllowances_le_of_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (d b k : ℕ) (hd : 2 ≤ d) (hCut : cutSize G S ≤ 14 * k * d) :
    initialBlockExternalAllowance G d b S + phaseTwoBlockExternalAllowance G d b S ≤
      1000000 * (k : ℝ) + 58 * (b : ℝ) * Real.log (d + 1 : ℝ) := by
  let x := (d : ℝ) + 1
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHalf : 0 < ((d / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRound : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show d ≤ 3 * (d / 2) by omega)
  have hCutR : (cutSize G S : ℝ) ≤ 14 * (k : ℝ) * (d : ℝ) := by exact_mod_cast hCut
  have hFirst : (1 / ((d / 2 : ℕ) : ℝ)) * (cutSize G S : ℝ) ≤ 42 * (k : ℝ) := by
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ hHalf).mpr
    nlinarith only [hCutR, mul_le_mul_of_nonneg_left hRound (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hSecond : ((20000 : ℝ) / d) * (cutSize G S : ℝ) ≤ 280000 * (k : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hdR).mpr
    nlinarith only [hCutR]
  have hExp : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have hFirstCost :=
    mul_le_mul hExp hFirst (by positivity : 0 ≤ (1 / ((d / 2 : ℕ) : ℝ)) * (cutSize G S : ℝ)) (by norm_num)
  have hSecondCost :=
    mul_le_mul hExp hSecond (by positivity : 0 ≤ ((20000 : ℝ) / d) * (cutSize G S : ℝ)) (by norm_num)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (show 2 ≤ d + 1 by omega)
  have hxPos : 0 < x := by linarith
  have hFirstScale : x * (8 * (x ^ 12 + 1)) ≤ x ^ 17 := by
    have hPow : 1 ≤ x ^ 12 := one_le_pow₀ (by linarith)
    have hSixteen : (16 : ℝ) ≤ x ^ 4 := by
      simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num) hx 4
    calc
      _ ≤ x * (8 * (x ^ 12 + x ^ 12)) :=
        mul_le_mul_of_nonneg_left (by linarith) hxPos.le
      _ = 16 * x ^ 13 := by ring
      _ ≤ x ^ 4 * x ^ 13 := mul_le_mul_of_nonneg_right hSixteen (by positivity)
      _ = _ := by rw [← pow_add]
  have hSecondScale : 4 * (x ^ 9 + 1) ≤ x ^ 12 := by
    have hPow : 1 ≤ x ^ 9 := one_le_pow₀ (by linarith)
    have hEight : (8 : ℝ) ≤ x ^ 3 := by
      simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) hx 3
    calc
      _ ≤ 8 * x ^ 9 := by linarith
      _ ≤ x ^ 3 * x ^ 9 := mul_le_mul_of_nonneg_right hEight (by positivity)
      _ = _ := by rw [← pow_add]
  have hLogFirst : Real.log (x * (8 * (x ^ 12 + 1))) ≤ 17 * Real.log x := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity) hFirstScale
  have hLogSecond : Real.log (4 * (x ^ 9 + 1)) ≤ 12 * Real.log x := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity) hSecondScale
  have hLogCosts := mul_le_mul_of_nonneg_left (add_le_add hLogFirst hLogSecond)
    (by positivity : 0 ≤ 2 * (b : ℝ))
  simp only [initialBlockExternalAllowance, phaseTwoBlockExternalAllowance,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  change _ + 2 * (b : ℝ) * Real.log (x * (8 * (x ^ 12 + 1))) +
    (_ + 2 * (b : ℝ) * Real.log (4 * (x ^ 9 + 1))) ≤ 1000000 * (k : ℝ) + 58 * (b : ℝ) * Real.log x
  nlinarith only [hFirstCost, hSecondCost, hLogCosts, Nat.cast_nonneg (α := ℝ) k]

/-- With a polylogarithmic class gap and light sources of degree at most
`d^(7/8)` into the block, the coverage allowance is at most `d^(31/32)`
for all sufficiently large degrees. -/
theorem exists_degree_threshold_for_externalAllowances :
    ∃ D : ℕ, ∀ d ≥ D, ∀ b k : ℕ,
      (b : ℝ) ≤ (d : ℝ) ^ (7 / 8 : ℝ) →
      (k : ℝ) ≤ Real.log (d + 1 : ℝ) ^ 7 →
      1000000 * (k : ℝ) + 58 * (b : ℝ) * Real.log (d + 1 : ℝ) ≤ (d : ℝ) ^ (31 / 32 : ℝ) := by
  have hGap := (isLittleO_log_rpow_rpow_atTop (s := (31 / 32 : ℝ)) 7 (by norm_num)).def
    (c := 1 / 256000000) (by norm_num)
  have hDegree := (isLittleO_log_rpow_atTop (r := (3 / 32 : ℝ)) (by norm_num)).def
    (c := 1 / 232) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp (hGap.and hDegree)
  obtain ⟨N, hN⟩ := exists_nat_gt x₀
  refine ⟨max N 2, ?_⟩
  intro d hd b k hb hk
  have hTwo : (2 : ℝ) ≤ d := by exact_mod_cast (le_max_right N 2).trans hd
  have hD : (0 : ℝ) < d := by linarith
  have hGe : x₀ ≤ (d : ℝ) := hN.le.trans (Nat.cast_le.mpr ((le_max_left N 2).trans hd))
  obtain ⟨hGapNorm, hDegreeNorm⟩ := hx₀ (d : ℝ) hGe
  have hLogNonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hLogPlusNonneg : 0 ≤ Real.log (d + 1 : ℝ) := Real.log_nonneg (by linarith)
  have hLog : Real.log (d + 1 : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    rw [← show Real.log ((d : ℝ) ^ (2 : ℕ)) = 2 * Real.log (d : ℝ) by
      simp only [Real.log_pow, Nat.cast_ofNat]]
    exact Real.log_le_log (by positivity) (by nlinarith only [hTwo, sq_nonneg ((d : ℝ) - 2)])
  have hGapBound : Real.log (d : ℝ) ^ 7 ≤ (1 / 256000000 : ℝ) * (d : ℝ) ^ (31 / 32 : ℝ) := by
    have hSeven : Real.log (d : ℝ) ^ (7 : ℝ) = Real.log (d : ℝ) ^ (7 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log (d : ℝ)) 7
    simpa only [hSeven, Real.norm_of_nonneg (pow_nonneg hLogNonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hD.le _)] using hGapNorm
  have hLogBound : Real.log (d : ℝ) ≤ (1 / 232 : ℝ) * (d : ℝ) ^ (3 / 32 : ℝ) := by
    simpa only [Real.norm_of_nonneg hLogNonneg, Real.norm_of_nonneg (Real.rpow_nonneg hD.le _)]
      using hDegreeNorm
  have hFirst : 1000000 * (k : ℝ) ≤ (1 / 2 : ℝ) * (d : ℝ) ^ (31 / 32 : ℝ) := by
    have hPow := pow_le_pow_left₀ hLogPlusNonneg hLog 7
    rw [mul_pow] at hPow
    nlinarith only [hk, hPow, hGapBound]
  have hSecond : 58 * (b : ℝ) * Real.log (d + 1 : ℝ) ≤
      (1 / 2 : ℝ) * (d : ℝ) ^ (31 / 32 : ℝ) := by
    calc
      _ ≤ 58 * ((d : ℝ) ^ (7 / 8 : ℝ)) * (2 * Real.log (d : ℝ)) := by
        gcongr
      _ ≤ 58 * ((d : ℝ) ^ (7 / 8 : ℝ)) * (2 * ((1 / 232 : ℝ) * (d : ℝ) ^ (3 / 32 : ℝ))) := by
        gcongr
      _ = _ := by
        rw [show (31 / 32 : ℝ) = 7 / 8 + 3 / 32 by norm_num, Real.rpow_add hD]
        ring
  linarith only [hFirst, hSecond]

/-- In near-full dense blocks, the cluster cut bound controls both coverage allowances. -/
theorem externalAllowances_le_of_nearFullBlock (P : InitialClassPartition G d)
    (hd : 2 ≤ d) (reg : G.IsRegularOfDegree d) (j : P.Group) (hDense : P.dense j)
    (k b : ℕ) (hGap : 2000000 * k ≤ d) (hFull : d + 1 ≤ (P.classes j).card + k) :
    initialBlockExternalAllowance G d b (P.block j) +
      phaseTwoBlockExternalAllowance G d b (P.block j) ≤
        1000000 * (k : ℝ) + 58 * (b : ℝ) * Real.log (d + 1 : ℝ) := by
  obtain ⟨data, hClasses⟩ := P.denseData j hDense
  rw [hClasses] at hFull
  obtain ⟨_, _, _, _, _, _, hCut⟩ :=
    MolloyReed.denseCluster_near_full_kernel G d k (by omega) reg data.denseCenter data.cluster
      data.isMatching data.cap data.cappedOrMaximum data.classUpper hFull hGap
  exact externalAllowances_le_of_cut G (P.block j) d b k hd hCut

end MolloyReed.RandomClassColors.InitialClassPartition
