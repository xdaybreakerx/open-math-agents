import InitialColorLocality
import InitialPotentialRejects
import LocalLemma

/-! Simultaneous bounds for repeated colors, uncolored classes, and
potential rejects in Phase 1. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory ProbabilityTheory MolloyReed.Sparsification

attribute [local instance] InitialClassPartition.groupFintype InitialClassPartition.groupDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Sum of the Phase 1 bounds for the repeated-color, uncolored-class, and potential-reject events. -/
noncomputable def initialPhaseFailureBound (d n t : ℕ) : ℝ :=
  Real.exp (-(d : ℝ) / (512 * (144000000 : ℝ) ^ 2)) +
    (Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n) +
    2 * (3 / 4 : ℝ) ^ n + Real.exp (-(d : ℝ) / 32000000000000)

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- One Phase 1 sample meets the repeated-color, uncolored-class, and
potential-reject bounds and avoids additional events with the same local supports. -/
theorem exists_seed_and_sample_avoiding (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (reg : G.IsRegularOfDegree d)
    (large : 4000000 ≤ d) (hd : 0 < d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (F n t : ℕ) (hF : 0 < F) (fraction : d + 1 ≤ F * n)
    (target : 4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
      (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2)
    (lossBudget : 3 * (n : ℝ) ≤ ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ))
    (extra : V → Set (∀ j, P.GroupSample label gap limit j))
    (extraLocal : ∀ x, DependsOn (fun s => s ∈ extra x) (P.initialEventGroups x : Set P.Group))
    (ε : ℝ)
    (extraBound : ∀ x,
      (Measure.pi (P.groupSampleLaw label gap limit
        (fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).1))).real
        (extra x) ≤ ε)
    (smallProb : initialPhaseFailureBound d n t + ε ≤
        1 / (4 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1))) :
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
        ∀ x, (P.groupSampleEquiv label gap limit).symm sample ∉ extra x := by
  classical
  let fit := fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).1
  let law := P.groupSampleLaw label gap limit fit
  let μ := Measure.pi law
  obtain ⟨seed, hSeed, hPr⟩ := P.exists_seed_repeatedColors_tail label gap limit reg large hd
    smallGap smallLimit enough proper symmetric F n t hF fraction target
  let e := P.groupSampleEquiv label gap limit
  let R := P.badRepeatedColors label gap limit F seed (t - n)
  let U := P.badUncoloredGroup label gap limit F seed n
  let Q (x : V) := let j := (P.classOf x).1
    {s | P.dense j ∧ 2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) ≤
      ((P.potentialRejectsFromOmission label gap limit seed (e s) j x).card : ℝ)}
  let base (x : V) := (R x ∪ U x) ∪ Q x
  let A (x : V) := base x ∪ extra x
  let near := closedBall G 12
  have hSize : 10000 ≤ d := by omega
  have hBaseLocal (x : V) :
      DependsOn (fun s => s ∈ base x) (P.initialEventGroups x : Set P.Group) := by
    intro z z' agree
    change ((z ∈ R x ∨ z ∈ U x) ∨ z ∈ Q x) = ((z' ∈ R x ∨ z' ∈ U x) ∨ z' ∈ Q x)
    have hr : (z ∈ R x) = (z' ∈ R x) :=
      P.badRepeatedColors_dependsOn hSize label gap limit F seed (t - n) x agree
    have hu : (z ∈ U x) = (z' ∈ U x) :=
      P.badUncoloredGroup_dependsOn hSize label gap limit F seed n x agree
    have hq : (z ∈ Q x) = (z' ∈ Q x) := by
      let j := (P.classOf x).1
      have hMem : j ∈ P.initialEventGroups x :=
        Finset.mem_image_of_mem _ ((mem_closedBall G).mpr (by simp))
      have h := agree j hMem
      have hCount := P.potentialRejectsFromOmission_eq_of_group_agree label gap limit seed (e z) (e z') j x
        (congrArg Prod.fst h) (congrArg Prod.snd h)
      change (P.dense j ∧ 2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) ≤
        ((P.potentialRejectsFromOmission label gap limit seed (e z) j x).card : ℝ)) =
        (P.dense j ∧ 2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) ≤
          ((P.potentialRejectsFromOmission label gap limit seed (e z') j x).card : ℝ))
      rw [hCount]
    exact congrArg₂ Or (congrArg₂ Or hr hu) hq
  have hLocal (x : V) : DependsOn (fun s => s ∈ A x) (P.initialEventGroups x : Set P.Group) := by
    intro z z' agree
    exact congrArg₂ Or (hBaseLocal x agree) (extraLocal x agree)
  have hSep (x y : V) (_ : x ≠ y) (hFar : y ∉ near x) :
      Disjoint (P.initialEventGroups x) (P.initialEventGroups y) :=
    P.initialEventGroups_disjoint (by omega)
      (lt_of_not_ge fun h => hFar ((mem_closedBall G).mpr h))
  let D := (d + 1) ^ 12
  have hMap (E : Set (P.InitialSample label gap limit)) :
      μ.real (e ⁻¹' E) = (P.initialLaw label gap limit fit).real E := by
    rw [Measure.real, ← Measure.map_apply (measurable_of_countable e) (Set.to_countable E).measurableSet]
    change ((Measure.pi (P.groupSampleLaw label gap limit fit)).map e).real E = _
    rw [P.map_groupSampleEquiv_pi label gap limit fit]
  have hRepeated (x : V) : μ.real (R x) ≤
      Real.exp (-(d : ℝ) / (512 * (144000000 : ℝ) ^ 2)) +
        (Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n) := by
    by_cases hx : P.needsRepeatedColors x
    · let E : Set (P.InitialSample label gap limit) := {sample | (InitialRejects.repeatedColorsIn
        (P.initialTruePaint label gap limit F seed sample) (G.neighborFinset x) Finset.univ).card < t - n}
      have hPreimage : R x = e ⁻¹' E := by
        ext s
        exact and_iff_right hx
      rw [hPreimage, hMap]
      exact hPr x hx
    · have hEmpty : R x = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hx h.1)
      rw [hEmpty, measureReal_empty]
      positivity
  have hPalette (j : P.Group) : (d : ℝ) / 2 ≤ (Fintype.card (P.Palette label gap limit j) : ℝ) := by
    have hl := (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).2.1
    have hn : d ≤ 2 * Fintype.card (P.Palette label gap limit j) := by omega
    have hr : (d : ℝ) ≤ 2 * (Fintype.card (P.Palette label gap limit j) : ℝ) := by exact_mod_cast hn
    linarith
  have hUncolored (x : V) : μ.real (U x) ≤ 2 * (3 / 4 : ℝ) ^ n := by
    let j := (P.classOf x).1
    by_cases hx : P.dense j
    · let E : Set (P.InitialSample label gap limit) :=
        {s | (seed j).card + n ≤ (P.uncoloredGroupClasses label gap limit F seed s j).card}
      have hPreimage : U x = e ⁻¹' E := by
        ext s
        exact and_iff_right hx
      rw [hPreimage, hMap]
      exact P.measureReal_many_uncoloredGroupClasses_le label gap limit F n hd hF fit hPalette
        (fun v => (reg.degree_eq v).le) fraction proper seed j
    · have hEmpty : U x = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hx h.1)
      rw [hEmpty, measureReal_empty]
      positivity
  have hPotential (x : V) : μ.real (Q x) ≤ Real.exp (-(d : ℝ) / 32000000000000) := by
    let j := (P.classOf x).1
    by_cases hx : P.dense j
    · let E : Set (P.InitialSample label gap limit) :=
        {s | 2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) ≤
          ((P.potentialRejectsFromOmission label gap limit seed s j x).card : ℝ)}
      have hPreimage : Q x = e ⁻¹' E := by ext s; exact and_iff_right hx
      rw [hPreimage, hMap]
      have hCount : (seed j).card = d / 5000 := by simpa only [if_pos hx] using hSeed j
      exact P.measureReal_potentialRejectsFromOmission_dense_le label gap limit seed fit j hx x hSize hCount
        (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).2.1 proper
    · have hEmpty : Q x = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hx h.1)
      rw [hEmpty, measureReal_empty]
      positivity
  have hBaseBound (x : V) : μ.real (base x) ≤ initialPhaseFailureBound d n t :=
    (measureReal_union_le (R x ∪ U x) (Q x)).trans
      (add_le_add ((measureReal_union_le (R x) (U x)).trans
        (add_le_add (hRepeated x) (hUncolored x))) (hPotential x))
  have hSmall (x : V) : μ.real (A x) ≤ 1 / (4 * ((D : ℝ) + 1)) :=
    ((measureReal_union_le (base x) (extra x)).trans
      (add_le_add (hBaseBound x) (extraBound x))).trans smallProb
  obtain ⟨s, _, hAvoid⟩ := exists_avoid_pi_of_local_lemma law A P.initialEventGroups near hLocal hSep D
    (closedBall_card_le G d (fun v => (reg.degree_eq v).le) 12) hSmall (fun _ => True) (by simp)
  have hs (x : V) : s ∉ base x := fun h => hAvoid x (Or.inl h)
  have hAllUncolored (j : P.Group) (hj : P.dense j) :
      (P.uncoloredGroupClasses label gap limit F seed (e s) j).card < (seed j).card + n := by
    obtain ⟨data, _⟩ := P.denseData j hj
    have hGroup : (P.classOf data.center).1 = j :=
      (P.memBlock _ _).mp data.cluster.center_mem
    apply Nat.lt_of_not_ge
    intro h
    apply hs data.center
    apply Or.inl
    apply Or.inr
    change P.dense (P.classOf data.center).1 ∧
      (seed (P.classOf data.center).1).card + n ≤
        (P.uncoloredGroupClasses label gap limit F seed (e s) (P.classOf data.center).1).card
    rw [hGroup]
    exact ⟨hj, h⟩
  refine ⟨seed, hSeed, e s, fun x hx => Nat.le_of_not_gt (fun h => hs x (Or.inl (Or.inl ⟨hx, h⟩))),
    hAllUncolored, ?_, fun x => by
      simpa only [e, Equiv.symm_apply_apply] using (fun h => hAvoid x (Or.inr h) : s ∉ extra x)⟩
  intro x hx
  let j := (P.classOf x).1
  have hj : P.dense j := hx
  have hCount : (seed j).card = d / 5000 := by simpa only [if_pos hj] using hSeed j
  have hOmission : ((P.potentialRejectsFromOmission label gap limit seed (e s) j x).card : ℝ) <
      2 * ((seed j).card : ℝ) ^ 2 / (d : ℝ) :=
    lt_of_not_ge (fun h => hs x (Or.inr ⟨hx, h⟩))
  have hLoss : 3 * (n : ℝ) ≤ ((seed j).card : ℝ) ^ 2 / (d : ℝ) := by rwa [hCount]
  simpa only [hCount] using P.card_initialPotentialRejects_lt_of_bounds label gap limit F seed (e s) j x n
    proper (hAllUncolored j hx) hOmission hLoss

open scoped Classical in
/-- Phase 1 can meet the repeated-color, uncolored-class, and potential-reject bounds. -/
theorem exists_seed_and_sample_with_repeatedColors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (reg : G.IsRegularOfDegree d)
    (large : 4000000 ≤ d) (hd : 0 < d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (F n t : ℕ) (hF : 0 < F) (fraction : d + 1 ≤ F * n)
    (target : 4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
      (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2)
    (lossBudget : 3 * (n : ℝ) ≤ ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ))
    (smallProb : initialPhaseFailureBound d n t ≤ 1 / (4 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1))) :
    ∃ seed : ∀ j, Finset (P.Slot j),
      (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
      ∃ sample : P.InitialSample label gap limit,
        (∀ x, P.needsRepeatedColors x →
          t - n ≤ (InitialRejects.repeatedColorsIn (P.initialTruePaint label gap limit F seed sample)
            (G.neighborFinset x) Finset.univ).card) ∧
        (∀ j, P.dense j →
          (P.uncoloredGroupClasses label gap limit F seed sample j).card < (seed j).card + n) ∧
        ∀ x, P.dense (P.classOf x).1 →
          ((P.initialPotentialRejects label gap limit F seed sample (P.classOf x).1 x).card : ℝ) <
            3 * ((d / 5000 : ℕ) : ℝ) ^ 2 / (d : ℝ) := by
  obtain ⟨seed, hSeed, sample, hRepeat, hUncolored, hPotential, _⟩ :=
    P.exists_seed_and_sample_avoiding label gap limit reg large hd smallGap smallLimit enough proper
      symmetric F n t hF fraction target lossBudget (fun _ => ∅) (by
        intro x left right agree
        rfl) 0 (by simp) (by simpa only [add_zero] using smallProb)
  exact ⟨seed, hSeed, sample, hRepeat, hUncolored, hPotential⟩

end MolloyReed.RandomClassColors.InitialClassPartition
