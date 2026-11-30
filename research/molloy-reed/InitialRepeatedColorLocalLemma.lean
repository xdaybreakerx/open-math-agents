import InitialColorLocality
import InitialPotentialRejects
import LocalLemma

/-! Simultaneous bounds for repeated colors, uncolored classes, and
potential rejects in Phase 1. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory ProbabilityTheory MolloyReed.Sparsification

attribute [local instance] InitialClassPartition.groupFintype InitialClassPartition.groupDecidableEq

private theorem indepSet_pi_of_dependsOn {I : Type*} [Fintype I] {T : I → Type*} [∀ i, Finite (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
    (ν : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (ν i)] (s t : Finset I) (sep : Disjoint s t)
    (A B : Set (∀ i, T i)) (hA : DependsOn (fun x => x ∈ A) (s : Set I))
    (hB : DependsOn (fun x => x ∈ B) (t : Set I)) : IndepSet A B (Measure.pi ν) := by
  obtain ⟨a, ha⟩ := dependsOn_iff_exists_comp.mp hA
  obtain ⟨b, hb⟩ := dependsOn_iff_exists_comp.mp hB
  let read (i : I) (x : ∀ j, T j) := x i
  have hRead : iIndepFun read (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hMeas (u : Finset I) : Measurable (fun (x : ∀ i, T i) (j : u) => x j) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)
  have h := (indepFun_iff_indepSet_preimage (hMeas s) (hMeas t)).mp
    (hRead.indepFun_finset s t sep (fun i => measurable_pi_apply i)) {x | a x} {x | b x}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  have hLeft : A = (fun (z : ∀ i, T i) (j : s) => z j) ⁻¹' {x | a x} := by
    ext z
    exact Iff.of_eq (congrFun ha z)
  have hRight : B = (fun (z : ∀ i, T i) (j : t) => z j) ⁻¹' {x | b x} := by
    ext z
    exact Iff.of_eq (congrFun hb z)
  rwa [← hLeft, ← hRight] at h

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

set_option maxHeartbeats 1200000 in
open scoped Classical in
/-- One Phase 1 sample meets the repeated-color, uncolored-class, and
potential-reject bounds when their tails fit the local-lemma bound. -/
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
    (smallProb : Real.exp (-(d : ℝ) / (512 * (144000000 : ℝ) ^ 2)) +
      (Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n) +
      2 * (3 / 4 : ℝ) ^ n + Real.exp (-(d : ℝ) / 32000000000000) ≤
        1 / (4 * ((((d + 1) ^ 12 : ℕ) : ℝ) + 1))) :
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
  let A (x : V) := (R x ∪ U x) ∪ Q x
  let near := closedBall G 12
  have hSize : 10000 ≤ d := by omega
  have hLocal (x : V) : DependsOn (fun s => s ∈ A x) (P.initialEventGroups x : Set P.Group) := by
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
  have hIndep (x : V) (s : Finset V) (_ : x ∉ s) (far : Disjoint s (near x)) :
      IndepSet (A x) (avoidEvents A s) μ := by
    let region := s.biUnion P.initialEventGroups
    have sep : Disjoint (P.initialEventGroups x) region := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hj'
      obtain ⟨y, hy, hjy⟩ := Finset.mem_biUnion.mp hj'
      have hFar : 12 < G.edist x y := lt_of_not_ge (fun h =>
        Finset.disjoint_left.mp far hy ((mem_closedBall G).mpr h))
      exact Finset.disjoint_left.mp (P.initialEventGroups_disjoint (by omega) hFar) hj hjy
    have hAvoid : DependsOn (fun z => z ∈ avoidEvents A s) (region : Set P.Group) := by
      intro z z' agree
      have hs y (hy : y ∈ s) : (z ∈ A y) = (z' ∈ A y) :=
        hLocal y (fun j hj => agree j (Finset.mem_biUnion.mpr ⟨y, hy, hj⟩))
      apply propext
      exact ⟨fun h y hy => Eq.mp (congrArg Not (hs y hy)) (h y hy),
        fun h y hy => Eq.mp (congrArg Not (hs y hy)).symm (h y hy)⟩
    exact indepSet_pi_of_dependsOn law _ region sep _ _ (hLocal x) hAvoid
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
  have hSmall (x : V) : μ.real (A x) ≤ 1 / (4 * ((D : ℝ) + 1)) :=
    ((measureReal_union_le (R x ∪ U x) (Q x)).trans
      (add_le_add ((measureReal_union_le (R x) (U x)).trans
        (add_le_add (hRepeated x) (hUncolored x))) (hPotential x))).trans smallProb
  obtain ⟨p, hp, hp₁, hParam⟩ := localLemma_parameter D
  obtain ⟨s, hs⟩ := exists_avoid_of_local_lemma (μ := μ) A near (fun x => (Set.to_countable (A x)).measurableSet)
    D (closedBall_card_le G d (fun v => (reg.degree_eq v).le) 12) p hp hp₁
    (fun x => (hSmall x).trans hParam) hIndep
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
    hAllUncolored, ?_⟩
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

end MolloyReed.RandomClassColors.InitialClassPartition
