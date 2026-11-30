import InitialRepeatedColors

/-! Counting the eligible pairs that survive the Phase 1 selection of
classes, before drawing the palette assignments. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory

variable {J : Type*} {A : J → Type*}
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- Use a uniform permutation in each group to choose the omitted
classes, with the number omitted fixed by the size of the seed set. -/
def classesAfterOmission (omissionSeed : ∀ j, Finset (A j)) (perm : ∀ j, A j ↪ A j) (j : J) : Finset (A j) :=
  Finset.univ \ (omissionSeed j).map (perm j)

theorem card_classesAfterOmission (omissionSeed : ∀ j, Finset (A j)) (perm : ∀ j, A j ↪ A j) (j : J) :
    (classesAfterOmission omissionSeed perm j).card = Fintype.card (A j) - (omissionSeed j).card := by
  rw [classesAfterOmission, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map, Finset.card_univ]

/-- Omitting at most `⌊d / 5000⌋` of at least `d / 2` classes discards at
most one part in 2500 of the group. -/
theorem omissionFraction_le_of_half_degree {S : Type*} [Fintype S]
    (d : ℕ) (hd : 0 < d) (manyClasses : d ≤ 2 * Fintype.card S) (omissionSeed : Finset S)
    (fewOmitted : omissionSeed.card ≤ d / 5000) :
    (omissionSeed.card : ℝ) / (Fintype.card S : ℝ) ≤ 1 / 2500 := by
  have hCard : 0 < Fintype.card S := by omega
  have hPos : 0 < (Fintype.card S : ℝ) := by exact_mod_cast hCard
  have hOmitted := (Nat.mul_le_mul_right 5000 fewOmitted).trans (Nat.div_mul_le_self d 5000)
  have hOmittedReal : (omissionSeed.card : ℝ) * 5000 ≤ (d : ℝ) := by exact_mod_cast hOmitted
  have hMany : (d : ℝ) ≤ 2 * (Fintype.card S : ℝ) := by exact_mod_cast manyClasses
  apply (div_le_iff₀ hPos).mpr
  linarith

variable [Fintype J]
variable [∀ j, Fintype (A j ↪ A j)] [∀ j, Nonempty (A j ↪ A j)]
variable [∀ j, MeasurableSpace (A j ↪ A j)] [∀ j, MeasurableSingletonClass (A j ↪ A j)]

/-- Each slot is omitted with probability equal to the omitted fraction
in its group. -/
theorem measureReal_class_omitted (omissionSeed : ∀ j, Finset (A j)) (j : J) (w : A j) :
    (uniformGroups A A).real {perm | w ∉ classesAfterOmission omissionSeed perm j} =
      ((omissionSeed j).card : ℝ) / (Fintype.card (A j) : ℝ) := by
  let hit : Set (A j ↪ A j) := {f | w ∈ (omissionSeed j).map f}
  let avoid : Set (A j ↪ A j) := {f | ∀ u ∈ omissionSeed j, f u ≠ w}
  let eval (perm : ∀ k, A k ↪ A k) := perm j
  have hMap : (uniformGroups A A).map eval = uniformInjection (A j) (A j) :=
    (measurePreserving_eval (μ := fun k => uniformInjection (A k) (A k)) j).map_eq
  have hEvent : {perm | w ∉ classesAfterOmission omissionSeed perm j} = eval ⁻¹' hit := by
    ext f
    simp [classesAfterOmission, eval, hit]
  have hHit : hit = avoidᶜ := by
    ext f
    simp only [hit, avoid, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_map]
    push Not
    rfl
  have hPreimage : (uniformGroups A A).real (eval ⁻¹' hit) = ((uniformGroups A A).map eval).real hit := by
    rw [Measure.real, Measure.real, Measure.map_apply (measurable_of_countable eval) (Set.to_countable hit).measurableSet]
  rw [hEvent, hPreimage, hMap, hHit, probReal_compl_eq_one_sub (Set.to_countable avoid).measurableSet]
  change 1 - (uniformInjection (A j) (A j)).real {f | ∀ u ∈ omissionSeed j, f u ≠ w} = _
  rw [measureReal_avoid_color_eq]
  ring

noncomputable def pairsAfterOmission (omissionSeed : ∀ j, Finset (A j)) (pairs : Finset (Sigma A × Sigma A))
    (perm : ∀ j, A j ↪ A j) : Finset (Sigma A × Sigma A) :=
  pairs.filter fun p => p.1.2 ∈ classesAfterOmission omissionSeed perm p.1.1 ∧
    p.2.2 ∈ classesAfterOmission omissionSeed perm p.2.1

/-- An upper bound on the omitted fraction in each group gives a lower
bound on the expected number of eligible pairs after selection. -/
theorem integral_pairsAfterOmission_card_ge (omissionSeed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (q : ℝ)
    (small : ∀ j, ((omissionSeed j).card : ℝ) / (Fintype.card (A j) : ℝ) ≤ q) :
    (1 - 2 * q) * (pairs.card : ℝ) ≤
      ∫ perm, ((pairsAfterOmission omissionSeed pairs perm).card : ℝ) ∂(uniformGroups A A) := by
  classical
  let law := uniformGroups A A
  let event (p : Sigma A × Sigma A) : Set (∀ j, A j ↪ A j) :=
    {f | p.1.2 ∈ classesAfterOmission omissionSeed f p.1.1 ∧ p.2.2 ∈ classesAfterOmission omissionSeed f p.2.1}
  have hEvent (p : Sigma A × Sigma A) : 1 - 2 * q ≤ law.real (event p) := by
    let miss (s : Sigma A) : Set (∀ j, A j ↪ A j) := {f | s.2 ∉ classesAfterOmission omissionSeed f s.1}
    have hFail : (event p)ᶜ = miss p.1 ∪ miss p.2 := by
      ext f
      simp only [event, miss, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
      exact not_and_or
    have hMiss (s : Sigma A) : law.real (miss s) ≤ q :=
      (measureReal_class_omitted omissionSeed s.1 s.2).le.trans (small s.1)
    have hBound : law.real (event p)ᶜ ≤ 2 * q := by
      rw [hFail]
      linarith [measureReal_union_le (μ := law) (miss p.1) (miss p.2), hMiss p.1, hMiss p.2]
    rw [probReal_compl_eq_one_sub (Set.to_countable (event p)).measurableSet] at hBound
    linarith
  have hCount (f : ∀ j, A j ↪ A j) : ((pairsAfterOmission omissionSeed pairs f).card : ℝ) =
      ∑ p ∈ pairs, (event p).indicator (1 : (∀ j, A j ↪ A j) → ℝ) f := by
    simp only [Set.indicator_apply, Pi.one_apply]
    exact (Finset.sum_boole _ _).symm
  simp_rw [hCount]
  have hMeas (p : Sigma A × Sigma A) : MeasurableSet (event p) := (Set.to_countable _).measurableSet
  rw [integral_finsetSum]
  · simp_rw [integral_indicator_one (hMeas _)]
    calc
      _ = ∑ _ ∈ pairs, (1 - 2 * q) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum fun p _ => hEvent p
  · exact fun p _ => (integrable_const (1 : ℝ)).indicator (hMeas p)

/-- The Phase 1 omission count preserves at least `1249 / 1250` of the
eligible pairs in expectation. Groups with no omissions need no size bound. -/
theorem integral_pairsAfterOmission_card_ge_dense_selection (omissionSeed : ∀ j, Finset (A j))
    (pairs : Finset (Sigma A × Sigma A)) (d : ℕ) (hd : 0 < d)
    (limit : ∀ j, (omissionSeed j).card ≤ d / 5000)
    (dense : ∀ j, (omissionSeed j).Nonempty → d ≤ 2 * Fintype.card (A j)) :
    (1249 / 1250 : ℝ) * (pairs.card : ℝ) ≤
      ∫ perm, ((pairsAfterOmission omissionSeed pairs perm).card : ℝ) ∂(uniformGroups A A) := by
  have hSmall (j : J) : ((omissionSeed j).card : ℝ) / (Fintype.card (A j) : ℝ) ≤ 1 / 2500 := by
    by_cases hj : (omissionSeed j).Nonempty
    · exact omissionFraction_le_of_half_degree d hd (dense j hj) _ (limit j)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hj]
  convert integral_pairsAfterOmission_card_ge omissionSeed pairs (1 / 2500) hSmall using 1
  ring

end MolloyReed.RandomClassColors
