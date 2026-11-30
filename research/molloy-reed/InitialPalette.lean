import InitialClassPartition
import OrnerySets

/-! The Phase 1 palettes and omission counts for the class partition. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- Only a dense group whose class count is within the specified gap
of the ambient palette excludes its overused colors. -/
noncomputable def forbiddenColors (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (j : P.Group) : Finset (Fin (d + 1)) := by
  classical
  exact if P.dense j ∧ d + 1 ≤ (P.classes j).card + gap
    then overusedColors G (P.block j) label (d - limit) else ∅

noncomputable def allowedColors (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (j : P.Group) : Finset (Fin (d + 1)) :=
  Finset.univ \ P.forbiddenColors label gap limit j

abbrev Palette (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (j : P.Group) := ↥(P.allowedColors label gap limit j)

def paletteEmbedding (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (j : P.Group) : P.Palette label gap limit j ↪ Fin (d + 1) :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The palettes fit every class and are large enough for the common
color bound, including in groups that exclude overused colors. -/
theorem palette_bounds (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (hd : 0 < d) (reg : G.IsRegularOfDegree d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d) (j : P.Group) :
    Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j) ∧
    d - (d / 250000 + d / 100000) ≤ Fintype.card (P.Palette label gap limit j) ∧
    Fintype.card (P.Palette label gap limit j) ≤ d + 1 := by
  classical
  let forbidden := P.forbiddenColors label gap limit j
  let allowed := P.allowedColors label gap limit j
  have hCard : allowed.card + forbidden.card = d + 1 := by
    simpa only [allowed, forbidden, allowedColors, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forbidden)
  have hFit : (P.classes j).card ≤ allowed.card := by
    by_cases hj : P.dense j
    · obtain ⟨data, hClasses⟩ := P.denseData j hj
      by_cases hFull : d + 1 ≤ (P.classes j).card + gap
      · have hRoom := palette_after_excluding_overused G d gap limit hd reg label data.denseCenter data.cluster
          data.isMatching data.cap data.cappedOrMaximum data.classUpper (by simpa only [hClasses] using hFull)
          smallGap smallLimit enough
        have hForbidden : forbidden = overusedColors G (P.block j) label (d - limit) := by
          simp only [forbidden, forbiddenColors, if_pos (And.intro hj hFull)]
        have hRoom' : (P.classes j).card + forbidden.card ≤ d + 1 := by
          rw [hClasses, hForbidden]
          exact hRoom
        omega
      · have hEmpty : forbidden = ∅ := by simp [forbidden, forbiddenColors, hFull]
        have hUpper : (P.classes j).card ≤ d + 1 := by rw [hClasses]; exact data.classUpper
        rw [hEmpty, Finset.card_empty, add_zero] at hCard
        rw [hCard]
        exact hUpper
    · obtain ⟨_, _, hClasses⟩ := P.sparseData j hj
      have hEmpty : forbidden = ∅ := by simp [forbidden, forbiddenColors, hj]
      rw [hEmpty, Finset.card_empty, add_zero] at hCard
      rw [hClasses, Finset.card_singleton, hCard]
      omega
  have hLower : d - (d / 250000 + d / 100000) ≤ allowed.card := by
    by_cases hj : P.dense j
    · obtain ⟨data, hClasses⟩ := P.denseData j hj
      exact (show d - (d / 250000 + d / 100000) ≤ (P.classes j).card by
        rw [hClasses]; exact data.classLower).trans hFit
    · have hEmpty : forbidden = ∅ := by simp [forbidden, forbiddenColors, hj]
      rw [hEmpty, Finset.card_empty, add_zero] at hCard
      omega
  simpa only [Fintype.card_coe] using And.intro hFit (And.intro hLower (show allowed.card ≤ d + 1 by omega))

open scoped Classical in
/-- Fix seed sets for the random omission step, of size `⌊d/5000⌋` in
dense groups and zero in singleton groups. The selected classes leave
at least one part in ten thousand of each palette unused. -/
theorem exists_omissionSeed (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (large : 10000 ≤ d) (reg : G.IsRegularOfDegree d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d) :
    ∃ seed : ∀ j, Finset (P.Slot j),
      (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
      (∀ j, (seed j).Nonempty → d ≤ 2 * Fintype.card (P.Slot j)) ∧
      (∀ j, ((Fintype.card (P.Slot j) - (seed j).card : ℕ) : ℝ) ≤
        (1 - 1 / 10000 : ℝ) * Fintype.card (P.Palette label gap limit j)) := by
  classical
  have hd : 0 < d := by omega
  have hSeed (j : P.Group) : ∃ s : Finset (P.Slot j),
      s.card = if P.dense j then d / 5000 else 0 := by
    by_cases hj : P.dense j
    · obtain ⟨data, hClasses⟩ := P.denseData j hj
      have hLower := data.classLower
      have hRoom : d / 5000 ≤ (Finset.univ : Finset (P.Slot j)).card := by
        rw [Finset.card_univ, Fintype.card_coe, hClasses]
        omega
      obtain ⟨s, _, hCard⟩ := Finset.exists_subset_card_eq hRoom
      exact ⟨s, by rw [if_pos hj]; exact hCard⟩
    · exact ⟨∅, by rw [if_neg hj, Finset.card_empty]⟩
  choose seed hCount using hSeed
  refine ⟨seed, hCount, ?_, ?_⟩
  · intro j hNonempty
    have hPos := Finset.card_pos.mpr hNonempty
    by_cases hj : P.dense j
    · obtain ⟨data, hClasses⟩ := P.denseData j hj
      have hLower := data.classLower
      rw [Fintype.card_coe, hClasses]
      omega
    · rw [hCount j, if_neg hj] at hPos
      omega
  · intro j
    obtain ⟨hFit, hPalette, hUpper⟩ := P.palette_bounds label gap limit hd reg smallGap smallLimit enough j
    have hCard := Finset.card_sdiff_of_subset (Finset.subset_univ (seed j))
    rw [Finset.card_univ] at hCard
    rw [← hCard]
    by_cases hj : P.dense j
    · apply card_retainedClasses_le_of_omitting d _ large hFit hUpper
      rw [hCount j, if_pos hj]
    · obtain ⟨_, _, hClasses⟩ := P.sparseData j hj
      apply card_singletonGroup_retained_le
      · simp only [Fintype.card_coe, hClasses, Finset.card_singleton, le_rfl]
      · omega

end MolloyReed.RandomClassColors.InitialClassPartition
