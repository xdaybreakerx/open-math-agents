import PhaseTwoExternalColorBudget

/-! Complete the raw class assignment at the Phase 2 handoff. -/

namespace MolloyReed.DenseColoring.RoundState

variable {A C E : Type*}

/-- Complete the raw slot coloring by pairing the remaining slots and colors.
The range of the result is exactly the used colors and the unused pool. -/
theorem exists_totalSlotPaint (s : RoundState A C E)
    (hCard : s.slots.card = s.colors.card)
    (hSlots : ∀ w, s.paint w = none ↔ w ∈ s.slots)
    (hInjective : ∀ {w z c}, s.paint w = some c → s.paint z = some c → w = z)
    (hUnused : ∀ {w c}, s.paint w = some c → c ∉ s.colors) :
    ∃ full : A ↪ C,
      (∀ w c, s.paint w = some c → full w = c) ∧
      ∀ c, c ∈ Set.range full ↔ c ∈ s.colors ∨ ∃ w, s.paint w = some c := by
  classical
  let e : s.slots ≃ s.colors :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hCard)
  have hSome (w : A) (hw : w ∉ s.slots) : (s.paint w).isSome :=
    Option.isSome_iff_ne_none.mpr (fun h => hw ((hSlots w).mp h))
  let finish (w : A) : C := if h : w ∈ s.slots then (e ⟨w, h⟩).val else (s.paint w).get (hSome w h)
  have hEarlier (w : A) (hw : w ∉ s.slots) : s.paint w = some (finish w) := by
    rw [show finish w = (s.paint w).get (hSome w hw) from dif_neg hw]
    exact (Option.some_get _).symm
  have hLater (w : A) (hw : w ∈ s.slots) : finish w ∈ s.colors := by
    rw [show finish w = (e ⟨w, hw⟩).val from dif_pos hw]
    exact (e ⟨w, hw⟩).property
  have hInject : Function.Injective finish := by
    intro w z heq
    by_cases hw : w ∈ s.slots
    · by_cases hz : z ∈ s.slots
      · have he : (e ⟨w, hw⟩).val = (e ⟨z, hz⟩).val := by
          simpa only [finish, dif_pos hw, dif_pos hz] using heq
        exact congrArg Subtype.val (e.injective (Subtype.ext he))
      · exact (hUnused (hEarlier z hz) (heq ▸ hLater w hw)).elim
    · by_cases hz : z ∈ s.slots
      · exact (hUnused (hEarlier w hw) (heq.symm ▸ hLater z hz)).elim
      · exact hInjective (hEarlier w hw) ((hEarlier z hz).trans (congrArg some heq.symm))
  let full : A ↪ C := ⟨finish, hInject⟩
  have hPreserved (w : A) (c : C) (h : s.paint w = some c) : full w = c := by
    have hw : w ∉ s.slots := by
      intro hw
      exact Option.some_ne_none _ (h.symm.trans ((hSlots w).mpr hw))
    exact Option.some.inj ((hEarlier w hw).symm.trans h)
  refine ⟨full, hPreserved, fun c => ?_⟩
  constructor
  · rintro ⟨w, rfl⟩
    by_cases hw : w ∈ s.slots
    · exact Or.inl (hLater w hw)
    · exact Or.inr ⟨w, hEarlier w hw⟩
  · rintro (hc | ⟨w, hw⟩)
    · let w := e.symm ⟨c, hc⟩
      refine ⟨w.val, ?_⟩
      change finish w.val = c
      rw [show finish w.val = (e w).val from dif_pos w.property, e.apply_symm_apply]
    · exact ⟨w, hPreserved w c hw⟩

end MolloyReed.DenseColoring.RoundState

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MolloyReed.DenseColoring MolloyReed.Sparsification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- Read a complete per-class assignment at a vertex. -/
def classAssignmentVertexColor (P : InitialClassPartition G d) (full : ∀ j, P.Slot j ↪ Fin (d + 1))
    (v : V) : Fin (d + 1) :=
  full (P.classOf v).1 (P.classOf v).2

/-- Used and unused colors together give exactly the sampled palette at
the start of the dense rounds. -/
theorem initialDenseState_palette_iff (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (j : P.Group) (c : Fin (d + 1)) :
    let initial := P.initialDenseState label gap limit F seed sample j
    (c ∈ initial.colors ∨ ∃ w, initial.paint w = some c) ↔
      c ∈ Set.range (P.sampledColorEmbedding label gap limit sample j) := by
  let initial := P.initialDenseState label gap limit F seed sample j
  let full := P.sampledColorEmbedding label gap limit sample j
  have hColor (w : P.Slot j) (b : Fin (d + 1)) (hw : initial.paint w = some b) : full w = b := by
    change P.initialClassPaintAfterRejects label gap limit F seed sample ⟨j, w⟩ = some b at hw
    unfold initialClassPaintAfterRejects initialClassPaint at hw
    split_ifs at hw
    exact Option.some.inj hw
  change (c ∈ initial.colors ∨ ∃ w, initial.paint w = some c) ↔ c ∈ Set.range full
  constructor
  · rintro (hc | ⟨w, hw⟩)
    · obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hc
      exact ⟨w, hw⟩
    · exact ⟨w, hColor w c hw⟩
  · rintro ⟨w, rfl⟩
    by_cases hw : w ∈ P.uncoloredGroupClasses label gap limit F seed sample j
    · exact Or.inl (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
    · have hSome : initial.paint w ≠ none := fun h =>
        hw ((P.mem_uncoloredGroupClasses label gap limit F seed sample j w).mpr h)
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp hSome
      exact Or.inr ⟨w, hb.symm.trans (congrArg some (hColor w b hb.symm).symm)⟩

/-- Fill unmatched classes from the remaining pool. The completed assignment
extends the true paint and uses allowed colors in each block. -/
theorem exists_phaseTwoRawCompletion (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j))
    (sample : P.InitialSample label gap limit) (threshold : ℕ) (state : ∀ j, P.DenseState j)
    (hOutcome : ∀ j, P.PhaseTwoGroupOutcome label gap limit F seed sample threshold j (state j))
    (paint : V → Option (Fin (d + 1))) (hRaw : Extends paint (P.assembledDensePaint state)) :
    ∃ full : ∀ j, P.Slot j ↪ Fin (d + 1),
      Extends paint (some ∘ P.classAssignmentVertexColor full) ∧
      (∀ j c, c ∈ Set.range (full j) ↔ c ∈ (state j).rawPalette) ∧
      ∀ j w, full j w ∈ P.allowedColors label gap limit j := by
  have hComplete (j : P.Group) := (state j).exists_totalSlotPaint (hOutcome j).1.card_eq
    (hOutcome j).1.uncolored (hOutcome j).1.injective (hOutcome j).1.unused
  choose full hColors hRange using hComplete
  refine ⟨full, fun v c h => congrArg some (hColors _ _ c (hRaw v c h)), hRange, ?_⟩
  intro j w
  have hFinal : full j w ∈ (state j).rawPalette := (hRange j _).mp ⟨w, rfl⟩
  obtain ⟨u, hu⟩ := (P.initialDenseState_palette_iff label gap limit F seed sample j _).mp
    ((hOutcome j).2.2.2 hFinal)
  rw [← hu]
  exact (sample.2 j u).property

end MolloyReed.RandomClassColors.InitialClassPartition
