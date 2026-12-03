import DenseRoundNewForbidden

/-! The exclusions carried into a round come from the targets of the
rejects recorded in earlier rounds. This identifies the next round's
forbidden degrees with the statistics used in the one-round bounds. -/

namespace MolloyReed.DenseColoring

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]

def rejectTargetForbiddenColors (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (recorded : Finset E) (w : A) : Finset C :=
  rejectTargetShadow (arcs.filter fun e => source e = w) target label recorded

theorem mem_rejectTargetForbiddenColors (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (recorded : Finset E) (w : A) (c : C) :
    c ∈ rejectTargetForbiddenColors arcs source target label recorded w ↔
      ∃ e ∈ arcs, source e = w ∧ label e = c ∧ target e ∈ recorded.image target := by
  simp only [rejectTargetForbiddenColors, rejectTargetShadow, Finset.mem_image, Finset.mem_filter]
  tauto

theorem mem_rejectTargetForbiddenColors_of_mem (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (recorded : Finset E) (e : E)
    (he : e ∈ arcs) (hTarget : target e ∈ recorded.image target) :
    label e ∈ rejectTargetForbiddenColors arcs source target label recorded (source e) :=
  (mem_rejectTargetForbiddenColors arcs source target label recorded _ _).mpr ⟨e, he, rfl, rfl, hTarget⟩

variable {W : Finset A} {U : Finset C}

theorem card_roundForbiddenColors_rejectTargets_eq (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (recorded : Finset E) (w : W) :
    (roundForbiddenColors (U := U) (rejectTargetForbiddenColors arcs source target label recorded) w).card =
      (rejectTargetShadow ((potentialRoundArcs W U arcs source label).filter fun e => source e = w.val)
        target label recorded).card := by
  let old := roundForbiddenColors (U := U) (rejectTargetForbiddenColors arcs source target label recorded) w
  let embed := Function.Embedding.subtype (· ∈ U)
  let active := (potentialRoundArcs W U arcs source label).filter fun e => source e = w.val
  have hImage : old.map embed = rejectTargetShadow active target label recorded := by
    ext c
    constructor
    · intro hc
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
      obtain ⟨e, heArc, heSource, heColor, heTarget⟩ :=
        (mem_rejectTargetForbiddenColors arcs source target label recorded w.val c'.val).mp
          (Finset.mem_filter.mp hc').2
      have heW : source e ∈ W := heSource ▸ w.property
      have heU : label e ∈ U := heColor ▸ c'.property
      have heActive : e ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heArc, heW, heU⟩, heSource⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heActive, heTarget⟩, heColor⟩
    · intro hc
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨heActive, heTarget⟩ := Finset.mem_filter.mp he
      obtain ⟨hePossible, heSource⟩ := Finset.mem_filter.mp heActive
      obtain ⟨heArc, _, heColor⟩ := Finset.mem_filter.mp hePossible
      refine Finset.mem_map.mpr ⟨⟨label e, heColor⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (mem_rejectTargetForbiddenColors arcs source target label recorded w.val (label e)).mpr
        ⟨e, heArc, heSource, rfl, heTarget⟩
  calc
    old.card = (old.map embed).card := by rw [Finset.card_map]
    _ = _ := by rw [hImage]

theorem card_roundForbiddenSlots_rejectTargets_eq (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (recorded : Finset E) (c : U) :
    (roundForbiddenSlots (W := W) (rejectTargetForbiddenColors arcs source target label recorded) c).card =
      (rejectTargetShadow ((potentialRoundArcs W U arcs source label).filter fun e => label e = c.val)
        target source recorded).card := by
  let old := roundForbiddenSlots (W := W) (rejectTargetForbiddenColors arcs source target label recorded) c
  let embed := Function.Embedding.subtype (· ∈ W)
  let active := (potentialRoundArcs W U arcs source label).filter fun e => label e = c.val
  have hImage : old.map embed = rejectTargetShadow active target source recorded := by
    ext w
    constructor
    · intro hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨e, heArc, heSource, heColor, heTarget⟩ :=
        (mem_rejectTargetForbiddenColors arcs source target label recorded w'.val c.val).mp
          (Finset.mem_filter.mp hw').2
      have heW : source e ∈ W := heSource ▸ w'.property
      have heU : label e ∈ U := heColor ▸ c.property
      have heActive : e ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heArc, heW, heU⟩, heColor⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heActive, heTarget⟩, heSource⟩
    · intro hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨heActive, heTarget⟩ := Finset.mem_filter.mp he
      obtain ⟨hePossible, heColor⟩ := Finset.mem_filter.mp heActive
      obtain ⟨heArc, heSource, _⟩ := Finset.mem_filter.mp hePossible
      refine Finset.mem_map.mpr ⟨⟨source e, heSource⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (mem_rejectTargetForbiddenColors arcs source target label recorded (source e) c.val).mpr
        ⟨e, heArc, rfl, heColor, heTarget⟩
  calc
    old.card = (old.map embed).card := by rw [Finset.card_map]
    _ = _ := by rw [hImage]

/-- The part of a dense group's coloring that changes between rounds. -/
structure RoundState (A C E : Type*) where
  slots : Finset A
  colors : Finset C
  paint : A → Option C
  recorded : Finset E

namespace RoundState

variable [DecidableEq E]

/-- The colors assigned to slots or still available for an unfilled slot. -/
def rawPalette (s : RoundState A C E) : Set C :=
  {c | c ∈ s.colors ∨ ∃ w, s.paint w = some c}

/-- The round records only new phase-two rejects. The phase-one rejects
are tracked separately by a fixed set of arcs. -/
structure Valid (s : RoundState A C E) (arcs baseline : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) : Prop where
  card_eq : s.slots.card = s.colors.card
  uncolored : ∀ w, s.paint w = none ↔ w ∈ s.slots
  injective : ∀ {w z c}, s.paint w = some c → s.paint z = some c → w = z
  unused : ∀ {w c}, s.paint w = some c → c ∉ s.colors
  rejects_eq : (arcs.filter fun e => s.paint (source e) = some (label e)) = baseline ∪ s.recorded
  recorded_lt : ∀ v, (s.recorded.filter fun e => target e = v).card < threshold

noncomputable def advance (s : RoundState A C E) (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) (adjusted : A → Finset C)
    (out : RoundOutcome s.slots s.colors) : RoundState A C E :=
  let kept := roundKeptSlots arcs source target label s.recorded threshold adjusted out
  { slots := s.slots \ usedSlots kept
    colors := s.colors \ usedColors out.1 kept
    paint := colorAfterRound out.1 kept s.paint
    recorded := s.recorded ∪ roundAcceptedRejects arcs source target label s.recorded threshold adjusted out }

/-- A round moves colors from the pool to the slots and preserves their union. -/
theorem rawPalette_advance (s : RoundState A C E) (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) (adjusted : A → Finset C)
    (out : RoundOutcome s.slots s.colors) (hUncolored : ∀ w ∈ s.slots, s.paint w = none) :
    (s.advance arcs source target label threshold adjusted out).rawPalette = s.rawPalette := by
  let kept := roundKeptSlots arcs source target label s.recorded threshold adjusted out
  ext c
  change (c ∈ s.colors \ usedColors out.1 kept ∨
      ∃ w, colorAfterRound out.1 kept s.paint w = some c) ↔ _
  constructor
  · rintro (hPool | ⟨w, hw⟩)
    · exact Or.inl (Finset.mem_sdiff.mp hPool).1
    · by_cases hUsed : w ∈ usedSlots kept
      · obtain ⟨z, hz, rfl⟩ := mem_usedSlots.mp hUsed
        rw [colorAfterRound_of_pick out.1 kept s.paint z hz] at hw
        exact Or.inl (Option.some.inj hw ▸ (out.1 z).property)
      · rw [colorAfterRound, if_neg hUsed] at hw
        exact Or.inr ⟨w, hw⟩
  · rintro (hPool | ⟨w, hw⟩)
    · by_cases hUsed : c ∈ usedColors out.1 kept
      · obtain ⟨w, hw, hColor⟩ := Finset.mem_map.mp hUsed
        exact Or.inr ⟨w.val, (colorAfterRound_of_pick out.1 kept s.paint w hw).trans
          (congrArg some hColor)⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hPool, hUsed⟩)
    · exact Or.inr ⟨w, colorAfterRound_extends out.1 kept s.paint hUncolored hw⟩

theorem valid_advance (s : RoundState A C E) (arcs baseline : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) (adjusted : A → Finset C)
    (out : RoundOutcome s.slots s.colors) (h : s.Valid arcs baseline source target label threshold) :
    (s.advance arcs source target label threshold adjusted out).Valid arcs baseline source target label threshold := by
  let kept := roundKeptSlots arcs source target label s.recorded threshold adjusted out
  refine ⟨card_remaining_slots_eq_card_remaining_colors out.1 kept, ?_, ?_, ?_, ?_, ?_⟩
  · exact colorAfterRound_eq_none_iff out.1 kept s.paint h.uncolored
  · intro w z c hw hz
    exact colorAfterRound_injective out.1 kept s.paint h.injective h.unused hw hz
  · intro w c hw
    exact colorAfterRound_not_mem_remaining_colors out.1 kept s.paint h.unused hw
  · have hFilter := filter_rejects_colorAfterRound out.1 arcs source label kept s.paint
      (fun w hw => (h.uncolored w).mpr hw)
    dsimp only at hFilter
    change (arcs.filter fun e => colorAfterRound out.1 kept s.paint (source e) = some (label e)) =
      baseline ∪ (s.recorded ∪ acceptedRejects out.1 arcs source label kept)
    exact hFilter.trans (by rw [h.rejects_eq, Finset.union_assoc])
  · intro v
    exact card_recordedRejects_at_lt out.1 arcs source target label s.recorded threshold adjusted
      (fun w => out.2 (w, out.1 w) = true) v (h.recorded_lt v)

theorem paint_advance_extends (s : RoundState A C E) (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (threshold : ℕ) (adjusted : A → Finset C)
    (out : RoundOutcome s.slots s.colors) (hUncolored : ∀ w ∈ s.slots, s.paint w = none)
    {w c} (h : s.paint w = some c) :
    (s.advance arcs source target label threshold adjusted out).paint w = some c :=
  colorAfterRound_extends out.1 _ s.paint hUncolored h

omit [DecidableEq V] [DecidableEq E] in
theorem cast_card_slots_sdiff_usedSlots (W : Finset A) (kept : Finset W) :
    ((W \ usedSlots kept).card : ℝ) = (W.card : ℝ) - kept.card := by
  have hSub : usedSlots kept ⊆ W := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := mem_usedSlots.mp hw
    exact z.property
  rw [Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub), usedSlots, Finset.card_map]

end RoundState

end MolloyReed.DenseColoring
