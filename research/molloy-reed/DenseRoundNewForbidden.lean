import DenseRoundSurvival

/-! Bound the number of exclusions contributed by the new reject
targets in one dense-group round. -/

namespace MolloyReed.DenseColoring

open MeasureTheory

variable {A C E V I : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

def potentialRoundArcs (W : Finset A) (U : Finset C) (arcs : Finset E)
    (source : E → A) (label : E → C) : Finset E :=
  arcs.filter fun e => source e ∈ W ∧ label e ∈ U

theorem proposedRejects_subset_potentialRoundArcs (matching : W ≃ U)
    (arcs : Finset E) (source : E → A) (label : E → C) :
    proposedRejects matching arcs source label ⊆ potentialRoundArcs W U arcs source label := by
  intro e he
  obtain ⟨heArc, heColor⟩ := Finset.mem_filter.mp he
  change proposedColor matching (source e) = some (label e) at heColor
  unfold proposedColor at heColor
  split_ifs at heColor with hw
  exact Finset.mem_filter.mpr ⟨heArc, hw, Option.some.inj heColor ▸ (matching ⟨_, hw⟩).property⟩

open Classical in
theorem card_potentialRoundArcs_row_col_le (arcs : Finset E) (source : E → A) (label : E → C)
    (pairCap : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    (∀ w : W, ((potentialRoundArcs W U arcs source label).filter fun e => source e = w.val).card ≤
      U.card * 2) ∧
    (∀ c : U, ((potentialRoundArcs W U arcs source label).filter fun e => label e = c.val).card ≤
      W.card * 2) := by
  classical
  let cell (a : A) (b : C) := arcs.filter fun e => source e = a ∧ label e = b
  constructor
  · intro w
    have hSub : ((potentialRoundArcs W U arcs source label).filter fun e => source e = w.val) ⊆
        U.biUnion (cell w.val) := by
      intro e he
      obtain ⟨hePossible, hw⟩ := Finset.mem_filter.mp he
      obtain ⟨heArc, _, hc⟩ := Finset.mem_filter.mp hePossible
      exact Finset.mem_biUnion.mpr ⟨label e, hc, Finset.mem_filter.mpr ⟨heArc, hw, rfl⟩⟩
    exact (Finset.card_le_card hSub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun c hc => pairCap w ⟨c, hc⟩)
  · intro c
    have hSub : ((potentialRoundArcs W U arcs source label).filter fun e => label e = c.val) ⊆
        W.biUnion (fun w => cell w c.val) := by
      intro e he
      obtain ⟨hePossible, hc⟩ := Finset.mem_filter.mp he
      obtain ⟨heArc, hw, _⟩ := Finset.mem_filter.mp hePossible
      exact Finset.mem_biUnion.mpr ⟨source e, hw, Finset.mem_filter.mpr ⟨heArc, rfl, hc⟩⟩
    exact (Finset.card_le_card hSub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun w hw => pairCap ⟨w, hw⟩ c)

noncomputable def roundAcceptedRejects (arcs : Finset E) (source : E → A) (target : E → V)
    (label : E → C) (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (out : RoundOutcome W U) : Finset E :=
  acceptedRejects out.1 arcs source label
    (roundKeptSlots arcs source target label priorRejects threshold forbidden out)

private theorem roundAcceptedRejects_subset_potential (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (priorRejects : Finset E) (threshold : ℕ)
    (forbidden : A → Finset C) (out : RoundOutcome W U) :
    roundAcceptedRejects arcs source target label priorRejects threshold forbidden out ⊆
      potentialRoundArcs W U arcs source label := by
  exact (Finset.filter_subset _ _).trans (proposedRejects_subset_potentialRoundArcs out.1 arcs source label)

private theorem event_roundAcceptedReject_eq (arcs : Finset E) (source : E → A)
    (target : E → V) (label : E → C) (priorRejects : Finset E) (threshold : ℕ)
    (forbidden : A → Finset C) {e : E} (he : e ∈ potentialRoundArcs W U arcs source label) :
    let data := Finset.mem_filter.mp he
    let w : W := ⟨source e, data.2.1⟩
    let c : U := ⟨label e, data.2.2⟩
    {out : RoundOutcome W U | e ∈ roundAcceptedRejects arcs source target label priorRejects
        threshold forbidden out} =
      {out | out.1 w = c ∧ w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} := by
  let data := Finset.mem_filter.mp he
  let w : W := ⟨source e, data.2.1⟩
  let c : U := ⟨label e, data.2.2⟩
  ext out
  let kept := roundKeptSlots arcs source target label priorRejects threshold forbidden out
  change e ∈ acceptedRejects out.1 arcs source label kept ↔ out.1 w = c ∧ w ∈ kept
  constructor
  · intro h
    obtain ⟨heProposed, heSet⟩ := Finset.mem_filter.mp h
    obtain ⟨x, hx, hSource⟩ := mem_usedSlots.mp heSet
    have hX : x = w := Subtype.ext hSource
    have hPick : proposedColor out.1 (source e) = some (label e) := (Finset.mem_filter.mp heProposed).2
    rw [proposedColor, dif_pos w.property] at hPick
    exact ⟨Subtype.ext (Option.some.inj hPick), hX ▸ hx⟩
  · rintro ⟨hMatch, hw⟩
    have hPick : proposedColor out.1 (source e) = some (label e) := by
      rw [proposedColor, dif_pos w.property]
      exact congrArg (fun c : U => some c.val) hMatch
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨data.1, hPick⟩, mem_usedSlots.mpr ⟨w, hw, rfl⟩⟩

section Probabilities

variable (reference : W ≃ U) (p : W → U → unitInterval) (arcs : Finset E)
variable (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
variable (threshold : ℕ) (forbidden : A → Finset C)

/-- Activating a target requires retaining at least one currently
potential reject incident to it. -/
theorem measureReal_new_reject_target_le (v : V)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    (roundLaw reference p).real {out | v ∈ (roundAcceptedRejects arcs source target label priorRejects
      threshold forbidden out).image target} ≤
      (((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card : ℝ) *
        ((199 / 200 : ℝ) / U.card) := by
  classical
  let μ := roundLaw reference p
  let fresh : RoundOutcome W U → Finset E :=
    roundAcceptedRejects arcs source target label priorRejects threshold forbidden
  let possible := (potentialRoundArcs W U arcs source label).filter fun e => target e = v
  let arcEvent (e : E) : Set (RoundOutcome W U) := {out | e ∈ fresh out}
  have hCover : {out : RoundOutcome W U | v ∈ (fresh out).image target} ⊆ ⋃ e ∈ possible, arcEvent e := by
    intro out h
    obtain ⟨e, he, hTarget⟩ := Finset.mem_image.mp h
    have hePossible : e ∈ possible := Finset.mem_filter.mpr
      ⟨roundAcceptedRejects_subset_potential arcs source target label priorRejects threshold forbidden out he, hTarget⟩
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨hePossible, he⟩⟩
  have hArc (e : E) (he : e ∈ possible) : μ.real (arcEvent e) ≤ (199 / 200 : ℝ) / U.card := by
    have hePot := (Finset.mem_filter.mp he).1
    let hPot := (Finset.mem_filter.mp hePot).2
    let w : W := ⟨source e, hPot.1⟩
    let c : U := ⟨label e, hPot.2⟩
    have hEvent : arcEvent e = {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} :=
      event_roundAcceptedReject_eq arcs source target label priorRejects threshold forbidden hePot
    rw [hEvent]
    by_cases hAllowed : c.val ∉ forbidden w.val
    · exact (keptPair w c hAllowed).le
    · have hEmpty : {out : RoundOutcome W U | out.1 w = c ∧
          w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro out hOut
        obtain ⟨hMatch, hKept⟩ := hOut
        have hNot := ((mem_roundKeptSlots arcs source target label priorRejects threshold
          forbidden out w).mp hKept).2.1
        exact hAllowed (hMatch ▸ hNot)
      rw [hEmpty, measureReal_empty]
      positivity
  calc
    _ ≤ μ.real (⋃ e ∈ possible, arcEvent e) := measureReal_mono hCover (measure_ne_top _ _)
    _ ≤ ∑ e ∈ possible, μ.real (arcEvent e) := measureReal_biUnion_finset_le possible arcEvent
    _ ≤ ∑ _ ∈ possible, (199 / 200 : ℝ) / U.card := Finset.sum_le_sum hArc
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; rfl

/-- Follow the edges from the newly activated targets back to the
tracked arcs. The image counts distinct newly forbidden partners. -/
def rejectTargetShadow [DecidableEq I] (tracked : Finset E) (target : E → V)
    (partner : E → I) (fresh : Finset E) : Finset I :=
  (tracked.filter fun e => target e ∈ fresh.image target).image partner

omit [DecidableEq A] [DecidableEq C] in
theorem rejectTargetShadow_union [DecidableEq E] [DecidableEq I] (tracked : Finset E)
    (target : E → V) (partner : E → I) (first second : Finset E) :
    rejectTargetShadow tracked target partner (first ∪ second) =
      rejectTargetShadow tracked target partner first ∪ rejectTargetShadow tracked target partner second := by
  have hFilter : (tracked.filter fun e => target e ∈ (first ∪ second).image target) =
      (tracked.filter fun e => target e ∈ first.image target) ∪
        (tracked.filter fun e => target e ∈ second.image target) := by
    rw [Finset.image_union]
    simp_rw [Finset.mem_union]
    exact Finset.filter_or ..
  rw [rejectTargetShadow, hFilter, Finset.image_union]
  rfl

omit [DecidableEq A] [DecidableEq C] in
theorem rejectTargetShadow_shrink_union_subset [DecidableEq E] [DecidableEq I]
    {tracked remaining : Finset E} (target : E → V) (partner : E → I)
    (prior fresh : Finset E) (survives : I → Prop) [DecidablePred survives]
    (hSub : remaining ⊆ tracked) (hSurvives : ∀ e ∈ remaining, survives (partner e)) :
    rejectTargetShadow remaining target partner (prior ∪ fresh) ⊆
      (rejectTargetShadow tracked target partner prior).filter survives ∪
        rejectTargetShadow tracked target partner fresh := by
  rw [rejectTargetShadow_union]
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨heRem, hePrior⟩ := Finset.mem_filter.mp he
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hSub heRem, hePrior⟩, rfl⟩, hSurvives e heRem⟩)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨heRem, heFresh⟩ := Finset.mem_filter.mp he
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hSub heRem, heFresh⟩, rfl⟩)

theorem integral_card_newForbiddenArcs_le (tracked : Finset E)
    (potentialCap : ℕ)
    (hCap : ∀ v, ((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card ≤ potentialCap)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    (∫ out, ((tracked.filter fun e => target e ∈
      (roundAcceptedRejects arcs source target label priorRejects threshold forbidden out).image target).card : ℝ)
        ∂(roundLaw reference p)) ≤
      (tracked.card : ℝ) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card)) := by
  let μ := roundLaw reference p
  let fresh : RoundOutcome W U → Finset E :=
    roundAcceptedRejects arcs source target label priorRejects threshold forbidden
  let marked (out : RoundOutcome W U) (e : E) := target e ∈ (fresh out).image target
  calc
    _ = ∑ e ∈ tracked, μ.real {out | marked out e} := integral_card_filter_eq_sum_measureReal _ _ _
    _ ≤ ∑ _e ∈ tracked, (potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card) := by
      apply Finset.sum_le_sum
      intro e _
      refine (measureReal_new_reject_target_le reference p arcs source target label priorRejects
        threshold forbidden (target e) keptPair).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hCap (target e)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem integral_card_rejectTargetShadow_le [DecidableEq I] (tracked : Finset E) (partner : E → I)
    (potentialCap : ℕ)
    (hCap : ∀ v, ((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card ≤ potentialCap)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    (∫ out, ((rejectTargetShadow tracked target partner
      (roundAcceptedRejects arcs source target label priorRejects threshold forbidden out)).card : ℝ)
        ∂(roundLaw reference p)) ≤
      (tracked.card : ℝ) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card)) := by
  refine le_trans ?_ (integral_card_newForbiddenArcs_le reference p arcs source target label priorRejects
    threshold forbidden tracked potentialCap hCap keptPair)
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro out
  let active := tracked.filter (fun e => target e ∈
    (roundAcceptedRejects arcs source target label priorRejects threshold forbidden out).image target)
  change ((active.image partner).card : ℝ) ≤ (active.card : ℝ)
  exact_mod_cast (Finset.card_image_le (s := active) (f := partner))

/-- At most two arcs per class–color pair suffice to bound the expected
new row and column degrees by `(199 / 100) * potentialCap`. The count
includes exclusions whose partners cease to be active in this round. -/
theorem integral_new_forbidden_degrees_le (potentialCap : ℕ) (hSize : 0 < U.card)
    (pairCap : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (hCap : ∀ v, ((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card ≤ potentialCap)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card) :
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let active := potentialRoundArcs W U arcs source label
    (∀ w : W, (∫ out, ((rejectTargetShadow (active.filter fun e => source e = w.val) target label
      (fresh out)).card : ℝ) ∂(roundLaw reference p)) ≤ (199 / 100 : ℝ) * potentialCap) ∧
    (∀ c : U, (∫ out, ((rejectTargetShadow (active.filter fun e => label e = c.val) target source
      (fresh out)).card : ℝ) ∂(roundLaw reference p)) ≤ (199 / 100 : ℝ) * potentialCap) := by
  let active := potentialRoundArcs W U arcs source label
  obtain ⟨hRows, hCols⟩ := card_potentialRoundArcs_row_col_le arcs source label pairCap
  have hCard : W.card = U.card := by simpa only [Fintype.card_coe] using Fintype.card_congr reference
  have hSize' : (0 : ℝ) < U.card := by exact_mod_cast hSize
  have hProduct (tracked : Finset E) (hBound : tracked.card ≤ U.card * 2) :
      (tracked.card : ℝ) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card)) ≤
        (199 / 100 : ℝ) * (potentialCap : ℝ) := by
    have hBound' : (tracked.card : ℝ) ≤ (U.card : ℝ) * 2 := by exact_mod_cast hBound
    calc
      _ ≤ ((U.card : ℝ) * 2) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card)) :=
        mul_le_mul_of_nonneg_right hBound' (by positivity)
      _ = _ := by field_simp [hSize'.ne']; ring
  refine ⟨fun w => ?_, fun c => ?_⟩
  · exact (integral_card_rejectTargetShadow_le reference p arcs source target label priorRejects
      threshold forbidden (active.filter fun e => source e = w.val) label potentialCap hCap keptPair).trans
        (hProduct _ (hRows w))
  · exact (integral_card_rejectTargetShadow_le reference p arcs source target label priorRejects
      threshold forbidden (active.filter fun e => label e = c.val) source potentialCap hCap keptPair).trans
        (hProduct _ (hCard ▸ hCols c))

end Probabilities

omit [DecidableEq A] [DecidableEq C] in
/-- The next forbidden degree is bounded by the number of old partners
still present and the number of partners at newly activated targets. -/
theorem card_rejectTargetShadow_transition_le {J D : Type*} [DecidableEq J] [DecidableEq E]
    (tracked remaining : Finset E) (target : E → V) (partner : E → J)
    (prior fresh : Finset E) (survivors : Finset J) (encode : D → J) (oldPartners : Finset D)
    (hSub : remaining ⊆ tracked)
    (hSurvives : ∀ e ∈ remaining, partner e ∈ survivors)
    (hOld : Set.SurjOn encode (oldPartners : Set D)
      (rejectTargetShadow tracked target partner prior : Set J)) :
    (rejectTargetShadow remaining target partner (prior ∪ fresh)).card ≤
      (oldPartners.filter fun x => encode x ∈ survivors).card +
        (rejectTargetShadow tracked target partner fresh).card := by
  let survivingShadow := (rejectTargetShadow tracked target partner prior).filter fun x => x ∈ survivors
  have hOldCount : survivingShadow.card ≤ (oldPartners.filter fun x => encode x ∈ survivors).card := by
    apply Finset.card_le_card_of_surjOn encode
    intro x hx
    obtain ⟨hxOld, hxRemain⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨z, hz, he⟩ := hOld (Finset.mem_coe.mpr hxOld)
    exact ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hz, he.symm ▸ hxRemain⟩), he⟩
  have hBound := Finset.card_le_card (rejectTargetShadow_shrink_union_subset target partner prior
    fresh (fun x => x ∈ survivors) hSub hSurvives)
  exact (hBound.trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_right hOldCount _)

section Transition

variable [DecidableEq E]
variable (reference : W ≃ U) (p : W → U → unitInterval) (arcs : Finset E)
variable (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
variable (threshold : ℕ) (old adjusted : A → Finset C)

private theorem integral_card_shadow_transition_le {J : Type*} [DecidableEq J]
    (tracked : Finset E) (remaining : RoundOutcome W U → Finset E)
    (partner : E → J) (survivors : RoundOutcome W U → Finset J)
    {D : Type*} (encode : D → J) (oldPartners : Finset D)
    (hSub : ∀ out, remaining out ⊆ tracked)
    (hSurvives : ∀ out e, e ∈ remaining out → partner e ∈ survivors out)
    (hOld : Set.SurjOn encode
      (oldPartners : Set D) (rejectTargetShadow tracked target partner priorRejects : Set J)) :
    let μ := roundLaw reference p
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold adjusted
    (∫ out, ((rejectTargetShadow (remaining out) target partner (priorRejects ∪ fresh out)).card : ℝ) ∂μ) ≤
      (∫ out, ((oldPartners.filter fun x => encode x ∈ survivors out).card : ℝ) ∂μ) +
      (∫ out, ((rejectTargetShadow tracked target partner (fresh out)).card : ℝ) ∂μ) := by
  let μ := roundLaw reference p
  let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold adjusted
  let keptOld (out : RoundOutcome W U) := ((oldPartners.filter fun x => encode x ∈ survivors out).card : ℝ)
  let newCount (out : RoundOutcome W U) := ((rejectTargetShadow tracked target partner (fresh out)).card : ℝ)
  change (∫ out, ((rejectTargetShadow (remaining out) target partner (priorRejects ∪ fresh out)).card : ℝ) ∂μ) ≤
    (∫ out, keptOld out ∂μ) + (∫ out, newCount out ∂μ)
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro out
  change ((rejectTargetShadow (remaining out) target partner (priorRejects ∪ fresh out)).card : ℝ) ≤
    ((oldPartners.filter fun x => encode x ∈ survivors out).card : ℝ) +
      ((rejectTargetShadow tracked target partner (fresh out)).card : ℝ)
  exact_mod_cast card_rejectTargetShadow_transition_le tracked (remaining out) target partner priorRejects
    (fresh out) (survivors out) encode oldPartners (hSub out) (hSurvives out) hOld

/-- A row or column of the next forbidden relation consists of surviving
old exclusions and exclusions coming from this round's accepted rejects.
The bound applies with the original degrees before the balancing adjustment. -/
theorem integral_next_forbidden_degrees_le (potentialCap m : ℕ) (hSize : 0 < U.card)
    (hOld : ∀ e ∈ arcs, target e ∈ priorRejects.image target → label e ∈ old (source e))
    (rowBalance : ∀ w : W, (roundAllowedColors (U := U) adjusted w).card = m)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) adjusted c).card = m)
    (pairCap : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (hCap : ∀ v, ((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card ≤ potentialCap)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ adjusted w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold adjusted out} =
        (199 / 200 : ℝ) / U.card) :
    let μ := roundLaw reference p
    let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold adjusted
    let nextArcs (out : RoundOutcome W U) := potentialRoundArcs (W \ usedSlots (kept out))
      (U \ usedColors out.1 (kept out)) arcs source label
    let nextRejects (out : RoundOutcome W U) := priorRejects ∪
      roundAcceptedRejects arcs source target label priorRejects threshold adjusted out
    (∀ w : W, (∫ out,
      ((rejectTargetShadow ((nextArcs out).filter fun e => source e = w.val) target label
        (nextRejects out)).card : ℝ) ∂μ) ≤
      ((roundForbiddenColors (U := U) old w).card : ℝ) * survival + (199 / 100 : ℝ) * potentialCap) ∧
    (∀ c : U, (∫ out,
      ((rejectTargetShadow ((nextArcs out).filter fun e => label e = c.val) target source
        (nextRejects out)).card : ℝ) ∂μ) ≤
      ((roundForbiddenSlots (W := W) old c).card : ℝ) * survival + (199 / 100 : ℝ) * potentialCap) := by
  let active := potentialRoundArcs W U arcs source label
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold adjusted
  let leftSlots (out : RoundOutcome W U) := W \ usedSlots (kept out)
  let leftColors (out : RoundOutcome W U) := U \ usedColors out.1 (kept out)
  let nextArcs (out : RoundOutcome W U) := potentialRoundArcs (leftSlots out) (leftColors out) arcs source label
  have hSmaller (out : RoundOutcome W U) : nextArcs out ⊆ active := by
    intro e he
    obtain ⟨heArc, heLeft, heColor⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heArc, (Finset.mem_sdiff.mp heLeft).1, (Finset.mem_sdiff.mp heColor).1⟩
  obtain ⟨hFreshRows, hFreshCols⟩ := integral_new_forbidden_degrees_le reference p arcs source target label
    priorRejects threshold adjusted potentialCap hSize pairCap hCap keptPair
  constructor
  · intro w
    let tracked := active.filter fun e => source e = w.val
    let remaining (out : RoundOutcome W U) := (nextArcs out).filter fun e => source e = w.val
    let oldColors := roundForbiddenColors (U := U) old w
    have hOldRow : Set.SurjOn Subtype.val (oldColors : Set U)
        (rejectTargetShadow tracked target label priorRejects : Set C) := by
      intro c hc
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
      obtain ⟨heTracked, hePrior⟩ := Finset.mem_filter.mp he
      obtain ⟨heActive, heSource⟩ := Finset.mem_filter.mp heTracked
      obtain ⟨heArc, _, heColor⟩ := Finset.mem_filter.mp heActive
      refine ⟨⟨label e, heColor⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
      exact heSource ▸ hOld e heArc hePrior
    have hOldMean := (integral_tracked_survivors_of_balanced_round reference p arcs source target label
      priorRejects threshold adjusted m rowBalance colBalance keptPair ∅ oldColors).2
    have hTransition := integral_card_shadow_transition_le reference p arcs source target label priorRejects
      threshold adjusted tracked remaining label leftColors Subtype.val oldColors
      (fun out => Finset.filter_subset_filter _ (hSmaller out))
      (fun out _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2) hOldRow
    exact hTransition.trans (add_le_add hOldMean.le (hFreshRows w))
  · intro c
    let tracked := active.filter fun e => label e = c.val
    let remaining (out : RoundOutcome W U) := (nextArcs out).filter fun e => label e = c.val
    let oldSlots := roundForbiddenSlots (W := W) old c
    have hOldCol : Set.SurjOn Subtype.val (oldSlots : Set W)
        (rejectTargetShadow tracked target source priorRejects : Set A) := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      obtain ⟨heTracked, hePrior⟩ := Finset.mem_filter.mp he
      obtain ⟨heActive, heColor⟩ := Finset.mem_filter.mp heTracked
      obtain ⟨heArc, heSource, _⟩ := Finset.mem_filter.mp heActive
      refine ⟨⟨source e, heSource⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
      exact heColor ▸ hOld e heArc hePrior
    have hOldMean := (integral_tracked_survivors_of_balanced_round reference p arcs source target label
      priorRejects threshold adjusted m rowBalance colBalance keptPair oldSlots ∅).1
    have hTransition := integral_card_shadow_transition_le reference p arcs source target label priorRejects
      threshold adjusted tracked remaining source leftSlots Subtype.val oldSlots
      (fun out => Finset.filter_subset_filter _ (hSmaller out))
      (fun out _ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1) hOldCol
    exact hTransition.trans (add_le_add hOldMean.le (hFreshCols c))

end Transition

end MolloyReed.DenseColoring
