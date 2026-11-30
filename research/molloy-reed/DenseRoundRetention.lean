import DenseRoundProbability

/-! The joint law of a dense-group round and its balanced retention
probabilities. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

abbrev RoundOutcome (W : Finset A) (U : Finset C) := (W ≃ U) × (W × U → Bool)

noncomputable def roundCoinLaw (p : W → U → unitInterval) : Measure (W × U → Bool) :=
  Measure.pi fun q : W × U => bernoulliMeasure true false (p q.1 q.2)

instance (p : W → U → unitInterval) : IsProbabilityMeasure (roundCoinLaw p) := by
  unfold roundCoinLaw
  infer_instance

/-- Draw the matching and all class–color coins independently. A round
uses only the coin for the proposed color of each slot. -/
noncomputable def roundLaw (reference : W ≃ U) (p : W → U → unitInterval) :
    Measure (RoundOutcome W U) :=
  (uniformMatching reference).prod (roundCoinLaw p)

instance (reference : W ≃ U) (p : W → U → unitInterval) :
    IsProbabilityMeasure (roundLaw reference p) := by
  unfold roundLaw
  infer_instance

noncomputable def roundKeptSlots (arcs : Finset E) (source : E → A) (target : E → V)
    (label : E → C) (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (outcome : RoundOutcome W U) : Finset W :=
  keptSlots outcome.1 arcs source target label priorRejects threshold forbidden
    (fun w => outcome.2 (w, outcome.1 w) = true)

theorem mem_roundKeptSlots (arcs : Finset E) (source : E → A) (target : E → V)
    (label : E → C) (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (outcome : RoundOutcome W U) (w : W) :
    w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden outcome ↔
      outcome.2 (w, outcome.1 w) = true ∧ (outcome.1 w).val ∉ forbidden w.val ∧
        ∀ e ∈ proposedRejects outcome.1 arcs source label, source e = w.val →
          target e ∉ priorRejects.image target ∧
            ((proposedRejects outcome.1 arcs source label).filter fun f => target f = target e).card < threshold :=
  mem_keptSlots _ _ _ _ _ _ _ _ _ _

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
private theorem roundLaw_single_coin (reference : W ≃ U) (p : W → U → unitInterval)
    (w : W) (c : U) (event : Set (W ≃ U)) :
    (roundLaw reference p).real (event ×ˢ {bits | bits (w, c) = true}) =
      ((uniformMatching reference).prod (bernoulliMeasure true false (p w c))).real (event ×ˢ {true}) := by
  let ν := roundCoinLaw p
  let eval (bits : W × U → Bool) := bits (w, c)
  have hMap : ν.map eval = bernoulliMeasure true false (p w c) :=
    (measurePreserving_eval (μ := fun q : W × U => bernoulliMeasure true false (p q.1 q.2)) (w, c)).map_eq
  change ((uniformMatching reference).prod ν).real (event ×ˢ (eval ⁻¹' {true})) = _
  rw [measureReal_prod_prod, measureReal_prod_prod]
  congr 1
  rw [← hMap, Measure.real, Measure.real, Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]

omit [DecidableEq C] in
private theorem proposedColor_at (matching : W ≃ U) (w : W) :
    proposedColor matching w.val = some (matching w).val := by
  simp only [proposedColor, dif_pos w.property]

set_option maxHeartbeats 1000000 in
/-- One choice of the coin parameters gives the prescribed marginal
retention probability for every allowed pair in the same round law. -/
theorem exists_round_coins (reference : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (proper : Set.InjOn (fun e => (target e, label e)) (arcs : Set E))
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (hThreshold : 1601 ≤ threshold) (hSize : 2 ≤ U.card)
    (hOutgoing : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (hForbidden : ∀ e ∈ arcs, target e ∈ priorRejects.image target → label e ∈ forbidden (source e)) :
    ∃ p : W → U → unitInterval, ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card := by
  classical
  let μ := uniformMatching reference
  let chosen (w : W) (c : U) : Set (W ≃ U) := {f | f w = c}
  let bad (w : W) (c : U) : Set (W ≃ U) := {f | f w = c ∧
    ∃ e ∈ arcs, source e = w.val ∧ label e = c.val ∧
      threshold ≤ ((proposedRejects f arcs source label).filter fun r => target r = target e).card}
  have hCoin (w : W) (c : U) : ∃ q : unitInterval,
      (μ.prod (bernoulliMeasure true false q)).real ((chosen w c \ bad w c) ×ˢ {true}) /
        μ.real (chosen w c) = 199 / 200 :=
    exists_selected_retention_coin reference arcs source target label proper w c threshold hThreshold hSize
      (hOutgoing w c)
  choose p hp using hCoin
  refine ⟨p, ?_⟩
  intro w c hc
  have hEvent : {out : RoundOutcome W U | out.1 w = c ∧
      w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (chosen w c \ bad w c) ×ˢ {bits | bits (w, c) = true} := by
    ext out
    change (out.1 w = c ∧ w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out) ↔
      (out.1 ∈ chosen w c ∧ out.1 ∉ bad w c) ∧ out.2 (w, c) = true
    have hProposal (e : E) (he : e ∈ arcs) (hs : source e = w.val) (hMatch : out.1 w = c) :
        e ∈ proposedRejects out.1 arcs source label ↔ label e = c.val := by
      simp [proposedRejects, he, hs, proposedColor_at, hMatch, eq_comm]
    constructor
    · rintro ⟨hMatch, hKept⟩
      obtain ⟨hBit, _, hSafe⟩ := (mem_roundKeptSlots arcs source target label priorRejects threshold forbidden out w).mp hKept
      refine ⟨⟨hMatch, ?_⟩, ?_⟩
      · intro hBad
        obtain ⟨_, e, he, hs, hl, hTooMany⟩ := hBad
        exact (hSafe e ((hProposal e he hs hMatch).mpr hl) hs).2.not_ge hTooMany
      · simpa only [hMatch] using hBit
    · rintro ⟨⟨hMatch, hNotBad⟩, hBit⟩
      have hMatch' : out.1 w = c := hMatch
      refine ⟨hMatch', (mem_roundKeptSlots arcs source target label priorRejects threshold forbidden out w).mpr ?_⟩
      refine ⟨by simpa only [hMatch'] using hBit, by simpa only [hMatch'] using hc, ?_⟩
      intro e he hs
      have hArc := (Finset.mem_filter.mp he).1
      have hLabel := (hProposal e hArc hs hMatch').mp he
      refine ⟨?_, lt_of_not_ge (fun h => hNotBad ⟨hMatch', e, hArc, hs, hLabel, h⟩)⟩
      intro hPrior
      exact hc (by simpa only [hs, hLabel] using hForbidden e hArc hPrior)
  rw [hEvent, roundLaw_single_coin]
  have hOne : μ.real (chosen w c) = 1 / (U.card : ℝ) := by
    simpa only [μ, chosen, Fintype.card_coe] using measureReal_match_eq reference w c
  have hPos : 0 < μ.real (chosen w c) := by
    rw [hOne]
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < U.card by omega))
  have hMass := (div_eq_iff hPos.ne').mp (hp w c)
  rw [hMass, hOne]
  ring

private theorem measureReal_eq_card_mul_of_fibers {D I : Type*} [Finite D]
    [MeasurableSpace D] [MeasurableSingletonClass D] (μ : Measure D) [IsFiniteMeasure μ]
    (event : Set D) (coord : D → I) (allowed : Finset I) (p : ℝ)
    (cover : ∀ x ∈ event, coord x ∈ allowed)
    (prob : ∀ i ∈ allowed, μ.real {x | x ∈ event ∧ coord x = i} = p) :
    μ.real event = (allowed.card : ℝ) * p := by
  let fiber (i : I) : Set D := {x | x ∈ event ∧ coord x = i}
  have hEvent : event = ⋃ i ∈ allowed, fiber i := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨coord x, Set.mem_iUnion.mpr ⟨cover x hx, hx, rfl⟩⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, h⟩ := Set.mem_iUnion.mp hi
      exact h.1
  have hSep : Set.PairwiseDisjoint (allowed : Set I) fiber := by
    intro u _ v _ hne
    exact Set.disjoint_left.mpr fun x hu hv => hne (hu.2.symm.trans hv.2)
  rw [hEvent, measureReal_biUnion_finset hSep (fun i _ => (Set.to_countable (fiber i)).measurableSet)]
  calc
    _ = ∑ _ ∈ allowed, p := Finset.sum_congr rfl prob
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

def roundAllowedColors (forbidden : A → Finset C) (w : W) : Finset U :=
  Finset.univ.filter fun c => c.val ∉ forbidden w.val

def roundAllowedSlots (forbidden : A → Finset C) (c : U) : Finset W :=
  Finset.univ.filter fun w => c.val ∉ forbidden w.val

section Marginals

variable (reference : W ≃ U) (p : W → U → unitInterval) (arcs : Finset E)
variable (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
variable (threshold : ℕ) (forbidden : A → Finset C)

/-- The chance a slot is kept depends only on its number of allowed colors. -/
theorem measureReal_roundKeptSlot (w : W)
    (hProb : ∀ c : U, c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card) :
    (roundLaw reference p).real {out | w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
      ((roundAllowedColors (U := U) forbidden w).card : ℝ) * ((199 / 200 : ℝ) / U.card) := by
  apply measureReal_eq_card_mul_of_fibers _ _ (fun out => out.1 w)
  · intro out h
    have hAllowed := ((mem_roundKeptSlots arcs source target label priorRejects threshold forbidden out w).mp h).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAllowed⟩
  · intro c hc
    have hPair := hProb c (Finset.mem_filter.mp hc).2
    have hEvent : {out : RoundOutcome W U | w ∈
        roundKeptSlots arcs source target label priorRejects threshold forbidden out ∧ out.1 w = c} =
        {out | out.1 w = c ∧ w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} := by
      ext out
      exact and_comm
    change (roundLaw reference p).real {out | w ∈
      roundKeptSlots arcs source target label priorRejects threshold forbidden out ∧ out.1 w = c} = _
    rwa [hEvent]

/-- The chance a color is used depends only on how many slots allow it. -/
theorem measureReal_roundUsedColor (c : U)
    (hProb : ∀ w : W, c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card) :
    (roundLaw reference p).real
      {out | c.val ∈ usedColors out.1 (roundKeptSlots arcs source target label priorRejects threshold forbidden out)} =
      ((roundAllowedSlots (W := W) forbidden c).card : ℝ) * ((199 / 200 : ℝ) / U.card) := by
  let kept : RoundOutcome W U → Finset W := roundKeptSlots arcs source target label priorRejects threshold forbidden
  have hUsed (out : RoundOutcome W U) : c.val ∈ usedColors out.1 (kept out) ↔ out.1.symm c ∈ kept out := by
    constructor
    · intro h
      obtain ⟨w, hw, hMatch⟩ := Finset.mem_map.mp h
      have he : out.1 w = c := Subtype.ext hMatch
      rw [← he, Equiv.symm_apply_apply]
      exact hw
    · intro h
      exact Finset.mem_map.mpr ⟨out.1.symm c, h, congrArg Subtype.val (out.1.apply_symm_apply c)⟩
  apply measureReal_eq_card_mul_of_fibers _ _ (fun out => out.1.symm c)
  · intro out h
    have hAllowed := ((mem_roundKeptSlots arcs source target label priorRejects threshold forbidden
      out (out.1.symm c)).mp ((hUsed out).mp h)).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [Equiv.apply_symm_apply] using hAllowed⟩
  · intro w hw
    have hPair := hProb w (Finset.mem_filter.mp hw).2
    have hEvent : {out : RoundOutcome W U | c.val ∈ usedColors out.1 (kept out) ∧ out.1.symm c = w} =
        {out | out.1 w = c ∧ w ∈ kept out} := by
      ext out
      constructor
      · rintro ⟨h, he⟩
        have hEq : out.1.symm c = w := he
        exact ⟨(congrArg out.1 hEq).symm.trans (out.1.apply_symm_apply c), hEq ▸ (hUsed out).mp h⟩
      · rintro ⟨he, h⟩
        have hEq : out.1.symm c = w := by rw [← he, Equiv.symm_apply_apply]
        exact ⟨(hUsed out).mpr (hEq.symm ▸ h), hEq⟩
    change (roundLaw reference p).real {out | c.val ∈ usedColors out.1 (kept out) ∧ out.1.symm c = w} = _
    rwa [hEvent]

/-- When all slots have the same allowed count, the expected number
kept is that count times the common conditional retention rate. -/
theorem integral_card_roundKeptSlots_of_balanced_rows (m : ℕ) (hSize : 0 < U.card)
    (balance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = m)
    (hProb : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card) :
    (∫ out, ((roundKeptSlots arcs source target label priorRejects threshold forbidden out).card : ℝ)
      ∂(roundLaw reference p)) = (199 / 200 : ℝ) * m := by
  classical
  let μ := roundLaw reference p
  let kept : RoundOutcome W U → Finset W := roundKeptSlots arcs source target label priorRejects threshold forbidden
  let event (w : W) : Set (RoundOutcome W U) := {out | w ∈ kept out}
  have hCount (out : RoundOutcome W U) :
      ((kept out).card : ℝ) = ∑ w : W, (event w).indicator (1 : RoundOutcome W U → ℝ) out := by
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    have hFilter : (Finset.univ.filter fun w => out ∈ event w) = kept out := by
      ext w
      simp [event]
    rw [hFilter]
  change (∫ out, ((kept out).card : ℝ) ∂μ) = _
  simp_rw [hCount]
  rw [integral_finsetSum]
  · have hMeas (w : W) := (Set.to_countable (event w)).measurableSet
    simp_rw [integral_indicator_one (hMeas _)]
    have hCard : (Fintype.card W : ℝ) = U.card := by
      exact_mod_cast ((Fintype.card_congr reference).trans (Fintype.card_coe U))
    have hPos : (0 : ℝ) < U.card := by exact_mod_cast hSize
    calc
      _ = ∑ _ : W, (m : ℝ) * ((199 / 200 : ℝ) / U.card) := by
        apply Finset.sum_congr rfl
        intro w _
        have h := measureReal_roundKeptSlot reference p arcs source target label priorRejects threshold forbidden w (hProb w)
        rw [balance w] at h
        exact h
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard]
        field_simp [hPos.ne']
  · exact fun _ _ => Integrable.of_finite

/-- A balanced round leaves the same expected number of uncolored
slots and unused colors. -/
theorem integral_remaining_cards_of_balanced_rows (m : ℕ) (hSize : 0 < U.card)
    (balance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = m)
    (hProb : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let μ := roundLaw reference p
    (∫ out, (((W \ usedSlots (kept out)).card : ℕ) : ℝ) ∂μ) = (W.card : ℝ) - (199 / 200 : ℝ) * m ∧
    (∫ out, (((U \ usedColors out.1 (kept out)).card : ℕ) : ℝ) ∂μ) = (W.card : ℝ) - (199 / 200 : ℝ) * m := by
  let kept : RoundOutcome W U → Finset W := roundKeptSlots arcs source target label priorRejects threshold forbidden
  let μ := roundLaw reference p
  have hSlots (out : RoundOutcome W U) :
      ((W \ usedSlots (kept out)).card : ℝ) = (W.card : ℝ) - (kept out).card := by
    have hSub : usedSlots (kept out) ⊆ W := by
      intro w hw
      obtain ⟨s, _, rfl⟩ := mem_usedSlots.mp hw
      exact s.property
    rw [Finset.card_sdiff_of_subset hSub, Nat.cast_sub (Finset.card_le_card hSub), usedSlots, Finset.card_map]
  change (∫ out, ((W \ usedSlots (kept out)).card : ℝ) ∂μ) = _ ∧
    (∫ out, ((U \ usedColors out.1 (kept out)).card : ℝ) ∂μ) = _
  have hMean : (∫ out, ((W \ usedSlots (kept out)).card : ℝ) ∂μ) =
      (W.card : ℝ) - (199 / 200 : ℝ) * m := by
    simp_rw [hSlots]
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const]
    simp only [probReal_univ, one_smul]
    rw [integral_card_roundKeptSlots_of_balanced_rows reference p arcs source target label priorRejects threshold
      forbidden m hSize balance hProb]
  exact ⟨hMean, by simp_rw [← card_remaining_slots_eq_card_remaining_colors]; exact hMean⟩

end Marginals

end MolloyReed.DenseColoring
