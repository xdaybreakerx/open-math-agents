import DenseRoundMatching
import InitialRepeatedColors
import Mathlib.Probability.Distributions.Bernoulli

/-! Uniform dense-group matchings and probabilities for specified
matches in a round. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory RandomClassColors

scoped instance matchingMeasurableSpace {S T : Type*} : MeasurableSpace (S ≃ T) := ⊤

scoped instance matchingMeasurableSingleton {S T : Type*} :
    MeasurableSingletonClass (S ≃ T) := ⟨fun _ => trivial⟩

scoped instance roundEmbeddingMeasurableSpace {S T : Type*} : MeasurableSpace (S ↪ T) := ⊤

scoped instance roundEmbeddingMeasurableSingleton {S T : Type*} :
    MeasurableSingletonClass (S ↪ T) := ⟨fun _ => trivial⟩

section MatchingLaw

variable {S T : Type*} [Fintype S] [Fintype T]

private noncomputable def equivOfEmbedding (card : Fintype.card S = Fintype.card T)
    (f : S ↪ T) : S ≃ T :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, card⟩)

/-- With equally many slots and colors, the uniform injection law is
the uniform matching law. -/
noncomputable def uniformMatching (witness : S ≃ T) : Measure (S ≃ T) := by
  letI : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
  exact (uniformInjection S T).map (equivOfEmbedding (Fintype.card_congr witness))

instance (witness : S ≃ T) : IsProbabilityMeasure (uniformMatching witness) := by
  let : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
  unfold uniformMatching
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

private theorem map_uniformMatching_toEmbedding (witness : S ≃ T) :
    letI : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
    (uniformMatching witness).map (fun e => e.toEmbedding) = uniformInjection S T := by
  let nonempty : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
  unfold uniformMatching
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  change (uniformInjection S T).map id = _
  exact Measure.map_id

/-- Prescribing one slot of a matching costs one factor of the palette size. -/
theorem measureReal_match_eq (witness : S ≃ T) (w : S) (c : T) :
    (uniformMatching witness).real {f | f w = c} = 1 / (Fintype.card T : ℝ) := by
  let nonempty : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
  let event : Set (S ↪ T) := {f | f w = c}
  change (uniformMatching witness).real ((fun e : S ≃ T => e.toEmbedding) ⁻¹' event) = _
  rw [Measure.real, ← Measure.map_apply (measurable_of_countable _) (Set.to_countable event).measurableSet]
  change ((uniformMatching witness).map (fun e => e.toEmbedding)).real event = _
  rw [map_uniformMatching_toEmbedding]
  exact measureReal_at_eq w c

private def embeddingOfTwo {X : Type*} (x y : X) (hne : x ≠ y) : Bool ↪ X where
  toFun b := if b then y else x
  inj' := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl

/-- Specifying two distinct slots and two distinct colors gives the
exact two-point probability for sampling without replacement. -/
theorem measureReal_two_matches_eq (witness : S ≃ T) {w z : S} (hSlots : w ≠ z)
    {c b : T} (hColors : c ≠ b) :
    (uniformMatching witness).real {f | f w = c ∧ f z = b} =
      1 / ((Fintype.card T : ℝ) * ((Fintype.card T : ℝ) - 1)) := by
  let nonempty : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
  let event : Set (S ↪ T) := {f | f w = c ∧ f z = b}
  change (uniformMatching witness).real ((fun e : S ≃ T => e.toEmbedding) ⁻¹' event) = _
  rw [Measure.real, ← Measure.map_apply (measurable_of_countable _) (Set.to_countable event).measurableSet]
  change ((uniformMatching witness).map (fun e => e.toEmbedding)).real event = _
  rw [map_uniformMatching_toEmbedding]
  let sites := embeddingOfTwo w z hSlots
  let colors := embeddingOfTwo c b hColors
  have hEvent : event = {f | ∀ i, f (sites i) = colors i} := by
    ext f
    constructor
    · intro h i
      have hf : f w = c ∧ f z = b := h
      cases i
      · exact hf.1
      · exact hf.2
    · intro h
      exact ⟨h false, h true⟩
  have hCard : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨c⟩
  rw [hEvent, measureReal_prescribed_injection sites colors, Fintype.card_bool, Nat.descFactorial_succ,
    Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub hCard, Nat.cast_one, mul_comm]

/-- Prescribing the same color on different slots has probability zero,
so the two-point upper bound needs only distinct slots. -/
theorem measureReal_two_matches_le (witness : S ≃ T) {w z : S} (hSlots : w ≠ z) (c b : T) :
    (uniformMatching witness).real {f | f w = c ∧ f z = b} ≤
      1 / ((Fintype.card T : ℝ) * ((Fintype.card T : ℝ) - 1)) := by
  by_cases h : c = b
  · subst b
    have hEmpty : {f : S ≃ T | f w = c ∧ f z = c} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun f hf => hSlots (f.injective (hf.1.trans hf.2.symm))
    have hCard : (1 : ℝ) ≤ Fintype.card T := by
      exact_mod_cast (show 1 ≤ Fintype.card T from Fintype.card_pos_iff.mpr ⟨c⟩)
    rw [hEmpty, measureReal_empty]
    positivity
  · exact (measureReal_two_matches_eq witness hSlots h).le

omit [Fintype S] [Fintype T] in
noncomputable def matchingHits (pairs : Finset (S × T)) (f : S ≃ T) : Finset (S × T) :=
  open Classical in
  pairs.filter fun q => f q.1 = q.2

omit [Fintype S] [Fintype T] in
theorem mem_matchingHits (pairs : Finset (S × T)) (f : S ≃ T) (q : S × T) :
    q ∈ matchingHits pairs f ↔ q ∈ pairs ∧ f q.1 = q.2 := by
  classical
  simp only [matchingHits, Finset.mem_filter]

/-- A uniform matching has a binomial union bound for the number of
specified pairs it realizes, using sampling without replacement. -/
theorem measureReal_many_matching_hits_le (witness : S ≃ T) (pairs : Finset (S × T)) (k : ℕ) :
    (uniformMatching witness).real {f | k ≤ (matchingHits pairs f).card} ≤
      (pairs.card.choose k : ℝ) * (1 / ((Fintype.card T).descFactorial k : ℝ)) := by
  classical
  let μ := uniformMatching witness
  let event (B : Finset (S × T)) : Set (S ≃ T) := {f | ∀ q ∈ B, f q.1 = q.2}
  let candidates := pairs.powersetCard k
  have hSub : {f : S ≃ T | k ≤ (matchingHits pairs f).card} ⊆
      ⋃ B ∈ candidates, event B := by
    intro f hf
    obtain ⟨B, hB, hCard⟩ := Finset.exists_subset_card_eq hf
    have hHit (q : S × T) (hq : q ∈ B) := (mem_matchingHits pairs f q).mp (hB hq)
    exact Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨fun q hq => (hHit q hq).1, hCard⟩,
        fun q hq => (hHit q hq).2⟩⟩
  have hOne (B : Finset (S × T)) (hB : B ∈ candidates) :
      μ.real (event B) ≤ 1 / ((Fintype.card T).descFactorial k : ℝ) := by
    have hCard := (Finset.mem_powersetCard.mp hB).2
    by_cases hInject : Set.InjOn Prod.fst (B : Set (S × T)) ∧ Set.InjOn Prod.snd (B : Set (S × T))
    · let sites : B ↪ S := ⟨fun q => q.val.1, fun a b h => Subtype.ext (hInject.1 a.property b.property h)⟩
      let colors : B ↪ T := ⟨fun q => q.val.2, fun a b h => Subtype.ext (hInject.2 a.property b.property h)⟩
      let nonempty : Nonempty (S ↪ T) := ⟨witness.toEmbedding⟩
      let prescribed : Set (S ↪ T) := {g | ∀ q : B, g (sites q) = colors q}
      have hEvent : event B = (fun f : S ≃ T => f.toEmbedding) ⁻¹' prescribed := by
        ext f
        exact ⟨fun h q => h q.val q.property, fun h q hq => h ⟨q, hq⟩⟩
      rw [hEvent, show μ = uniformMatching witness from rfl, Measure.real,
        ← Measure.map_apply (measurable_of_countable _) (Set.to_countable prescribed).measurableSet]
      change ((uniformMatching witness).map (fun f => f.toEmbedding)).real prescribed ≤ _
      rw [map_uniformMatching_toEmbedding, ← hCard, ← Fintype.card_coe B]
      exact (measureReal_prescribed_injection sites colors).le
    · have hEmpty : event B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro f hf
        apply hInject
        constructor
        · intro q hq r hr he
          exact Prod.ext he ((hf q hq).symm.trans ((congrArg f he).trans (hf r hr)))
        · intro q hq r hr he
          exact Prod.ext (f.injective ((hf q hq).trans (he.trans (hf r hr).symm))) he
      rw [hEmpty, measureReal_empty]
      positivity
  refine ((measureReal_mono (μ := μ) hSub (measure_ne_top μ _)).trans
    (measureReal_biUnion_finset_le candidates event)).trans ?_
  calc
    ∑ B ∈ candidates, μ.real (event B) ≤ ∑ _ ∈ candidates, 1 / ((Fintype.card T).descFactorial k : ℝ) :=
      Finset.sum_le_sum hOne
    _ = _ := by simp [candidates, Finset.card_powersetCard, nsmul_eq_mul]

end MatchingLaw

section Overload

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

omit [DecidableEq C] in
private theorem proposedColor_mem (matching : W ≃ U) {w : A} {a : C}
    (h : proposedColor matching w = some a) : w ∈ W ∧ a ∈ U := by
  unfold proposedColor at h
  split_ifs at h with hw
  exact ⟨hw, Option.some.inj h ▸ (matching ⟨w, hw⟩).property⟩

set_option maxHeartbeats 1100000 in
/-- After fixing one proposed match, an overloaded target needs at least
`threshold - 1` matches from other slots. Each has the two-point
probability, and a target admits at most one arc per available color. -/
theorem measureReal_selected_and_target_overloaded_le (reference : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (proper : Set.InjOn (fun e => (target e, label e)) (arcs : Set E))
    (w : W) (c : U) (v : V) (threshold : ℕ) (hThreshold : 2 ≤ threshold) (hSize : 2 ≤ U.card) :
    (uniformMatching reference).real {f | f w = c ∧
      threshold ≤ ((proposedRejects f arcs source label).filter fun e => target e = v).card} ≤
        (1 / (U.card : ℝ)) * (2 / ((threshold - 1 : ℕ) : ℝ)) := by
  classical
  let μ := uniformMatching reference
  let n : ℝ := U.card
  let k : ℝ := (threshold - 1 : ℕ)
  let hitsAt (f : W ≃ U) := (proposedRejects f arcs source label).filter fun e => target e = v
  let E₀ : Set (W ≃ U) := {f | f w = c ∧ threshold ≤ (hitsAt f).card}
  let candidates := arcs.filter fun e => target e = v ∧ source e ≠ w.val ∧ source e ∈ W ∧ label e ∈ U
  let hit (e : E) : Set (W ≃ U) :=
    {f | f w = c ∧ proposedColor f (source e) = some (label e)}
  have hn : 2 ≤ n := by dsimp only [n]; exact_mod_cast hSize
  have hnPos : 0 < n := by linarith
  have hnSub : 0 < n - 1 := by linarith
  have hkPos : 0 < k := by dsimp only [k]; exact_mod_cast (show 0 < threshold - 1 by omega)
  have hCandidates : candidates.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn label
    · exact fun _ he => (Finset.mem_filter.mp he).2.2.2.2
    · intro e he r hr hLabels
      obtain ⟨heArc, heTarget, _⟩ := Finset.mem_filter.mp he
      obtain ⟨hrArc, hrTarget, _⟩ := Finset.mem_filter.mp hr
      exact proper heArc hrArc (Prod.ext (heTarget.trans hrTarget.symm) hLabels)
  have hHitBound (e : E) (he : e ∈ candidates) : μ.real (hit e) ≤ 1 / (n * (n - 1)) := by
    obtain ⟨_, _, hOther, hW, hU⟩ := Finset.mem_filter.mp he
    let z : W := ⟨source e, hW⟩
    let b : U := ⟨label e, hU⟩
    have hNe : w ≠ z := fun h => hOther (congrArg Subtype.val h.symm)
    have hEvent : hit e = {f | f w = c ∧ f z = b} := by
      ext f
      change (f w = c ∧ proposedColor f (source e) = some (label e)) ↔ _
      rw [proposedColor, dif_pos hW]
      exact and_congr_right fun _ => ⟨fun h => Subtype.ext (Option.some.inj h),
        fun h => congrArg (fun a : U => some a.val) h⟩
    rw [hEvent]
    simpa only [μ, n, Fintype.card_coe] using measureReal_two_matches_le reference hNe c b
  let I (S : Set (W ≃ U)) := S.indicator (1 : (W ≃ U) → ℝ)
  have hPoint (f : W ≃ U) : k * I E₀ f ≤ ∑ e ∈ candidates, I (hit e) f := by
    by_cases hf : f ∈ E₀
    · let fromW := (hitsAt f).filter fun e => source e = w.val
      let other := (hitsAt f).filter fun e => source e ≠ w.val
      have hCount : threshold ≤ (hitsAt f).card := hf.2
      have hChosen : f w = c := hf.1
      have hFromW (e : E) (he : e ∈ fromW) :
          e ∈ arcs ∧ target e = v ∧ label e = c.val := by
        obtain ⟨heHits, heSource⟩ := Finset.mem_filter.mp he
        obtain ⟨hProposal, hTarget⟩ := Finset.mem_filter.mp heHits
        obtain ⟨heArc, hColor⟩ := Finset.mem_filter.mp hProposal
        rw [heSource, proposedColor, dif_pos w.property] at hColor
        change some (f w).val = some (label e) at hColor
        rw [hChosen] at hColor
        exact ⟨heArc, hTarget, (Option.some.inj hColor).symm⟩
      have hOne : fromW.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro e he r hr
        obtain ⟨heArc, heV, heC⟩ := hFromW e he
        obtain ⟨hrArc, hrV, hrC⟩ := hFromW r hr
        exact proper heArc hrArc (Prod.ext (heV.trans hrV.symm) (heC.trans hrC.symm))
      have hSplit : fromW.card + other.card = (hitsAt f).card :=
        Finset.card_filter_add_card_filter_not (s := hitsAt f) (fun e => source e = w.val)
      have hElse : threshold - 1 ≤ other.card := by omega
      have hSub : other ⊆ candidates.filter (fun e => f ∈ hit e) := by
        intro e he
        obtain ⟨heHits, heOther⟩ := Finset.mem_filter.mp he
        obtain ⟨hProposed, hTarget⟩ := Finset.mem_filter.mp heHits
        obtain ⟨heArc, hColor⟩ := Finset.mem_filter.mp hProposed
        obtain ⟨heW, heU⟩ := proposedColor_mem f hColor
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heArc, hTarget, heOther, heW, heU⟩, hChosen, hColor⟩
      have hElse' := hElse.trans (Finset.card_le_card hSub)
      have hSum : (∑ e ∈ candidates, I (hit e) f) = ((candidates.filter fun e => f ∈ hit e).card : ℝ) := by
        simp only [I, Set.indicator_apply, Pi.one_apply]
        exact Finset.sum_boole _ _
      rw [hSum, show I E₀ f = 1 from Set.indicator_of_mem hf _, mul_one]
      dsimp only [k]
      exact_mod_cast hElse'
    · simp only [I, Set.indicator_of_notMem hf, mul_zero]
      exact Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hIntegrate := integral_mono (μ := μ)
    (f := fun f => k * I E₀ f) (g := fun f => ∑ e ∈ candidates, I (hit e) f)
    Integrable.of_finite Integrable.of_finite hPoint
  rw [integral_const_mul, integral_finsetSum] at hIntegrate
  · have hMeas (S : Set (W ≃ U)) : MeasurableSet S := (Set.to_countable S).measurableSet
    simp_rw [I, integral_indicator_one (hMeas _)] at hIntegrate
    have hCandReal : (candidates.card : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hCandidates
    have hSum : (∑ e ∈ candidates, μ.real (hit e)) ≤ n * (1 / (n * (n - 1))) := calc
      _ ≤ ∑ _ ∈ candidates, 1 / (n * (n - 1)) := Finset.sum_le_sum hHitBound
      _ = _ * (1 / (n * (n - 1))) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCandReal (div_nonneg zero_le_one (mul_nonneg hnPos.le hnSub.le))
    have hRatio : n * (1 / (n * (n - 1))) ≤ 2 / n := by
      calc
        _ = 1 / (n - 1) := by field_simp
        _ ≤ _ := (div_le_div_iff₀ hnSub hnPos).mpr (by linarith)
    change μ.real E₀ ≤ (1 / n) * (2 / k)
    calc
      _ ≤ (2 / n) / k := (le_div_iff₀ hkPos).mpr (by rw [mul_comm]; exact hIntegrate.trans (hSum.trans hRatio))
      _ = _ := by ring
  · exact fun e _ => Integrable.of_finite

/-- Conditioning on a proposed class–color match, the chance of
overloading one of the targets of that match is at most
`4 / (threshold - 1)` when the match can cause at most two rejects. -/
theorem selected_overload_probability_le (reference : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (proper : Set.InjOn (fun e => (target e, label e)) (arcs : Set E))
    (w : W) (c : U) (threshold : ℕ) (hThreshold : 2 ≤ threshold) (hSize : 2 ≤ U.card)
    (hOutgoing : (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    let μ := uniformMatching reference
    (μ.real {f | f w = c ∧ ∃ e ∈ arcs, source e = w.val ∧ label e = c.val ∧
      threshold ≤ ((proposedRejects f arcs source label).filter fun r => target r = target e).card}) /
      μ.real {f | f w = c} ≤ 4 / ((threshold - 1 : ℕ) : ℝ) := by
  classical
  let μ := uniformMatching reference
  let n : ℝ := U.card
  let k : ℝ := (threshold - 1 : ℕ)
  let outgoing := arcs.filter fun e => source e = w.val ∧ label e = c.val
  let events (e : E) : Set (W ≃ U) :=
    {f | f w = c ∧ threshold ≤ ((proposedRejects f arcs source label).filter fun r => target r = target e).card}
  let bad : Set (W ≃ U) := {f | f w = c ∧ ∃ e ∈ arcs, source e = w.val ∧ label e = c.val ∧
    threshold ≤ ((proposedRejects f arcs source label).filter fun r => target r = target e).card}
  have hSub : bad ⊆ ⋃ e ∈ outgoing, events e := by
    intro f hf
    obtain ⟨hMatch, e, he, hSource, hLabel, hCount⟩ := hf
    exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨he, hSource, hLabel⟩, hMatch, hCount⟩⟩
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast (show 0 < U.card by omega)
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast (show 0 < threshold - 1 by omega)
  have hCard : (outgoing.card : ℝ) ≤ 2 := by exact_mod_cast hOutgoing
  have hBound : μ.real bad ≤ (1 / n) * (4 / k) := calc
    _ ≤ ∑ e ∈ outgoing, μ.real (events e) :=
      (measureReal_mono hSub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le outgoing events)
    _ ≤ ∑ _ ∈ outgoing, (1 / n) * (2 / k) := Finset.sum_le_sum fun e _ =>
      measureReal_selected_and_target_overloaded_le reference arcs source target label proper w c (target e)
        threshold hThreshold hSize
    _ = (outgoing.card : ℝ) * ((1 / n) * (2 / k)) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((1 / n) * (2 / k)) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring
  have hFixed : μ.real {f | f w = c} = 1 / n := by
    simpa only [μ, n, Fintype.card_coe] using measureReal_match_eq reference w c
  change μ.real bad / μ.real {f | f w = c} ≤ 4 / k
  rw [hFixed]
  exact (div_le_iff₀ (by positivity)).mpr (hBound.trans_eq (by ring))

end Overload

section Retention

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An independent Bernoulli coin can lower the conditional acceptance
probability to a common value when the overload probability is at most
one in four hundred. -/
theorem exists_equalizing_retention_coin (μ : Measure Ω) [IsProbabilityMeasure μ]
    (chosen bad : Set Ω) (hSub : bad ⊆ chosen) (hMeas : MeasurableSet bad)
    (hChosen : 0 < μ.real chosen) (hBound : μ.real bad / μ.real chosen ≤ 1 / 400) :
    ∃ p : unitInterval, (μ.prod (bernoulliMeasure true false p)).real ((chosen \ bad) ×ˢ {true}) /
      μ.real chosen = 199 / 200 := by
  let r := μ.real bad / μ.real chosen
  let keep := (199 / 200 : ℝ) / (1 - r)
  have hPos : 0 < 1 - r := by
    have hr : r ≤ 1 / 400 := hBound
    linarith
  have hNonneg : 0 ≤ keep := div_nonneg (by norm_num) hPos.le
  have hLe : keep ≤ 1 := by
    apply (div_le_iff₀ hPos).mpr
    have hr : r ≤ 1 / 400 := hBound
    linarith
  let p : unitInterval := ⟨keep, hNonneg, hLe⟩
  refine ⟨p, ?_⟩
  have hFlip : (bernoulliMeasure true false p).real {true} = keep := by
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)
  have hSafe : μ.real (chosen \ bad) / μ.real chosen = 1 - r := by
    rw [measureReal_sdiff hSub hMeas, sub_div, div_self hChosen.ne']
  rw [measureReal_prod_prod, hFlip]
  calc
    _ = (μ.real (chosen \ bad) / μ.real chosen) * keep := by ring
    _ = _ := by rw [hSafe]; dsimp only [keep]; field_simp [hPos.ne']

end Retention

section MatchingRetention

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

/-- An allowed match can be retained with the same conditional
probability as every other allowed match after overload screening. -/
theorem exists_selected_retention_coin (reference : W ≃ U) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C)
    (proper : Set.InjOn (fun e => (target e, label e)) (arcs : Set E))
    (w : W) (c : U) (threshold : ℕ) (hThreshold : 1601 ≤ threshold) (hSize : 2 ≤ U.card)
    (hOutgoing : (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    let μ := uniformMatching reference
    let chosen : Set (W ≃ U) := {f | f w = c}
    let bad : Set (W ≃ U) := {f | f w = c ∧ ∃ e ∈ arcs, source e = w.val ∧ label e = c.val ∧
      threshold ≤ ((proposedRejects f arcs source label).filter fun r => target r = target e).card}
    ∃ p : unitInterval, (μ.prod (bernoulliMeasure true false p)).real ((chosen \ bad) ×ˢ {true}) /
      μ.real chosen = 199 / 200 := by
  let μ := uniformMatching reference
  let chosen : Set (W ≃ U) := {f | f w = c}
  let bad : Set (W ≃ U) := {f | f w = c ∧ ∃ e ∈ arcs, source e = w.val ∧ label e = c.val ∧
      threshold ≤ ((proposedRejects f arcs source label).filter fun r => target r = target e).card}
  have hChosen : 0 < μ.real chosen := by
    change 0 < (uniformMatching reference).real {f | f w = c}
    rw [measureReal_match_eq, Fintype.card_coe]
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < U.card by omega))
  have hk : (1600 : ℝ) ≤ ((threshold - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1600 ≤ threshold - 1 by omega)
  have hSmall : μ.real bad / μ.real chosen ≤ 1 / 400 :=
    (selected_overload_probability_le reference arcs source target label proper w c threshold
      (by omega) hSize hOutgoing).trans (by
        calc
          _ ≤ 4 / (1600 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
          _ = _ := by norm_num)
  exact exists_equalizing_retention_coin μ chosen bad (fun _ h => h.1) (Set.to_countable bad).measurableSet hChosen hSmall

end MatchingRetention

end MolloyReed.DenseColoring
