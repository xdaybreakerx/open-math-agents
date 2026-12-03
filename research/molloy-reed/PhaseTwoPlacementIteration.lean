import PhaseTwoPlacementLaw
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Combine the placement and survival bounds without a union bound
over all rounds. A pair still available keeps a budget of two divided
by the current pool size. -/

namespace MolloyReed.DenseColoring

open MeasureTheory
open scoped ENNReal

section FiniteStates

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Run a finite number of transitions, allowing the transition law
at each round to depend on the current state. -/
noncomputable def denseStateLaw (step : S → Measure S) : ℕ → S → Measure S
  | 0, s => Measure.dirac s
  | n + 1, s => (step s).bind (denseStateLaw step n)

omit [Finite S] [MeasurableSingletonClass S] in
theorem denseStateLaw_zero (step : S → Measure S) (s : S) :
    denseStateLaw step 0 s = Measure.dirac s := rfl

theorem denseStateLaw_isProbabilityMeasure (step : S → Measure S)
    (hProb : ∀ s, IsProbabilityMeasure (step s)) (n : ℕ) (s : S) :
    IsProbabilityMeasure (denseStateLaw step n s) := by
  induction n generalizing s with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    let : IsProbabilityMeasure (step s) := hProb s
    exact isProbabilityMeasure_bind (measurable_of_countable (denseStateLaw step n)).aemeasurable
      (ae_of_all _ ih)

private theorem denseStateLaw_ae_succ (step : S → Measure S) (n : ℕ) (s : S)
    [IsProbabilityMeasure (step s)] (p : S → Prop)
    (h : ∀ᵐ t ∂step s, ∀ᵐ u ∂denseStateLaw step n t, p u) :
    ∀ᵐ u ∂denseStateLaw step (n + 1) s, p u := by
  rw [ae_iff]
  simp_rw [ae_iff] at h
  change (step s).bind (denseStateLaw step n) {u | ¬p u} = _
  rw [Measure.bind_apply (Set.to_countable _).measurableSet
    (measurable_of_countable (denseStateLaw step n)).aemeasurable, lintegral_eq_const h]

/-- Decreasing the pool at every live step gives a finite upper bound
on the time to reach the stopping size. -/
theorem denseStateLaw_ae_below_cutoff (step : S → Measure S)
    (hProb : ∀ s, IsProbabilityMeasure (step s))
    (valid : S → Prop) (pool : S → ℕ) (cutoff : ℕ)
    (hStep : ∀ s, valid s → ∀ᵐ t ∂step s, valid t ∧ pool t ≤ pool s ∧
      (cutoff ≤ pool s → pool t < pool s))
    (n : ℕ) (s : S) (hs : valid s) :
    ∀ᵐ t ∂denseStateLaw step n s, valid t ∧ (pool t < cutoff ∨ pool t + n ≤ pool s) := by
  induction n generalizing s with
  | zero =>
    rw [denseStateLaw_zero, ae_dirac_iff (Set.to_countable _).measurableSet]
    exact ⟨hs, Or.inr (by omega)⟩
  | succ n ih =>
    let : IsProbabilityMeasure (step s) := hProb s
    apply denseStateLaw_ae_succ step n s
    filter_upwards [hStep s hs] with t ht
    filter_upwards [ih t ht.1] with u hu
    refine ⟨hu.1, ?_⟩
    rcases hu.2 with hu | hu
    · exact Or.inl hu
    · by_cases hSize : cutoff ≤ pool s
      · have hDrop := ht.2.2 hSize
        exact Or.inr (by omega)
      · have hStay := ht.2.1
        exact Or.inl (by omega)

private theorem denseStateLaw_event_le_of_potential (step : S → Measure S)
    (event : Set S) (potential : S → ℝ≥0∞) (hEvent : ∀ s ∈ event, 1 ≤ potential s)
    (hStep : ∀ s, (∫⁻ t, potential t ∂step s) ≤ potential s) (n : ℕ) (s : S) :
    denseStateLaw step n s event ≤ potential s := by
  induction n generalizing s with
  | zero =>
    rw [denseStateLaw_zero, Measure.dirac_apply]
    by_cases hs : s ∈ event
    · simpa [Set.indicator_of_mem hs] using hEvent s hs
    · simp [Set.indicator_of_notMem hs]
  | succ n ih =>
    change (step s).bind (denseStateLaw step n) event ≤ _
    rw [Measure.bind_apply (Set.to_countable event).measurableSet
      (measurable_of_countable (denseStateLaw step n)).aemeasurable]
    exact (lintegral_mono ih).trans (hStep s)

open Classical in
/-- The probability of having assigned a specified pair after any
finite sequence of conditioned rounds is at most two divided by the
initial unused pool size. -/
theorem measureReal_denseStateLaw_placed_le (step : S → Measure S)
    (hProb : ∀ s, IsProbabilityMeasure (step s))
    (ready active placed : Set S) (pool : S → ℕ)
    (hStopped : ∀ s ∉ ready, step s = Measure.dirac s)
    (hLarge : ∀ s ∈ ready, 2 ≤ pool s)
    (hNext : ∀ s ∈ ready, ∀ᵐ t ∂step s,
      (pool s : ℝ) / 16 ≤ pool t ∧ (t ∈ active → s ∈ active) ∧
        (t ∈ placed → s ∈ placed ∨ s ∈ active))
    (hAssign : ∀ s ∈ ready, s ∈ active → (step s).real placed ≤ (4 / 3 : ℝ) / pool s)
    (hSurvive : ∀ s ∈ ready, s ∈ active → (step s).real active ≤ (2 / 105 : ℝ))
    (rounds : ℕ) (s : S) (hs : s ∉ placed) :
    (denseStateLaw step rounds s).real placed ≤ (2 : ℝ) / pool s := by
  classical
  let potential (t : S) : ℝ≥0∞ :=
    if t ∈ placed then 1 else if t ∈ active then ENNReal.ofReal (min 1 (2 / (pool t : ℝ))) else 0
  have hMark (t : S) (ht : t ∈ placed) : 1 ≤ potential t := by simp [potential, ht]
  have hOne (t : S) : potential t ≤ 1 := by
    by_cases ht : t ∈ placed <;> by_cases ha : t ∈ active
    · simp [potential, ht]
    · simp [potential, ht]
    · simp only [potential, ht, ha, if_true]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one
    · simp [potential, ht, ha]
  have hStep (u : S) : (∫⁻ t, potential t ∂step u) ≤ potential u := by
    let : IsProbabilityMeasure (step u) := hProb u
    by_cases hReady : u ∈ ready
    · by_cases hPlaced : u ∈ placed
      · calc
          _ ≤ ∫⁻ _ : S, (1 : ℝ≥0∞) ∂step u := lintegral_mono hOne
          _ = _ := by simp [potential, hPlaced]
      · by_cases hActive : u ∈ active
        · have hu2 : (2 : ℝ) ≤ pool u := by exact_mod_cast hLarge u hReady
          have huPos : (0 : ℝ) < pool u := by linarith
          have hBudgetSmall : (2 : ℝ) / pool u ≤ 1 := (div_le_iff₀ huPos).mpr (by linarith)
          let hit := placed.indicator (fun _ : S => (1 : ℝ≥0∞))
          let rest := active.indicator (fun _ : S => ENNReal.ofReal ((32 : ℝ) / pool u))
          have hDom : ∀ᵐ t ∂step u, potential t ≤ hit t + rest t := by
            filter_upwards [hNext u hReady] with t ht
            by_cases hp : t ∈ placed
            · simp only [potential, hp, if_true, hit, Set.indicator_of_mem]
              exact le_self_add
            · by_cases ha : t ∈ active
              · simp only [potential, hp, ha, if_true, hit, rest,
                  Set.indicator_of_notMem hp, Set.indicator_of_mem ha, zero_add]
                apply ENNReal.ofReal_le_ofReal
                refine (min_le_right _ _).trans ?_
                calc
                  _ ≤ (2 : ℝ) / ((pool u : ℝ) / 16) :=
                    div_le_div_of_nonneg_left (by norm_num) (by positivity) ht.1
                  _ = _ := by field_simp [huPos.ne']; norm_num
              · simp [potential, hp, ha]
          have hHit : step u placed ≤ ENNReal.ofReal ((4 / 3 : ℝ) / pool u) :=
            (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr (hAssign u hReady hActive)
          have hRest : step u active ≤ ENNReal.ofReal (2 / 105 : ℝ) :=
            (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mpr (hSurvive u hReady hActive)
          have hIntegrate : (∫⁻ t, hit t + rest t ∂step u) =
              step u placed + ENNReal.ofReal ((32 : ℝ) / pool u) * step u active := by
            rw [lintegral_add_left (measurable_of_countable hit)]
            dsimp only [hit, rest]
            rw [lintegral_indicator_const (Set.to_countable placed).measurableSet,
              lintegral_indicator_const (Set.to_countable active).measurableSet, one_mul]
          calc
            _ ≤ ∫⁻ t, hit t + rest t ∂step u := lintegral_mono_ae hDom
            _ = _ := hIntegrate
            _ ≤ ENNReal.ofReal ((4 / 3 : ℝ) / pool u) +
                ENNReal.ofReal ((32 : ℝ) / pool u) * ENNReal.ofReal (2 / 105 : ℝ) :=
              add_le_add hHit (by gcongr)
            _ ≤ _ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
              simp only [potential, hPlaced, hActive, if_true, min_eq_right hBudgetSmall]
              apply ENNReal.ofReal_le_ofReal
              field_simp [huPos.ne']
              norm_num
        · have hZero : ∀ᵐ t ∂step u, potential t = 0 := by
            filter_upwards [hNext u hReady] with t ht
            have hNotPlaced : t ∉ placed := fun hp => (ht.2.2 hp).elim hPlaced hActive
            have hNotActive : t ∉ active := fun ha => hActive (ht.2.1 ha)
            simp [potential, hNotPlaced, hNotActive]
          rw [lintegral_eq_const hZero]
          simp [potential, hPlaced, hActive]
    · rw [hStopped u hReady, lintegral_dirac]
  have hBound := denseStateLaw_event_le_of_potential step placed potential hMark hStep rounds s
  have hInit : potential s ≤ ENNReal.ofReal ((2 : ℝ) / pool s) := by
    by_cases hActive : s ∈ active
    · simp only [potential, hs, hActive, if_true]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · simp [potential, hs, hActive]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hBound.trans hInit)

end FiniteStates

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring
open scoped MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- One law for a finished dense group controls all placements
simultaneously. Its draws preserve the initial painting and the internal
reject bound and stop below the logarithmic pool cutoff. -/
theorem exists_denseState_final_placement_distribution (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group) (initial : P.DenseState j)
    (baseline : Finset (P.InternalArc j)) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (valid : initial.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold)
    (hThreshold : 1601 ≤ threshold)
    (hInitial : (P.denseStateForbiddenCap label j initial : ℝ) +
      50 * (P.denseStatePotentialCap label j initial : ℝ) ≤ (3 / 100 : ℝ) * initial.colors.card) :
    ∃ law : Measure (P.DenseState j), IsProbabilityMeasure law ∧
      (∀ᵐ final ∂law, final.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
        (fun e => label e.val.2 e.val.1) threshold ∧
        (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
        final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold ∧
        (∀ w c, initial.paint w = none → final.paint w = some c → c ∈ initial.colors) ∧
        final.rawPalette ⊆ initial.rawPalette) ∧
      ∀ (w : initial.slots) (c : initial.colors), law.real {final | final.paint w.val = some c.val} ≤
        (2 : ℝ) / initial.colors.card := by
  classical
  let pool (s : P.DenseState j) := s.colors.card
  let vertices := (P.block j).card
  let κ := denseRoundLogScale (pool initial) vertices threshold
  let cutoff := denseRoundStoppingSize (pool initial) vertices threshold
  let stateValid (s : P.DenseState j) :=
    s.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold ∧
      P.DenseStateEnvelope label j s κ ∧ pool s ≤ pool initial ∧
      (∀ w c, initial.paint w = some c → s.paint w = some c) ∧ s.colors ⊆ initial.colors ∧
      ∀ w c, initial.paint w = none → s.paint w = some c → c ∈ initial.colors
  let ready : Set (P.DenseState j) := {s | stateValid s ∧ cutoff ≤ pool s}
  let supported (s t : P.DenseState j) :=
    t.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) threshold ∧
      P.DenseStateEnvelope label j t κ ∧ (pool s : ℝ) / 16 ≤ (pool t : ℝ) ∧
      (pool t : ℝ) ≤ (pool s : ℝ) / 8 ∧ t.slots ⊆ s.slots ∧ t.colors ⊆ s.colors ∧
      (∀ w c, s.paint w = some c → t.paint w = some c) ∧
      ∀ w c, s.paint w = none → t.paint w = some c → c ∈ s.colors
  have hκ : 0 ≤ κ := by dsimp [κ, denseRoundLogScale]; positivity
  have hCutoff : 10000 ≤ cutoff := le_max_left _ _
  have hScale : 400000 * κ ≤ Real.sqrt cutoff := by
    apply Real.le_sqrt_of_sq_le
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 10000 _))
  have hGood (s : ↥ready) : ∃ μ : Measure (P.DenseState j), IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ, supported s.val t) ∧
      (∀ (w : s.val.slots) (c : s.val.colors), μ.real {t | t.paint w.val = some c.val} ≤
        (4 / 3 : ℝ) / pool s.val) ∧
      ∀ (w : s.val.slots) (c : s.val.colors), μ.real {t | w.val ∈ t.slots ∧ c.val ∈ t.colors} ≤ (2 / 105 : ℝ) := by
    obtain ⟨⟨hs, hInv, hUpper, _⟩, hSize⟩ := s.property
    have hLarge := hCutoff.trans hSize
    have hScale' := hScale.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hSize))
    have hBudget := denseRoundFailureBudget_le_quarter (pool s.val) (pool initial) vertices threshold
      (by omega) hUpper (by omega)
    exact P.exists_denseState_advance_distribution label j s.val baseline threshold κ proper symmetric hs
      hThreshold hLarge hκ hScale' hInv (hs.card_eq.symm ▸ hBudget)
  choose accepted hAccepted using hGood
  let step (s : P.DenseState j) : Measure (P.DenseState j) :=
    if h : s ∈ ready then accepted ⟨s, h⟩ else Measure.dirac s
  have hStopped (s : P.DenseState j) (h : s ∉ ready) : step s = Measure.dirac s := dif_neg h
  have hProb (s : P.DenseState j) : IsProbabilityMeasure (step s) := by
    by_cases h : s ∈ ready
    · rw [show step s = accepted ⟨s, h⟩ from dif_pos h]
      exact (hAccepted ⟨s, h⟩).1
    · rw [hStopped s h]
      exact Measure.dirac.isProbabilityMeasure
  have hStep (s : P.DenseState j) (h : s ∈ ready) : ∀ᵐ t ∂step s, supported s t := by
    rw [show step s = accepted ⟨s, h⟩ from dif_pos h]
    exact (hAccepted ⟨s, h⟩).2.1
  have hRank (s : P.DenseState j) (hs : stateValid s) : ∀ᵐ t ∂step s, stateValid t ∧ pool t ≤ pool s ∧
      (cutoff ≤ pool s → pool t < pool s) := by
    by_cases h : s ∈ ready
    · filter_upwards [hStep s h] with t ht
      obtain ⟨hValid, hInv, _, hSmall, _, hColors, hExt, hAssigned⟩ := ht
      obtain ⟨_, _, hInitUpper, hInitExtend, hInitColors, hInitAssigned⟩ := hs
      have hLarge : 10000 ≤ pool s := hCutoff.trans h.2
      have hPos : (0 : ℝ) < pool s := by exact_mod_cast (show 0 < pool s by omega)
      have hDrop : pool t < pool s := by
        exact_mod_cast (show (pool t : ℝ) < (pool s : ℝ) by linarith)
      refine ⟨⟨hValid, hInv, hDrop.le.trans hInitUpper, fun w c hw => hExt w c (hInitExtend w c hw),
        hColors.trans hInitColors, ?_⟩, hDrop.le, fun _ => hDrop⟩
      intro w c hw hc
      cases hOld : s.paint w with
      | none => exact hInitColors (hAssigned w c hOld hc)
      | some a =>
        have hColor : a = c := Option.some.inj ((hExt w a hOld).symm.trans hc)
        subst a
        exact hInitAssigned w c hw hOld
    · rw [hStopped s h, ae_dirac_iff (Set.to_countable _).measurableSet]
      exact ⟨hs, le_rfl, fun hCut => (h ⟨hs, hCut⟩).elim⟩
  let rounds := pool initial + 1
  let law := denseStateLaw step rounds initial
  have hin : stateValid initial := ⟨valid, hInitial.trans (le_add_of_nonneg_right (by positivity)),
    le_rfl, (fun _ _ h => h), Finset.Subset.rfl, fun w _ h h' => by rw [h] at h'; cases h'⟩
  refine ⟨law, denseStateLaw_isProbabilityMeasure step hProb rounds initial, ?_, ?_⟩
  · filter_upwards [denseStateLaw_ae_below_cutoff step hProb stateValid pool cutoff hRank rounds initial hin] with s hs
    rcases hs.2 with hSmall | hImpossible
    · obtain ⟨hValid, _, _, hExtends, hColors, hAssigned⟩ := hs.1
      refine ⟨hValid, hExtends, hSmall, hAssigned, ?_⟩
      intro c hc
      rcases hc with hPool | ⟨w, hw⟩
      · exact Or.inl (hColors hPool)
      · cases hp : initial.paint w with
        | none => exact Or.inl (hAssigned w c hp hw)
        | some a =>
          have ha : a = c := Option.some.inj ((hExtends w a hp).symm.trans hw)
          exact Or.inr ⟨w, ha ▸ hp⟩
    · dsimp only [rounds] at hImpossible
      omega
  · intro w c
    let placed : Set (P.DenseState j) := {s | s.paint w.val = some c.val}
    let active : Set (P.DenseState j) := {s | w.val ∈ s.slots ∧ c.val ∈ s.colors}
    have hNotPlaced : initial ∉ placed := by
      change initial.paint w.val ≠ some c.val
      rw [(valid.uncolored w.val).mpr w.property]
      simp
    apply measureReal_denseStateLaw_placed_le step hProb ready active placed pool hStopped _ _ _ _
      rounds initial hNotPlaced
    · intro s hs
      have := hCutoff.trans hs.2
      omega
    · intro s hs
      filter_upwards [hStep s hs] with t ht
      obtain ⟨_, _, hLow, _, hSlots, hColors, hExt, hNew⟩ := ht
      refine ⟨hLow, fun h => ⟨hSlots h.1, hColors h.2⟩, ?_⟩
      intro h
      cases hw : s.paint w.val with
      | none => exact Or.inr ⟨(hs.1.1.uncolored w.val).mp hw, hNew w.val c.val hw h⟩
      | some a => exact Or.inl (hw.trans ((hExt w.val a hw).symm.trans h))
    · intro s hs ha
      rw [show step s = accepted ⟨s, hs⟩ from dif_pos hs]
      exact (hAccepted ⟨s, hs⟩).2.2.1 ⟨w.val, ha.1⟩ ⟨c.val, ha.2⟩
    · intro s hs ha
      rw [show step s = accepted ⟨s, hs⟩ from dif_pos hs]
      exact (hAccepted ⟨s, hs⟩).2.2.2 ⟨w.val, ha.1⟩ ⟨c.val, ha.2⟩

/-- With the Phase 1 pool size, any fixed color has probability at most
`20000 / d` of becoming the new color of a given class. -/
theorem exists_denseState_from_initial_placement_distribution (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit F : ℕ)
    (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (j : P.Group) (threshold : ℕ)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (hThreshold : 1601 ≤ threshold) (hd : 10000 ≤ d) (hSeed : (seed j).card = d / 5000)
    (hCap : ∀ v ∈ P.block j, ((P.initialPotentialRejects label gap limit F seed sample j v).card : ℝ) <
      3 * ((seed j).card : ℝ) ^ 2 / (d : ℝ)) :
    let initial := P.initialDenseState label gap limit F seed sample j
    let baseline := P.phaseOneInternalRejects label gap limit F seed sample j
    ∃ law : Measure (P.DenseState j), IsProbabilityMeasure law ∧
      (∀ᵐ final ∂law, final.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
        (fun e => label e.val.2 e.val.1) threshold ∧
        (∀ w c, initial.paint w = some c → final.paint w = some c) ∧
        final.colors.card < denseRoundStoppingSize initial.colors.card (P.block j).card threshold ∧
        final.rawPalette ⊆ initial.rawPalette) ∧
      ∀ (w : initial.slots) (c : Fin (d + 1)), law.real {final | final.paint w.val = some c} ≤
        (20000 : ℝ) / d := by
  let initial := P.initialDenseState label gap limit F seed sample j
  let baseline := P.phaseOneInternalRejects label gap limit F seed sample j
  have hValid : initial.Valid Finset.univ baseline (P.internalArcSource j) (fun e => e.val.2)
      (fun e => label e.val.2 e.val.1) threshold :=
    P.initialDenseState_valid label gap limit F seed sample j threshold (by omega)
  have hInitial := P.initialDenseState_cap_le_pool label gap limit F seed sample j (by omega) hSeed hCap
  obtain ⟨law, hProb, hSupp, hPlacement⟩ := P.exists_denseState_final_placement_distribution label j initial
    baseline threshold proper symmetric hValid hThreshold hInitial
  refine ⟨law, hProb, hSupp.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩), ?_⟩
  have hPool : d / 5000 ≤ initial.colors.card := by
    rw [← hValid.card_eq, ← hSeed]
    change (seed j).card ≤ (P.uncoloredGroupClasses label gap limit F seed sample j).card
    rw [P.card_uncoloredGroupClasses_eq_add_pruned]
    omega
  have hPos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hScale : (d : ℝ) / 10000 ≤ (initial.colors.card : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).mpr
    exact_mod_cast (show d ≤ initial.colors.card * 10000 by omega)
  intro w c
  by_cases hc : c ∈ initial.colors
  · calc
      _ ≤ (2 : ℝ) / initial.colors.card := hPlacement w ⟨c, hc⟩
      _ ≤ (2 : ℝ) / ((d : ℝ) / 10000) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hScale
      _ = _ := by
        field_simp [hPos.ne']
        norm_num
  · have hNo : ∀ᵐ final ∂law, final.paint w.val ≠ some c := by
      filter_upwards [hSupp] with final h
      exact fun hNew => hc (h.2.2.2.1 w.val c ((hValid.uncolored w.val).mpr w.property) hNew)
    have hNull : law {final | final.paint w.val = some c} = 0 := by
      simpa only [not_not] using ae_iff.mp hNo
    rw [Measure.real, hNull, ENNReal.toReal_zero]
    positivity

end MolloyReed.RandomClassColors.InitialClassPartition
