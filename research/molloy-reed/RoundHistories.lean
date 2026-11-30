import TrialSequence

/-! Multiplying conditional bounds along a sequence of independent rounds. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators

private theorem measureReal_prod_le_of_sections {A B : Type*} [Fintype A] [Finite B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (allowed : Set A) (E : Set (A × B)) (q : ℝ)
    (first : ∀ z ∈ E, z.1 ∈ allowed)
    (sectionBound : ∀ a ∈ allowed, ν.real {b | (a, b) ∈ E} ≤ q) :
    (μ.prod ν).real E ≤ μ.real allowed * q := by
  classical
  let supported : Finset A := Finset.univ.filter fun a => a ∈ allowed
  let slice (a : A) : Set (A × B) := {a} ×ˢ {b | (a, b) ∈ E}
  have hE : E = ⋃ a ∈ supported, slice a := by
    ext ⟨a, b⟩
    constructor
    · intro hz
      exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, first _ hz⟩, by simp [slice, hz]⟩⟩
    · intro hz
      obtain ⟨a', hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨_, hz⟩ := Set.mem_iUnion.mp hz
      have ha : a = a' := Set.mem_singleton_iff.mp hz.1
      exact ha ▸ hz.2
  have hAllowed : allowed = ⋃ a ∈ supported, ({a} : Set A) := by
    ext a
    simp [supported]
  have hDisjoint : (supported : Set A).PairwiseDisjoint fun a => ({a} : Set A) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  have hSlices : (supported : Set A).PairwiseDisjoint slice := by
    intro a _ a' _ h
    refine Set.disjoint_left.mpr fun ⟨b, c⟩ h₁ h₂ => h ?_
    have ha : b = a := Set.mem_singleton_iff.mp h₁.1
    have ha' : b = a' := Set.mem_singleton_iff.mp h₂.1
    exact ha.symm.trans ha'
  rw [hE, hAllowed,
    measureReal_biUnion_finset hSlices (fun _ _ => (Set.to_countable _).measurableSet),
    measureReal_biUnion_finset hDisjoint (fun _ _ => measurableSet_singleton _), Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  change (μ.prod ν).real ({a} ×ˢ {b | (a, b) ∈ E}) ≤ μ.real {a} * q
  rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (sectionBound a (Finset.mem_filter.mp ha).2) measureReal_nonneg

/-- Execute the checks against the state built from the preceding draws. -/
def checkedTrace {S Ω : Type*} (step : S → Ω → S) :
    (t : ℕ) → (Fin t → S → Ω → Prop) → S → (Fin t → Ω) → Prop
  | 0, _, _, _ => True
  | t + 1, check, state, x =>
    check 0 state (x 0) ∧
      checkedTrace step t (fun i => check i.succ) (step state (x 0)) (fun i => x i.succ)

theorem checkedTrace_iff {S Ω : Type*} (step : S → Ω → S)
    (t : ℕ) (check : Fin t → S → Ω → Prop) (state : S) (x : Fin t → Ω) :
    checkedTrace step t check state x ↔
      ∀ i : Fin t, check i (((List.ofFn x).take i.val).foldl step state) (x i) := by
  induction t generalizing state with
  | zero => simp [checkedTrace]
  | succ t ih =>
    rw [checkedTrace, ih, List.ofFn_succ]
    constructor
    · rintro ⟨head, tail⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact head
      · exact tail j
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

/-- Bounds that hold for the next draw from every state multiply along a
sequence of independent draws. -/
theorem measureReal_checkedTrace_le {S Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (law : Measure Ω) [IsProbabilityMeasure law]
    (step : S → Ω → S) (t : ℕ) (check : Fin t → S → Ω → Prop) (bound : Fin t → ℝ) (state : S)
    (hStep : ∀ i s, law.real {x | check i s x} ≤ bound i) :
    (Measure.pi (fun _ : Fin t => law)).real {x | checkedTrace step t check state x} ≤
      ∏ i, bound i := by
  induction t generalizing state with
  | zero => simp [checkedTrace]
  | succ t ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => Ω) 0
    let tailLaw := Measure.pi (fun _ : Fin t => law)
    let H : Set (Ω × (Fin t → Ω)) := {z | check 0 state z.1 ∧
      checkedTrace step t (fun i => check i.succ) (step state z.1) z.2}
    have hLaw : (Measure.pi (fun _ : Fin (t + 1) => law)).map e = law.prod tailLaw :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => law) 0).map_eq
    have hEvent : {x | checkedTrace step (t + 1) check state x} = e ⁻¹' H := rfl
    rw [hEvent, Measure.real, ← Measure.map_apply e.measurable (Set.to_countable H).measurableSet,
      hLaw, Fin.prod_univ_succ]
    change (law.prod tailLaw).real H ≤ bound 0 * ∏ i : Fin t, bound i.succ
    have hTailNonneg : 0 ≤ ∏ i : Fin t, bound i.succ :=
      Finset.prod_nonneg fun i _ => measureReal_nonneg.trans (hStep i.succ state)
    have hFiber (a : Ω) (ha : check 0 state a) :
        tailLaw.real {b | (a, b) ∈ H} ≤ ∏ i : Fin t, bound i.succ := by
      have hEq : {b | (a, b) ∈ H} =
          {b | checkedTrace step t (fun i => check i.succ) (step state a) b} := by
        ext b
        simp [H, ha]
      rw [hEq]
      exact ih _ _ _ (fun i s => hStep i.succ s)
    exact (measureReal_prod_le_of_sections law tailLaw {a | check 0 state a} H _
      (fun _ hz => hz.1) hFiber).trans (mul_le_mul_of_nonneg_right (hStep 0 state) hTailNonneg)

section Freeze

variable {V P : Type*} [Fintype V] [LinearOrder V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- Trials prescribed at this step and vertices required to keep waiting. -/
structure WaitingRound (V P : Type*) where
  prescribed : Finset V
  colors : V → P
  waiting : Finset V

def waitingCheck (seed : V → Option P) (critical batch cap : ℕ)
    (r : WaitingRound V P) (c : V → Option P) (trial : V → P) : Prop :=
  Extends seed c ∧
    (∀ v ∈ r.waiting, c v = none ∧ (saturatedNeighbors G label seed c critical v).card ≤ cap) ∧
    trial ∈ exposedColors r.prescribed r.colors ∧
    ∀ v ∈ r.waiting, freezeRound G label seed c trial critical batch cap v = none

omit [LinearOrder V] in
theorem freezeRun_take_extends (seed c : V → Option P) (trials : List (V → P))
    (critical batch cap n : ℕ) :
    Extends (freezeRun G label seed c (trials.take n) critical batch cap)
      (freezeRun G label seed c trials critical batch cap) := by
  have hFull : freezeRun G label seed c trials critical batch cap =
      freezeRun G label seed (freezeRun G label seed c (trials.take n) critical batch cap)
        (trials.drop n) critical batch cap := by
    rw [← freezeRun_append, List.take_append_drop]
  rw [hFull]
  exact freezeRun_extends G label seed _ _ critical batch cap

omit [LinearOrder V] in
theorem freezeRun_take_succ (seed c : V → Option P) {t : ℕ} (x : Fin t → V → P) (i : Fin t)
    (critical batch cap : ℕ) :
    freezeRun G label seed c ((List.ofFn x).take (i.val + 1)) critical batch cap =
      freezeRound G label seed (freezeRun G label seed c ((List.ofFn x).take i.val) critical batch cap)
        (x i) critical batch cap := by
  have hi : i.val < (List.ofFn x).length := by simp
  rw [List.take_succ_eq_append_getElem hi, List.getElem_ofFn, freezeRun_append]
  rfl

omit [Fintype V] [LinearOrder V] [DecidableEq P] in
theorem uncolored_of_extends {c p : V → Option P} (hExt : Extends c p) (v : V)
    (hNone : p v = none) : c v = none := by
  cases h : c v with
  | none => rfl
  | some a =>
    have hSome := hExt v a h
    rw [hNone] at hSome
    cases hSome

omit [LinearOrder V] [DecidableEq P] in
theorem measureReal_exposedColors {P : Type*} [Fintype P] [Nonempty P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (fixed : Finset V) (known : V → P) :
    (Occupancy.uniformRows V P).real (exposedColors fixed known) =
      (1 / (Fintype.card P : ℝ)) ^ fixed.card := by
  have hSet : exposedColors fixed known = (fixed : Set V).pi (fun v => ({known v} : Set P)) := by
    ext x
    simp [exposedColors, Set.mem_pi]
  rw [hSet, Measure.real, Occupancy.uniformRows, Measure.pi_pi_finset]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply,
    Finset.prod_const, ENNReal.toReal_pow]
  simp [one_div]

end Freeze

section Coloring

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A sequence of prescribed trials and waiting conditions costs the
product of their one-round probability bounds. -/
theorem measureReal_freezeTrace_le (R : ℕ) (hR : 0 < R) (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ)
    (requirements : Fin t → WaitingRound V (Fin (d + 1)))
    (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / waitingScale R)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (apart : ∀ i, Disjoint (requirements i).prescribed (requirements i).waiting)
    (fewFixed : ∀ i, (requirements i).prescribed.card ≤ d / waitingScale R)
    (smallGroup : ∀ i, (requirements i).waiting.card ≤ d / waitingScale R) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      checkedTrace (fun c trial => freezeRound G label seed c trial critical batch cap) t
        (fun i => waitingCheck G label seed critical batch cap (requirements i)) seed
        (fun i v => x v i)} ≤
    ∏ i, (1 / (d + 1 : ℝ)) ^ (requirements i).prescribed.card *
      (6 * waitingDecayAt R ^ (requirements i).waiting.card) := by
  let law := Occupancy.uniformRows V (Fin (d + 1))
  let step (c : V → Option (Fin (d + 1))) (trial : V → Fin (d + 1)) :=
    freezeRound G label seed c trial critical batch cap
  let check (i : Fin t) := waitingCheck G label seed critical batch cap (requirements i)
  let bound (i : Fin t) : ℝ := (1 / (d + 1 : ℝ)) ^ (requirements i).prescribed.card *
    (6 * waitingDecayAt R ^ (requirements i).waiting.card)
  have hStep (i : Fin t) (c : V → Option (Fin (d + 1))) :
      law.real {x | check i c x} ≤ bound i := by
    classical
    let r := requirements i
    by_cases h : Extends seed c ∧
        ∀ v ∈ r.waiting, c v = none ∧ (saturatedNeighbors G label seed c critical v).card ≤ cap
    · have hSub : {x | check i c x} ⊆ exposedColors r.prescribed r.colors ∩
          {x | ∀ v ∈ r.waiting, freezeRound G label seed c x critical batch cap v = none} :=
        fun _ hx => ⟨hx.2.2.1, hx.2.2.2⟩
      have hBound := measureReal_freeze_waiting_group_le G R hR d label seed c r.prescribed r.waiting
        r.colors critical batch cap large enoughBatch (apart i) (fewFixed i) (smallGroup i) maxDegree
        uniqueLabel (fun v hv => (h.2 v hv).1)
        (fun v hv => reserve c h.1 v (h.2 v hv).1) smallCap (fun v hv => (h.2 v hv).2)
      rw [measureReal_exposedColors, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hBound
      exact (measureReal_mono hSub (measure_ne_top _ _)).trans hBound
    · have hEmpty : {x | check i c x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hx => h ⟨hx.1, hx.2.1⟩
      rw [hEmpty, measureReal_empty]
      dsimp [bound]
      exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (pow_nonneg (waitingDecayAt_pos hR).le _))
  let E : Set (Fin t → V → Fin (d + 1)) := {x | checkedTrace step t check seed x}
  have hMeas : Measurable (fun (x : V → Fin t → Fin (d + 1)) (i : Fin t) (v : V) => x v i) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun v =>
      (measurable_pi_apply i).comp (measurable_pi_apply v)
  change (uniformTrials V (Fin (d + 1)) t).real ((fun x i v => x v i) ⁻¹' E) ≤ ∏ i, bound i
  rw [Measure.real, ← Measure.map_apply hMeas (Set.to_countable E).measurableSet,
    map_uniformTrials_transpose]
  exact measureReal_checkedTrace_le law step t check bound seed hStep

/-- A fixed group that remains uncolored and unfrozen has met the waiting
condition during every round. -/
theorem measureReal_fixed_group_survives_unfrozen_le (R : ℕ) (hR : 0 < R) (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t : ℕ) (group : Finset V)
    (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / waitingScale R)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (smallGroup : group.card ≤ d / waitingScale R) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
      ∀ v ∈ group, final v = none ∧ (saturatedNeighbors G label seed final critical v).card ≤ cap} ≤
      (6 * waitingDecayAt R ^ group.card) ^ t := by
  let r : WaitingRound V (Fin (d + 1)) := ⟨∅, fun _ => 0, group⟩
  let step (c : V → Option (Fin (d + 1))) (trial : V → Fin (d + 1)) :=
    freezeRound G label seed c trial critical batch cap
  let check (_ : Fin t) := waitingCheck G label seed critical batch cap r
  have hTrace := measureReal_freezeTrace_le G R hR d label seed critical batch cap t (fun _ => r)
    large enoughBatch smallCap maxDegree uniqueLabel reserve (fun _ => by simp [r])
    (fun _ => by simp [r]) (fun _ => smallGroup)
  have hSub : {x : V → Fin t → Fin (d + 1) |
        let final := freezeRun G label seed seed (List.ofFn fun i v => x v i) critical batch cap
        ∀ v ∈ group, final v = none ∧ (saturatedNeighbors G label seed final critical v).card ≤ cap} ⊆
      {x | checkedTrace step t check seed (fun i v => x v i)} := by
    intro x hx
    let seq (i : Fin t) (v : V) := x v i
    let trials := List.ofFn seq
    let final := freezeRun G label seed seed trials critical batch cap
    change ∀ v ∈ group, final v = none ∧ _ at hx
    change checkedTrace step t check seed seq
    rw [checkedTrace_iff]
    intro i
    let before := freezeRun G label seed seed (trials.take i.val) critical batch cap
    change waitingCheck G label seed critical batch cap r before (seq i)
    have hBefore : Extends before final :=
      freezeRun_take_extends G label seed seed trials critical batch cap i.val
    have hNext : Extends (step before (seq i)) final := by
      change Extends (freezeRound G label seed
        (freezeRun G label seed seed ((List.ofFn seq).take i.val) critical batch cap)
        (seq i) critical batch cap) final
      rw [← freezeRun_take_succ G label seed seed seq i critical batch cap]
      exact freezeRun_take_extends G label seed seed trials critical batch cap (i.val + 1)
    refine ⟨freezeRun_extends G label seed seed _ critical batch cap, ?_, by simp [r, exposedColors], ?_⟩
    · intro v hv
      exact ⟨uncolored_of_extends hBefore v (hx v hv).1,
        (Finset.card_le_card (saturatedNeighbors_mono G label seed before final hBefore critical v)).trans
          (hx v hv).2⟩
    · exact fun v hv => uncolored_of_extends hNext v (hx v hv).1
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  simpa [r, check, step] using hTrace

/-- Count uncolored vertices that have not frozen in a distance-two
neighborhood. -/
noncomputable def uncoloredUnfrozenNear (d : ℕ) (label : V → V → Fin (d + 1))
    (seed final : V → Option (Fin (d + 1))) (critical cap : ℕ) (v : V) : Finset V :=
  (uncoloredNear G final v).filter fun w =>
    (saturatedNeighbors G label seed final critical w).card ≤ cap

/-- Checking whether the nearby uncolored vertices are unfrozen takes
two more steps of locality than counting the uncolored vertices alone. -/
theorem uncoloredUnfrozenNear_local (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap : ℕ) (v : V)
    (trials₁ trials₂ : List (V → Fin (d + 1)))
    (agree : List.Forall₂ (fun f g => ∀ w,
      G.edist v w ≤ (↑(2 * trials₁.length) : ℕ∞) + 4 → f w = g w) trials₁ trials₂) :
    uncoloredUnfrozenNear G d label seed
        (freezeRun G label seed seed trials₁ critical batch cap) critical cap v =
      uncoloredUnfrozenNear G d label seed
        (freezeRun G label seed seed trials₂ critical batch cap) critical cap v := by
  let r : ℕ∞ := ↑(2 * trials₁.length)
  let final₁ := freezeRun G label seed seed trials₁ critical batch cap
  let final₂ := freezeRun G label seed seed trials₂ critical batch cap
  have hNear : uncoloredNear G final₁ v = uncoloredNear G final₂ v :=
    (freezeRun_neighborhood_local G label seed trials₁ trials₂ critical batch cap v
      (agree.imp fun _ _ h w hw =>
        h w (hw.trans (add_le_add_right (show (2 : ℕ∞) ≤ 4 by decide) r)))).1
  have hSat (w : V) (hw : G.edist v w ≤ 2) :
      saturatedNeighbors G label seed final₁ critical w = saturatedNeighbors G label seed final₂ critical w := by
    apply (freezeRun_neighborhood_local G label seed trials₁ trials₂ critical batch cap w ?_).2
    refine agree.imp fun _ _ h z hz => h z ?_
    have hDist := (G.edist_triangle (u := v) (v := w) (w := z)).trans (add_le_add hw hz)
    have hSum : (2 : ℕ∞) + (r + 2) = r + 4 := by
      rw [add_left_comm]
      rfl
    exact hDist.trans_eq hSum
  ext w
  change w ∈ uncoloredUnfrozenNear G d label seed final₁ critical cap v ↔
    w ∈ uncoloredUnfrozenNear G d label seed final₂ critical cap v
  simp only [uncoloredUnfrozenNear, Finset.mem_filter, hNear]
  by_cases hw : G.edist v w ≤ 2
  · rw [hSat w hw]
  · have hNot : w ∉ uncoloredNear G final₂ v := by simp [uncoloredNear, hw]
    simp [hNot]

/-- Union over the possible waiting groups inside one neighborhood. -/
theorem measureReal_many_uncoloredUnfrozenNear_le (R : ℕ) (hR : 0 < R) (d : ℕ) (label : V → V → Fin (d + 1))
    (seed : V → Option (Fin (d + 1))) (critical batch cap t k : ℕ) (v : V)
    (large : 4 * R ≤ d) (enoughBatch : 10 ≤ batch) (smallCap : cap ≤ d / waitingScale R)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (reserve : ∀ c, Extends seed c → ∀ v, c v = none →
      d / R ≤ {a | ∀ w, G.Adj v w → c w ≠ some a}.ncard)
    (smallGroup : k ≤ d / waitingScale R) :
    (uniformTrials V (Fin (d + 1)) t).real {x |
      let final := freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
      k ≤ (uncoloredUnfrozenNear G d label seed final critical cap v).card} ≤
      (((d + 1) ^ 2).choose k : ℝ) * (6 * waitingDecayAt R ^ k) ^ t := by
  classical
  let μ := uniformTrials V (Fin (d + 1)) t
  let final (x : V → Fin t → Fin (d + 1)) :=
    freezeRun G label seed seed (List.ofFn fun i w => x w i) critical batch cap
  let witnesses := (closedBall G 2 v).powersetCard k
  let E (s : Finset V) : Set (V → Fin t → Fin (d + 1)) :=
    {x | ∀ w ∈ s, final x w = none ∧ (saturatedNeighbors G label seed (final x) critical w).card ≤ cap}
  have hSub : {x | k ≤ (uncoloredUnfrozenNear G d label seed (final x) critical cap v).card} ⊆
      ⋃ s ∈ witnesses, E s := by
    intro x hx
    obtain ⟨s, hSub, hCard⟩ := Finset.exists_subset_card_eq hx
    have hBall w (hw : w ∈ s) : w ∈ closedBall G 2 v := by
      have h := (Finset.mem_filter.mp (hSub hw)).1
      have hNear : final x w = none ∧ w ≠ v ∧ G.edist v w ≤ 2 := by simpa [uncoloredNear] using h
      exact (mem_closedBall G).mpr hNear.2.2
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hBall, hCard⟩, ?_⟩⟩
    intro w hw
    obtain ⟨hNear, hSafe⟩ := Finset.mem_filter.mp (hSub hw)
    have hState : final x w = none ∧ w ≠ v ∧ G.edist v w ≤ 2 := by simpa [uncoloredNear] using hNear
    exact ⟨hState.1, hSafe⟩
  have hCount : (witnesses.card : ℝ) ≤ (((d + 1) ^ 2).choose k : ℝ) := by
    dsimp only [witnesses]
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_choose k (closedBall_card_le G d maxDegree 2 v)
  refine (measureReal_mono (μ := μ) hSub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le witnesses E).trans ?_)
  calc
    ∑ s ∈ witnesses, μ.real (E s) ≤ ∑ _ ∈ witnesses, (6 * waitingDecayAt R ^ k) ^ t := by
      apply Finset.sum_le_sum
      intro s hs
      have hSize := (Finset.mem_powersetCard.mp hs).2
      rw [← hSize]
      exact measureReal_fixed_group_survives_unfrozen_le G R hR d label seed critical batch cap t s
        large enoughBatch smallCap maxDegree uniqueLabel reserve (hSize ▸ smallGroup)
    _ = (witnesses.card : ℝ) * (6 * waitingDecayAt R ^ k) ^ t := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount
      (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (waitingDecayAt_pos hR).le _)) _)

end Coloring

end MolloyReed.Sparsification
