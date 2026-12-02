import DenseGroupAssembly
import DenseRoundExternalConflicts

/-! The one-round conflict bound applied to the vertices of an actual
dense group. External colors are fixed when analyzing the group's round. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq

/-- A vertex of a class that is still uncolored at the start of a round. -/
abbrev RoundVertex (P : InitialClassPartition G d) (j : P.Group) (W : Finset (P.Slot j)) :=
  Σ w : W, ↥(P.vertices ⟨j, w.val⟩)

theorem roundVertex_mem_block (P : InitialClassPartition G d) (j : P.Group)
    {W : Finset (P.Slot j)} (v : P.RoundVertex j W) : v.2.val ∈ P.block j := by
  apply (P.memBlock j v.2.val).mpr
  exact congrArg Sigma.fst (P.belongs ⟨j, v.1.val⟩ v.2.val v.2.property)

theorem card_externalColorList_le_outsideDegree (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1)))
    (j : P.Group) (v : V) (hv : v ∈ P.block j) :
    (externalColorList G (fun u => (P.classOf u).1) label paint v).card ≤ outsideDegree G (P.block j) v * 2 := by
  classical
  have hGroup := (P.memBlock j v).mp hv
  have hExternal : externalNeighborFinset G (fun w => (P.classOf w).1) v =
      G.neighborFinset v \ P.block j := by
    ext w
    simp only [externalNeighborFinset, Finset.mem_filter, Finset.mem_sdiff, P.memBlock, hGroup, ne_comm]
  have h := card_externalColorList_le G (fun u => (P.classOf u).1) label paint v
  rw [hExternal] at h
  exact h

/-- The available colors on external neighbors or edges of an active vertex. -/
noncomputable def roundExternalColors (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1)))
    (U : Finset (Fin (d + 1))) (v : V) : Finset U :=
  Finset.univ.filter fun c => c.val ∈ externalColorList G (fun u => (P.classOf u).1) label paint v

theorem card_roundExternalColors_le (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (paint : V → Option (Fin (d + 1))) (U : Finset (Fin (d + 1))) (j : P.Group) (v : V)
    (hv : v ∈ P.block j) :
    (P.roundExternalColors label paint U v).card ≤ outsideDegree G (P.block j) v * 2 := by
  refine (Finset.card_le_card_of_injOn
    (t := externalColorList G (fun u => (P.classOf u).1) label paint v) Subtype.val ?_ ?_).trans
      (P.card_externalColorList_le_outsideDegree label paint j v hv)
  · exact fun c hc => (Finset.mem_filter.mp hc).2
  · exact fun _ _ _ _ h => Subtype.ext h

/-- Conflict pairs for uncolored vertices whose external degree is at
most the given cutoff. Each pair consists of a vertex and one available
color that would be temporary for that vertex. -/
noncomputable def roundExternalConflictPairs (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1)))
    (j : P.Group) (W : Finset (P.Slot j)) (U : Finset (Fin (d + 1))) (cutoff : ℕ) :
    Finset (P.RoundVertex j W × U) :=
  (Finset.univ : Finset (P.RoundVertex j W × U)).filter fun q =>
    outsideDegree G (P.block j) q.1.2.val ≤ cutoff ∧ q.2 ∈ P.roundExternalColors label paint U q.1.2.val

theorem mem_roundExternalConflictPairs (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (cutoff : ℕ) (v : P.RoundVertex j W) (c : U) :
    (v, c) ∈ P.roundExternalConflictPairs label paint j W U cutoff ↔
      outsideDegree G (P.block j) v.2.val ≤ cutoff ∧ c ∈ P.roundExternalColors label paint U v.2.val := by
  simp only [roundExternalConflictPairs, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_roundExternalConflictPairs_iff_unsafe (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (cutoff : ℕ) (v : P.RoundVertex j W) (c : U) :
    (v, c) ∈ P.roundExternalConflictPairs label paint j W U cutoff ↔
      outsideDegree G (P.block j) v.2.val ≤ cutoff ∧
        ¬ externalColorSafe G (fun w => (P.classOf w).1) label paint v.2.val c.val := by
  classical
  rw [P.mem_roundExternalConflictPairs label paint j cutoff v c,
    externalColorSafe_iff_notMem_externalColorList]
  simp only [roundExternalColors, Finset.mem_filter, Finset.mem_univ, true_and, not_not]

/-- The lists used in one group's round are unchanged when that group's
own assignments change. -/
theorem roundExternalConflictPairs_eq_of_eq_outside (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (first second : V → Option (Fin (d + 1))) (j : P.Group)
    (W : Finset (P.Slot j)) (U : Finset (Fin (d + 1))) (cutoff : ℕ)
    (agree : ∀ v ∉ P.block j, first v = second v) :
    P.roundExternalConflictPairs label first j W U cutoff =
      P.roundExternalConflictPairs label second j W U cutoff := by
  ext q
  obtain ⟨v, c⟩ := q
  have hGroup := (P.memBlock j v.2.val).mp (P.roundVertex_mem_block j v)
  have hLists := externalColorList_eq_of_external_eq G (fun w => (P.classOf w).1) label first second
    v.2.val (fun w _ hAway => agree w (fun hw => hAway (hGroup.trans ((P.memBlock j w).mp hw).symm)))
  simp only [mem_roundExternalConflictPairs, roundExternalColors, Finset.mem_filter,
    Finset.mem_univ, true_and, hLists]

open Classical in
/-- The pair score counts exactly the newly assigned vertices for
which the external check marks the color temporary. -/
theorem roundExternalConflictCount_eq_card_vertices (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (paint : V → Option (Fin (d + 1))) (cutoff : ℕ) (out : RoundOutcome W U) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let kept := roundKeptSlots (W := W) (U := U) arcs
      (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    let marks := P.roundExternalConflictPairs label paint j W U cutoff
    roundListHitCount arcs (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1)
      priorRejects threshold forbidden marks Sigma.fst out =
      (((Finset.univ : Finset (P.RoundVertex j W)).filter fun v =>
        outsideDegree G (P.block j) v.2.val ≤ cutoff ∧
          ¬ externalColorSafe G (fun w => (P.classOf w).1) label paint v.2.val (out.1 v.1).val ∧
          v.1 ∈ kept out).card : ℝ) := by
  dsimp only
  rw [roundListHitCount_eq_card_vertices]
  congr 2
  ext v
  simp only [Finset.mem_filter, P.mem_roundExternalConflictPairs_iff_unsafe label paint j cutoff, and_assoc]

open Classical in
theorem card_roundExternalConflictPairs_fiber_le_two (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (cutoff : ℕ) (w : W) (c : U) :
    ((P.roundExternalConflictPairs label paint j W U cutoff).filter fun q => q.1.1 = w ∧ q.2 = c).card ≤ 2 := by
  classical
  let pairs := (P.roundExternalConflictPairs label paint j W U cutoff).filter fun q => q.1.1 = w ∧ q.2 = c
  refine (Finset.card_le_card_of_injOn (s := pairs) (t := P.vertices ⟨j, w.val⟩)
    (fun q => q.1.2.val) ?_ ?_).trans (P.class_properties ⟨j, w.val⟩).1
  · rintro ⟨⟨s, v⟩, a⟩ h
    obtain ⟨hs, _⟩ := (Finset.mem_filter.mp h).2
    change s = w at hs
    subst s
    exact v.property
  · rintro ⟨⟨s, v⟩, a⟩ h ⟨⟨t, u⟩, b⟩ k eq
    obtain ⟨hs, ha⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨ht, hb⟩ := (Finset.mem_filter.mp k).2
    change s = w at hs
    change t = w at ht
    change a = c at ha
    change b = c at hb
    subst s t a b
    have hEq : v = u := Subtype.ext eq
    rw [hEq]

open Classical in
theorem card_roundExternalConflictPairs_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (W : Finset (P.Slot j)) (U : Finset (Fin (d + 1))) (cutoff : ℕ) :
    (P.roundExternalConflictPairs label paint j W U cutoff).card ≤
      ∑ v ∈ (Finset.univ : Finset (P.RoundVertex j W)).filter
        (fun v => outsideDegree G (P.block j) v.2.val ≤ cutoff),
        (P.roundExternalColors label paint U v.2.val).card := by
  classical
  let eligible := (Finset.univ : Finset (P.RoundVertex j W)).filter
    fun v => outsideDegree G (P.block j) v.2.val ≤ cutoff
  let row (v : P.RoundVertex j W) : Finset (P.RoundVertex j W × U) :=
    (P.roundExternalColors label paint U v.2.val).map ⟨Prod.mk v, fun _ _ h => congrArg Prod.snd h⟩
  have hSub : P.roundExternalConflictPairs label paint j W U cutoff ⊆ eligible.biUnion row := by
    rintro ⟨v, c⟩ h
    obtain ⟨hv, hc⟩ := (P.mem_roundExternalConflictPairs label paint j cutoff v c).mp h
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
      Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩
  exact (Finset.card_le_card hSub).trans (by
    simpa only [row, Finset.card_map] using Finset.card_biUnion_le (s := eligible) (t := row))

/-- At the start of a round, each uncolored class contributes at most
two vertices and each eligible vertex contributes at most twice the cutoff. -/
theorem card_roundExternalConflictPairs_le_pool (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    (W : Finset (P.Slot j)) (U : Finset (Fin (d + 1))) (cutoff : ℕ) :
    (P.roundExternalConflictPairs label paint j W U cutoff).card ≤ W.card * (4 * cutoff) := by
  classical
  let eligible := (Finset.univ : Finset (P.RoundVertex j W)).filter
    fun v => outsideDegree G (P.block j) v.2.val ≤ cutoff
  have hVertices : Fintype.card (P.RoundVertex j W) ≤ W.card * 2 := by
    rw [Fintype.card_sigma, ← Fintype.card_coe W]
    calc
      _ ≤ ∑ w : W, 2 := Finset.sum_le_sum fun w _ => by
        rw [Fintype.card_coe]
        exact (P.class_properties ⟨j, w.val⟩).1
      _ = _ := by simp
  have hEligible : eligible.card ≤ W.card * 2 :=
    (Finset.card_filter_le _ _).trans (by simpa using hVertices)
  have hSum : (∑ v ∈ eligible, (P.roundExternalColors label paint U v.2.val).card) ≤
      eligible.card * (cutoff * 2) := by
    calc
      _ ≤ ∑ v ∈ eligible, cutoff * 2 := by
        apply Finset.sum_le_sum
        intro v hv
        exact (P.card_roundExternalColors_le label paint U j v.2.val (P.roundVertex_mem_block j v)).trans
          (Nat.mul_le_mul_right 2 (Finset.mem_filter.mp hv).2)
      _ = _ := by simp
  calc
    _ ≤ ∑ v ∈ eligible, (P.roundExternalColors label paint U v.2.val).card :=
      P.card_roundExternalConflictPairs_le label paint j W U cutoff
    _ ≤ eligible.card * (cutoff * 2) := hSum
    _ ≤ (W.card * 2) * (cutoff * 2) := Nat.mul_le_mul_right _ hEligible
    _ = W.card * (4 * cutoff) := by ring

/-- The smaller class and color pools present precisely the old pairs
whose class and color both survived. -/
theorem card_roundExternalConflictPairs_after_round (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (paint : V → Option (Fin (d + 1))) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))}
    (cutoff : ℕ) (f : W ≃ U) (kept : Finset W) :
    (P.roundExternalConflictPairs label paint j (W \ usedSlots kept) (U \ usedColors f kept) cutoff).card =
      (roundListSurvivors (P.roundExternalConflictPairs label paint j W U cutoff) Sigma.fst f kept).card := by
  classical
  let W' := W \ usedSlots kept
  let U' := U \ usedColors f kept
  let liftW (w : W') : W := ⟨w.val, (Finset.mem_sdiff.mp w.property).1⟩
  let liftC (c : U') : U := ⟨c.val, (Finset.mem_sdiff.mp c.property).1⟩
  let lift (q : P.RoundVertex j W' × U') : P.RoundVertex j W × U :=
    (⟨liftW q.1.1, q.1.2⟩, liftC q.2)
  have hInj : Function.Injective lift := by
    rintro ⟨⟨w, v⟩, c⟩ ⟨⟨s, u⟩, b⟩ he
    have hSlot : w = s := Subtype.ext
      (congrArg (fun q : P.RoundVertex j W × U => q.1.1.val) he)
    subst s
    have hColor : c = b := Subtype.ext (congrArg (fun q : P.RoundVertex j W × U => q.2.val) he)
    subst b
    have hVertex : v = u := Subtype.ext (congrArg (fun q : P.RoundVertex j W × U => q.1.2.val) he)
    subst u
    rfl
  let embedding : (P.RoundVertex j W' × U') ↪ (P.RoundVertex j W × U) := ⟨lift, hInj⟩
  let original := P.roundExternalConflictPairs label paint j W U cutoff
  let next := P.roundExternalConflictPairs label paint j W' U' cutoff
  have hMap : next.map embedding = roundListSurvivors original Sigma.fst f kept := by
    ext q
    constructor
    · intro h
      obtain ⟨⟨v, c⟩, hNext, rfl⟩ := Finset.mem_map.mp h
      have h := (P.mem_roundExternalConflictPairs_iff_unsafe label paint j cutoff v c).mp hNext
      exact (mem_roundListSurvivors original Sigma.fst f kept _).mpr
        ⟨(P.mem_roundExternalConflictPairs_iff_unsafe label paint j cutoff ⟨liftW v.1, v.2⟩ (liftC c)).mpr h,
          v.1.property, c.property⟩
    · intro h
      obtain ⟨hOld, hW, hU⟩ := (mem_roundListSurvivors original Sigma.fst f kept q).mp h
      let v : P.RoundVertex j W' := ⟨⟨q.1.1.val, hW⟩, q.1.2⟩
      let c : U' := ⟨q.2.val, hU⟩
      refine Finset.mem_map.mpr ⟨(v, c), (P.mem_roundExternalConflictPairs_iff_unsafe
        label paint j cutoff v c).mpr
          ((P.mem_roundExternalConflictPairs_iff_unsafe label paint j cutoff q.1 q.2).mp hOld), ?_⟩
      rcases q with ⟨⟨⟨w, hw⟩, u⟩, ⟨b, hb⟩⟩
      rfl
  exact (Finset.card_map embedding).symm.trans (congrArg Finset.card hMap)

open Classical in
/-- An actual dense round contracts the expected number of active
external conflict pairs by at least a factor of seventy. -/
theorem integral_card_roundExternalConflictPairs_after_round_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U) (p : W → U → unitInterval)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (paint : V → Option (Fin (d + 1))) (cutoff : ℕ)
    (hSize : 10000 ≤ U.card)
    (hRows : ∀ w : W, 16 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card)
    (hCols : ∀ c : U, 16 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card) :
    let kept := roundKeptSlots (W := W) (U := U) (Finset.univ : Finset (P.InternalArc j))
      (P.internalArcSource j) (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    (∫ out, ((P.roundExternalConflictPairs label paint j (W \ usedSlots (kept out))
      (U \ usedColors out.1 (kept out)) cutoff).card : ℝ) ∂roundLaw reference p) ≤
      ((P.roundExternalConflictPairs label paint j W U cutoff).card : ℝ) / 70 := by
  dsimp only
  intro keptPair
  simp_rw [P.card_roundExternalConflictPairs_after_round label paint j cutoff]
  exact integral_card_roundListSurvivors_le reference p Finset.univ (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden
    (fun w c => Or.inr ⟨hSize, hRows w, hCols c⟩) keptPair _ Sigma.fst

open Classical in
/-- A bound on the number of retained colors that are temporary in
one round, among vertices with external degree at most the cutoff. -/
theorem measureReal_roundExternalConflicts_ge_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U) (p : W → U → unitInterval)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (paint : V → Option (Fin (d + 1))) (cutoff : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let arcs := (Finset.univ : Finset (P.InternalArc j))
    let source := P.internalArcSource j
    let target (e : P.InternalArc j) := e.val.2
    let arcColor (e : P.InternalArc j) := label e.val.2 e.val.1
    let μ := roundLaw reference p
    let kept := roundKeptSlots (W := W) (U := U) arcs source target arcColor priorRejects threshold forbidden
    let marks := P.roundExternalConflictPairs label paint j W U cutoff
    let score := roundListHitCount arcs source target arcColor priorRejects threshold forbidden marks Sigma.fst
    let listSize := ∑ v ∈ (Finset.univ : Finset (P.RoundVertex j W)).filter
      (fun v => outsideDegree G (P.block j) v.2.val ≤ cutoff), (P.roundExternalColors label paint U v.2.val).card
    let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 : ℕ)
    (∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      μ.real {out | out.1 w = c ∧ w ∈ kept out} = (199 / 200 : ℝ) / U.card) →
    μ.real {out | (listSize : ℝ) * ((199 / 200 : ℝ) / U.card) + (x + y) ≤ score out} ≤
      Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * matchingCost ^ 2)) +
        Real.exp (-(y ^ 2) / (2 * (W.card : ℝ))) := by
  dsimp only
  intro keptPair
  let marks := P.roundExternalConflictPairs label paint j W U cutoff
  let score := roundListHitCount (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden marks Sigma.fst
  have hTail := measureReal_roundListHitCount_ge_le reference p Finset.univ (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden keptPair marks Sigma.fst
    (P.card_roundExternalConflictPairs_fiber_le_two label paint j cutoff)
    (fun w c => P.card_internalArcs_from_class_color_le_two label j proper symmetric w.val c.val)
    x y hx hy
  refine (measureReal_mono (s₂ := {out | (marks.card : ℝ) * ((199 / 200 : ℝ) / U.card) + (x + y) ≤
    score out}) ?_ (measure_ne_top (roundLaw reference p) _)).trans hTail
  intro out h
  have hSize := P.card_roundExternalConflictPairs_le label paint j W U cutoff
  have hFactor : 0 ≤ (199 / 200 : ℝ) / U.card := by positivity
  exact (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSize) hFactor)
    (le_refl (x + y))).trans h

open Classical in
/-- The sparse-list bound for an actual dense group. Its error bound
depends on the size of the candidate lists and the number of hits. -/
theorem measureReal_roundExternalConflicts_ge_twice_le (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (j : P.Group)
    {W : Finset (P.Slot j)} {U : Finset (Fin (d + 1))} (reference : W ≃ U) (p : W → U → unitInterval)
    (priorRejects : Finset (P.InternalArc j)) (threshold : ℕ) (forbidden : P.Slot j → Finset (Fin (d + 1)))
    (paint : V → Option (Fin (d + 1))) (cutoff k : ℕ) :
    let marks := P.roundExternalConflictPairs label paint j W U cutoff
    let score := roundListHitCount (Finset.univ : Finset (P.InternalArc j)) (P.internalArcSource j)
      (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden marks Sigma.fst
    let listSize := ∑ v ∈ (Finset.univ : Finset (P.RoundVertex j W)).filter
      (fun v => outsideDegree G (P.block j) v.2.val ≤ cutoff), (P.roundExternalColors label paint U v.2.val).card
    (roundLaw reference p).real {out | ((2 * k : ℕ) : ℝ) ≤ score out} ≤
      (listSize.choose k : ℝ) * (1 / (U.card.descFactorial k : ℝ)) := by
  let marks := P.roundExternalConflictPairs label paint j W U cutoff
  have hTail := measureReal_roundListHitCount_ge_twice_le reference p Finset.univ (P.internalArcSource j)
    (fun e => e.val.2) (fun e => label e.val.2 e.val.1) priorRejects threshold forbidden marks Sigma.fst k
    (P.card_roundExternalConflictPairs_fiber_le_two label paint j cutoff)
  refine hTail.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  exact Nat.choose_le_choose k ((card_roundListPairs_le marks Sigma.fst).trans
    (P.card_roundExternalConflictPairs_le label paint j W U cutoff))

end MolloyReed.RandomClassColors.InitialClassPartition
