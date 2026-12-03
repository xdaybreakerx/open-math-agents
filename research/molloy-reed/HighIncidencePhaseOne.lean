import HighIncidenceLossProbability
import HighIncidenceRestrictions
import InitialColorLocality
import InitialExternalColorLoad
import Phase3ReserveHandoff

/-! Translate high-incidence pruning losses into class-color witness counts. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.Sparsification
open scoped MolloyReed.RandomClassColors.InitialClassPartition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- Both kinds of losses are witnessed at the class level. -/
def highIncidenceLossMarks (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ) (neighbors : Finset V) :
    Finset ((Sigma P.Slot) × Fin (d + 1)) :=
  neighbors.biUnion fun v => (P.highIncidenceBannedColors blocks label b minLabelUse v).image
    (fun c => (P.classOf v, c))

def highIncidenceLossPairs (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b : ℕ) (neighbors : Finset V) : Finset ((Sigma P.Slot) × (Sigma P.Slot)) :=
  neighbors.biUnion fun v => (P.highIncidencePeers blocks b v).image
    (fun w => (P.classOf v, P.classOf w))

theorem card_highIncidenceLossMarks_le (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (label : V → V → Fin (d + 1)) (b minLabelUse B : ℕ) (neighbors : Finset V)
    (hBans : ∀ v ∈ neighbors, (P.highIncidenceBannedColors blocks label b minLabelUse v).card ≤ B) :
    (P.highIncidenceLossMarks blocks label b minLabelUse neighbors).card ≤ neighbors.card * B :=
  Finset.card_biUnion_le_card_mul _ _ _ fun v hv => Finset.card_image_le.trans (hBans v hv)

theorem card_highIncidenceLossPairs_le (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b D : ℕ) (neighbors : Finset V)
    (hPeers : ∀ v ∈ neighbors, (P.highIncidencePeers blocks b v).card ≤ D) :
    (P.highIncidenceLossPairs blocks b neighbors).card ≤ neighbors.card * D :=
  Finset.card_biUnion_le_card_mul _ _ _ fun v hv => Finset.card_image_le.trans (hPeers v hv)

theorem highIncidenceLossPairs_ne (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b : ℕ) (neighbors : Finset V) (e : (Sigma P.Slot) × (Sigma P.Slot))
    (he : e ∈ P.highIncidenceLossPairs blocks b neighbors) : e.1 ≠ e.2 := by
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact ((P.mem_highIncidencePeers blocks b v w).mp hw).2

open scoped Classical in
/-- At most eight times the vertex peer bound counts pair witnesses that
touch either of the two classes of one witness. -/
theorem card_highIncidenceLossPairs_overlap_le (P : InitialClassPartition G d) (blocks : Finset P.Group)
    (b D : ℕ) (neighbors : Finset V) (hPeers : ∀ v, (P.highIncidencePeers blocks b v).card ≤ D)
    (e : (Sigma P.Slot) × (Sigma P.Slot)) :
    ((P.highIncidenceLossPairs blocks b neighbors).filter fun f =>
      ¬Disjoint ({e.1, e.2} : Finset (Sigma P.Slot)) {f.1, f.2}).card ≤ 8 * D := by
  classical
  let edges := P.highIncidenceLossPairs blocks b neighbors
  let peers (a : Sigma P.Slot) :=
    ((P.vertices a).biUnion fun v => P.highIncidencePeers blocks b v).image P.classOf
  have hPeerCount (a : Sigma P.Slot) : (peers a).card ≤ 2 * D :=
    Finset.card_image_le.trans ((Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => hPeers v)).trans
      (Nat.mul_le_mul_right D (P.class_properties a).1))
  have hEndpoints (f : (Sigma P.Slot) × (Sigma P.Slot)) (hf : f ∈ edges) :
      f.2 ∈ peers f.1 ∧ f.1 ∈ peers f.2 := by
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨v, P.cover v, hw⟩, rfl⟩,
      Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr
        ⟨w, P.cover w, (P.mem_highIncidencePeers_comm blocks b v w).mp hw⟩, rfl⟩⟩
  let fromClass (a : Sigma P.Slot) := edges.filter fun f => f.1 = a
  let toClass (a : Sigma P.Slot) := edges.filter fun f => f.2 = a
  have hFrom (a : Sigma P.Slot) : (fromClass a).card ≤ 2 * D := by
    refine (Finset.card_le_card_of_injOn (t := peers a) Prod.snd ?_ ?_).trans (hPeerCount a)
    · intro f hf
      obtain ⟨hfEdge, hfEq⟩ := Finset.mem_filter.mp hf
      exact hfEq ▸ (hEndpoints f hfEdge).1
    · intro f hf g hg he
      exact Prod.ext ((Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm) he
  have hTo (a : Sigma P.Slot) : (toClass a).card ≤ 2 * D := by
    refine (Finset.card_le_card_of_injOn (t := peers a) Prod.fst ?_ ?_).trans (hPeerCount a)
    · intro f hf
      obtain ⟨hfEdge, hfEq⟩ := Finset.mem_filter.mp hf
      exact hfEq ▸ (hEndpoints f hfEdge).2
    · intro f hf g hg he
      exact Prod.ext he ((Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm)
  let incident (a : Sigma P.Slot) := fromClass a ∪ toClass a
  have hIncident (a : Sigma P.Slot) : (incident a).card ≤ 4 * D :=
    (Finset.card_union_le _ _).trans (by have h₁ := hFrom a; have h₂ := hTo a; omega)
  refine (Finset.card_le_card (t := incident e.1 ∪ incident e.2) ?_).trans
    ((Finset.card_union_le _ _).trans (by have h₁ := hIncident e.1; have h₂ := hIncident e.2; omega))
  intro f hf
  obtain ⟨hEdge, hOverlap⟩ := Finset.mem_filter.mp hf
  obtain ⟨a, ha⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hOverlap
  obtain ⟨haE, haF⟩ := Finset.mem_inter.mp ha
  have hMem : f ∈ incident a := by
    rcases Finset.mem_insert.mp haF with hf | hf
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hEdge, hf.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hEdge, (Finset.mem_singleton.mp hf).symm⟩)
  rcases Finset.mem_insert.mp haE with rfl | haE
  · exact Finset.mem_union_left _ hMem
  · exact Finset.mem_union_right _ (Finset.mem_singleton.mp haE ▸ hMem)

open Classical in
/-- Every erased true color has a witnessed ban or peer conflict in the
raw assignments. A witnessed class accounts for at most two vertices. -/
theorem card_changedColoredVertices_pruneHighIncidence_le (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ)
    (neighbors : Finset V) (raw : Sigma P.Slot → Option (Fin (d + 1))) (paint : V → Option (Fin (d + 1)))
    (hRaw : ∀ v c, paint v = some c → raw (P.classOf v) = some c) :
    (MolloyReed.changedColoredVertices neighbors paint
      (P.pruneHighIncidence blocks label b minLabelUse (fun _ => none) paint)).card ≤
      2 * ((InitialRejects.realizedRejects (P.highIncidenceLossMarks blocks label b minLabelUse neighbors)
        Prod.fst Prod.snd (fun _ : Unit => raw) ()).card +
        (InitialRejects.realizedSameColorPairs (P.highIncidenceLossPairs blocks b neighbors)
          (fun _ : Unit => raw) ()).card) := by
  classical
  let after := P.pruneHighIncidence blocks label b minLabelUse (fun _ => none) paint
  let marks := P.highIncidenceLossMarks blocks label b minLabelUse neighbors
  let edges := P.highIncidenceLossPairs blocks b neighbors
  let bans := InitialRejects.realizedRejects marks Prod.fst Prod.snd (fun _ : Unit => raw) ()
  let conflicts := InitialRejects.realizedSameColorPairs edges (fun _ : Unit => raw) ()
  let classes := bans.image Prod.fst ∪ conflicts.image Prod.fst
  have hSubset : MolloyReed.changedColoredVertices neighbors paint after ⊆ classes.biUnion P.vertices := by
    intro v hv
    simp only [MolloyReed.changedColoredVertices, Finset.mem_filter] at hv
    obtain ⟨hNear, c, hColor, hChanged⟩ := hv
    have hUnsafe : ¬ P.highIncidenceColorSafe blocks label b minLabelUse paint v c := by
      intro hSafe
      apply hChanged
      simp [after, pruneHighIncidence, hColor, hSafe]
    refine Finset.mem_biUnion.mpr ⟨P.classOf v, ?_, P.cover v⟩
    by_cases hBan : c ∈ P.highIncidenceBannedColors blocks label b minLabelUse v
    · have hMark : (P.classOf v, c) ∈ marks :=
        Finset.mem_biUnion.mpr ⟨v, hNear, Finset.mem_image.mpr ⟨c, hBan, rfl⟩⟩
      have hHit : (P.classOf v, c) ∈ bans := by
        simp only [bans, InitialRejects.mem_realizedRejects]
        exact ⟨hMark, hRaw v c hColor⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hHit, rfl⟩)
    · have hPeer : ∃ w ∈ P.highIncidencePeers blocks b v, paint w = some c := by
        by_contra hNone
        exact hUnsafe ⟨hBan, fun w hw h => hNone ⟨w, hw, h⟩⟩
      obtain ⟨w, hw, hwColor⟩ := hPeer
      have hEdge : (P.classOf v, P.classOf w) ∈ edges :=
        Finset.mem_biUnion.mpr ⟨v, hNear, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
      have hHit : (P.classOf v, P.classOf w) ∈ conflicts := by
        simp only [conflicts, InitialRejects.realizedSameColorPairs, Finset.mem_filter]
        exact ⟨hEdge, c, hRaw v c hColor, hRaw w c hwColor⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hHit, rfl⟩)
  have hClasses : classes.card ≤ bans.card + conflicts.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  calc
    _ ≤ (classes.biUnion P.vertices).card := Finset.card_le_card hSubset
    _ ≤ classes.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => (P.class_properties a).1)
    _ ≤ (bans.card + conflicts.card) * 2 := Nat.mul_le_mul_right _ hClasses
    _ = _ := Nat.mul_comm _ _

/-- Both ways to certify a large loss depend only on raw class colors. -/
def highIncidenceLossEvent (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ)
    (neighbors : Finset V) {Ω : Type*} (raw : Ω → Sigma P.Slot → Option (Fin (d + 1)))
    (D k l : ℕ) : Set Ω :=
  {ω | k ≤ (InitialRejects.realizedRejects (P.highIncidenceLossMarks blocks label b minLabelUse neighbors)
      Prod.fst Prod.snd raw ω).card ∨
    l * (8 * D + 1) ≤ (InitialRejects.realizedSameColorPairs (P.highIncidenceLossPairs blocks b neighbors) raw ω).card}

theorem measureReal_highIncidenceLossEvent_le (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ)
    (neighbors : Finset V) {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω) [IsFiniteMeasure law]
    (raw : Ω → Sigma P.Slot → Option (Fin (d + 1)))
    (q : ℝ) (hq : 0 ≤ q) (hPaint : InitialRejects.PrescriptionBound law raw q)
    (D k l : ℕ) (hPeers : ∀ v, (P.highIncidencePeers blocks b v).card ≤ D) :
    law.real (P.highIncidenceLossEvent blocks label b minLabelUse neighbors raw D k l) ≤
      ((P.highIncidenceLossMarks blocks label b minLabelUse neighbors).card.choose k : ℝ) * q ^ k +
      ((P.highIncidenceLossPairs blocks b neighbors).card.choose l : ℝ) * ((d + 1 : ℝ) * q ^ 2) ^ l := by
  let marks := P.highIncidenceLossMarks blocks label b minLabelUse neighbors
  let edges := P.highIncidenceLossPairs blocks b neighbors
  let banEvent : Set Ω := {ω | k ≤ (InitialRejects.realizedRejects marks Prod.fst Prod.snd raw ω).card}
  let conflictEvent : Set Ω := {ω | l * (8 * D + 1) ≤ (InitialRejects.realizedSameColorPairs edges raw ω).card}
  change law.real (banEvent ∪ conflictEvent) ≤ _
  have hBans := InitialRejects.measureReal_many_bannedColorHits_le law raw q hq hPaint marks k
  have hConflicts := InitialRejects.measureReal_many_sameColorPairs_le law raw q hPaint edges
    (P.highIncidenceLossPairs_ne blocks b neighbors) (8 * D + 1) l (by omega)
    (fun e _ => (P.card_highIncidenceLossPairs_overlap_le blocks b D neighbors hPeers e).trans
      (Nat.le_succ _))
  have hBoundBan : law.real banEvent ≤ (marks.card.choose k : ℝ) * q ^ k := hBans
  have hBoundConflicts : law.real conflictEvent ≤
      (edges.card.choose l : ℝ) * ((d + 1 : ℝ) * q ^ 2) ^ l := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hConflicts
  exact (measureReal_union_le _ _).trans (add_le_add hBoundBan hBoundConflicts)

/-- Avoiding the raw loss event bounds the true colors erased by pruning. -/
theorem card_pruneHighIncidence_lt_of_notMem_lossEvent (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ)
    (neighbors : Finset V) {Ω : Type*} (raw : Ω → Sigma P.Slot → Option (Fin (d + 1)))
    (ω : Ω) (paint : V → Option (Fin (d + 1)))
    (hRaw : ∀ v c, paint v = some c → raw ω (P.classOf v) = some c)
    (D k l : ℕ) (hAvoid : ω ∉ P.highIncidenceLossEvent blocks label b minLabelUse neighbors raw D k l) :
    (MolloyReed.changedColoredVertices neighbors paint
      (P.pruneHighIncidence blocks label b minLabelUse (fun _ => none) paint)).card <
      2 * (k + l * (8 * D + 1)) := by
  have hLoss := P.card_changedColoredVertices_pruneHighIncidence_le blocks label b minLabelUse
    neighbors (raw ω) paint hRaw
  have hBans := not_le.mp (fun h => hAvoid (Or.inl h))
  have hPeers := not_le.mp (fun h => hAvoid (Or.inr h))
  exact lt_of_le_of_lt hLoss (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add hBans hPeers) (by decide))

open Classical in
/-- The Phase 1 pruning loss has a binomial tail for banned colors and
a separate tail for matchings of same-color peers. -/
theorem measureReal_highIncidencePruningLoss_ge_le (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (b minLabelUse : ℕ)
    (neighbors : Finset V) {Ω : Type*} [MeasurableSpace Ω]
    (law : Measure Ω) [IsFiniteMeasure law]
    (raw : Ω → Sigma P.Slot → Option (Fin (d + 1))) (paint : Ω → V → Option (Fin (d + 1)))
    (hRaw : ∀ ω v c, paint ω v = some c → raw ω (P.classOf v) = some c)
    (q : ℝ) (hq : 0 ≤ q) (hPaint : InitialRejects.PrescriptionBound law raw q)
    (D k l : ℕ) (hPeers : ∀ v, (P.highIncidencePeers blocks b v).card ≤ D) :
    law.real {ω | 2 * (k + l * (8 * D + 1)) ≤
      (MolloyReed.changedColoredVertices neighbors (paint ω)
        (P.pruneHighIncidence blocks label b minLabelUse (fun _ => none) (paint ω))).card} ≤
      ((P.highIncidenceLossMarks blocks label b minLabelUse neighbors).card.choose k : ℝ) * q ^ k +
      ((P.highIncidenceLossPairs blocks b neighbors).card.choose l : ℝ) * ((d + 1 : ℝ) * q ^ 2) ^ l := by
  have hCover : {ω | 2 * (k + l * (8 * D + 1)) ≤
      (MolloyReed.changedColoredVertices neighbors (paint ω)
        (P.pruneHighIncidence blocks label b minLabelUse (fun _ => none) (paint ω))).card} ⊆
      P.highIncidenceLossEvent blocks label b minLabelUse neighbors raw D k l := by
    intro ω hω
    by_contra hNone
    exact (not_le_of_gt (P.card_pruneHighIncidence_lt_of_notMem_lossEvent blocks label b minLabelUse
      neighbors raw ω (paint ω) (hRaw ω) D k l hNone)) hω
  exact (measureReal_mono hCover (measure_ne_top _ _)).trans
    (P.measureReal_highIncidenceLossEvent_le blocks label b minLabelUse neighbors law raw q hq hPaint
      D k l hPeers)

theorem prescriptionBound_initialRawPaint (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (hd : 0 < d) (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (hPalette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (P.Palette label gap limit j) : ℝ)) :
    InitialRejects.PrescriptionBound (P.initialLaw label gap limit fit)
      (fun s a => some (assignedClassColor (P.paletteEmbedding label gap limit) s.2 a)) (6 / (d : ℝ)) := by
  classical
  let (j : P.Group) : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  let embed := P.paletteEmbedding label gap limit
  intro sites desired
  let assignmentEvent : Set (∀ j, P.Slot j ↪ P.Palette label gap limit j) :=
    {f | ∀ a ∈ sites, some (assignedClassColor embed f a) = some (desired a)}
  have hRect : {s : P.InitialSample label gap limit |
      ∀ a ∈ sites, some (assignedClassColor embed s.2 a) = some (desired a)} =
      Set.univ ×ˢ assignmentEvent := by ext s; simp [assignmentEvent]
  change (P.initialLaw label gap limit fit).real
    {s | ∀ a ∈ sites, some (assignedClassColor embed s.2 a) = some (desired a)} ≤ _
  rw [hRect, initialLaw, Measure.real, Measure.prod_prod, measure_univ, one_mul]
  have h := prescriptionBound_initialClassPaint (fun j => (Finset.univ : Finset (P.Slot j)))
    embed d hd hPalette sites desired
  simpa only [Measure.real, assignmentEvent, initialClassPaint, Finset.mem_univ, if_true] using h

/-- The actual Phase 1 sample gives the high-incidence loss estimate,
including the random omissions and the original reject cleanup. -/
theorem measureReal_initialHighIncidencePruningLoss_ge_le (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (gap limit F b minLabelUse : ℕ)
    (hd : 0 < d) (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (hPalette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (P.Palette label gap limit j) : ℝ))
    (seed : ∀ j, Finset (P.Slot j)) (neighbors : Finset V)
    (D k l : ℕ) (hPeers : ∀ v, (P.highIncidencePeers blocks b v).card ≤ D) :
    (P.initialLaw label gap limit fit).real {s |
      let paint := P.initialTruePaint label gap limit F seed s
      2 * (k + l * (8 * D + 1)) ≤ (MolloyReed.changedColoredVertices neighbors paint
        (P.pruneHighIncidence blocks label b minLabelUse (fun _ => none) paint)).card} ≤
      ((P.highIncidenceLossMarks blocks label b minLabelUse neighbors).card.choose k : ℝ) * (6 / (d : ℝ)) ^ k +
      ((P.highIncidenceLossPairs blocks b neighbors).card.choose l : ℝ) *
        ((d + 1 : ℝ) * (6 / (d : ℝ)) ^ 2) ^ l := by
  exact P.measureReal_highIncidencePruningLoss_ge_le blocks label b minLabelUse neighbors
    (P.initialLaw label gap limit fit)
    (fun s a => some (assignedClassColor (P.paletteEmbedding label gap limit) s.2 a))
    (P.initialTruePaint label gap limit F seed)
    (fun s v c h => congrArg some (P.assignedClassColor_of_initialTruePaint label gap limit F seed s v h))
    (6 / (d : ℝ)) (by positivity) (P.prescriptionBound_initialRawPaint label gap limit hd fit hPalette)
    D k l hPeers

/-- Peers are connected by a walk through the block they both meet. -/
theorem edist_le_four_of_highIncidencePeer (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (hd : 10000 ≤ d) (b : ℕ) (v w : V)
    (hw : w ∈ P.highIncidencePeers blocks b v) : G.edist v w ≤ 4 := by
  obtain ⟨⟨j, _, hvIn, hwIn⟩, _⟩ := (P.mem_highIncidencePeers blocks b v w).mp hw
  have hContact (x : V) (hx : x ∈ highIncidenceSources G (P.block j) b) :
      ∃ y ∈ P.block j, G.Adj x y := by
    have hPos : 0 < insideDegree G (P.block j) x :=
      Nat.zero_lt_of_lt ((mem_highIncidenceSources (P.block j) b x).mp hx).2
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hPos
    obtain ⟨hNear, hY⟩ := Finset.mem_inter.mp hy
    exact ⟨y, hY, (G.mem_neighborFinset x y).mp hNear⟩
  obtain ⟨y, hy, hVY⟩ := hContact v hvIn
  obtain ⟨z, hz, hWZ⟩ := hContact w hwIn
  have hMiddle : G.edist y z ≤ 2 := P.edist_le_two_of_same_group hd
    (((P.memBlock j y).mp hy).trans ((P.memBlock j z).mp hz).symm)
  have hLeft : G.edist v y ≤ 1 := (G.edist_eq_one_iff_adj.mpr hVY).le
  have hRight : G.edist z w ≤ 1 := (G.edist_eq_one_iff_adj.mpr hWZ.symm).le
  calc
    _ ≤ G.edist v y + G.edist y w := G.edist_triangle
    _ ≤ G.edist v y + (G.edist y z + G.edist z w) := add_le_add le_rfl G.edist_triangle
    _ ≤ 1 + (2 + 1) := add_le_add hLeft (add_le_add hMiddle hRight)
    _ = _ := by decide

/-- The loss certificates only use groups already read by the Phase 1
events for the same neighborhood. -/
theorem highIncidenceLossPairs_initialEventGroups (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (hd : 10000 ≤ d) (b : ℕ) (x : V)
    (e : (Sigma P.Slot) × (Sigma P.Slot))
    (he : e ∈ P.highIncidenceLossPairs blocks b (G.neighborFinset x)) :
    e.1.1 ∈ P.initialEventGroups x ∧ e.2.1 ∈ P.initialEventGroups x := by
  obtain ⟨v, hv, hvE⟩ := Finset.mem_biUnion.mp he
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvE
  have hXV : G.edist x v ≤ 1 := (G.edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x v).mp hv)).le
  have hXW : G.edist x w ≤ 5 := G.edist_triangle.trans
    ((add_le_add hXV (P.edist_le_four_of_highIncidencePeer blocks hd b v w hw)).trans (by decide))
  exact ⟨Finset.mem_image.mpr ⟨v, (mem_closedBall G).mpr (hXV.trans (by decide)), rfl⟩,
    Finset.mem_image.mpr ⟨w, (mem_closedBall G).mpr hXW, rfl⟩⟩

/-- The new forbidden events have the same group support as the existing
Phase 1 events. They use neither the omission permutations nor the reject cleanup. -/
theorem highIncidenceLossEvent_dependsOn (P : InitialClassPartition G d)
    (blocks : Finset P.Group) (label : V → V → Fin (d + 1)) (gap limit b minLabelUse : ℕ)
    (hd : 10000 ≤ d) (x : V) (D k l : ℕ) :
    DependsOn (fun s : ∀ j, P.GroupSample label gap limit j =>
      s ∈ P.highIncidenceLossEvent blocks label b minLabelUse (G.neighborFinset x)
        (fun t a => some (assignedClassColor (P.paletteEmbedding label gap limit) (fun j => (t j).2) a))
        D k l) (P.initialEventGroups x : Set P.Group) := by
  classical
  intro left right agree
  let raw (s : ∀ j, P.GroupSample label gap limit j) (a : Sigma P.Slot) :=
    some (assignedClassColor (P.paletteEmbedding label gap limit) (fun j => (s j).2) a)
  have hColor (a : Sigma P.Slot) (ha : a.1 ∈ P.initialEventGroups x) : raw left a = raw right a := by
    dsimp only [raw, assignedClassColor]
    rw [agree _ ha]
  let marks := P.highIncidenceLossMarks blocks label b minLabelUse (G.neighborFinset x)
  let edges := P.highIncidenceLossPairs blocks b (G.neighborFinset x)
  have hMarks : InitialRejects.realizedRejects marks Prod.fst Prod.snd raw left =
      InitialRejects.realizedRejects marks Prod.fst Prod.snd raw right := by
    ext e
    simp only [InitialRejects.mem_realizedRejects]
    apply and_congr_right
    intro he
    obtain ⟨v, hv, hMark⟩ := Finset.mem_biUnion.mp he
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hMark
    have hNear : G.edist x v ≤ 1 := (G.edist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x v).mp hv)).le
    have hGroup : (P.classOf v).1 ∈ P.initialEventGroups x :=
      Finset.mem_image.mpr ⟨v, (mem_closedBall G).mpr (hNear.trans (by decide)), rfl⟩
    rw [hColor _ hGroup]
  have hPairs : InitialRejects.realizedSameColorPairs edges raw left =
      InitialRejects.realizedSameColorPairs edges raw right := by
    ext e
    simp only [InitialRejects.realizedSameColorPairs, Finset.mem_filter]
    apply and_congr_right
    intro he
    obtain ⟨hFst, hSnd⟩ := P.highIncidenceLossPairs_initialEventGroups blocks hd b x e he
    rw [hColor _ hFst, hColor _ hSnd]
  change ((k ≤ (InitialRejects.realizedRejects marks Prod.fst Prod.snd raw left).card) ∨
    l * (8 * D + 1) ≤ (InitialRejects.realizedSameColorPairs edges raw left).card) = _
  rw [hMarks, hPairs]
  rfl

end MolloyReed.RandomClassColors.InitialClassPartition
