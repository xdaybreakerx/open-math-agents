import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.TotalColouring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-! Deterministic completion step from §7.2 of Molloy–Reed, *A Bound on the
Total Chromatic Number*. The probabilistic step supplies the private candidate
at each uncolored vertex. The lemma below tracks the new rejects at the other
endpoint of such an edge. -/

namespace MolloyReed

open Finset SimpleGraph

variable {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbors that use the color prescribed by their edge into `u`. -/
def incoming (edgeColor : V → V → P) (c : V → Option P) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun v => c v = some (edgeColor u v)

/-- A private candidate is fresh at every colored neighbor, is absent from the
candidate lists of uncolored neighbors, and has no competing candidate that
would add another reject at the same vertex. -/
def IsPrivateCandidate (edgeColor : V → V → P) (c : V → Option P)
    (candidate : V → Finset P) (v : V) (a : P) : Prop :=
  a ∈ candidate v ∧
    (∀ w, G.Adj v w → c w ≠ some a) ∧
    (∀ w, G.Adj v w → c w = none → a ∉ candidate w) ∧
    ∀ u w, G.Adj u v → G.Adj u w → w ≠ v → c w = none →
      a = edgeColor u v → edgeColor u w ∉ candidate w

/-- Filling all the private candidates produces a proper vertex coloring and
raises the incoming reject count at each vertex by at most one. -/
theorem complete_with_private_candidates (edgeColor : V → V → P) (c : V → Option P)
    (candidate : V → Finset P) (B : ℕ)
    (proper : ∀ v w a, G.Adj v w → c v = some a → c w ≠ some a)
    (bounded : ∀ u, (incoming G edgeColor c u).card ≤ B)
    (privateChoice : ∀ v, c v = none → ∃ a, IsPrivateCandidate G edgeColor c candidate v a) :
    ∃ k : V → P,
      (∀ v a, c v = some a → k v = a) ∧
      (∀ v w, G.Adj v w → k v ≠ k w) ∧
      ∀ u, (incoming G edgeColor (some ∘ k) u).card ≤ B + 1 := by
  classical
  let k (v : V) : P := if h : c v = none then (privateChoice v h).choose
    else (c v).get (Option.isSome_iff_ne_none.mpr h)
  have hOld (v : V) (a : P) (h : c v = some a) : k v = a := by
    simp [k, h]
  have hNew (v : V) (h : c v = none) :
      IsPrivateCandidate G edgeColor c candidate v (k v) := by
    simpa [k, h] using (privateChoice v h).choose_spec
  refine ⟨k, hOld, ?_, ?_⟩
  · intro v w hvw heq
    cases hv : c v with
    | some a =>
      cases hw : c w with
      | some b =>
        have hab : a = b := (hOld v a hv).symm.trans (heq.trans (hOld w b hw))
        exact proper v w a hvw hv (hw.trans (congrArg some hab.symm))
      | none =>
        exact (hNew w hw).2.1 v hvw.symm (hv.trans (congrArg some ((hOld v a hv).symm.trans heq)))
    | none =>
      cases hw : c w with
      | some b =>
        exact (hNew v hv).2.1 w hvw (hw.trans (congrArg some ((hOld w b hw).symm.trans heq.symm)))
      | none =>
        exact (hNew v hv).2.2.1 w hvw hw (heq ▸ (hNew w hw).1)
  · intro u
    let fresh := (G.neighborFinset u).filter fun v =>
      c v = none ∧ k v = edgeColor u v
    have hFresh : fresh.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv w hw
      by_contra hne
      obtain ⟨hvAdj, hvNone, hvEdge⟩ := Finset.mem_filter.mp hv
      obtain ⟨hwAdj, hwNone, hwEdge⟩ := Finset.mem_filter.mp hw
      rw [G.mem_neighborFinset] at hvAdj hwAdj
      exact (hNew v hvNone).2.2.2 u w hvAdj hwAdj (Ne.symm hne) hwNone hvEdge
        (hwEdge ▸ (hNew w hwNone).1)
    have hSub : incoming G edgeColor (some ∘ k) u ⊆ incoming G edgeColor c u ∪ fresh := by
      intro v hv
      obtain ⟨hvAdj, hvEdge⟩ := Finset.mem_filter.mp hv
      have hMatch : k v = edgeColor u v := Option.some.inj hvEdge
      apply Finset.mem_union.mpr
      cases hc : c v with
      | none => exact Or.inr (Finset.mem_filter.mpr ⟨hvAdj, hc, hMatch⟩)
      | some a =>
        have ha : a = edgeColor u v := (hOld v a hc).symm.trans hMatch
        exact Or.inl (Finset.mem_filter.mpr ⟨hvAdj, hc.trans (congrArg some ha)⟩)
    exact (Finset.card_le_card hSub).trans <|
      (Finset.card_union_le _ _).trans (Nat.add_le_add (bounded u) hFresh)

/-- Expose the edge color on adjacent vertices. Its default value off the edge
set is unused in the candidate and reject tests. -/
def edgeColorAt [Inhabited P] (e : G.edgeSet → P) (u v : V) : P :=
  if h : G.Adj u v then e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ else default

/-- An incident reject either comes from the other endpoint or is an edge of
the vertex's own color. Proper edge coloring allows at most one of the latter. -/
theorem reject_count_le_incoming_add_one [Inhabited P] (e : G.edgeSet → P)
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b) (k : V → P) (u : V) :
    {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩}.ncard ≤
      (incoming G (edgeColorAt G e) (some ∘ k) u).card + 1 := by
  classical
  let own : Set (Sym2 V) := {a | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, k u = e ⟨a, ha⟩}
  let others : Set (Sym2 V) := (fun v => s(u, v)) ''
    (incoming G (edgeColorAt G e) (some ∘ k) u : Set V)
  have hOwn : own.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff).mpr
    rintro a b ⟨ha, haEdge, haColor⟩ ⟨hb, hbEdge, hbColor⟩
    by_contra hab
    exact he ⟨a, haEdge⟩ ⟨b, hbEdge⟩ (fun h => hab (congrArg Subtype.val h))
      ⟨u, ha, hb⟩ (haColor.symm.trans hbColor)
  have hOthers : others.ncard = (incoming G (edgeColorAt G e) (some ∘ k) u).card := by
    change ((fun v => s(u, v)) '' (incoming G (edgeColorAt G e) (some ∘ k) u : Set V)).ncard = _
    rw [Set.ncard_image_of_injective _ (fun _ _ h => Sym2.congr_right.mp h), Set.ncard_coe_finset]
  have hSub : {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩} ⊆
      others ∪ own := by
    rintro a ⟨hu, ha, v, hv, hColor⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
    rcases Sym2.mem_iff.mp hv with huv | hwv
    · subst v
      exact Or.inr ⟨hu, ha, hColor⟩
    · subst v
      have hAdj := (G.mem_edgeSet).mp ha
      apply Or.inl
      refine ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr hAdj, ?_⟩, rfl⟩
      change some (k w) = some (edgeColorAt G e u w)
      simpa [edgeColorAt, hAdj] using congrArg some hColor
  exact (Set.ncard_le_ncard hSub).trans <|
    (Set.ncard_union_le _ _).trans (Nat.add_le_add hOthers.le hOwn)

/-- The deterministic interface to the reject bound in the Molloy–Reed
reduction, with one extra reject from the completion and one from the vertex's
own color. -/
theorem complete_with_bounded_rejects [Inhabited P] (e : G.edgeSet → P)
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b) (c : V → Option P) (candidate : V → Finset P) (B : ℕ)
    (proper : ∀ v w a, G.Adj v w → c v = some a → c w ≠ some a)
    (bounded : ∀ u, (incoming G (edgeColorAt G e) c u).card ≤ B)
    (privateChoice : ∀ v, c v = none →
      ∃ a, IsPrivateCandidate G (edgeColorAt G e) c candidate v a) :
    ∃ k : V → P, (∀ u v, G.Adj u v → k u ≠ k v) ∧
      ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩}.ncard ≤
        B + 2 := by
  obtain ⟨k, _, hProper, hIncoming⟩ :=
    complete_with_private_candidates G (edgeColorAt G e) c candidate B proper bounded privateChoice
  refine ⟨k, hProper, fun u => (reject_count_le_incoming_add_one G e he k u).trans ?_⟩
  exact Nat.add_le_add_right (hIncoming u) 1

omit [Fintype V] in
/-- Select one available color at each active vertex when each neighboring
choice forbids at most two colors and each list exceeds that total. -/
theorem choose_compatible [Inhabited P] (active : Finset V)
    (available : V → Finset P) (near : V → Finset V) (blocked : V → V → P → Finset P)
    (hSymm : ∀ v w a b, a ∈ blocked v w b ↔ b ∈ blocked w v a)
    (hFar : ∀ v ∈ active, ∀ w ∈ active, v ≠ w → ∀ a, w ∉ near v → blocked v w a = ∅)
    (hPair : ∀ v w a, (blocked v w a).card ≤ 2)
    (hAvailable : ∀ v ∈ active, 2 * (near v).card < (available v).card) :
    ∃ k : V → P, (∀ v ∈ active, k v ∈ available v) ∧
      ∀ v ∈ active, ∀ w ∈ active, v ≠ w → k v ∉ blocked v w (k w) := by
  classical
  suffices ∀ s : Finset V, s ⊆ active → ∃ k : V → P, (∀ v ∈ s, k v ∈ available v) ∧
      ∀ v ∈ s, ∀ w ∈ s, v ≠ w → k v ∉ blocked v w (k w) from this active (fun _ h => h)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    intro hSub
    obtain ⟨k, hkAvailable, hkCompatible⟩ := ih (fun _ hx => hSub (mem_insert_of_mem hx))
    let forbidden := (s ∩ near v).biUnion fun w => blocked v w (k w)
    have hBound : forbidden.card ≤ 2 * (near v).card := by
      rw [Nat.mul_comm 2]
      exact (Finset.card_biUnion_le_card_mul _ _ 2 fun w _ => hPair v w (k w)).trans
        (Nat.mul_le_mul_right 2 (Finset.card_le_card inter_subset_right))
    obtain ⟨a, ha, haFresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hBound.trans_lt (hAvailable v (hSub (mem_insert_self v s))))
    have haWorks (w : V) (hw : w ∈ s) : a ∉ blocked v w (k w) := by
      by_cases hNear : w ∈ near v
      · intro h
        exact haFresh (Finset.mem_biUnion.mpr ⟨w, mem_inter.mpr ⟨hw, hNear⟩, h⟩)
      · have hne : v ≠ w := fun h => hv (h.symm ▸ hw)
        rw [hFar v (hSub (mem_insert_self v s)) w (hSub (mem_insert_of_mem hw)) hne _ hNear]
        exact Finset.notMem_empty _
    refine ⟨Function.update k v a, ?_, ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · simpa using ha
      · have hne : w ≠ v := fun h => hv (h ▸ hw)
        simpa [Function.update_of_ne hne] using hkAvailable w hw
    · intro w hw x hx hne
      rcases mem_insert.mp hw with hw | hw
      · subst w
        rcases mem_insert.mp hx with hx | hx
        · exact (hne hx.symm).elim
        · simpa [Function.update_of_ne hne.symm] using haWorks x hx
      · have hwne : w ≠ v := fun h => hv (h ▸ hw)
        rcases mem_insert.mp hx with hx | hx
        · subst x
          simpa [Function.update_of_ne hwne] using mt (hSymm w v (k w) a).mp (haWorks w hw)
        · have hxne : x ≠ v := fun h => hv (h ▸ hx)
          simpa [Function.update_of_ne hwne, Function.update_of_ne hxne] using
            hkCompatible w hw x hx hne

/-- An uncolored vertex within one or two edges can impose a constraint on a
choice at `v`. The vertex `v` itself is excluded. -/
noncomputable def nearbyUncolored (c : V → Option P) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter fun w => c w = none ∧ w ≠ v ∧
    (G.Adj v w ∨ ∃ u, G.Adj u v ∧ G.Adj u w)

/-- A deterministic variant of the last step of Molloy–Reed. An already chosen
color can forbid at most two colors at another vertex: its own color if the
vertices are adjacent, and one color from a common neighbor. The latter uses
proper edge coloring, since at most one edge into the earlier vertex matches
its chosen color. -/
theorem complete_from_available_colors [Inhabited P] (e : G.edgeSet → P)
    (he : ∀ a b : G.edgeSet, a ≠ b → (∃ v, v ∈ (a : Sym2 V) ∧ v ∈ (b : Sym2 V)) →
      e a ≠ e b) (c : V → Option P) (available : V → Finset P) (B : ℕ)
    (proper : ∀ v w a, G.Adj v w → c v = some a → c w ≠ some a)
    (bounded : ∀ u, (incoming G (edgeColorAt G e) c u).card ≤ B)
    (hFresh : ∀ v, c v = none → ∀ a ∈ available v, ∀ w, G.Adj v w → c w ≠ some a)
    (hAvailable : ∀ v, c v = none →
      2 * (nearbyUncolored G c v).card < (available v).card) :
    ∃ k : V → P, (∀ u v, G.Adj u v → k u ≠ k v) ∧
      ∀ u, {a : Sym2 V | u ∈ a ∧ ∃ ha : a ∈ G.edgeSet, ∃ v ∈ a, k v = e ⟨a, ha⟩}.ncard ≤
        B + 2 := by
  classical
  let active := Finset.univ.filter fun v => c v = none
  let centers (v w : V) (b : P) := (G.neighborFinset w).filter fun u =>
    G.Adj u v ∧ b = edgeColorAt G e u w
  let blocked (v w : V) (b : P) :=
    (if G.Adj v w then {b} else ∅) ∪ (centers v w b).image fun u => edgeColorAt G e u v
  have hBlocked (v w : V) (a b : P) : a ∈ blocked v w b ↔
      (G.Adj v w ∧ a = b) ∨
        ∃ u, G.Adj u v ∧ G.Adj u w ∧ a = edgeColorAt G e u v ∧ b = edgeColorAt G e u w := by
    simp only [blocked, Finset.mem_union, Finset.mem_image, centers, Finset.mem_filter,
      G.mem_neighborFinset]
    rw [show a ∈ (if G.Adj v w then {b} else ∅ : Finset P) ↔ G.Adj v w ∧ a = b by
      by_cases h : G.Adj v w <;> simp [h]]
    rw [or_congr_right]
    constructor
    · rintro ⟨u, ⟨hwu, huv, hb⟩, ha⟩
      exact ⟨u, huv, hwu.symm, ha.symm, hb⟩
    · rintro ⟨u, huv, huw, ha, hb⟩
      exact ⟨u, ⟨huw.symm, huv, hb⟩, ha.symm⟩
  have hSymm (v w : V) (a b : P) : a ∈ blocked v w b ↔ b ∈ blocked w v a := by
    rw [hBlocked, hBlocked]
    constructor <;> rintro (⟨hvw, hab⟩ | ⟨u, huv, huw, ha, hb⟩)
    all_goals first | exact Or.inl ⟨hvw.symm, hab.symm⟩ |
      exact Or.inr ⟨u, huw, huv, hb, ha⟩
  have hCenters (v w : V) (b : P) : (centers v w b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu u' hu'
    obtain ⟨hwu, _, hb⟩ := Finset.mem_filter.mp hu
    obtain ⟨hwu', _, hb'⟩ := Finset.mem_filter.mp hu'
    have hAdj := ((G.mem_neighborFinset w u).mp hwu).symm
    have hAdj' := ((G.mem_neighborFinset w u').mp hwu').symm
    by_contra hne
    exact he ⟨s(u, w), (G.mem_edgeSet).mpr hAdj⟩ ⟨s(u', w), (G.mem_edgeSet).mpr hAdj'⟩
      (fun h => hne (Sym2.congr_left.mp (congrArg Subtype.val h)))
      ⟨w, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inr rfl)⟩
      (by simpa [edgeColorAt, hAdj, hAdj'] using hb.symm.trans hb')
  have hPair (v w : V) (b : P) : (blocked v w b).card ≤ 2 := by
    have hSingle : (if G.Adj v w then {b} else ∅ : Finset P).card ≤ 1 := by
      by_cases hAdj : G.Adj v w <;> simp [hAdj]
    have hImage : ((centers v w b).image fun u => edgeColorAt G e u v).card ≤ 1 :=
      Finset.card_image_le.trans (hCenters v w b)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hSingle hImage)
  obtain ⟨k, hkAvailable, hkCompatible⟩ := choose_compatible active available
    (nearbyUncolored G c) blocked hSymm
    (by
      intro v _ w hw hne b hNotNear
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a hMem
      apply hNotNear
      simp only [nearbyUncolored, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(Finset.mem_filter.mp hw).2, hne.symm, ?_⟩
      rcases (hBlocked v w a b).mp hMem with ⟨hAdj, _⟩ | ⟨u, huv, huw, _, _⟩
      · exact Or.inl hAdj
      · exact Or.inr ⟨u, huv, huw⟩)
    hPair (by intro v hv; exact hAvailable v (Finset.mem_filter.mp hv).2)
  apply complete_with_bounded_rejects G e he c (fun v => {k v}) B proper bounded
  intro v hv
  have hv' : v ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  refine ⟨k v, Finset.mem_singleton_self _, hFresh v hv (k v) (hkAvailable v hv'), ?_, ?_⟩
  · intro w hvw hw hMem
    have hw' : w ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    exact hkCompatible v hv' w hw' hvw.ne
      ((hBlocked v w _ _).mpr (Or.inl ⟨hvw, Finset.mem_singleton.mp hMem⟩))
  · intro u w huv huw hwv hw hvc hMem
    have hw' : w ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    exact hkCompatible v hv' w hw' hwv.symm ((hBlocked v w _ _).mpr
      (Or.inr ⟨u, huv, huw, hvc, (Finset.mem_singleton.mp hMem).symm⟩))

end MolloyReed
