import RepeatedColorExposureSchedule
import Mathlib.Data.List.Sort

/-! The sorted observation order and its degree bound for the initial
repeated-color statistic. -/

namespace MolloyReed.RandomClassColors

section SortedOrder

variable {J : Type*} {A : J → Type*} [Fintype J]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

/-- Outside slots precede neighborhood slots and are ordered by the
number of neighboring classes they can affect. -/
def initialExposureKey (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A))
    (p : Sigma A) : ℕ := if p.2 ∈ slots p.1 then 0 else (touched p).card + 1

noncomputable def initialExposureOrder (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A)) : List (Sigma A) :=
  (Finset.univ : Finset (Sigma A)).toList.mergeSort (fun p q => decide (initialExposureKey slots touched q ≤ initialExposureKey slots touched p))

theorem initialExposureOrder_nodup (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A)) :
    (initialExposureOrder slots touched).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_initialExposureOrder (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A))
    (p : Sigma A) : p ∈ initialExposureOrder slots touched := by
  simp [initialExposureOrder]

theorem initialExposureOrder_sorted (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A)) :
    (initialExposureOrder slots touched).Pairwise (fun p q => initialExposureKey slots touched q ≤ initialExposureKey slots touched p) := by
  let r (p q : Sigma A) := decide (initialExposureKey slots touched q ≤ initialExposureKey slots touched p)
  have hTrans (p q z : Sigma A) (hpq : r p q) (hqz : r q z) : r p z := by
    simp only [r, decide_eq_true_eq] at *
    exact hqz.trans hpq
  have hTotal (p q : Sigma A) : r p q || r q p := by
    simp only [r, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  simpa only [initialExposureOrder, r, decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := r) hTrans hTotal (Finset.univ : Finset (Sigma A)).toList)

noncomputable def initialExposureIndex (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A)) :
    Fin (initialExposureOrder slots touched).length ≃ Sigma A :=
  Equiv.ofBijective (initialExposureOrder slots touched).get
    ⟨(initialExposureOrder_nodup slots touched).injective_get, fun p =>
      List.mem_iff_get.mp (mem_initialExposureOrder slots touched p)⟩

variable [DecidableEq J]

private theorem get_mem_take_toFinset {S : Type*} [DecidableEq S] (order : List S)
    {i k : Fin order.length} (hik : i < k) : order.get i ∈ (order.take k.val).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_iff_getElem.mpr
  have hi : i.val < (order.take k.val).length := by
    rw [List.length_take, Nat.min_eq_left k.isLt.le]
    exact hik
  exact ⟨i.val, hi, List.getElem_take⟩

private theorem take_toFinset_subset_of_le {S : Type*} [DecidableEq S] (order : List S)
    {i k : ℕ} (hik : i ≤ k) : (order.take i).toFinset ⊆ (order.take k).toFinset :=
  fun _ h => List.mem_toFinset.mpr ((List.take_prefix_take_left hik).subset (List.mem_toFinset.mp h))

/-- Every previously unexposed slot appears later than the current slot. -/
theorem initialExposureKey_le_of_remaining (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A))
    (i : Fin (initialExposureOrder slots touched).length) (p : Sigma A)
    (notSeen : p ∉ ((initialExposureOrder slots touched).take i.val).toFinset)
    (different : p ≠ (initialExposureOrder slots touched).get i) :
    initialExposureKey slots touched p ≤ initialExposureKey slots touched ((initialExposureOrder slots touched).get i) := by
  obtain ⟨k, hk⟩ := (initialExposureIndex slots touched).surjective p
  change (initialExposureOrder slots touched).get k = p at hk
  have hi : i < k := by
    rcases lt_trichotomy i k with h | h | h
    · exact h
    · subst k
      exact (different hk.symm).elim
    · exact (notSeen (hk ▸ get_mem_take_toFinset (initialExposureOrder slots touched) h)).elim
  rw [← hk]
  exact (List.pairwise_iff_get.mp (initialExposureOrder_sorted slots touched)) i k hi

/-- When an outside slot is exposed, none of the neighborhood slots
in its group has been exposed yet. -/
theorem neighborhood_unseen_at_outside (slots : ∀ j, List (A j)) (touched : Sigma A → Finset (Sigma A))
    (i : Fin (initialExposureOrder slots touched).length)
    (outside : let p := (initialExposureOrder slots touched).get i; p.2 ∉ slots p.1)
    (q : Sigma A) (inside : q.2 ∈ slots q.1) :
    q ∉ ((initialExposureOrder slots touched).take i.val).toFinset := by
  intro hq
  obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq)
  have hk' : k < i.val := by
    rw [List.length_take, Nat.min_eq_left i.isLt.le] at hk
    exact hk
  let index : Fin (initialExposureOrder slots touched).length := ⟨k, hk'.trans i.isLt⟩
  have hEq : (initialExposureOrder slots touched).get index = q := by
    change (initialExposureOrder slots touched)[k] = q
    simpa only [List.getElem_take] using hAt
  have hKey := (List.pairwise_iff_get.mp (initialExposureOrder_sorted slots touched)) index i hk'
  rw [hEq] at hKey
  dsimp only at outside
  simp only [initialExposureKey, if_pos inside, if_neg outside] at hKey
  omega

/-- The outside slots in a single group. -/
def outsideInGroup (slots : ∀ j, List (A j)) (j : J) : Finset (Sigma A) :=
  Finset.univ.filter fun q => q.1 = j ∧ q.2 ∉ slots q.1

@[simp] theorem mem_outsideInGroup {slots : ∀ j, List (A j)} {j : J} {p : Sigma A} :
    p ∈ outsideInGroup slots j ↔ p.1 = j ∧ p.2 ∉ slots p.1 := by
  simp [outsideInGroup]

/-- The possible outside partners of a new initial color. -/
def pendingOutside (slots : ∀ j, List (A j)) (prior : Finset (Sigma A)) (p : Sigma A) : Finset (Sigma A) :=
  ((outsideInGroup slots p.1) \ prior).erase p

@[simp] theorem mem_pendingOutside {slots : ∀ j, List (A j)} {prior : Finset (Sigma A)} {p q : Sigma A} :
    q ∈ pendingOutside slots prior p ↔ q ≠ p ∧ q.1 = p.1 ∧ q.2 ∉ slots q.1 ∧ q ∉ prior := by
  simp only [pendingOutside, Finset.mem_erase, Finset.mem_sdiff, mem_outsideInGroup, and_assoc]

/-- On an outside step, the possible partners consist of every
neighborhood slot and the still unobserved outside slots in the group. -/
theorem remainingSlots_cards_of_neighborhood_unseen (slots : ∀ j, List (A j)) (prior : Finset (Sigma A))
    (j : J) (v : A j) (hv : v ∉ slots j) (hUnseen : ∀ w ∈ slots j, Sigma.mk j w ∉ prior) :
    let R := RemainingSlots (priorInGroup prior j) v
    let near := (Finset.univ : Finset R).filter (fun w => w.val ∈ slots j)
    near.card = (slots j).toFinset.card ∧
      Fintype.card R = (slots j).toFinset.card + (pendingOutside slots prior ⟨j, v⟩).card := by
  let R := RemainingSlots (priorInGroup prior j) v
  let near := (Finset.univ : Finset R).filter (fun w => w.val ∈ slots j)
  let far := (Finset.univ : Finset R).filter (fun w => w.val ∉ slots j)
  let proj : R ↪ A j := ⟨Subtype.val, Subtype.val_injective⟩
  let site : A j ↪ Sigma A := ⟨Sigma.mk j, sigma_mk_injective⟩
  have hNear : near.map proj = (slots j).toFinset := by
    ext w
    rw [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (Finset.mem_filter.mp hu).2
    · intro hw
      let u : R := ⟨w, fun hp => hUnseen w hw (mem_priorInGroup.mp hp), fun he => hv (he ▸ hw)⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hFar : far.map (proj.trans site) = pendingOutside slots prior ⟨j, v⟩ := by
    ext q
    rw [Finset.mem_map, mem_pendingOutside]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun h => u.property.2 (site.injective h), rfl, (Finset.mem_filter.mp hu).2,
        fun h => u.property.1 (mem_priorInGroup.mpr h)⟩
    · rintro ⟨hNe, hGroup, hOutside, hPrior⟩
      obtain ⟨k, w⟩ := q
      change k = j at hGroup
      subst k
      let u : R := ⟨w, fun h => hPrior (mem_priorInGroup.mp h), fun he => hNe (congrArg (Sigma.mk j) he)⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOutside⟩, rfl⟩
  have hNearCard : near.card = (slots j).toFinset.card := by rw [← hNear, Finset.card_map]
  have hFarCard : far.card = (pendingOutside slots prior ⟨j, v⟩).card := by rw [← hFar, Finset.card_map]
  refine ⟨hNearCard, ?_⟩
  rw [← hNearCard, ← hFarCard]
  simpa only [Finset.card_univ] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R)) (fun w => w.val ∈ slots j)).symm

private theorem pendingOutside_card_lt (slots : ∀ j, List (A j)) (prior : Finset (Sigma A))
    (p : Sigma A) (hp : p.2 ∉ slots p.1) :
    (pendingOutside slots prior p).card < (outsideInGroup slots p.1).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨p, mem_outsideInGroup.mpr ⟨rfl, hp⟩, ?_⟩
  intro q hq
  obtain ⟨hne, hg, ho, _⟩ := mem_pendingOutside.mp hq
  exact Finset.mem_erase.mpr ⟨hne, mem_outsideInGroup.mpr ⟨hg, ho⟩⟩

private theorem pendingOutside_card_strict_decrease (slots : ∀ j, List (A j)) (order : List (Sigma A))
    (hn : order.Nodup) {i k : Fin order.length} (hik : i < k)
    (same : (order.get i).1 = (order.get k).1) (laterOutside : (order.get k).2 ∉ slots (order.get k).1) :
    (pendingOutside slots (order.take k.val).toFinset (order.get k)).card <
      (pendingOutside slots (order.take i.val).toFinset (order.get i)).card := by
  have hEarlier := get_mem_take_toFinset order hik
  have hLater : order.get k ∉ (order.take i.val).toFinset := by
    intro h
    exact getElem_not_mem_take_toFinset k.isLt hn (take_toFinset_subset_of_le order hik.le h)
  have hNe : order.get k ≠ order.get i := fun h => hik.ne (hn.injective_get h).symm
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_exists_subset_erase.mpr
  refine ⟨order.get k, mem_pendingOutside.mpr ⟨hNe, same.symm, laterOutside, hLater⟩, ?_⟩
  intro p hp
  obtain ⟨hne, hg, ho, hnot⟩ := mem_pendingOutside.mp hp
  refine Finset.mem_erase.mpr ⟨hne, mem_pendingOutside.mpr ⟨?_, hg.trans same.symm, ho, ?_⟩⟩
  · exact fun he => hnot (he.symm ▸ hEarlier)
  · exact fun h => hnot (take_toFinset_subset_of_le order hik.le h)

/-- The positions at which an outside slot is exposed. -/
def outsideSteps (slots : ∀ j, List (A j)) (order : List (Sigma A)) : Finset (Fin order.length) :=
  Finset.univ.filter fun i => (order.get i).2 ∉ slots (order.get i).1

/-- Ratio of neighborhood slots to all possible partners on an outside step. -/
noncomputable def outsidePartnerRatio (slots : ∀ j, List (A j)) (order : List (Sigma A)) (i : Fin order.length) : ℝ :=
  let p := order.get i
  let m := (slots p.1).toFinset.card
  (m : ℝ) / ((m : ℝ) + (pendingOutside slots (order.take i.val).toFinset p).card)

/-- Within a group, the number of remaining outside slots takes distinct
values below the original number of outside slots. Summing the squared
partner ratios over all groups therefore costs at most twice the number
of neighborhood slots. -/
theorem sum_sq_outsidePartnerRatio_le (slots : ∀ j, List (A j)) (order : List (Sigma A)) (hn : order.Nodup) :
    (∑ i ∈ outsideSteps slots order, outsidePartnerRatio slots order i ^ 2) ≤
      2 * (∑ j, ((slots j).toFinset.card : ℝ)) := by
  classical
  let S := outsideSteps slots order
  let group (i : Fin order.length) := (order.get i).1
  let k (i : Fin order.length) := (pendingOutside slots (order.take i.val).toFinset (order.get i)).card
  have perGroup (j : J) : (∑ i ∈ S.filter (fun i => group i = j), outsidePartnerRatio slots order i ^ 2) ≤
      2 * ((slots j).toFinset.card : ℝ) := by
    let fiber := S.filter (fun i => group i = j)
    let m := (slots j).toFinset.card
    let weight (r : ℕ) := ((m : ℝ) / ((m : ℝ) + r)) ^ 2
    have hInj : Set.InjOn k (fiber : Set (Fin order.length)) := by
      intro i hi l hl heq
      have hGroup : group i = group l := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm
      have hI : (order.get i).2 ∉ slots (order.get i).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hL : (order.get l).2 ∉ slots (order.get l).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
      rcases lt_trichotomy i l with h | h | h
      · have hlt : k l < k i := pendingOutside_card_strict_decrease slots order hn h hGroup hL
        exact (hlt.ne heq.symm).elim
      · exact h
      · have hlt : k i < k l := pendingOutside_card_strict_decrease slots order hn h hGroup.symm hI
        exact (hlt.ne heq).elim
    have hSub : fiber.image k ⊆ Finset.range (outsideInGroup slots j).card := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      have hg : (order.get i).1 = j := (Finset.mem_filter.mp hi).2
      have ho : (order.get i).2 ∉ slots (order.get i).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      apply Finset.mem_range.mpr
      rw [← hg]
      exact pendingOutside_card_lt slots _ _ ho
    calc
      _ = ∑ i ∈ fiber, weight (k i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hg : (order.get i).1 = j := (Finset.mem_filter.mp hi).2
        have hm : (slots (order.get i).1).toFinset.card = (slots j).toFinset.card :=
          congrArg (fun g => (slots g).toFinset.card) hg
        dsimp only [outsidePartnerRatio, k, weight, m]
        rw [hm]
      _ = ∑ r ∈ fiber.image k, weight r := (Finset.sum_image hInj).symm
      _ ≤ ∑ r ∈ Finset.range (outsideInGroup slots j).card, weight r :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun r _ _ => sq_nonneg _)
      _ ≤ 2 * (m : ℝ) := sum_sq_remaining_swapPartner_le m _
  calc
    _ = ∑ j, ∑ i ∈ S.filter (fun i => group i = j), outsidePartnerRatio slots order i ^ 2 :=
      (Finset.sum_fiberwise S group _).symm
    _ ≤ ∑ j, 2 * ((slots j).toFinset.card : ℝ) := Finset.sum_le_sum fun j _ => perGroup j
    _ = _ := by rw [Finset.mul_sum]

theorem card_neighborhoodSlots (slots : ∀ j, List (A j)) :
    ((Finset.univ : Finset (Sigma A)).filter fun p => p.2 ∈ slots p.1).card =
      ∑ j, (slots j).toFinset.card := by
  let inside := (Finset.univ : Finset (Sigma A)).filter fun p => p.2 ∈ slots p.1
  calc
    _ = ∑ j : J, (inside.filter fun p => p.1 = j).card :=
      Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (fun _ _ => Finset.mem_univ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      let e : A j ↪ Sigma A := ⟨Sigma.mk j, sigma_mk_injective⟩
      have h : inside.filter (fun p => p.1 = j) = (slots j).toFinset.map e := by
        ext p
        obtain ⟨k, w⟩ := p
        by_cases hk : k = j
        · subst k
          simp [inside, e]
        · refine ⟨fun hp => (hk (Finset.mem_filter.mp hp).2).elim, ?_⟩
          rintro hp
          obtain ⟨v, _, he⟩ := Finset.mem_map.mp hp
          exact (hk (congrArg Sigma.fst he).symm).elim
      rw [h, Finset.card_map]

end SortedOrder

section Tail

variable {J : Type*} {A C : J → Type*} {P : Type*} [Fintype J] [DecidableEq J] [DecidableEq P]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
variable [∀ j, Nonempty (C j)] [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]

set_option maxHeartbeats 1200000 in
/-- With the graph incidence and palette bounds, the sorted exposure
order gives an exponentially small lower tail on the degree scale. -/
theorem finiteAverage_repeatedColorsInSample_low_le_degree
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (neighbors : Finset (Sigma A)) (touched : Sigma A → Finset (Sigma A))
    (d : ℕ) (hd : 0 < d) (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (full : ∀ j (g : A j ↪ C j), Function.Surjective g)
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (neighborCount : neighbors.card ≤ d) (requestCount : (∑ j, (slots j).length) ≤ d)
    (touchSubset : ∀ p, touched p ⊆ neighbors)
    (touchTotal : (∑ p, (touched p).card) ≤ 2 * d ^ 2)
    (touchBlockers : ∀ j w, w ∉ slots j → ∀ p ∈ blockingPairs pairs blocked j w,
      p.1 ∈ touched ⟨j, w⟩ ∨ p.2 ∈ touched ⟨j, w⟩)
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score := repeatedColorsInSample color pairs blocked common slots
    (open Classical in finiteAverage (fun x => if threshold ≤ finiteAverage score - score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (131144 * (d : ℝ))) := by
  classical
  let initial := initialExposureOrder slots touched
  let requests := (Finset.univ : Finset (Σ j, Fin (slots j).length)).toList
  let p := initialExposureIndex slots touched
  let outside := outsideSteps slots initial
  let inside := (Finset.univ : Finset (Fin initial.length)) \ outside
  let cost (i : Fin initial.length) := 128 * ((touched (p i)).card : ℝ) / (d : ℝ)
  let partner := outsidePartnerRatio slots initial
  let b (i : Fin initial.length) := if (p i).2 ∈ slots (p i).1 then 2 else cost i + 2 * partner i
  let costNat (i : ℕ) := if h : i < initial.length then cost ⟨i, h⟩ else 0
  let boundNat (i : ℕ) := if h : i < initial.length then b ⟨i, h⟩ else 0
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hNeighbors : (neighbors.card : ℝ) ≤ d := by exact_mod_cast neighborCount
  have hReqLen : requests.length = ∑ j, (slots j).length := by
    simp [requests, Fintype.card_sigma]
  have hReqPos : 0 < requests.length := by
    obtain ⟨q, hq⟩ := hasPair
    have hPos := List.length_pos_of_mem (endpoints q hq).1
    rw [hReqLen]
    exact hPos.trans_le (Finset.single_le_sum (fun j _ => Nat.zero_le ((slots j).length)) (Finset.mem_univ q.1.1))
  have hReqBound : (requests.length : ℝ) ≤ d := by exact_mod_cast hReqLen.le.trans requestCount
  have hNearCount : (∑ j, (slots j).toFinset.card) ≤ d :=
    (Finset.sum_le_sum fun j _ => List.toFinset_card_le (slots j)).trans requestCount
  have hInside' (i : Fin initial.length) (hi : i ∈ inside) : (p i).2 ∈ slots (p i).1 := by
    change (initial.get i).2 ∈ slots (initial.get i).1
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hInside : (inside.card : ℝ) ≤ d := by
    have hSub : inside.map p.toEmbedding ⊆ (Finset.univ : Finset (Sigma A)).filter (fun q => q.2 ∈ slots q.1) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInside' i hi⟩
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_map, card_neighborhoodSlots] at hCard
    exact_mod_cast hCard.trans hNearCount
  have hPartner : (∑ i ∈ outside, partner i ^ 2) ≤ 2 * (d : ℝ) := by
    apply (sum_sq_outsidePartnerRatio_le slots initial (initialExposureOrder_nodup slots touched)).trans
    have hCount : (∑ j, ((slots j).toFinset.card : ℝ)) ≤ d := by exact_mod_cast hNearCount
    linarith
  have hTouchTotal : (∑ i ∈ outside, ((touched (p i)).card : ℝ)) ≤ 2 * (d : ℝ) ^ 2 := calc
    _ ≤ ∑ i : Fin initial.length, ((touched (p i)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = ∑ q : Sigma A, ((touched q).card : ℝ) := p.bijective.sum_comp (fun q => ((touched q).card : ℝ))
    _ ≤ _ := by exact_mod_cast touchTotal
  have hCost : (∑ i ∈ outside, cost i ^ 2) ≤ 32768 * (d : ℝ) := by
    apply sum_sq_outsideExposure_le outside d hd' (fun i => (touched (p i)).card) cost
      (fun _ _ => by dsimp [cost]; positivity) (fun _ _ => le_rfl) _ hTouchTotal
    intro i _
    exact_mod_cast (Finset.card_le_card (touchSubset (p i))).trans neighborCount
  have hOutside (i : Fin initial.length) (hi : i ∈ outside) : (p i).2 ∉ slots (p i).1 := (Finset.mem_filter.mp hi).2
  have hCostNonneg (i : Fin initial.length) : 0 ≤ cost i := div_nonneg (by positivity) hd'.le
  have hPartnerNonneg (i : Fin initial.length) : 0 ≤ partner i := by
    change 0 ≤ ((slots (initial.get i).1).toFinset.card : ℝ) / _
    exact div_nonneg (by positivity) (by positivity)
  have hBudget : ((∑ i ∈ Finset.range initial.length, boundNat i ^ 2) + 16 * (requests.length : ℝ)) ≤
      65572 * (d : ℝ) := by
    have hSum : (∑ i ∈ Finset.range initial.length, boundNat i ^ 2) = ∑ i : Fin initial.length, b i ^ 2 := calc
      _ = ∑ i : Fin initial.length, boundNat i.val ^ 2 :=
        (Fin.sum_univ_eq_sum_range (fun i => boundNat i ^ 2) initial.length).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by simp only [boundNat, dif_pos i.isLt]
    rw [hSum, ← Finset.sum_sdiff (Finset.subset_univ outside) (f := fun i => b i ^ 2), add_comm (∑ i ∈ inside, b i ^ 2)]
    apply sum_sq_repeatedColorExposure_le outside inside requests.length d cost partner b
      _ (fun i hi => le_of_eq (if_neg (hOutside i hi))) (fun i hi => le_of_eq (if_pos (hInside' i hi)))
      hCost hPartner hInside hReqBound
    intro i
    by_cases h : (p i).2 ∈ slots (p i).1
    · rw [show b i = 2 from if_pos h]
      norm_num
    · rw [show b i = _ from if_neg h]
      exact add_nonneg (hCostNonneg i) (mul_nonneg (by norm_num) (hPartnerNonneg i))
  have hTail := finiteAverage_repeatedColorsInSample_low_le_twoStages color pairs blocked common slots
    initial requests (initialExposureOrder_nodup slots touched) (Finset.nodup_toList _)
    (mem_initialExposureOrder slots touched) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    full different endpoints costNat boundNat
  have hCostNat (i : ℕ) : 0 ≤ costNat i := by
    unfold costNat
    split_ifs with hi
    · exact hCostNonneg ⟨i, hi⟩
    · exact le_rfl
  have hOutsideCost (i : ℕ) (hi : i < initial.length) :
      let q := initial[i]
      q.2 ∉ slots q.1 → ∀ w : RemainingSlots (priorInGroup (initial.take i).toFinset q.1) q.2, w.val ∉ slots q.1 →
        ∑ z ∈ ({q.2, w.val} : Finset (A q.1)), blockingWeight C pairs blocked q.1 z ≤ costNat i := by
    have hCostAt : costNat i = 128 * ((touched initial[i]).card : ℝ) / (d : ℝ) := dif_pos hi
    rw [hCostAt]
    dsimp only
    have hKey := initialExposureKey_le_of_remaining slots touched (⟨i, hi⟩ : Fin initial.length)
    change ∀ q, q ∉ (initial.take i).toFinset → q ≠ initial[i] →
      initialExposureKey slots touched q ≤ initialExposureKey slots touched initial[i] at hKey
    generalize initial[i] = q at hKey ⊢
    obtain ⟨j, v⟩ := q
    intro hv w hw
    have hKey' := hKey ⟨j, w.val⟩ (fun h => w.property.1 (mem_priorInGroup.mpr h))
      (fun h => w.property.2 (sigma_mk_injective h))
    have hOrder : (touched ⟨j, w.val⟩).card ≤ (touched ⟨j, v⟩).card := by
      simp only [initialExposureKey, if_neg hv, if_neg hw] at hKey'
      omega
    exact sum_blockingWeight_pair_le_touchRatio pairs blocked C v w.val neighbors (fun z => touched ⟨j, z⟩)
      d hd' palette hNeighbors inNeighbors (fun z hz => touchBlockers j z (by
        rcases Finset.mem_insert.mp hz with h | h
        · exact h.symm ▸ hv
        · exact (Finset.mem_singleton.mp h).symm ▸ hw)) hOrder
  have hBounds (i : ℕ) (hi : i < initial.length) :
      let q := initial[i]
      let R := RemainingSlots (priorInGroup (initial.take i).toFinset q.1) q.2
      let near := (Finset.univ : Finset R).filter (fun w => w.val ∈ slots q.1)
      (if q.2 ∈ slots q.1 then 2 else costNat i + 2 * (near.card : ℝ) / (Fintype.card R : ℝ)) ≤ boundNat i := by
    rw [show boundNat i = b ⟨i, hi⟩ from dif_pos hi, show costNat i = cost ⟨i, hi⟩ from dif_pos hi]
    change _ ≤ if initial[i].2 ∈ slots initial[i].1 then 2 else
      cost ⟨i, hi⟩ + 2 * outsidePartnerRatio slots initial ⟨i, hi⟩
    by_cases hNear : initial[i].2 ∈ slots initial[i].1
    · simp only [if_pos hNear, le_refl]
    · rw [if_neg hNear, if_neg hNear]
      have hUnseen := neighborhood_unseen_at_outside slots touched (⟨i, hi⟩ : Fin initial.length) hNear
      change ∀ q : Sigma A, q.2 ∈ slots q.1 → q ∉ (initial.take i).toFinset at hUnseen
      have hRatio (q : Sigma A) (hv : q.2 ∉ slots q.1) :
          let R := RemainingSlots (priorInGroup (initial.take i).toFinset q.1) q.2
          let near := (Finset.univ : Finset R).filter (fun w => w.val ∈ slots q.1)
          2 * (near.card : ℝ) / (Fintype.card R : ℝ) =
            2 * (((slots q.1).toFinset.card : ℝ) /
              (((slots q.1).toFinset.card : ℝ) + (pendingOutside slots (initial.take i).toFinset q).card)) := by
        obtain ⟨j, v⟩ := q
        obtain ⟨hNum, hDen⟩ := remainingSlots_cards_of_neighborhood_unseen slots (initial.take i).toFinset j v hv
          (fun w hw => hUnseen ⟨j, w⟩ hw)
        dsimp only at hNum hDen ⊢
        rw [hNum, hDen, Nat.cast_add, mul_div_assoc]
      exact le_of_eq (congrArg (cost ⟨i, hi⟩ + ·) (hRatio initial[i] hNear))
  refine (hTail hCostNat hOutsideCost hBounds threshold hThreshold).trans ?_
  have hVariance : 0 < (∑ i ∈ Finset.range initial.length, boundNat i ^ 2) + 16 * (requests.length : ℝ) := by
    have hPos : 0 < (requests.length : ℝ) := by exact_mod_cast hReqPos
    positivity
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  apply neg_le_neg
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- The graph hypotheses giving the degree-scale lower-tail estimate.
Only blocking slots outside the neighborhood need adjacency to the pair. -/
theorem finiteAverage_repeatedColorsInSample_low_le_of_graph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w)
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (neighbors : Finset (Sigma A))
    (d : ℕ) (hd : 0 < d) (degree : ∀ v, G.degree v ≤ d)
    (classSize : ∀ v ∈ neighbors, (vertices v).card ≤ 2)
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (full : ∀ j (g : A j ↪ C j), Function.Surjective g)
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (neighborCount : neighbors.card ≤ d) (requestCount : (∑ j, (slots j).length) ≤ d)
    (blockedAdjacent : ∀ p ∈ pairs, ∀ j w, w ∉ slots j → w ∈ blocked p j →
      (∃ u ∈ vertices ⟨j, w⟩, ∃ v ∈ vertices p.1, G.Adj u v) ∨
      (∃ u ∈ vertices ⟨j, w⟩, ∃ v ∈ vertices p.2, G.Adj u v))
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score := repeatedColorsInSample color pairs blocked common slots
    (open Classical in finiteAverage (fun x => if threshold ≤ finiteAverage score - score x then (1 : ℝ) else 0)) ≤
      Real.exp (-(threshold ^ 2) / (131144 * (d : ℝ))) := by
  let touched := adjacentClassesWithin G vertices neighbors
  refine finiteAverage_repeatedColorsInSample_low_le_degree color pairs blocked common slots neighbors touched d hd
    palette full hasPair different endpoints inNeighbors neighborCount requestCount ?_ ?_ ?_ threshold hThreshold
  · exact fun p q hq => (mem_adjacentClassesWithin.mp hq).1
  · exact sum_card_adjacentClassesWithin_le vertices classOf belongs Finset.univ neighbors d degree classSize neighborCount
  · intro j w hw p hp
    obtain ⟨hPair, _, _, hBlocked⟩ := mem_blockingPairs.mp hp
    obtain ⟨hLeft, hRight⟩ := inNeighbors p hPair
    rcases blockedAdjacent p hPair j w hw hBlocked with h | h
    · exact Or.inl (mem_adjacentClassesWithin.mpr ⟨hLeft, h⟩)
    · exact Or.inr (mem_adjacentClassesWithin.mpr ⟨hRight, h⟩)

end Tail

section Stationary

open MeasureTheory

variable {J : Type*} {A C : J → Type*} [Fintype J] [DecidableEq J] [∀ j, DecidableEq (C j)]
variable [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] [∀ j, Fintype (A j ↪ C j)]

/-- The joint recoloring of all groups preserves the uniform law of the
initial injections. Every statistic therefore has the same finite mean. -/
theorem finiteAverage_recolorGroups_preserves (slots : ∀ j, List (A j)) (stat : (∀ j, A j ↪ C j) → ℝ) :
    finiteAverage (fun p : ColoringSample (C := C) slots => stat (recolorGroups p.1 slots p.2)) = finiteAverage stat := by
  let pack : ColoringSample (C := C) slots ≃ (∀ j, (A j ↪ C j) × (Fin (slots j).length → C j)) :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun q => (fun j => (q j).1, fun j => (q j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := pack.trans (Equiv.piCongrRight (fun j => forceColorSequencePerm (slots j))) |>.trans pack.symm
  have hFst (p : ColoringSample (C := C) slots) : (e p).1 = recolorGroups p.1 slots p.2 := by
    funext j
    exact forceColorSequencePerm_fst (slots j) (p.1 j) (p.2 j)
  have h := finiteAverage_comp_equiv (fun p : ColoringSample (C := C) slots => stat p.1) e
  calc
    _ = finiteAverage (fun p : ColoringSample (C := C) slots => stat p.1) := by simpa only [hFst] using h
    _ = _ := by
      rw [finiteAverage_prod]
      simp only [finiteAverage_const]

theorem finiteAverage_recolorGroups_eq_integral [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    (slots : ∀ j, List (A j)) (stat : (∀ j, A j ↪ C j) → ℝ) :
    finiteAverage (fun p : ColoringSample (C := C) slots => stat (recolorGroups p.1 slots p.2)) =
      ∫ f, stat f ∂(uniformGroups A C) := by
  rw [finiteAverage_recolorGroups_preserves, uniformGroups_eq_uniformOfFintype]
  exact (integral_uniformOfFintype_eq_average stat).symm

/-- The mean in the tail estimate is the mean in the independent-group
expectation calculation. -/
theorem finiteAverage_repeatedColorsInSample_eq_integral [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    {P : Type*} [DecidableEq P] (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) :
    finiteAverage (repeatedColorsInSample color pairs blocked common slots) =
      ∫ f, ((cleanRepeatedColors color pairs blocked common f).card : ℝ) ∂(uniformGroups A C) :=
  finiteAverage_recolorGroups_eq_integral slots (fun f => ((cleanRepeatedColors color pairs blocked common f).card : ℝ))

/-- Events in the joint recolored sample have exactly their original
independent-group probabilities. -/
theorem finiteAverage_recolorGroups_indicator_eq_measureReal [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    (slots : ∀ j, List (A j)) (event : Set (∀ j, A j ↪ C j)) :
    (open Classical in finiteAverage (fun p : ColoringSample (C := C) slots =>
      if recolorGroups p.1 slots p.2 ∈ event then (1 : ℝ) else 0)) = (uniformGroups A C).real event := by
  classical
  have h := finiteAverage_recolorGroups_eq_integral slots (event.indicator (1 : (∀ j, A j ↪ C j) → ℝ))
  rw [integral_indicator_one (Set.to_countable event).measurableSet] at h
  simpa only [Set.indicator_apply, Pi.one_apply] using h

end Stationary

section OriginalLaw

open MeasureTheory

variable {J : Type*} {A C : J → Type*} {P : Type*} [Fintype J] [DecidableEq J] [DecidableEq P]
variable [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
variable [∀ j, Nonempty (C j)] [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

/-- The count of distinct clean repeated colors in the original initial
coloring has the degree-scale lower-tail bound. -/
theorem measureReal_cleanRepeatedColors_low_le_of_graph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (vertices : Sigma A → Finset V) (classOf : V → Sigma A)
    (belongs : ∀ w v, v ∈ vertices w → classOf v = w)
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k)) (common : (Sigma A × Sigma A) → Finset P)
    (slots : ∀ j, List (A j)) (neighbors : Finset (Sigma A))
    (d : ℕ) (hd : 0 < d) (degree : ∀ v, G.degree v ≤ d)
    (classSize : ∀ v ∈ neighbors, (vertices v).card ≤ 2)
    (palette : ∀ j, (d : ℝ) / 2 ≤ (Fintype.card (C j) : ℝ))
    (full : ∀ j (g : A j ↪ C j), Function.Surjective g)
    (hasPair : pairs.Nonempty) (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (endpoints : ∀ p ∈ pairs, p.1.2 ∈ slots p.1.1 ∧ p.2.2 ∈ slots p.2.1)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (neighborCount : neighbors.card ≤ d) (requestCount : (∑ j, (slots j).length) ≤ d)
    (blockedAdjacent : ∀ p ∈ pairs, ∀ j w, w ∉ slots j → w ∈ blocked p j →
      (∃ u ∈ vertices ⟨j, w⟩, ∃ v ∈ vertices p.1, G.Adj u v) ∨
      (∃ u ∈ vertices ⟨j, w⟩, ∃ v ∈ vertices p.2, G.Adj u v))
    (threshold : ℝ) (hThreshold : 0 ≤ threshold) :
    let score (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
    (uniformGroups A C).real {f | threshold ≤ (∫ x, score x ∂(uniformGroups A C)) - score f} ≤
      Real.exp (-(threshold ^ 2) / (131144 * (d : ℝ))) := by
  let score (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
  let event := {f | threshold ≤ (∫ x, score x ∂(uniformGroups A C)) - score f}
  change (uniformGroups A C).real event ≤ _
  rw [← finiteAverage_recolorGroups_indicator_eq_measureReal slots event]
  have h := finiteAverage_repeatedColorsInSample_low_le_of_graph G vertices classOf belongs color pairs blocked common
    slots neighbors d hd degree classSize palette full hasPair different endpoints inNeighbors neighborCount requestCount
    blockedAdjacent threshold hThreshold
  dsimp only at h
  rw [finiteAverage_repeatedColorsInSample_eq_integral color pairs blocked common slots] at h
  exact h

end OriginalLaw

end MolloyReed.RandomClassColors
