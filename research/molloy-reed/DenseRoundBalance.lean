import DenseRoundRetention

/-! Equalize the forbidden rows and columns by adding pairs to the
forbidden relation. A maximal completion can be augmented by a switch. -/

namespace MolloyReed.DenseColoring

open Finset

section Bipartite

variable {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]

private def degreeAt {D I : Type*} [DecidableEq I] (endpoint : D → I) (edges : Finset D) (i : I) : ℕ :=
  (edges.filter fun e => endpoint e = i).card

private theorem degreeAt_insert {D I : Type*} [DecidableEq D] [DecidableEq I]
    (endpoint : D → I) {edges : Finset D} {e : D} (he : e ∉ edges) (i : I) :
    degreeAt endpoint (insert e edges) i = degreeAt endpoint edges i + if endpoint e = i then 1 else 0 := by
  rw [degreeAt, filter_insert]
  by_cases h : endpoint e = i
  · rw [if_pos h, if_pos h, card_insert_of_notMem (fun hf => he (mem_filter.mp hf).1)]
    rfl
  · simp only [h, if_false, Nat.add_zero, degreeAt]

private theorem degreeAt_sdiff_add {D I : Type*} [DecidableEq D] [DecidableEq I]
    (endpoint : D → I) {base edges : Finset D} (h : base ⊆ edges) (i : I) :
    degreeAt endpoint (edges \ base) i + degreeAt endpoint base i = degreeAt endpoint edges i := by
  have hSets : ((edges \ base).filter fun e => endpoint e = i) =
      (edges.filter fun e => endpoint e = i) \ (base.filter fun e => endpoint e = i) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  simp only [degreeAt, hSets]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

private theorem degreeAt_erase_add {D I : Type*} [DecidableEq D] [DecidableEq I]
    (endpoint : D → I) {edges : Finset D} {e : D} (he : e ∈ edges) (i : I) :
    degreeAt endpoint edges i = degreeAt endpoint (edges.erase e) i +
      if endpoint e = i then 1 else 0 := by
  have h := degreeAt_insert endpoint (notMem_erase e edges) i
  rw [insert_erase he] at h
  exact h

private theorem card_eq_sum_degreeAt {D I : Type*} [Fintype I] [DecidableEq I]
    (endpoint : D → I) (edges : Finset D) :
    edges.card = ∑ i, degreeAt endpoint edges i :=
  card_eq_sum_card_fiberwise fun _ _ => mem_univ _

/-- A bipartite graph of maximum degree at most `t` on two parts of size
`n ≥ 9t` extends to a `2t`-regular bipartite graph on the same parts. -/
theorem exists_regular_bipartite_superset (base : Finset (A × C)) (t : ℕ)
    (hParts : Fintype.card A = Fintype.card C) (hSize : 9 * t ≤ Fintype.card A)
    (hRows : ∀ a, (base.filter fun e => e.1 = a).card ≤ t)
    (hCols : ∀ b, (base.filter fun e => e.2 = b).card ≤ t) :
    ∃ edges : Finset (A × C), base ⊆ edges ∧
      (∀ a, (edges.filter fun e => e.1 = a).card = 2 * t) ∧
      (∀ b, (edges.filter fun e => e.2 = b).card = 2 * t) := by
  classical
  by_cases ht : t = 0
  · subst t
    exact ⟨base, Subset.rfl, fun a => by simpa using hRows a, fun b => by simpa using hCols b⟩
  let row := degreeAt (Prod.fst : A × C → A)
  let col := degreeAt (Prod.snd : A × C → C)
  let admissible (edges : Finset (A × C)) : Prop :=
    base ⊆ edges ∧ (∀ a, row edges a ≤ 2 * t) ∧ (∀ b, col edges b ≤ 2 * t)
  let candidates := (univ : Finset (A × C)).powerset.filter admissible
  have hCandidates (E : Finset (A × C)) : E ∈ candidates ↔ admissible E := by
    simp only [candidates, mem_filter, mem_powerset, subset_univ, true_and]
  obtain ⟨filled, hFilled, hMax⟩ := exists_max_image candidates Finset.card
    ⟨base, (hCandidates base).mpr ⟨Subset.rfl, fun a => by
      have h := hRows a
      change row base a ≤ t at h
      omega, fun b => by
      have h := hCols b
      change col base b ≤ t at h
      omega⟩⟩
  obtain ⟨hBase, hRow, hCol⟩ := (hCandidates filled).mp hFilled
  have hAdj (a : A) (b : C) (ha : row filled a < 2 * t) (hb : col filled b < 2 * t) : (a, b) ∈ filled := by
    by_contra hMissing
    have hAdd : admissible (insert (a, b) filled) := by
      refine ⟨hBase.trans (subset_insert _ _), ?_, ?_⟩
      · intro u
        change degreeAt Prod.fst (insert (a, b) filled) u ≤ _
        rw [degreeAt_insert _ hMissing]
        by_cases he : a = u
        · subst u
          change row filled a + (if a = a then 1 else 0) ≤ _
          rw [if_pos rfl]
          omega
        · simpa only [he, if_false, add_zero] using hRow u
      · intro v
        change degreeAt Prod.snd (insert (a, b) filled) v ≤ _
        rw [degreeAt_insert _ hMissing]
        by_cases he : b = v
        · subst v
          change col filled b + (if b = b then 1 else 0) ≤ _
          rw [if_pos rfl]
          omega
        · simpa only [he, if_false, add_zero] using hCol v
    have h := hMax _ ((hCandidates _).mpr hAdd)
    rw [card_insert_of_notMem hMissing] at h
    omega
  have hNoPair (a : A) (b : C) (ha : row filled a < 2 * t) (hb : col filled b < 2 * t) : False := by
    let westNeighbors := (filled.filter fun e => e.2 = b).image Prod.fst
    let eastNeighbors := (filled.filter fun e => e.1 = a).image Prod.snd
    let west := univ \ westNeighbors
    let added := filled \ base
    let addedWest := added.filter fun e => e.1 ∈ west
    have hWest (u : A) : u ∈ west ↔ (u, b) ∉ filled := by
      simp only [west, westNeighbors, mem_sdiff, mem_univ, true_and, mem_image, mem_filter]
      constructor
      · exact fun h hu => h ⟨(u, b), ⟨hu, rfl⟩, rfl⟩
      · rintro h ⟨⟨x, y⟩, ⟨hxy, rfl⟩, rfl⟩
        exact h hxy
    have hEast (v : C) : v ∈ eastNeighbors ↔ (a, v) ∈ filled := by
      simp only [eastNeighbors, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨hxy, rfl⟩, rfl⟩
        exact hxy
      · exact fun hv => ⟨(a, v), ⟨hv, rfl⟩, rfl⟩
    have hWestNeighbors : westNeighbors.card ≤ 2 * t :=
      card_image_le.trans (hCol b)
    have hEastNeighbors : eastNeighbors.card ≤ 2 * t :=
      card_image_le.trans (hRow a)
    have hWestSize : 4 * t < west.card := by
      have h := card_sdiff_add_card_eq_card (subset_univ westNeighbors)
      change west.card + westNeighbors.card = _ at h
      rw [card_univ] at h
      omega
    have hWestRows (u : A) (hu : u ∈ west) : t ≤ row added u := by
      have hSaturated : row filled u = 2 * t := by
        refine (hRow u).antisymm ?_
        exact Nat.le_of_not_gt (fun h => (hWest u).mp hu (hAdj u b h hb))
      have hDecomp : row added u + row base u = row filled u := degreeAt_sdiff_add Prod.fst hBase u
      have hOld : row base u ≤ t := hRows u
      omega
    have hLower : west.card * t ≤ addedWest.card := by
      calc
        west.card * t = ∑ _u ∈ west, t := (sum_const_nat fun _ _ => rfl).symm
        _ ≤ ∑ u ∈ west, row added u := sum_le_sum hWestRows
        _ = addedWest.card := sum_card_fiberwise_eq_card_filter added west Prod.fst
    have hSwitch : ∃ e ∈ addedWest, e.2 ∉ eastNeighbors := by
      by_contra! hAll
      have hSub : addedWest ⊆ filled.filter fun e => e.2 ∈ eastNeighbors := by
        intro e he
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1, hAll e he⟩
      have hUpper : addedWest.card ≤ (2 * t) * (2 * t) := by
        calc
          _ ≤ (filled.filter fun e => e.2 ∈ eastNeighbors).card := card_le_card hSub
          _ = ∑ v ∈ eastNeighbors, col filled v := (sum_card_fiberwise_eq_card_filter filled eastNeighbors Prod.snd).symm
          _ ≤ ∑ _v ∈ eastNeighbors, 2 * t := sum_le_sum fun v _ => hCol v
          _ = eastNeighbors.card * (2 * t) := sum_const_nat fun _ _ => rfl
          _ ≤ (2 * t) * (2 * t) := Nat.mul_le_mul_right _ hEastNeighbors
      have hTooMany : (2 * t) * (2 * t) < west.card * t := by
        calc
          _ = (4 * t) * t := by ring
          _ < _ := Nat.mul_lt_mul_of_pos_right hWestSize (Nat.pos_of_ne_zero ht)
      exact (hLower.trans hUpper).not_gt hTooMany
    obtain ⟨⟨u, v⟩, he, hv⟩ := hSwitch
    obtain ⟨heAdded, hu⟩ := mem_filter.mp he
    obtain ⟨heFilled, heNotBase⟩ := mem_sdiff.mp heAdded
    have hTop : (a, v) ∉ filled := fun h => hv ((hEast v).mpr h)
    have hRight : (u, b) ∉ filled := (hWest u).mp hu
    have hNe : (a, v) ≠ (u, b) := by
      intro h
      have heq : v = b := congrArg Prod.snd h
      exact hRight (heq ▸ heFilled)
    let deleted := filled.erase (u, v)
    let inserted := insert (u, b) deleted
    let repaired := insert (a, v) inserted
    have hRight' : (u, b) ∉ deleted := fun h => hRight (erase_subset _ _ h)
    have hTop' : (a, v) ∉ inserted := by
      intro h
      exact (mem_insert.mp h).elim hNe (fun h' => hTop (erase_subset _ _ h'))
    have hRowRepair (i : A) : row repaired i = row filled i + if a = i then 1 else 0 := by
      change degreeAt Prod.fst (insert (a, v) (insert (u, b) deleted)) i =
        degreeAt Prod.fst filled i + if a = i then 1 else 0
      rw [degreeAt_insert _ hTop', degreeAt_insert _ hRight', degreeAt_erase_add Prod.fst heFilled i]
    have hColRepair (i : C) : col repaired i = col filled i + if b = i then 1 else 0 := by
      change degreeAt Prod.snd (insert (a, v) (insert (u, b) deleted)) i =
        degreeAt Prod.snd filled i + if b = i then 1 else 0
      rw [degreeAt_insert _ hTop', degreeAt_insert _ hRight', degreeAt_erase_add Prod.snd heFilled i]
      change degreeAt Prod.snd deleted i + (if b = i then 1 else 0) + (if v = i then 1 else 0) =
        degreeAt Prod.snd deleted i + (if v = i then 1 else 0) + (if b = i then 1 else 0)
      exact Nat.add_right_comm _ _ _
    have hAdm : admissible repaired := by
      refine ⟨?_, ?_, ?_⟩
      · intro e heBase
        have hMem : e ∈ deleted :=
          mem_erase.mpr ⟨fun h => heNotBase (h ▸ heBase), hBase heBase⟩
        exact mem_insert_of_mem (mem_insert_of_mem hMem)
      · intro i
        rw [hRowRepair]
        by_cases hi : a = i
        · subst i
          simp only [if_true]
          omega
        · simpa only [hi, if_false, add_zero] using hRow i
      · intro i
        rw [hColRepair]
        by_cases hi : b = i
        · subst i
          simp only [if_true]
          omega
        · simpa only [hi, if_false, add_zero] using hCol i
    have hNewCard : repaired.card = filled.card + 1 := by
      change (insert (a, v) inserted).card = _
      rw [card_insert_of_notMem hTop', show inserted = insert (u, b) deleted from rfl,
        card_insert_of_notMem hRight']
      exact congrArg (· + 1) (card_erase_add_one heFilled)
    have h := hMax repaired ((hCandidates repaired).mpr hAdm)
    omega
  have hRowTotal : filled.card = ∑ i, row filled i := card_eq_sum_degreeAt Prod.fst filled
  have hColTotal : filled.card = ∑ i, col filled i := card_eq_sum_degreeAt Prod.snd filled
  have hSameMax : (∑ _ : A, 2 * t) = ∑ _ : C, 2 * t := by
    simp only [sum_const, card_univ, nsmul_eq_mul, hParts]
  have hRowsFull (a : A) : row filled a = 2 * t := by
    by_contra hShort
    have ha : row filled a < 2 * t := (hRow a).lt_of_ne hShort
    have hAllCols (b : C) : col filled b = 2 * t :=
      (hCol b).antisymm (Nat.le_of_not_gt (hNoPair a b ha))
    have hCount : filled.card = ∑ _ : C, 2 * t := by simpa only [hAllCols] using hColTotal
    have hSmall : (∑ i, row filled i) < ∑ _ : A, 2 * t :=
      sum_lt_sum (fun i _ => hRow i) ⟨a, mem_univ _, ha⟩
    exact hSmall.not_ge (hRowTotal.symm.trans (hCount.trans hSameMax.symm)).ge
  have hColsFull (b : C) : col filled b = 2 * t := by
    by_contra hShort
    have hb : col filled b < 2 * t := (hCol b).lt_of_ne hShort
    have hCount : filled.card = ∑ _ : A, 2 * t := by simpa only [hRowsFull] using hRowTotal
    have hSmall : (∑ i, col filled i) < ∑ _ : C, 2 * t :=
      sum_lt_sum (fun i _ => hCol i) ⟨b, mem_univ _, hb⟩
    exact hSmall.not_ge (hColTotal.symm.trans (hCount.trans hSameMax)).ge
  exact ⟨filled, hBase, hRowsFull, hColsFull⟩

end Bipartite

section ForbiddenColors

variable {A C : Type*} [DecidableEq A] [DecidableEq C]
variable {W : Finset A} {U : Finset C}

def roundForbiddenColors (forbidden : A → Finset C) (w : W) : Finset U :=
  univ.filter fun c => c.val ∈ forbidden w.val

def roundForbiddenSlots (forbidden : A → Finset C) (c : U) : Finset W :=
  univ.filter fun w => c.val ∈ forbidden w.val

private theorem card_pairs_at_left {S T : Type*} [Fintype T] [DecidableEq S] [DecidableEq T]
    (edges : Finset (S × T)) (s : S) :
    (univ.filter fun c => (s, c) ∈ edges).card = (edges.filter fun e => e.1 = s).card := by
  refine card_nbij' (fun c => (s, c)) Prod.snd ?_ ?_ (fun _ _ => rfl) ?_
  · intro c hc
    exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hc)).2, rfl⟩)
  · rintro ⟨s', c⟩ hc
    obtain ⟨hEdge, he⟩ := mem_filter.mp (mem_coe.mp hc)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he ▸ hEdge⟩)
  · rintro ⟨s', c⟩ hc
    exact Prod.ext (mem_filter.mp (mem_coe.mp hc)).2.symm rfl

private theorem card_pairs_at_right {S T : Type*} [Fintype S] [DecidableEq S] [DecidableEq T]
    (edges : Finset (S × T)) (c : T) :
    (univ.filter fun s => (s, c) ∈ edges).card = (edges.filter fun e => e.2 = c).card := by
  refine card_nbij' (fun s => (s, c)) Prod.fst ?_ ?_ (fun _ _ => rfl) ?_
  · intro s hs
    exact mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hs)).2, rfl⟩)
  · rintro ⟨s, c'⟩ hs
    obtain ⟨hEdge, he⟩ := mem_filter.mp (mem_coe.mp hs)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, he ▸ hEdge⟩)
  · rintro ⟨s, c'⟩ hs
    exact Prod.ext rfl (mem_filter.mp (mem_coe.mp hs)).2.symm

/-- When all forbidden degrees are at most `t`, add exclusions so each
uncolored class and unused color has exactly `2t` forbidden partners.
The original forbidden sets are contained in the adjusted sets. -/
theorem exists_balanced_forbidden (reference : W ≃ U) (forbidden : A → Finset C) (t : ℕ)
    (hSize : 9 * t ≤ W.card)
    (hRows : ∀ w : W, (roundForbiddenColors (U := U) forbidden w).card ≤ t)
    (hCols : ∀ c : U, (roundForbiddenSlots (W := W) forbidden c).card ≤ t) :
    ∃ adjusted : A → Finset C, (∀ a, forbidden a ⊆ adjusted a) ∧
      (∀ w : W, (roundAllowedColors (U := U) adjusted w).card = U.card - 2 * t) ∧
      (∀ c : U, (roundAllowedSlots (W := W) adjusted c).card = W.card - 2 * t) := by
  classical
  let base : Finset (W × U) := univ.filter fun e => e.2.val ∈ forbidden e.1.val
  have hBase (w : W) (c : U) : (w, c) ∈ base ↔ c.val ∈ forbidden w.val := by simp [base]
  have hRowBase (w : W) : (base.filter fun p => p.1 = w).card ≤ t := by
    rw [← card_pairs_at_left]
    simpa only [hBase, roundForbiddenColors] using hRows w
  have hColBase (c : U) : (base.filter fun p => p.2 = c).card ≤ t := by
    rw [← card_pairs_at_right]
    simpa only [hBase, roundForbiddenSlots] using hCols c
  obtain ⟨edges, hSup, hRow, hCol⟩ := exists_regular_bipartite_superset base t
    (Fintype.card_congr reference) (by simpa only [Fintype.card_coe] using hSize) hRowBase hColBase
  let onRow (w : W) : Finset U := univ.filter fun c => (w, c) ∈ edges
  let extension (w : W) : Finset C := (onRow w).map (Function.Embedding.subtype (· ∈ U))
  let adjusted (a : A) : Finset C :=
    if h : a ∈ W then forbidden a ∪ extension ⟨a, h⟩ else forbidden a
  have hAdjust (w : W) (c : U) : c.val ∈ adjusted w.val ↔ (w, c) ∈ edges := by
    have hMap : c.val ∈ extension w ↔ (w, c) ∈ edges := by
      constructor
      · intro hc
        obtain ⟨r, hr, heq⟩ := mem_map.mp hc
        have heq' : r = c := Subtype.ext heq
        exact heq' ▸ (mem_filter.mp hr).2
      · intro hc
        exact mem_map.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩
    simp only [adjusted, dif_pos w.property, mem_union, hMap]
    exact ⟨fun h => h.elim (fun h' => hSup ((hBase w c).mpr h')) id, Or.inr⟩
  refine ⟨adjusted, ?_, ?_, ?_⟩
  · intro a c hc
    by_cases ha : a ∈ W
    · simp only [adjusted, dif_pos ha, mem_union]
      exact Or.inl hc
    · simpa only [adjusted, dif_neg ha] using hc
  · intro w
    have hRow' : (onRow w).card = 2 * t :=
      (card_pairs_at_left edges w).trans (hRow w)
    have hSum := card_filter_add_card_filter_not (s := (univ : Finset U)) (fun c => (w, c) ∈ edges)
    change (onRow w).card + (univ.filter fun c => (w, c) ∉ edges).card = _ at hSum
    rw [hRow', card_univ, Fintype.card_coe] at hSum
    simp only [roundAllowedColors, hAdjust]
    omega
  · intro c
    have hCol' : (univ.filter fun w => (w, c) ∈ edges).card = 2 * t :=
      (card_pairs_at_right edges c).trans (hCol c)
    have hSum := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun w => (w, c) ∈ edges)
    rw [hCol', card_univ, Fintype.card_coe] at hSum
    simp only [roundAllowedSlots, hAdjust]
    omega

end ForbiddenColors

end MolloyReed.DenseColoring
