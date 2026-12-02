import DenseRoundTrackedConcentration
import DenseRoundPotentialSensitivity

/-! A fixed list of external conflict pairs can be tested against a
single round's retained assignments. The tracked objects are vertices,
so a two-vertex class can contribute one or two conflicts. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory

variable {A C E V D : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

noncomputable def roundListHitCount (arcs : Finset E) (source : E → A) (target : E → V)
    (label : E → C) (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (marked : Finset (D × U)) (slot : D → W) (out : RoundOutcome W U) : ℝ :=
  open Classical in
  ((marked.filter fun q => out.1 (slot q.1) = q.2 ∧
    slot q.1 ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out).card : ℝ)

open Classical in
/-- One retained class–color assignment can hit at most one marked
color at each vertex, so the pair statistic also counts vertices. -/
theorem roundListHitCount_eq_card_vertices [Fintype D]
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (marked : Finset (D × U)) (slot : D → W) (out : RoundOutcome W U) :
    roundListHitCount arcs source target label priorRejects threshold forbidden marked slot out =
      (((Finset.univ : Finset D).filter fun v => (v, out.1 (slot v)) ∈ marked ∧
        slot v ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out).card : ℝ) := by
  classical
  let kept := roundKeptSlots arcs source target label priorRejects threshold forbidden out
  let embed : D ↪ (D × U) := ⟨fun v => (v, out.1 (slot v)), fun _ _ h => congrArg Prod.fst h⟩
  have hMap :
      ((Finset.univ : Finset D).filter fun v => embed v ∈ marked ∧ slot v ∈ kept).map embed =
        marked.filter (fun q => out.1 (slot q.1) = q.2 ∧ slot q.1 ∈ kept) := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨hv, hKept⟩, rfl⟩
      exact ⟨hv, rfl, hKept⟩
    · rintro ⟨hq, hColor, hKept⟩
      have hEq : embed q.1 = q := Prod.ext rfl hColor
      exact ⟨q.1, ⟨hEq.symm ▸ hq, hKept⟩, hEq⟩
  have hCard := congrArg Finset.card hMap
  rw [Finset.card_map] at hCard
  unfold roundListHitCount
  exact_mod_cast hCard.symm

/-- Each tracked vertex–color pair contributes its exact retention
probability when allowed, and zero when forbidden. -/
theorem integral_roundListHitCount_eq (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card)
    (marked : Finset (D × U)) (slot : D → W) :
    (∫ out, roundListHitCount arcs source target label priorRejects threshold forbidden marked slot out
      ∂roundLaw reference p) =
      ((marked.filter fun q => q.2.val ∉ forbidden (slot q.1).val).card : ℝ) *
        ((199 / 200 : ℝ) / U.card) := by
  classical
  let μ := roundLaw reference p
  let event (q : D × U) : Set (RoundOutcome W U) := {out | out.1 (slot q.1) = q.2 ∧
    slot q.1 ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out}
  unfold roundListHitCount
  rw [integral_card_filter_eq_sum_measureReal]
  have hEvent (q : D × U) : μ.real (event q) =
      if q.2.val ∉ forbidden (slot q.1).val then (199 / 200 : ℝ) / U.card else 0 := by
    by_cases h : q.2.val ∉ forbidden (slot q.1).val
    · rw [if_pos h]
      exact keptPair (slot q.1) q.2 h
    · rw [if_neg h]
      have hEmpty : event q = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro out ho
        obtain ⟨hColor, hKept⟩ := ho
        have hAllowed := (mem_roundKeptSlots arcs source target label priorRejects threshold
          forbidden out (slot q.1)).mp hKept
        exact h (hColor ▸ hAllowed.2.1)
      rw [hEmpty, measureReal_empty]
  change (∑ q ∈ marked, μ.real (event q)) = _
  simp_rw [hEvent]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

theorem integral_roundListHitCount_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card)
    (marked : Finset (D × U)) (slot : D → W) :
    (∫ out, roundListHitCount arcs source target label priorRejects threshold forbidden marked slot out
      ∂roundLaw reference p) ≤
      (marked.card : ℝ) * ((199 / 200 : ℝ) / U.card) := by
  rw [integral_roundListHitCount_eq reference p arcs source target label
    priorRejects threshold forbidden keptPair]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)

/-- Collapse the marked vertices to their distinct class and color pairs. -/
def roundListPairs (marked : Finset (D × U)) (slot : D → W) : Finset (W × U) :=
  marked.image fun q => (slot q.1, q.2)

theorem card_roundListPairs_le (marked : Finset (D × U)) (slot : D → W) :
    (roundListPairs marked slot).card ≤ marked.card := by
  unfold roundListPairs
  exact Finset.card_image_le

/-- The marked pairs still active after deleting the retained classes
and colors. A pair only survives when both of its endpoints survive. -/
def roundListSurvivors (marked : Finset (D × U)) (slot : D → W) (f : W ≃ U) (kept : Finset W) :
    Finset (D × U) :=
  survivingArcs marked (fun q => (slot q.1).val) (fun q => q.2.val) f kept

theorem mem_roundListSurvivors (marked : Finset (D × U)) (slot : D → W)
    (f : W ≃ U) (kept : Finset W) (q : D × U) :
    q ∈ roundListSurvivors marked slot f kept ↔
      q ∈ marked ∧ (slot q.1).val ∈ W \ usedSlots kept ∧ q.2.val ∈ U \ usedColors f kept := by
  simp only [roundListSurvivors, survivingArcs, Finset.mem_filter, Finset.mem_sdiff,
    Subtype.property, true_and]

/-- With the same balanced padding as the internal reject analysis,
every marked vertex–color pair survives with probability at most 1/70. -/
theorem integral_card_roundListSurvivors_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (hDensity : ∀ (w : W) (c : U),
      (1000 ≤ U.card ∧ 20 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card ∧
        20 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card) ∨
      (10000 ≤ U.card ∧ 16 * (roundForbiddenColors (U := U) forbidden w).card ≤ U.card ∧
        16 * (roundForbiddenSlots (W := W) forbidden c).card ≤ U.card))
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card)
    (marked : Finset (D × U)) (slot : D → W) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    (∫ out, ((roundListSurvivors marked slot out.1 (kept out)).card : ℝ) ∂roundLaw reference p) ≤
      (marked.card : ℝ) / 70 := by
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let μ := roundLaw reference p
  let survives (out : RoundOutcome W U) (q : D × U) :=
    (slot q.1).val ∈ W \ usedSlots (kept out) ∧ q.2.val ∈ U \ usedColors out.1 (kept out)
  have hFilter (out : RoundOutcome W U) :
      roundListSurvivors marked slot out.1 (kept out) = marked.filter (survives out) := by
    ext q
    simp only [mem_roundListSurvivors, Finset.mem_filter, survives]
  dsimp only
  change (∫ out, ((roundListSurvivors marked slot out.1 (kept out)).card : ℝ) ∂μ) ≤ _
  simp_rw [hFilter]
  rw [integral_card_filter_eq_sum_measureReal]
  calc
    _ ≤ ∑ _ ∈ marked, (1 / 70 : ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      exact measureReal_round_pair_survives_le_one_div_seventy reference p forbidden arcs source target
        label priorRejects threshold (slot q.1) q.2 (hDensity (slot q.1) q.2) keptPair
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]

open Classical in
/-- A bound for sparse marked lists. Two temporary vertices can share a
matched slot, so at least half as many distinct proposed pairs must hit. -/
theorem measureReal_roundListHitCount_ge_twice_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (marked : Finset (D × U)) (slot : D → W) (k : ℕ)
    (hFiber : ∀ w : W, ∀ c : U, (marked.filter fun q => slot q.1 = w ∧ q.2 = c).card ≤ 2) :
    let pairs := roundListPairs marked slot
    let score := roundListHitCount arcs source target label priorRejects threshold forbidden marked slot
    (roundLaw reference p).real {out | ((2 * k : ℕ) : ℝ) ≤ score out} ≤
      (pairs.card.choose k : ℝ) * (1 / (U.card.descFactorial k : ℝ)) := by
  let key (q : D × U) : W × U := (slot q.1, q.2)
  let pairs := roundListPairs marked slot
  classical
  let matched := matchingHits pairs
  let event : Set (W ≃ U) := {f | k ≤ (matched f).card}
  have hSub : {out | ((2 * k : ℕ) : ℝ) ≤ roundListHitCount arcs source target label
      priorRejects threshold forbidden marked slot out} ⊆ event ×ˢ Set.univ := by
    intro out hout
    let hit := marked.filter fun q => out.1 (slot q.1) = q.2 ∧
      slot q.1 ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out
    let fibers (wc : W × U) := marked.filter fun q => key q = wc
    have hCover : hit ⊆ (matched out.1).biUnion fibers := by
      intro q hq
      obtain ⟨hqMarked, hqColor, _⟩ := Finset.mem_filter.mp hq
      have hPair : key q ∈ pairs := by
        unfold pairs roundListPairs
        rw [Finset.mem_image]
        exact ⟨q, hqMarked, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨key q,
        (mem_matchingHits pairs out.1 (key q)).mpr ⟨hPair, hqColor⟩,
        Finset.mem_filter.mpr ⟨hqMarked, rfl⟩⟩
    have hCard : hit.card ≤ (matched out.1).card * 2 := by
      refine (Finset.card_le_card hCover).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
      rintro ⟨w, c⟩ _
      simpa only [fibers, key, Prod.mk.injEq] using hFiber w c
    change ((2 * k : ℕ) : ℝ) ≤ (hit.card : ℝ) at hout
    have hLower : 2 * k ≤ hit.card := by exact_mod_cast hout
    refine ⟨?_, Set.mem_univ _⟩
    change k ≤ (matched out.1).card
    omega
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  rw [roundLaw, measureReal_prod_prod, probReal_univ, mul_one]
  simpa only [event, matched, Fintype.card_coe, pairs] using
    measureReal_many_matching_hits_le reference pairs k

section Sensitivity

variable (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
variable (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
variable (marked : Finset (D × U)) (slot : D → W)

private def matchingPair (f : W ≃ U) : W ↪ (W × U) :=
  ⟨fun w => (w, f w), fun _ _ h => congrArg Prod.fst h⟩

private noncomputable def roundKeptPairs (out : RoundOutcome W U) : Finset (W × U) :=
  (roundKeptSlots arcs source target label priorRejects threshold forbidden out).map (matchingPair out.1)

private theorem roundListHitCount_eq_card_filter_keptPairs (out : RoundOutcome W U) :
    roundListHitCount arcs source target label priorRejects threshold forbidden marked slot out =
      ((marked.filter fun q => (slot q.1, q.2) ∈
        roundKeptPairs arcs source target label priorRejects threshold forbidden out).card : ℝ) := by
  classical
  unfold roundListHitCount
  congr 2
  ext q
  simp only [roundKeptPairs, Finset.mem_filter, Finset.mem_map]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨hColor, hKept⟩
    exact ⟨slot q.1, hKept, congrArg (Prod.mk (slot q.1)) hColor⟩
  · rintro ⟨w, hw, hEq⟩
    have hSlot : w = slot q.1 := congrArg Prod.fst hEq
    subst w
    exact ⟨congrArg Prod.snd hEq, hw⟩

private theorem abs_roundListHitCount_sub_le (first second : RoundOutcome W U) (cost : ℕ)
    (hFiber : ∀ w : W, ∀ c : U, (marked.filter fun q => slot q.1 = w ∧ q.2 = c).card ≤ 2)
    (hFirst : (roundKeptPairs arcs source target label priorRejects threshold forbidden first \
      roundKeptPairs arcs source target label priorRejects threshold forbidden second).card ≤ cost)
    (hSecond : (roundKeptPairs arcs source target label priorRejects threshold forbidden second \
      roundKeptPairs arcs source target label priorRejects threshold forbidden first).card ≤ cost) :
    |roundListHitCount arcs source target label priorRejects threshold forbidden marked slot first -
      roundListHitCount arcs source target label priorRejects threshold forbidden marked slot second| ≤
        (cost * 2 : ℕ) := by
  classical
  let key (q : D × U) : W × U := (slot q.1, q.2)
  have hCap (wc : W × U) : (marked.filter fun q => key q = wc).card ≤ 2 := by
    obtain ⟨w, c⟩ := wc
    simpa only [key, Prod.mk.injEq] using hFiber w c
  rw [roundListHitCount_eq_card_filter_keptPairs, roundListHitCount_eq_card_filter_keptPairs]
  apply abs_cast_card_sub_le_of_card_sdiff_le
  · exact (card_filter_mem_sdiff_le marked key _ _ 2 hCap).trans (Nat.mul_le_mul_right 2 hFirst)
  · exact (card_filter_mem_sdiff_le marked key _ _ 2 hCap).trans (Nat.mul_le_mul_right 2 hSecond)

private theorem abs_roundListHitCount_sub_swap_le (f : W ≃ U) (a b : W) (bits : W × U → Bool)
    (hFiber : ∀ w : W, ∀ c : U, (marked.filter fun q => slot q.1 = w ∧ q.2 = c).card ≤ 2)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    |roundListHitCount arcs source target label priorRejects threshold forbidden marked slot (f, bits) -
      roundListHitCount arcs source target label priorRejects threshold forbidden marked slot
        ((Equiv.swap a b).trans f, bits)| ≤ ((4 + 4 * (threshold - 1)) * 2 : ℕ) := by
  classical
  let changed : Finset W := {a, b}
  let swapped := (Equiv.swap a b).trans f
  have hSize : changed.card ≤ 2 := (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have hSame (w : W) (hw : w ∉ changed) : f w = swapped w := by
    have hNe : w ≠ a ∧ w ≠ b := by simpa [changed] using hw
    change f w = f (Equiv.swap a b w)
    rw [Equiv.swap_apply_of_ne_of_ne hNe.1 hNe.2]
  let pairs := roundKeptPairs (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  have hLost (g₁ g₂ : W ≃ U) (same : ∀ w ∉ changed, g₁ w = g₂ w) :
      (pairs (g₁, bits) \ pairs (g₂, bits)).card ≤ 4 + 4 * (threshold - 1) := by
    have hKept := card_lost_keptSlots_le g₁ g₂ arcs source target label priorRejects threshold forbidden
      (fun w => bits (w, g₁ w) = true) (fun w => bits (w, g₂ w) = true)
      changed 2 hPairs same (fun w hw _ => by rwa [← same w hw])
    change (roundKeptSlots arcs source target label priorRejects threshold forbidden (g₁, bits) \
      roundKeptSlots arcs source target label priorRejects threshold forbidden (g₂, bits)).card ≤ _ at hKept
    refine (card_map_sdiff_le_of_eq_outside (matchingPair g₁) (matchingPair g₂) _ _ changed
      (fun w hw => congrArg (Prod.mk w) (same w hw))).trans ?_
    have hProduct := Nat.mul_le_mul_right (threshold - 1) (Nat.mul_le_mul_right 2 hSize)
    omega
  exact abs_roundListHitCount_sub_le arcs source target label priorRejects threshold forbidden marked slot
    (f, bits) (swapped, bits) _ hFiber (hLost f swapped hSame)
    (hLost swapped f fun w hw => (hSame w hw).symm)

private theorem abs_roundListHitCount_sub_coin_le (f : W ≃ U) (w : W) (first second : W × U → Bool)
    (hFiber : ∀ w : W, ∀ c : U, (marked.filter fun q => slot q.1 = w ∧ q.2 = c).card ≤ 2)
    (hAgree : ∀ z : W, z ≠ w → first (z, f z) = second (z, f z)) :
    |roundListHitCount arcs source target label priorRejects threshold forbidden marked slot (f, first) -
      roundListHitCount arcs source target label priorRejects threshold forbidden marked slot (f, second)| ≤ 2 := by
  classical
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let pairs := roundKeptPairs (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  have hKept (z : W) (hz : z ≠ w) : z ∈ kept (f, first) ↔ z ∈ kept (f, second) := by
    simp only [kept, mem_roundKeptSlots, hAgree z hz]
  have hOne (x y : W × U → Bool)
      (h : ∀ z : W, z ≠ w → z ∈ kept (f, x) → z ∈ kept (f, y)) :
      (pairs (f, x) \ pairs (f, y)).card ≤ 1 := by
    change ((kept (f, x)).map (matchingPair f) \ (kept (f, y)).map (matchingPair f)).card ≤ _
    rw [← Finset.map_sdiff, Finset.card_map]
    have hSub : kept (f, x) \ kept (f, y) ⊆ {w} := by
      intro z hz
      obtain ⟨hFirst, hSecond⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_singleton.mpr (Classical.byContradiction fun hn => hSecond (h z hn hFirst))
    simpa only [Finset.card_singleton] using Finset.card_le_card hSub
  simpa only [Nat.one_mul, Nat.cast_ofNat] using
    abs_roundListHitCount_sub_le arcs source target label priorRejects threshold forbidden marked slot
      (f, first) (f, second) 1 hFiber
      (hOne first second fun z hz => (hKept z hz).mp) (hOne second first fun z hz => (hKept z hz).mpr)

end Sensitivity

/-- A one-round upper tail for external conflicts among any selected
vertices, conditional on their fixed external color lists. -/
theorem measureReal_roundListHitCount_ge_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card)
    (marked : Finset (D × U)) (slot : D → W)
    (hFiber : ∀ w : W, ∀ c : U, (marked.filter fun q => slot q.1 = w ∧ q.2 = c).card ≤ 2)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let score := roundListHitCount arcs source target label priorRejects threshold forbidden marked slot
    let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 : ℕ)
    (roundLaw reference p).real
      {out | (marked.card : ℝ) * ((199 / 200 : ℝ) / U.card) + (x + y) ≤ score out} ≤
      Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * matchingCost ^ 2)) +
        Real.exp (-(y ^ 2) / (2 * (W.card : ℝ))) := by
  let μ := roundLaw reference p
  let score := roundListHitCount arcs source target label priorRejects threshold forbidden marked slot
  let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 : ℕ)
  let coinBound := Real.exp (-(y ^ 2) / (2 * (W.card : ℝ)))
  let base := (marked.card : ℝ) * ((199 / 200 : ℝ) / U.card)
  have hMean : (∫ out, score out ∂μ) ≤ base :=
    integral_roundListHitCount_le reference p arcs source target label priorRejects threshold forbidden
      keptPair marked slot
  have hSwap (f : W ≃ U) (a b : W) (bits : W × U → Bool) :
      |score (f, bits) - score ((Equiv.swap a b).trans f, bits)| ≤ matchingCost :=
    abs_roundListHitCount_sub_swap_le arcs source target label priorRejects threshold forbidden marked slot
      f a b bits hFiber hPairs
  have hCoinTail (f : W ≃ U) :
      (roundCoinLaw p).real {bits | y ≤ score (f, bits) - (∫ other, score (f, other) ∂roundCoinLaw p)} ≤
        coinBound := by
    have hDepends (first second : W × U → Bool)
        (h : ∀ w : W, first (w, f w) = second (w, f w)) :
        score (f, first) = score (f, second) := by
      have hKept := roundKeptSlots_eq_of_selectedCoins_eq arcs source target label priorRejects threshold
        forbidden f first second h
      dsimp only [score]
      rw [roundListHitCount_eq_card_filter_keptPairs, roundListHitCount_eq_card_filter_keptPairs]
      have hPairsEq : roundKeptPairs arcs source target label priorRejects threshold forbidden (f, first) =
          roundKeptPairs arcs source target label priorRejects threshold forbidden (f, second) :=
        congrArg (fun kept : Finset W => kept.map (matchingPair f)) hKept
      congr 2
      ext q
      simp only [Finset.mem_filter, hPairsEq]
    have hMGF := hasSubgaussianMGF_roundCoin_score p f (fun bits => score (f, bits)) 2 hDepends
      (fun w first second h => abs_roundListHitCount_sub_coin_le arcs source target label priorRejects
        threshold forbidden marked slot f w first second hFiber h)
    have hTail := hMGF.measure_ge_le hy
    simpa only [coinBound, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      NNReal.coe_natCast, div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one] using hTail
  dsimp only
  refine (measureReal_mono (s₂ := {out | x + y ≤ score out - (∫ o, score o ∂μ)})
    ?_ (measure_ne_top μ _)).trans
      (measureReal_round_score_above_mean_le reference p score matchingCost x y coinBound hx hSwap hCoinTail)
  intro out h
  change base + (x + y) ≤ score out at h
  change x + y ≤ score out - _
  linarith

end MolloyReed.DenseColoring
