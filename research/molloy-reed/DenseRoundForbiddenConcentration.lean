import DenseRoundConcentration
import DenseRoundNewForbidden

/-! Concentration for newly forbidden partners in a dense round. The arc
count at newly activated targets bounds the number of distinct partners. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

omit [DecidableEq V] in
theorem card_acceptedRejects_sdiff_le_of_support [DecidableEq E]
    (arcs : Finset E) (source : E → A) (label : E → C) (f g : W ≃ U)
    (firstKept secondKept affected : Finset W)
    (hMatch : ∀ w ∉ affected, f w = g w)
    (hKept : ∀ w ∉ affected, w ∈ firstKept → w ∈ secondKept)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    (acceptedRejects f arcs source label firstKept \
      acceptedRejects g arcs source label secondKept).card ≤ affected.card * 2 := by
  let cell (w : W) := arcs.filter fun e => source e = w.val ∧ label e = (f w).val
  have hCover : acceptedRejects f arcs source label firstKept \
      acceptedRejects g arcs source label secondKept ⊆ affected.biUnion cell := by
    intro e he
    obtain ⟨heFirst, heSecond⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heProposed, heUsed⟩ := Finset.mem_filter.mp heFirst
    obtain ⟨heArc, heColor⟩ := Finset.mem_filter.mp heProposed
    obtain ⟨w, hw, hSource⟩ := mem_usedSlots.mp heUsed
    change proposedColor f (source e) = some (label e) at heColor
    rw [← hSource, proposedColor, dif_pos w.property] at heColor
    have heLabel := (Option.some.inj heColor).symm
    have hwAffected : w ∈ affected := by
      by_contra hw'
      apply heSecond
      have heNow : proposedColor g (source e) = some (label e) := by
        rw [← hSource, proposedColor, dif_pos w.property, ← hMatch w hw', heLabel]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨heArc, heNow⟩, mem_usedSlots.mpr ⟨w, hKept w hw' hw, hSource⟩⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwAffected, Finset.mem_filter.mpr ⟨heArc, hSource.symm, heLabel⟩⟩
  exact (Finset.card_le_card hCover).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun w _ => hPairs w (f w))

omit [DecidableEq V] in
private theorem card_acceptedRejects_sdiff_le [DecidableEq E]
    (arcs : Finset E) (source : E → A) (label : E → C) (f g : W ≃ U)
    (firstKept secondKept changed : Finset W) (hSame : ∀ w ∉ changed, f w = g w)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    (acceptedRejects f arcs source label firstKept \
      acceptedRejects g arcs source label secondKept).card ≤ ((firstKept \ secondKept).card + changed.card) * 2 := by
  let affected := (firstKept \ secondKept) ∪ changed
  have hMatch (w : W) (hw : w ∉ affected) : f w = g w :=
    hSame w (fun h => hw (Finset.mem_union_right _ h))
  have hKept (w : W) (hw : w ∉ affected) (hs : w ∈ firstKept) : w ∈ secondKept := by
    by_contra h
    exact hw (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, h⟩))
  exact (card_acceptedRejects_sdiff_le_of_support arcs source label f g firstKept secondKept
    affected hMatch hKept hPairs).trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))

section FiberCounts

omit [DecidableEq A] [DecidableEq C] in
theorem card_image_sdiff_le [DecidableEq E] (target : E → V) (first second : Finset E) :
    (first.image target \ second.image target).card ≤ (first \ second).card := by
  have hCover : first.image target \ second.image target ⊆ (first \ second).image target := by
    intro v hv
    obtain ⟨hvFirst, hvSecond⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hvFirst
    exact Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr
      ⟨he, fun h => hvSecond (Finset.mem_image_of_mem _ h)⟩, rfl⟩
  exact (Finset.card_le_card hCover).trans Finset.card_image_le

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
theorem card_filter_mem_sdiff_le {J : Type*} [DecidableEq J] [DecidableEq E]
    (tracked : Finset E) (key : E → J) (first second : Finset J) (cap : ℕ)
    (hCap : ∀ v, (tracked.filter fun e => key e = v).card ≤ cap) :
    ((tracked.filter fun e => key e ∈ first) \ (tracked.filter fun e => key e ∈ second)).card ≤
      (first \ second).card * cap := by
  let fibers (v : J) := tracked.filter fun e => key e = v
  have hCover : (tracked.filter fun e => key e ∈ first) \ (tracked.filter fun e => key e ∈ second) ⊆
      (first \ second).biUnion fibers := by
    intro e he
    obtain ⟨hFirst, hSecond⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hMem, hKey⟩ := Finset.mem_filter.mp hFirst
    exact Finset.mem_biUnion.mpr ⟨key e, Finset.mem_sdiff.mpr
      ⟨hKey, fun h => hSecond (Finset.mem_filter.mpr ⟨hMem, h⟩)⟩,
      Finset.mem_filter.mpr ⟨hMem, rfl⟩⟩
  exact (Finset.card_le_card hCover).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun v _ => hCap v)

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
theorem abs_cast_card_sub_le_of_card_sdiff_le {D : Type*} [DecidableEq D]
    (first second : Finset D) (cost : ℕ)
    (hFirst : (first \ second).card ≤ cost) (hSecond : (second \ first).card ≤ cost) :
    |(first.card : ℝ) - second.card| ≤ (cost : ℝ) := by
  have h₁ : first.card ≤ cost + second.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hFirst _)
  have h₂ : second.card ≤ cost + first.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hSecond _)
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

omit [DecidableEq A] [DecidableEq C] in
theorem abs_card_filter_rejectTarget_sub_le [DecidableEq E]
    (tracked : Finset E) (target : E → V) (first second : Finset E) (cap changes : ℕ)
    (hCap : ∀ v, (tracked.filter fun e => target e = v).card ≤ cap)
    (hFirst : (first \ second).card ≤ changes) (hSecond : (second \ first).card ≤ changes) :
    |((tracked.filter fun e => target e ∈ first.image target).card : ℝ) -
      ((tracked.filter fun e => target e ∈ second.image target).card : ℝ)| ≤ (changes * cap : ℕ) := by
  apply abs_cast_card_sub_le_of_card_sdiff_le
  · exact (card_filter_mem_sdiff_le tracked target _ _ cap hCap).trans
      (Nat.mul_le_mul_right _ ((card_image_sdiff_le target first second).trans hFirst))
  · exact (card_filter_mem_sdiff_le tracked target _ _ cap hCap).trans
      (Nat.mul_le_mul_right _ ((card_image_sdiff_le target second first).trans hSecond))

end FiberCounts

section Round

variable [DecidableEq E]
variable (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
variable (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)

theorem abs_card_newForbiddenArcs_sub_swap_le (tracked : Finset E) (cap : ℕ)
    (hCap : ∀ v, (tracked.filter fun e => target e = v).card ≤ cap)
    (f : W ≃ U) (a b : W) (bits : W × U → Bool)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let swapped := (Equiv.swap a b).trans f
    |((tracked.filter fun e => target e ∈ (fresh (f, bits)).image target).card : ℝ) -
      ((tracked.filter fun e => target e ∈ (fresh (swapped, bits)).image target).card : ℝ)| ≤
      ((4 + 4 * (threshold - 1)) * 2 * cap : ℕ) := by
  classical
  let changed : Finset W := {a, b}
  let swapped := (Equiv.swap a b).trans f
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  have hSize : changed.card ≤ 2 := (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
  have hSame (w : W) (hw : w ∉ changed) : f w = swapped w := by
    have hNe : w ≠ a ∧ w ≠ b := by simpa [changed] using hw
    change f w = f (Equiv.swap a b w)
    rw [Equiv.swap_apply_of_ne_of_ne hNe.1 hNe.2]
  have hLost (g₁ g₂ : W ≃ U) (h : ∀ w ∉ changed, g₁ w = g₂ w) :
      (roundAcceptedRejects arcs source target label priorRejects threshold forbidden (g₁, bits) \
        roundAcceptedRejects arcs source target label priorRejects threshold forbidden (g₂, bits)).card ≤
        (4 + 4 * (threshold - 1)) * 2 := by
    have hKept : ((kept (g₁, bits)) \ kept (g₂, bits)).card ≤
        changed.card + changed.card * 2 * (threshold - 1) :=
      card_lost_keptSlots_le g₁ g₂ arcs source target label priorRejects threshold forbidden
        (fun w => bits (w, g₁ w) = true) (fun w => bits (w, g₂ w) = true)
        changed 2 hPairs h (fun w hw hc => by rwa [← h w hw])
    have hEstimate : ((kept (g₁, bits)) \ kept (g₂, bits)).card + changed.card ≤
        4 + 4 * (threshold - 1) := by
      have hProduct := Nat.mul_le_mul_right (threshold - 1) (Nat.mul_le_mul_right 2 hSize)
      omega
    exact (card_acceptedRejects_sdiff_le arcs source label g₁ g₂ (kept (g₁, bits)) (kept (g₂, bits))
      changed h hPairs).trans (Nat.mul_le_mul_right _ hEstimate)
  exact abs_card_filter_rejectTarget_sub_le tracked target _ _ cap _ hCap
    (hLost f swapped hSame) (hLost swapped f fun w hw => (hSame w hw).symm)

theorem abs_card_newForbiddenArcs_sub_coin_le (tracked : Finset E) (cap : ℕ)
    (hCap : ∀ v, (tracked.filter fun e => target e = v).card ≤ cap)
    (f : W ≃ U) (w : W) (first second : W × U → Bool)
    (hAgree : ∀ z : W, z ≠ w → first (z, f z) = second (z, f z))
    (hPairs : ∀ (s : W) (c : U), (arcs.filter fun e => source e = s.val ∧ label e = c.val).card ≤ 2) :
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    |((tracked.filter fun e => target e ∈ (fresh (f, first)).image target).card : ℝ) -
      ((tracked.filter fun e => target e ∈ (fresh (f, second)).image target).card : ℝ)| ≤ (2 * cap : ℕ) := by
  classical
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  have hSame (z : W) (hz : z ∉ ({w} : Finset W)) : z ∈ kept (f, first) ↔ z ∈ kept (f, second) := by
    have he : z ≠ w := fun h => hz (Finset.mem_singleton.mpr h)
    simp only [kept, mem_roundKeptSlots, hAgree z he]
  have hChange (x y : W × U → Bool)
      (h : ∀ z ∉ ({w} : Finset W), z ∈ kept (f, x) → z ∈ kept (f, y)) :
      (roundAcceptedRejects arcs source target label priorRejects threshold forbidden (f, x) \
        roundAcceptedRejects arcs source target label priorRejects threshold forbidden (f, y)).card ≤ 2 := by
    change (acceptedRejects f arcs source label (kept (f, x)) \
      acceptedRejects f arcs source label (kept (f, y))).card ≤ 2
    simpa only [Finset.card_singleton, Nat.one_mul] using
      card_acceptedRejects_sdiff_le_of_support arcs source label f f (kept (f, x)) (kept (f, y))
        {w} (fun _ _ => rfl) h hPairs
  exact abs_card_filter_rejectTarget_sub_le tracked target _ _ cap 2 hCap
    (hChange first second fun z hz => (hSame z hz).mp)
    (hChange second first fun z hz => (hSame z hz).mpr)

/-- A bound on the new forbidden degree uses all tracked arcs at the
new reject targets, so it also covers vertices removed during the round. -/
theorem measureReal_newForbiddenArcs_after_round_ge_le (reference : W ≃ U) (p : W → U → unitInterval)
    (tracked : Finset E) (cap potentialCap : ℕ)
    (hTracked : ∀ v, (tracked.filter fun e => target e = v).card ≤ cap)
    (hPotential : ∀ v, ((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card ≤ potentialCap)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 * cap : ℕ)
    (roundLaw reference p).real
      {out | (tracked.card : ℝ) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card)) + (x + y) ≤
        ((tracked.filter fun e => target e ∈ (fresh out).image target).card : ℝ)} ≤
      Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * matchingCost ^ 2)) +
        Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (cap : ℝ) ^ 2))) := by
  let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let μ := roundLaw reference p
  let score (out : RoundOutcome W U) : ℝ := (tracked.filter fun e => target e ∈ (fresh out).image target).card
  let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 * cap : ℕ)
  let coinBound := Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (cap : ℝ) ^ 2)))
  let base := (tracked.card : ℝ) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card))
  have hMean : (∫ out, score out ∂μ) ≤ base :=
    integral_card_newForbiddenArcs_le reference p arcs source target label priorRejects threshold forbidden
      tracked potentialCap hPotential keptPair
  have hSwap (f : W ≃ U) (a b : W) (bits : W × U → Bool) :
      |score (f, bits) - score ((Equiv.swap a b).trans f, bits)| ≤ matchingCost :=
    abs_card_newForbiddenArcs_sub_swap_le arcs source target label priorRejects threshold forbidden
      tracked cap hTracked f a b bits hPairs
  have hCoinTail (f : W ≃ U) :
      (roundCoinLaw p).real {bits | y ≤ score (f, bits) - (∫ other, score (f, other) ∂(roundCoinLaw p))} ≤
        coinBound := by
    have hDepends (first second : W × U → Bool)
        (h : ∀ w : W, first (w, f w) = second (w, f w)) :
        score (f, first) = score (f, second) := by
      have he := roundKeptSlots_eq_of_selectedCoins_eq arcs source target label priorRejects threshold
        forbidden f first second h
      exact congrArg (fun kept : Finset W => ((tracked.filter fun e =>
        target e ∈ (acceptedRejects f arcs source label kept).image target).card : ℝ)) he
    have hDiff (w : W) (first second : W × U → Bool)
        (h : ∀ z : W, z ≠ w → first (z, f z) = second (z, f z)) :
        |score (f, first) - score (f, second)| ≤ (2 * cap : ℕ) :=
      abs_card_newForbiddenArcs_sub_coin_le arcs source target label priorRejects threshold
        forbidden tracked cap hTracked f w first second h hPairs
    have hMGF := hasSubgaussianMGF_roundCoin_score p f (fun bits => score (f, bits))
      ((2 * cap : ℕ) : NNReal) hDepends hDiff
    have h := hMGF.measure_ge_le hy
    have hParam : ((((2 * cap : ℕ) : NNReal) : ℝ) / 2) ^ 2 = (cap : ℝ) ^ 2 := by push_cast; ring
    simpa only [coinBound, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      hParam, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_ofNat,
      show ((2 * (cap : ℝ)) / 2) ^ 2 = (cap : ℝ) ^ 2 by ring] using h
  dsimp only
  refine (measureReal_mono (s₂ := {out | x + y ≤ score out - (∫ o, score o ∂μ)})
    ?_ (measure_ne_top μ _)).trans
      (measureReal_round_score_above_mean_le reference p score matchingCost x y coinBound hx hSwap hCoinTail)
  intro out h
  change base + (x + y) ≤ score out at h
  change x + y ≤ score out - _
  linarith

theorem measureReal_newForbiddenShadow_after_round_ge_le (reference : W ≃ U) (p : W → U → unitInterval)
    {J : Type*} [DecidableEq J] (tracked : Finset E) (partner : E → J) (cap potentialCap : ℕ)
    (hSize : 0 < U.card) (hCount : tracked.card ≤ U.card * 2)
    (hTracked : ∀ v, (tracked.filter fun e => target e = v).card ≤ cap)
    (hPotential : ∀ v, ((potentialRoundArcs W U arcs source label).filter fun e => target e = v).card ≤ potentialCap)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
        (199 / 200 : ℝ) / U.card)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let matchingCost : ℝ := ((4 + 4 * (threshold - 1)) * 2 * cap : ℕ)
    (roundLaw reference p).real {out | (199 / 100 : ℝ) * potentialCap + (x + y) ≤
      ((rejectTargetShadow tracked target partner (fresh out)).card : ℝ)} ≤
      Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * matchingCost ^ 2)) +
        Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (cap : ℝ) ^ 2))) := by
  let fresh := roundAcceptedRejects (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let μ := roundLaw reference p
  let count (out : RoundOutcome W U) : ℝ := (tracked.filter fun e => target e ∈ (fresh out).image target).card
  let base := (tracked.card : ℝ) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card))
  have hBase : base ≤ (199 / 100 : ℝ) * potentialCap := by
    have hPos : (0 : ℝ) < U.card := by exact_mod_cast hSize
    have hCount' : (tracked.card : ℝ) ≤ (U.card : ℝ) * 2 := by exact_mod_cast hCount
    calc
      _ ≤ ((U.card : ℝ) * 2) * ((potentialCap : ℝ) * ((199 / 200 : ℝ) / U.card)) :=
        mul_le_mul_of_nonneg_right hCount' (by positivity)
      _ = _ := by field_simp [hPos.ne']; ring
  dsimp only
  refine (measureReal_mono (s₂ := {out | base + (x + y) ≤ count out})
    ?_ (measure_ne_top μ _)).trans
      (measureReal_newForbiddenArcs_after_round_ge_le arcs source target label priorRejects threshold
        forbidden reference p tracked cap potentialCap hTracked hPotential hPairs keptPair x y hx hy)
  intro out h
  change (199 / 100 : ℝ) * potentialCap + (x + y) ≤
    ((rejectTargetShadow tracked target partner (fresh out)).card : ℝ) at h
  change base + (x + y) ≤ count out
  have hShadow : ((rejectTargetShadow tracked target partner (fresh out)).card : ℝ) ≤ count out := by
    let included := tracked.filter fun e => target e ∈ (fresh out).image target
    change ((included.image partner).card : ℝ) ≤ (included.card : ℝ)
    exact_mod_cast (Finset.card_image_le (s := included) (f := partner))
  exact (add_le_add hBase (le_refl _)).trans (h.trans hShadow)

end Round

end MolloyReed.DenseColoring
