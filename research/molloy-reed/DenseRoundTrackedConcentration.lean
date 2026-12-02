import DenseRoundForbiddenConcentration

/-! Concentration for fixed sets of old partners carried into the next
round. The retained slots are mapped to the partners removed. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory

theorem card_map_sdiff_le_of_eq_outside {S J : Type*} [DecidableEq S] [DecidableEq J]
    (f g : S ↪ J) (first second changed : Finset S)
    (hSame : ∀ s ∉ changed, f s = g s) :
    (first.map f \ second.map g).card ≤ (first \ second).card + changed.card := by
  have hSub : first.map f \ second.map g ⊆ ((first \ second) ∪ changed).map f := by
    intro j hj
    obtain ⟨hFirst, hSecond⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hFirst
    apply Finset.mem_map.mpr
    refine ⟨s, ?_, rfl⟩
    by_cases hChanged : s ∈ changed
    · exact Finset.mem_union_right _ hChanged
    · apply Finset.mem_union_left _
      refine Finset.mem_sdiff.mpr ⟨hs, fun h => hSecond ?_⟩
      exact Finset.mem_map.mpr ⟨s, h, (hSame s hChanged).symm⟩
  exact (Finset.card_le_card hSub).trans
    (by simpa only [Finset.card_map] using Finset.card_union_le (first \ second) changed)

private theorem abs_card_tracked_filter_notMem_sub_le {D J : Type*} [DecidableEq D] [DecidableEq J]
    (tracked : Finset D) (partner : D ↪ J) (first second : Finset J) (cost : ℕ)
    (hFirst : (first \ second).card ≤ cost) (hSecond : (second \ first).card ≤ cost) :
    |((tracked.filter fun i => partner i ∉ first).card : ℝ) -
      ((tracked.filter fun i => partner i ∉ second).card : ℝ)| ≤ (cost : ℝ) := by
  let pool := tracked.map partner
  have hFilter (used : Finset J) : (tracked.filter fun i => partner i ∉ used) =
      tracked.filter fun i => partner i ∈ pool \ used := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, Finset.mem_map.mpr ⟨i, h.1, rfl⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hCap (j : J) : (tracked.filter fun i => partner i = j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact partner.injective ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hPool (x y : Finset J) : (pool \ x) \ (pool \ y) ⊆ y \ x := by
    intro j hj
    obtain ⟨hPool, hNot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hMem, hx⟩ := Finset.mem_sdiff.mp hPool
    exact Finset.mem_sdiff.mpr ⟨Classical.byContradiction fun hy => hNot (Finset.mem_sdiff.mpr ⟨hMem, hy⟩), hx⟩
  rw [hFilter, hFilter]
  apply abs_cast_card_sub_le_of_card_sdiff_le
  · have h := card_filter_mem_sdiff_le tracked partner (pool \ first) (pool \ second) 1 hCap
    rw [Nat.mul_one] at h
    exact h.trans ((Finset.card_le_card (hPool _ _)).trans hSecond)
  · have h := card_filter_mem_sdiff_le tracked partner (pool \ second) (pool \ first) 1 hCap
    rw [Nat.mul_one] at h
    exact h.trans ((Finset.card_le_card (hPool _ _)).trans hFirst)

section Round

variable {A C E V D J : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable [DecidableEq D] [DecidableEq J] {W : Finset A} {U : Finset C}
variable (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
variable (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
variable (tracked : Finset D) (partner : D ↪ J) (project : (W ≃ U) → W ↪ J)

/-- The number of tracked partners outside the retained images. -/
noncomputable def roundTrackedSurvivorCount (out : RoundOutcome W U) : ℝ :=
  ((tracked.filter fun i => partner i ∉
    (roundKeptSlots arcs source target label priorRejects threshold forbidden out).map (project out.1)).card : ℝ)

private theorem abs_roundTrackedSurvivorCount_sub_swap_le (f : W ≃ U) (a b : W) (bits : W × U → Bool)
    (hProject : ∀ (g₁ g₂ : W ≃ U) (w : W), g₁ w = g₂ w → project g₁ w = project g₂ w)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    |roundTrackedSurvivorCount arcs source target label priorRejects threshold forbidden tracked partner project (f, bits) -
      roundTrackedSurvivorCount arcs source target label priorRejects threshold forbidden tracked partner project
        ((Equiv.swap a b).trans f, bits)| ≤ (4 + 4 * (threshold - 1) : ℕ) := by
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
      ((kept (g₁, bits)).map (project g₁) \ (kept (g₂, bits)).map (project g₂)).card ≤
        4 + 4 * (threshold - 1) := by
    have hKept : (kept (g₁, bits) \ kept (g₂, bits)).card ≤
        changed.card + changed.card * 2 * (threshold - 1) :=
      card_lost_keptSlots_le g₁ g₂ arcs source target label priorRejects threshold forbidden
        (fun w => bits (w, g₁ w) = true) (fun w => bits (w, g₂ w) = true)
        changed 2 hPairs h (fun w hw _ => by rwa [← h w hw])
    refine (card_map_sdiff_le_of_eq_outside (project g₁) (project g₂) _ _ changed
      (fun w hw => hProject g₁ g₂ w (h w hw))).trans ?_
    have hProduct := Nat.mul_le_mul_right (threshold - 1) (Nat.mul_le_mul_right 2 hSize)
    omega
  exact abs_card_tracked_filter_notMem_sub_le tracked partner _ _ _
    (hLost f swapped hSame) (hLost swapped f fun w hw => (hSame w hw).symm)

private theorem abs_roundTrackedSurvivorCount_sub_coin_le (f : W ≃ U) (w : W)
    (first second : W × U → Bool)
    (hAgree : ∀ z : W, z ≠ w → first (z, f z) = second (z, f z)) :
    |roundTrackedSurvivorCount arcs source target label priorRejects threshold forbidden tracked partner project (f, first) -
      roundTrackedSurvivorCount arcs source target label priorRejects threshold forbidden tracked partner project
        (f, second)| ≤ 1 := by
  classical
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  have hKept (z : W) (hz : z ≠ w) : z ∈ kept (f, first) ↔ z ∈ kept (f, second) := by
    simp only [kept, mem_roundKeptSlots, hAgree z hz]
  have hOne (x y : W × U → Bool)
      (h : ∀ z : W, z ≠ w → z ∈ kept (f, x) → z ∈ kept (f, y)) :
      ((kept (f, x)).map (project f) \ (kept (f, y)).map (project f)).card ≤ 1 := by
    rw [← Finset.map_sdiff, Finset.card_map]
    have hSub : kept (f, x) \ kept (f, y) ⊆ {w} := by
      intro z hz
      obtain ⟨hFirst, hSecond⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_singleton.mpr (Classical.byContradiction fun hn => hSecond (h z hn hFirst))
    simpa only [Finset.card_singleton] using Finset.card_le_card hSub
  change |((tracked.filter fun i => partner i ∉ (kept (f, first)).map (project f)).card : ℝ) -
    ((tracked.filter fun i => partner i ∉ (kept (f, second)).map (project f)).card : ℝ)| ≤ _
  simpa only [Nat.cast_one] using
    abs_card_tracked_filter_notMem_sub_le tracked partner _ _ 1
      (hOne first second fun z hz => (hKept z hz).mp)
      (hOne second first fun z hz => (hKept z hz).mpr)

/-- Old entries from any fixed list have an exponential upper tail
around their expected survivor count. -/
theorem measureReal_roundTrackedSurvivorCount_above_mean_le (reference : W ≃ U) (p : W → U → unitInterval)
    (hProject : ∀ (f g : W ≃ U) (w : W), f w = g w → project f w = project g w)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let μ := roundLaw reference p
    let score := roundTrackedSurvivorCount arcs source target label priorRejects threshold forbidden
      tracked partner project
    let cost : ℝ := (4 + 4 * (threshold - 1) : ℕ)
    μ.real {out | x + y ≤ score out - (∫ o, score o ∂μ)} ≤
      Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
        Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (1 / 4)))) := by
  let score := roundTrackedSurvivorCount arcs source target label priorRejects threshold forbidden
    tracked partner project
  dsimp only
  refine measureReal_round_score_above_mean_le reference p score (4 + 4 * (threshold - 1) : ℕ) x y _ hx
    (fun f a b bits => abs_roundTrackedSurvivorCount_sub_swap_le arcs source target label priorRejects threshold
      forbidden tracked partner project f a b bits hProject hPairs) ?_
  intro f
  have hDepends (first second : W × U → Bool)
      (h : ∀ w : W, first (w, f w) = second (w, f w)) :
      score (f, first) = score (f, second) := by
    have he := roundKeptSlots_eq_of_selectedCoins_eq arcs source target label priorRejects threshold
      forbidden f first second h
    exact congrArg (fun kept : Finset W => ((tracked.filter fun i => partner i ∉ kept.map (project f)).card : ℝ)) he
  have hMGF := hasSubgaussianMGF_roundCoin_score p f (fun bits => score (f, bits))
    1 hDepends (fun w first second h => abs_roundTrackedSurvivorCount_sub_coin_le arcs source target label
      priorRejects threshold forbidden tracked partner project f w first second h)
  have hTail := hMGF.measure_ge_le hy
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_natCast, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] using hTail

end Round

section Balanced

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

/-- In a balanced round the expected survivor counts for a fixed class
list and a fixed color list use the same survival factor. -/
theorem measureReal_trackedSurvivors_of_balanced_round_ge_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (m : ℕ) (rowBalance : ∀ w : W, (roundAllowedColors (U := U) forbidden w).card = m)
    (colBalance : ∀ c : U, (roundAllowedSlots (W := W) forbidden c).card = m)
    (keptPair : ∀ (w : W) (c : U), c.val ∉ forbidden w.val →
      (roundLaw reference p).real {out | out.1 w = c ∧
        w ∈ roundKeptSlots arcs source target label priorRejects threshold forbidden out} =
          (199 / 200 : ℝ) / U.card)
    (hPairs : ∀ (w : W) (c : U), (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (trackedSlots : Finset W) (trackedColors : Finset U) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    let μ := roundLaw reference p
    let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
    let cost : ℝ := (4 + 4 * (threshold - 1) : ℕ)
    let bound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
      Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (1 / 4))))
    μ.real {out | (trackedSlots.card : ℝ) * survival + (x + y) ≤
      ((trackedSlots.filter fun w => w.val ∈ W \ usedSlots (kept out)).card : ℝ)} ≤ bound ∧
    μ.real {out | (trackedColors.card : ℝ) * survival + (x + y) ≤
      ((trackedColors.filter fun c => c.val ∈ U \ usedColors out.1 (kept out)).card : ℝ)} ≤ bound := by
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let μ := roundLaw reference p
  let survival := 1 - (m : ℝ) * ((199 / 200 : ℝ) / U.card)
  let cost : ℝ := (4 + 4 * (threshold - 1) : ℕ)
  let bound := Real.exp (-(x ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
    Real.exp (-(y ^ 2) / (2 * ((W.card : ℝ) * (1 / 4))))
  let slot := Function.Embedding.subtype (· ∈ W)
  let color := Function.Embedding.subtype (· ∈ U)
  let slotCount (out : RoundOutcome W U) : ℝ :=
    (trackedSlots.filter fun w => w.val ∈ W \ usedSlots (kept out)).card
  let colorCount (out : RoundOutcome W U) : ℝ :=
    (trackedColors.filter fun c => c.val ∈ U \ usedColors out.1 (kept out)).card
  have hSlotCount : roundTrackedSurvivorCount arcs source target label priorRejects threshold
      forbidden trackedSlots slot (fun (_ : W ≃ U) => slot) = slotCount := by
    funext out
    have hFilter : (trackedSlots.filter fun w => slot w ∉ (kept out).map slot) =
        trackedSlots.filter fun w => w.val ∈ W \ usedSlots (kept out) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, w.property, true_and]
      rfl
    change (((trackedSlots.filter fun w => slot w ∉ (kept out).map slot).card : ℕ) : ℝ) = _
    rw [hFilter]
  have hColorCount : roundTrackedSurvivorCount arcs source target label priorRejects threshold
      forbidden trackedColors color (fun f : W ≃ U => f.toEmbedding.trans color) = colorCount := by
    funext out
    have hFilter : (trackedColors.filter fun c => color c ∉ (kept out).map (out.1.toEmbedding.trans color)) =
        trackedColors.filter fun c => c.val ∈ U \ usedColors out.1 (kept out) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_sdiff, c.property, true_and]
      rfl
    change (((trackedColors.filter fun c => color c ∉ (kept out).map (out.1.toEmbedding.trans color)).card : ℕ) : ℝ) = _
    rw [hFilter]
  obtain ⟨hSlots, hColors⟩ := integral_tracked_survivors_of_balanced_round reference p arcs source target label
    priorRejects threshold forbidden m rowBalance colBalance keptPair trackedSlots trackedColors
  have hUse {count : RoundOutcome W U → ℝ} {base : ℝ}
      (hMean : (∫ out, count out ∂μ) = base)
      (hTail : μ.real {out | x + y ≤ count out - (∫ o, count o ∂μ)} ≤ bound) :
      μ.real {out | base + (x + y) ≤ count out} ≤ bound := by
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans hTail
    intro out h
    change base + (x + y) ≤ count out at h
    change x + y ≤ count out - (∫ o, count o ∂μ)
    rw [hMean]
    linarith
  have hSlotTail := measureReal_roundTrackedSurvivorCount_above_mean_le arcs source target label priorRejects
    threshold forbidden trackedSlots slot (fun _ => slot) reference p (fun _ _ _ _ => rfl) hPairs x y hx hy
  have hColorTail := measureReal_roundTrackedSurvivorCount_above_mean_le arcs source target label priorRejects
    threshold forbidden trackedColors color (fun f => f.toEmbedding.trans color) reference p
    (fun _ _ _ h => congrArg color h) hPairs x y hx hy
  dsimp only at hSlotTail hColorTail
  rw [hSlotCount] at hSlotTail
  rw [hColorCount] at hColorTail
  exact ⟨hUse hSlots hSlotTail, hUse hColors hColorTail⟩

end Balanced

/-- Pointwise domination by a sum combines upper tails without any
independence assumption on the two terms. -/
theorem measureReal_ge_le_of_pointwise_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (total first second : Ω → ℝ)
    (a b r s : ℝ) (hDom : ∀ x, total x ≤ first x + second x)
    (hFirst : μ.real {x | a ≤ first x} ≤ r) (hSecond : μ.real {x | b ≤ second x} ≤ s) :
    μ.real {x | a + b ≤ total x} ≤ r + s := by
  have hSub : {x | a + b ≤ total x} ⊆ {x | a ≤ first x} ∪ {x | b ≤ second x} := by
    intro x hx
    change a + b ≤ total x at hx
    by_cases h : a ≤ first x
    · exact Or.inl h
    · right
      change b ≤ second x
      have hStrict := lt_of_not_ge h
      linarith [hDom x]
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hFirst hSecond))

end MolloyReed.DenseColoring
