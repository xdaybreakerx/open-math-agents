import DenseRoundSensitivity
import FiniteExposureMartingale
import Mathlib.Probability.Moments.SubGaussian

/-! For a fixed matching, the retained count is a sum of independent
indicators. The mean of this sum is stable under swaps of the matching. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory RandomClassColors

/-- A uniform bijection has a lower-tail bound for scores stable under
swapping the colors assigned to two slots. -/
theorem finiteAverage_matching_low_le {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (reference : S ≃ T) (score : (S ≃ T) → ℝ) (cost deviation : ℝ)
    (hDev : 0 ≤ deviation)
    (hSwap : ∀ (f : S ≃ T) (a b : S), |score f - score ((Equiv.swap a b).trans f)| ≤ cost) :
    finiteAverage (fun f => if deviation ≤ finiteAverage score - score f then (1 : ℝ) else 0) ≤
      Real.exp (-(deviation ^ 2) / (2 * (Fintype.card S : ℝ) * cost ^ 2)) := by
  classical
  let _ : Nonempty (S ≃ T) := ⟨reference⟩
  let order := (Finset.univ : Finset S).toList
  let read (f : S ≃ T) (w : S) := f w
  have hOrder : order.toFinset = Finset.univ := Finset.toList_toFinset _
  have hLength : order.length = Fintype.card S := by simp [order]
  have hDetermines (f g : S ≃ T) (h : ∀ w ∈ order.toFinset, read f w = read g w) : score f = score g := by
    apply congrArg score
    exact Equiv.ext fun w => h w (hOrder.symm ▸ Finset.mem_univ w)
  have hStep (i : ℕ) (hi : i < order.length) (f g : S ≃ T)
      (hPrior : ∀ w ∈ (order.take i).toFinset, read f w = read g w) :
      |historyAverage (observedValues read (order.take (i + 1)).toFinset) score f -
        historyAverage (observedValues read (order.take (i + 1)).toFinset) score g| ≤ cost := by
    let next := order[i]
    let colors := Equiv.swap (f next) (g next)
    let e : Equiv.Perm (S ≃ T) := Equiv.equivCongr (Equiv.refl S) colors
    let prior := (order.take i).toFinset
    have hNext : next ∉ prior :=
      getElem_not_mem_take_toFinset hi (Finset.nodup_toList _)
    have hInsert : (order.take (i + 1)).toFinset = insert next prior := take_succ_toFinset_eq_insert hi
    rw [hInsert]
    refine abs_historyAverage_sub_le_of_coupling _ score f g e ?_ cost ?_
    · intro z
      rw [observedValues_eq_iff, observedValues_eq_iff]
      have hApply (w : S) : read (e z) w = colors (read z w) := rfl
      have hFix (w : S) (hw : w ∈ prior) : colors (read f w) = read g w := by
        have hLeft : f w ≠ f next := fun he => hNext (f.injective he ▸ hw)
        have hRight : f w ≠ g next := fun he => hNext (g.injective ((hPrior w hw).symm.trans he) ▸ hw)
        change Equiv.swap (f next) (g next) (f w) = g w
        rw [Equiv.swap_apply_of_ne_of_ne hLeft hRight]
        exact hPrior w hw
      have hHit : colors (read f next) = read g next := Equiv.swap_apply_left _ _
      have hCorrespond (w : S) (hw : w ∈ insert next prior) : colors (read f w) = read g w := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hHit
        · exact hFix w hw
      constructor
      · intro h w hw
        rw [hApply, h w hw, hCorrespond w hw]
      · intro h w hw
        apply colors.injective
        rw [hCorrespond w hw, ← hApply]
        exact h w hw
    · intro z _
      have hSwapSlots : e z = (Equiv.swap (z.symm (f next)) (z.symm (g next))).trans z := by
        have h := Equiv.trans_swap_trans_symm (f next) (g next) z
        change z.trans colors = _
        rw [← h, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
      rw [hSwapSlots]
      exact hSwap z _ _
  have hTail := finiteAverage_score_low_le_of_observationOrder read order score (fun _ => cost)
    deviation hDev hDetermines hStep
  simpa only [Finset.sum_const, Finset.card_range, hLength, nsmul_eq_mul, ← mul_assoc] using hTail

/-- The uniform injection law used to define a round gives the arithmetic
mean over bijections when the slot and color sets have equal size. -/
theorem integral_uniformMatching_eq_average {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (reference : S ≃ T) (score : (S ≃ T) → ℝ) :
    (∫ f, score f ∂(uniformMatching reference)) = finiteAverage score := by
  classical
  let _ : Nonempty (S ↪ T) := ⟨reference.toEmbedding⟩
  let ofEmbedding (f : S ↪ T) : S ≃ T :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, Fintype.card_congr reference⟩)
  let identify : (S ↪ T) ≃ (S ≃ T) :=
    { toFun := ofEmbedding
      invFun := fun f => f.toEmbedding
      left_inv := fun f => Function.Embedding.ext fun _ => rfl
      right_inv := fun f => Equiv.ext fun _ => rfl }
  change (∫ f, score f ∂((PMF.uniformOfFintype (S ↪ T)).toMeasure.map ofEmbedding)) = _
  rw [integral_map (measurable_of_countable ofEmbedding).aemeasurable
    (measurable_of_countable score).aestronglyMeasurable, integral_uniformOfFintype_eq_average]
  exact finiteAverage_comp_equiv score identify

/-- The swap bound for the arithmetic mean also bounds the lower tail
under the round's sampling measure. -/
theorem measureReal_uniformMatching_low_le {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq S] [DecidableEq T]
    (reference : S ≃ T) (score : (S ≃ T) → ℝ) (cost deviation : ℝ)
    (hDev : 0 ≤ deviation)
    (hSwap : ∀ (f : S ≃ T) (a b : S), |score f - score ((Equiv.swap a b).trans f)| ≤ cost) :
    let μ := uniformMatching reference
    μ.real {f | deviation ≤ (∫ g, score g ∂μ) - score f} ≤
      Real.exp (-(deviation ^ 2) / (2 * (Fintype.card S : ℝ) * cost ^ 2)) := by
  classical
  let μ := uniformMatching reference
  let event : Set (S ≃ T) := {f | deviation ≤ finiteAverage score - score f}
  have hMeas := (Set.to_countable event).measurableSet
  dsimp only
  rw [integral_uniformMatching_eq_average]
  change μ.real event ≤ _
  rw [← integral_indicator_one hMeas, integral_uniformMatching_eq_average]
  exact finiteAverage_matching_low_le reference score cost deviation hDev hSwap

variable {A C E V : Type*} [DecidableEq A] [DecidableEq C] [DecidableEq V]
variable {W : Finset A} {U : Finset C}

noncomputable def roundKeptMean (p : W → U → unitInterval) (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
    (threshold : ℕ) (forbidden : A → Finset C) (matching : W ≃ U) : ℝ :=
  ∫ bits, ((roundKeptSlots arcs source target label priorRejects threshold forbidden
    (matching, bits)).card : ℝ) ∂(roundCoinLaw p)

/-- Averaging over the thinning coins preserves the pointwise swap bound. -/
theorem abs_roundKeptMean_sub_swap_le (p : W → U → unitInterval) (matching : W ≃ U)
    (a b : W) (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (hCapacity : ∀ (w : W) (c : U),
      (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2) :
    |roundKeptMean p arcs source target label priorRejects threshold forbidden matching -
      roundKeptMean p arcs source target label priorRejects threshold forbidden
        ((Equiv.swap a b).trans matching)| ≤ (2 + 4 * (threshold - 1) : ℕ) := by
  let μ := roundCoinLaw p
  let score (f : W ≃ U) (bits : W × U → Bool) : ℝ :=
    (roundKeptSlots arcs source target label priorRejects threshold forbidden (f, bits)).card
  let K : ℝ := (2 + 4 * (threshold - 1) : ℕ)
  let swapped := (Equiv.swap a b).trans matching
  change |∫ bits, score matching bits ∂μ - ∫ bits, score swapped bits ∂μ| ≤ K
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ : W × U → Bool, K ∂μ := by
      apply integral_mono Integrable.of_finite (integrable_const K)
      intro bits
      exact abs_card_roundKeptSlots_sub_swap_le matching a b arcs source target label
        priorRejects threshold forbidden bits hCapacity
    _ = K := by simp [μ]

/-- Once the matching is fixed, a lower-tail deviation from its coin mean
obeys Hoeffding's bound, with one independent eligible coin per slot. -/
theorem measureReal_roundKeptSlots_below_coinMean_le (p : W → U → unitInterval)
    (matching : W ≃ U) (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (deviation : ℝ) (hDev : 0 ≤ deviation) :
    (roundCoinLaw p).real {bits | deviation ≤
      roundKeptMean p arcs source target label priorRejects threshold forbidden matching -
        ((roundKeptSlots arcs source target label priorRejects threshold forbidden (matching, bits)).card : ℝ)} ≤
      Real.exp (-(deviation ^ 2) / (2 * ((W.card : ℝ) * (1 / 4)))) := by
  classical
  let μ := roundCoinLaw p
  let eligible := keptSlots matching arcs source target label priorRejects threshold forbidden (fun _ => True)
  let entry (w : W) : W × U := (w, matching w)
  let indicator (w : W) (b : Bool) : ℝ := if w ∈ eligible ∧ b = true then 1 else 0
  let X (w : W) (bits : W × U → Bool) := -(indicator w (bits (entry w)))
  have hIndependent : iIndepFun X μ := by
    have hAll : iIndepFun (fun (q : W × U) (bits : W × U → Bool) => bits q) μ :=
      iIndepFun_pi (μ := fun q : W × U => bernoulliMeasure true false (p q.1 q.2))
        (X := fun _ => id) (fun _ => aemeasurable_id)
    have hEntry : Function.Injective entry := fun _ _ h => congrArg Prod.fst h
    exact (hAll.precomp hEntry).comp (fun w b => -(indicator w b))
      (fun _ => Measurable.of_discrete)
  let Y (w : W) (bits : W × U → Bool) := X w bits - ∫ k, X w k ∂μ
  have hCenteredIndependent : iIndepFun Y μ :=
    hIndependent.comp (fun w (x : ℝ) => x - ∫ k, X w k ∂μ) (fun _ => measurable_id.sub_const _)
  have hBounded (w : W) : ∀ᵐ bits ∂μ, X w bits ∈ Set.Icc (-1 : ℝ) 0 := by
    apply ae_of_all
    intro bits
    change -(indicator w (bits (entry w))) ∈ Set.Icc (-1 : ℝ) 0
    by_cases h : w ∈ eligible ∧ bits (entry w) = true
    · simp [indicator, h]
    · simp [indicator, h]
  have hMGF (w : W) : HasSubgaussianMGF (Y w) (1 / 4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (X := X w) Measurable.of_discrete.aemeasurable (hBounded w)
    convert h using 1
    norm_num
  let kept (bits : W × U → Bool) :=
    roundKeptSlots arcs source target label priorRejects threshold forbidden (matching, bits)
  have hCount (bits : W × U → Bool) : ∑ w : W, X w bits = -((kept bits).card : ℝ) := by
    dsimp only [X]
    rw [Finset.sum_neg_distrib]
    congr 1
    dsimp only [indicator]
    rw [Finset.sum_boole]
    have hFilter : (Finset.univ.filter fun w => w ∈ eligible ∧ bits (entry w) = true) = kept bits := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [eligible, kept]
      rw [mem_roundKeptSlots, mem_keptSlots]
      simp only [true_and, entry]
      tauto
    rw [hFilter]
  have hSum (bits : W × U → Bool) :
      ∑ w : W, Y w bits = roundKeptMean p arcs source target label priorRejects threshold forbidden matching -
        (kept bits).card := by
    dsimp only [Y]
    rw [Finset.sum_sub_distrib, ← integral_finsetSum _ (fun _ _ => Integrable.of_finite), hCount bits]
    simp_rw [hCount]
    rw [integral_neg]
    change -((kept bits).card : ℝ) - -(roundKeptMean p arcs source target label priorRejects
      threshold forbidden matching) = _
    ring
  have hTail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hCenteredIndependent
    (s := (Finset.univ : Finset W)) (c := fun _ => 1 / 4) (fun w _ => hMGF w) hDev
  simp only [hSum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hTail
  exact hTail

/-- Split a lower-tail deviation into a deviation of the matching's coin
mean and a deviation of the retained count from that conditional mean. -/
theorem measureReal_roundKeptSlots_below_mean_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (hCapacity : ∀ (w : W) (c : U),
      (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (matchingDev coinDev : ℝ) (hMatching : 0 ≤ matchingDev) (hCoin : 0 ≤ coinDev) :
    let μ := roundLaw reference p
    let score (out : RoundOutcome W U) : ℝ :=
      (roundKeptSlots arcs source target label priorRejects threshold forbidden out).card
    let cost : ℝ := (2 + 4 * (threshold - 1) : ℕ)
    μ.real {out | matchingDev + coinDev ≤ (∫ o, score o ∂μ) - score out} ≤
      Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
      Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (1 / 4)))) := by
  classical
  let μ := uniformMatching reference
  let ν := roundCoinLaw p
  let score (out : RoundOutcome W U) : ℝ :=
    (roundKeptSlots arcs source target label priorRejects threshold forbidden out).card
  let mean := roundKeptMean p arcs source target label priorRejects threshold forbidden
  let expectation := ∫ out, score out ∂(μ.prod ν)
  let cost : ℝ := (2 + 4 * (threshold - 1) : ℕ)
  let matchingBound := Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2))
  let coinBound := Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (1 / 4))))
  let matchingBad : Set (W ≃ U) := {f | matchingDev ≤ expectation - mean f}
  let coinBad : Set (RoundOutcome W U) := {out | coinDev ≤ mean out.1 - score out}
  let bad : Set (RoundOutcome W U) := {out | matchingDev + coinDev ≤ expectation - score out}
  have hExp : expectation = ∫ f, mean f ∂μ := integral_prod score Integrable.of_finite
  have hMatchingBad : μ.real matchingBad ≤ matchingBound := by
    have hBound := measureReal_uniformMatching_low_le reference mean cost matchingDev hMatching
      (fun f a b => abs_roundKeptMean_sub_swap_le p f a b arcs source target label
        priorRejects threshold forbidden hCapacity)
    simpa only [matchingBad, hExp, matchingBound, Fintype.card_coe] using hBound
  have hFiber (f : W ≃ U) :
      (∫ bits, coinBad.indicator (1 : RoundOutcome W U → ℝ) (f, bits) ∂ν) =
        ν.real {bits | coinDev ≤ mean f - score (f, bits)} := by
    let fiber : Set (W × U → Bool) := {bits | coinDev ≤ mean f - score (f, bits)}
    change _ = ν.real fiber
    rw [← integral_indicator_one (Set.to_countable fiber).measurableSet]
    rfl
  have hCoinBad : (μ.prod ν).real coinBad ≤ coinBound := by
    rw [← integral_indicator_one (Set.to_countable coinBad).measurableSet,
      integral_prod _ Integrable.of_finite]
    simp_rw [hFiber]
    calc
      _ ≤ ∫ _ : W ≃ U, coinBound ∂μ := by
        apply integral_mono Integrable.of_finite (integrable_const coinBound)
        intro f
        exact measureReal_roundKeptSlots_below_coinMean_le p f arcs source target label
          priorRejects threshold forbidden coinDev hCoin
      _ = coinBound := by simp [μ]
  have hSubset : bad ⊆ (matchingBad ×ˢ Set.univ) ∪ coinBad := by
    intro out hOut
    change matchingDev + coinDev ≤ expectation - score out at hOut
    by_cases h : out.1 ∈ matchingBad
    · exact Or.inl ⟨h, Set.mem_univ _⟩
    · right
      change ¬matchingDev ≤ expectation - mean out.1 at h
      change coinDev ≤ mean out.1 - score out
      push Not at h
      linarith
  change (μ.prod ν).real bad ≤ matchingBound + coinBound
  calc
    _ ≤ (μ.prod ν).real ((matchingBad ×ˢ Set.univ) ∪ coinBad) :=
      measureReal_mono hSubset (measure_ne_top _ _)
    _ ≤ (μ.prod ν).real (matchingBad ×ˢ Set.univ) + (μ.prod ν).real coinBad :=
      measureReal_union_le _ _
    _ ≤ matchingBound + coinBound := by
      rw [measureReal_prod_prod]
      simpa [ν] using add_le_add hMatchingBad hCoinBad

end MolloyReed.DenseColoring
