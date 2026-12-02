import DenseRoundSensitivity
import FiniteExposureMartingale
import BooleanProductConcentration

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

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
/-- Fixing the matching leaves one independent thinning coin per slot,
with the parameter for that slot's proposed color. -/
theorem measurePreserving_selected_roundCoins (p : W → U → unitInterval) (matching : W ≃ U) :
    MeasurePreserving (fun (table : W × U → Bool) (w : W) => table (w, matching w))
      (roundCoinLaw p) (Measure.pi fun w : W => bernoulliMeasure true false (p w (matching w))) := by
  let μ (q : W × U) : Measure Bool := bernoulliMeasure true false (p q.1 q.2)
  let entry (w : W) : W × U := (w, matching w)
  have hEntry : Function.Injective entry := fun _ _ h => congrArg Prod.fst h
  let eval (w : W) (table : W × U → Bool) := table (entry w)
  have hMeas (w : W) : Measurable (eval w) := measurable_pi_apply (entry w)
  have hIndependent : iIndepFun (fun (q : W × U) (table : W × U → Bool) => table q) (roundCoinLaw p) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨measurable_pi_lambda _ hMeas, ?_⟩
  change (roundCoinLaw p).map (fun table w => eval w table) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun w => (hMeas w).aemeasurable)).mp
    (hIndependent.precomp hEntry)]
  congr 1
  funext w
  exact (measurePreserving_eval μ (entry w)).map_eq

/-- The selected coins determine the retained slots once the matching
has been fixed. -/
theorem roundKeptSlots_eq_of_selectedCoins_eq (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
    (threshold : ℕ) (forbidden : A → Finset C) (f : W ≃ U)
    (first second : W × U → Bool)
    (h : ∀ w : W, first (w, f w) = second (w, f w)) :
    roundKeptSlots arcs source target label priorRejects threshold forbidden (f, first) =
      roundKeptSlots arcs source target label priorRejects threshold forbidden (f, second) := by
  ext w
  simp only [mem_roundKeptSlots, h w]

omit [DecidableEq A] [DecidableEq C] [DecidableEq V] in
/-- With the matching fixed, a statistic controlled by the selected
coins concentrates at the scale of the number of slots. -/
theorem hasSubgaussianMGF_roundCoin_score (p : W → U → unitInterval) (f : W ≃ U)
    (score : (W × U → Bool) → ℝ) (cost : NNReal)
    (hDepends : ∀ x y, (∀ w : W, x (w, f w) = y (w, f w)) → score x = score y)
    (hDiff : ∀ (w : W) x y, (∀ z : W, z ≠ w → x (z, f z) = y (z, f z)) →
      |score x - score y| ≤ (cost : ℝ)) :
    HasSubgaussianMGF (fun x => score x - ∫ y, score y ∂(roundCoinLaw p))
      ((W.card : NNReal) * (cost / 2) ^ 2) (roundCoinLaw p) := by
  let selected (table : W × U → Bool) (w : W) := table (w, f w)
  let extend (coins : W → Bool) (q : W × U) := coins q.1
  let law (w : W) := bernoulliMeasure true false (p w (f w))
  let smallScore (coins : W → Bool) := score (extend coins)
  have hSel : MeasurePreserving selected (roundCoinLaw p) (Measure.pi law) :=
    measurePreserving_selected_roundCoins p f
  have hEval (table : W × U → Bool) : smallScore (selected table) = score table :=
    hDepends _ _ fun _ => rfl
  have hMean : (∫ x, smallScore x ∂(Measure.pi law)) = ∫ table, score table ∂(roundCoinLaw p) := by
    rw [← hSel.map_eq, integral_map hSel.measurable.aemeasurable
      (measurable_of_countable smallScore).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hEval)
  have hSmall := hasSubgaussianMGF_centered_pi_bool law smallScore cost
    (fun w x y h => hDiff w (extend x) (extend y) h)
  have hMapped : HasSubgaussianMGF (fun x => smallScore x - ∫ y, smallScore y ∂(Measure.pi law))
      ((W.card : NNReal) * (cost / 2) ^ 2) ((roundCoinLaw p).map selected) := by
    rw [hSel.map_eq]
    simpa only [Fintype.card_coe] using hSmall
  apply (HasSubgaussianMGF.of_map hSel.measurable.aemeasurable hMapped).congr
  apply ae_of_all
  intro x
  change smallScore (selected x) - (∫ y, smallScore y ∂(Measure.pi law)) = _
  rw [hEval, hMean]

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

omit [DecidableEq C] [DecidableEq V] in
/-- A matching swap bound and a uniform conditional tail for the coins
give a lower tail under the joint round law. -/
theorem measureReal_round_score_below_mean_le (reference : W ≃ U) (p : W → U → unitInterval)
    (score : RoundOutcome W U → ℝ) (cost matchingDev coinDev coinBound : ℝ)
    (hMatching : 0 ≤ matchingDev)
    (hSwap : ∀ (f : W ≃ U) (a b : W) bits,
      |score (f, bits) - score ((Equiv.swap a b).trans f, bits)| ≤ cost)
    (hCoinTail : ∀ f : W ≃ U, (roundCoinLaw p).real
      {bits | coinDev ≤ (∫ other, score (f, other) ∂(roundCoinLaw p)) - score (f, bits)} ≤ coinBound) :
    let μ := roundLaw reference p
    μ.real {out | matchingDev + coinDev ≤ (∫ o, score o ∂μ) - score out} ≤
      Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) + coinBound := by
  classical
  let μ := uniformMatching reference
  let ν := roundCoinLaw p
  let mean (f : W ≃ U) := ∫ bits, score (f, bits) ∂ν
  let expectation := ∫ out, score out ∂(μ.prod ν)
  let matchingBound := Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2))
  let matchingBad : Set (W ≃ U) := {f | matchingDev ≤ expectation - mean f}
  let coinBad : Set (RoundOutcome W U) := {out | coinDev ≤ mean out.1 - score out}
  let bad : Set (RoundOutcome W U) := {out | matchingDev + coinDev ≤ expectation - score out}
  have hExp : expectation = ∫ f, mean f ∂μ := integral_prod score Integrable.of_finite
  have hMeanSwap (f : W ≃ U) (a b : W) : |mean f - mean ((Equiv.swap a b).trans f)| ≤ cost := by
    dsimp only [mean]
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ _ : W × U → Bool, cost ∂ν :=
        integral_mono Integrable.of_finite (integrable_const _) (hSwap f a b)
      _ = cost := by simp [ν]
  have hMatchingBad : μ.real matchingBad ≤ matchingBound := by
    have hBound := measureReal_uniformMatching_low_le reference mean cost matchingDev hMatching hMeanSwap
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
        exact hCoinTail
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

omit [DecidableEq C] [DecidableEq V] in
/-- A matching swap bound and a uniform conditional upper tail for the
coins also give an upper tail under the joint round law. -/
theorem measureReal_round_score_above_mean_le (reference : W ≃ U) (p : W → U → unitInterval)
    (score : RoundOutcome W U → ℝ) (cost matchingDev coinDev coinBound : ℝ)
    (hMatching : 0 ≤ matchingDev)
    (hSwap : ∀ (f : W ≃ U) (a b : W) bits,
      |score (f, bits) - score ((Equiv.swap a b).trans f, bits)| ≤ cost)
    (hCoinTail : ∀ f : W ≃ U, (roundCoinLaw p).real
      {bits | coinDev ≤ score (f, bits) - (∫ other, score (f, other) ∂(roundCoinLaw p))} ≤ coinBound) :
    let μ := roundLaw reference p
    μ.real {out | matchingDev + coinDev ≤ score out - (∫ o, score o ∂μ)} ≤
      Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) + coinBound := by
  have hSwapNeg (f : W ≃ U) (a b : W) (bits : W × U → Bool) :
      |(-score (f, bits)) - (-score ((Equiv.swap a b).trans f, bits))| ≤ cost := by
    simpa only [neg_sub_neg, abs_sub_comm] using hSwap f a b bits
  have hCoinNeg (f : W ≃ U) : (roundCoinLaw p).real
      {bits | coinDev ≤ (∫ other, -score (f, other) ∂(roundCoinLaw p)) - (-score (f, bits))} ≤ coinBound := by
    simp only [integral_neg, neg_sub_neg]
    exact hCoinTail f
  have h := measureReal_round_score_below_mean_le reference p (fun out => -score out)
    cost matchingDev coinDev coinBound hMatching hSwapNeg hCoinNeg
  simpa only [integral_neg, neg_sub_neg] using h

/-- The swap bound and the thinning coin tail control the total
deviation of the number of retained classes. -/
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
  dsimp only
  exact measureReal_round_score_below_mean_le reference p
    (fun out => ((roundKeptSlots arcs source target label priorRejects threshold forbidden out).card : ℝ))
    (2 + 4 * (threshold - 1) : ℕ) matchingDev coinDev _ hMatching
    (fun f a b bits => abs_card_roundKeptSlots_sub_swap_le f a b arcs source target label
      priorRejects threshold forbidden bits hCapacity)
    (fun f => measureReal_roundKeptSlots_below_coinMean_le p f arcs source target label
      priorRejects threshold forbidden coinDev hCoin)

/-- Changing one selected coin changes the number of retained slots by
at most one. -/
theorem abs_card_roundKeptSlots_sub_coin_le (arcs : Finset E)
    (source : E → A) (target : E → V) (label : E → C) (priorRejects : Finset E)
    (threshold : ℕ) (forbidden : A → Finset C) (f : W ≃ U) (w : W)
    (first second : W × U → Bool)
    (h : ∀ z : W, z ≠ w → first (z, f z) = second (z, f z)) :
    let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
    |((kept (f, first)).card : ℝ) - ((kept (f, second)).card : ℝ)| ≤ 1 := by
  classical
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  let s := kept (f, first)
  let t := kept (f, second)
  have hErase : s.erase w = t.erase w := by
    ext z
    simp only [Finset.mem_erase]
    by_cases hz : z = w
    · subst z
      simp
    · apply and_congr Iff.rfl
      simp only [s, t, kept, mem_roundKeptSlots, h z hz]
  have hBound (p : Finset W) : (p.erase w).card ≤ p.card ∧ p.card ≤ (p.erase w).card + 1 := by
    refine ⟨Finset.card_le_card (Finset.erase_subset _ _), ?_⟩
    by_cases hp : w ∈ p
    · exact (Finset.card_erase_add_one hp).ge
    · rw [Finset.erase_eq_of_notMem hp]
      exact Nat.le_succ _
  obtain ⟨hslo, hshi⟩ := hBound s
  obtain ⟨htlo, hthi⟩ := hBound t
  rw [hErase] at hslo hshi
  have hFirst : s.card ≤ 1 + t.card := by omega
  have hSecond : t.card ≤ 1 + s.card := by omega
  change |(s.card : ℝ) - t.card| ≤ (1 : ℝ)
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast hFirst, by exact_mod_cast hSecond⟩

/-- This upper tail for the retained count supplies the lower tail for
the number of uncolored classes carried into the next round. -/
theorem measureReal_roundKeptSlots_above_mean_le (reference : W ≃ U) (p : W → U → unitInterval)
    (arcs : Finset E) (source : E → A) (target : E → V) (label : E → C)
    (priorRejects : Finset E) (threshold : ℕ) (forbidden : A → Finset C)
    (hCapacity : ∀ (w : W) (c : U),
      (arcs.filter fun e => source e = w.val ∧ label e = c.val).card ≤ 2)
    (matchingDev coinDev : ℝ) (hMatching : 0 ≤ matchingDev) (hCoin : 0 ≤ coinDev) :
    let μ := roundLaw reference p
    let score (out : RoundOutcome W U) : ℝ :=
      (roundKeptSlots arcs source target label priorRejects threshold forbidden out).card
    let cost : ℝ := (2 + 4 * (threshold - 1) : ℕ)
    μ.real {out | matchingDev + coinDev ≤ score out - (∫ o, score o ∂μ)} ≤
      Real.exp (-(matchingDev ^ 2) / (2 * (W.card : ℝ) * cost ^ 2)) +
      Real.exp (-(coinDev ^ 2) / (2 * ((W.card : ℝ) * (1 / 4)))) := by
  dsimp only
  let kept := roundKeptSlots (W := W) (U := U) arcs source target label priorRejects threshold forbidden
  refine measureReal_round_score_above_mean_le reference p (fun out => (kept out).card)
    (2 + 4 * (threshold - 1) : ℕ) matchingDev coinDev _ hMatching
    (fun f a b bits => abs_card_roundKeptSlots_sub_swap_le f a b arcs source target label
      priorRejects threshold forbidden bits hCapacity) ?_
  intro f
  have hDepends (first second : W × U → Bool)
      (h : ∀ w : W, first (w, f w) = second (w, f w)) :
      ((kept (f, first)).card : ℝ) = (kept (f, second)).card := by
    have hKept : kept (f, first) = kept (f, second) :=
      roundKeptSlots_eq_of_selectedCoins_eq arcs source target label priorRejects threshold forbidden f first second h
    rw [hKept]
  have hMGF := hasSubgaussianMGF_roundCoin_score p f (fun bits => ((kept (f, bits)).card : ℝ))
    1 hDepends (fun w first second h =>
      abs_card_roundKeptSlots_sub_coin_le arcs source target label priorRejects threshold forbidden f w first second h)
  have hTail := hMGF.measure_ge_le hCoin
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    NNReal.coe_natCast, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] using hTail

end MolloyReed.DenseColoring
