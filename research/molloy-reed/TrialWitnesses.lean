import SparsificationProbability
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Uniform trial probabilities for finite certificates. In Section 7.1
of Molloy–Reed, certificates specify colors at given vertices and rounds. -/

namespace MolloyReed.Sparsification

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators

variable {V P : Type*} [Fintype V] [Fintype P] [Nonempty P]
variable [MeasurableSpace P] [MeasurableSingletonClass P]

/-- All coordinates in `s` receive their prescribed trial colors. -/
def prescribedTrials {t : ℕ} (s : Finset (V × Fin t)) (value : V × Fin t → P) :
    Set (V → Fin t → P) :=
  {x | ∀ j ∈ s, x j.1 j.2 = value j}

instance isProbabilityMeasure_uniformTrials (t : ℕ) :
    IsProbabilityMeasure (uniformTrials V P t) := by
  unfold uniformTrials
  infer_instance

/-- The probability of fixing any set of vertex-round pairs. -/
theorem measureReal_prescribedTrials {t : ℕ} (s : Finset (V × Fin t)) (value : V × Fin t → P) :
    (uniformTrials V P t).real (prescribedTrials s value) =
      (1 / (Fintype.card P : ℝ)) ^ s.card := by
  classical
  let slots (v : V) := (Finset.univ : Finset (Fin t)).filter fun i => (v, i) ∈ s
  have hFiber (v : V) : (slots v).card = (s.filter fun j => j.1 = v).card := by
    let emb : Fin t ↪ V × Fin t := ⟨fun i => (v, i), fun _ _ h => congrArg Prod.snd h⟩
    have hMap : (slots v).map emb = s.filter fun j => j.1 = v := by
      ext ⟨w, i⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, slots]
      constructor
      · rintro ⟨j, hj, heq⟩
        change (v, j) = (w, i) at heq
        cases heq
        exact ⟨hj, rfl⟩
      · rintro ⟨hj, rfl⟩
        exact ⟨i, hj, rfl⟩
    rw [← hMap, Finset.card_map]
  have hTotal : ∑ v, (slots v).card = s.card := by
    simp_rw [hFiber]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hRect : prescribedTrials s value =
      Set.univ.pi (fun v => (slots v : Set (Fin t)).pi fun i => {value (v, i)}) := by
    ext x
    simp [prescribedTrials, slots, Set.mem_pi, Prod.forall]
  rw [hRect, Measure.real, uniformTrials, Measure.pi_pi]
  simp_rw [Measure.pi_pi_finset, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hTotal]
  simp [one_div, ENNReal.toReal_pow]

/-- A union of certificates of equal size is bounded by their number
times the probability of each certificate. -/
theorem measureReal_prescribedTrials_biUnion_le {t : ℕ} {W : Type*} (witnesses : Finset W)
    (support : W → Finset (V × Fin t)) (value : W → V × Fin t → P)
    (k : ℕ) (hSize : ∀ w ∈ witnesses, (support w).card = k) :
    (uniformTrials V P t).real (⋃ w ∈ witnesses, prescribedTrials (support w) (value w)) ≤
      witnesses.card * (1 / (Fintype.card P : ℝ)) ^ k := by
  classical
  apply (measureReal_biUnion_finset_le witnesses _).trans
  simp only [measureReal_prescribedTrials]
  rw [Finset.sum_congr rfl (fun w hw => congrArg (fun n => (1 / (Fintype.card P : ℝ)) ^ n) (hSize w hw))]
  simp

variable [DecidableEq P] (G : SimpleGraph V) [DecidableRel G.Adj] (label : V → V → P)

/-- If a center receives at least `k` trial hits in one round, some
`k` neighbors must have chosen their respective edge colors. -/
theorem measureReal_trialHits_ge_le {t : ℕ} (i : Fin t) (c : V → Option P) (u : V) (k : ℕ) :
    (uniformTrials V P t).real {x | k ≤ (trialHits G label c (fun v => x v i) u).card} ≤
      ((G.degree u).choose k : ℝ) * (1 / (Fintype.card P : ℝ)) ^ k := by
  classical
  let witnesses := (G.neighborFinset u).powersetCard k
  let emb : V ↪ V × Fin t := ⟨fun v => (v, i), fun _ _ h => congrArg Prod.fst h⟩
  let support (s : Finset V) := s.map emb
  let value (_ : Finset V) (j : V × Fin t) := label u j.1
  have hSub : {x | k ≤ (trialHits G label c (fun v => x v i) u).card} ⊆
      ⋃ s ∈ witnesses, prescribedTrials (support s) (value s) := by
    intro x hx
    obtain ⟨s, hSubset, hCard⟩ := Finset.exists_subset_card_eq hx
    have hWitness : s ∈ witnesses := Finset.mem_powersetCard.mpr
      ⟨hSubset.trans (Finset.filter_subset _ _), hCard⟩
    refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hWitness, ?_⟩⟩
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp (hSubset hv)).2.2
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  simpa only [witnesses, Finset.card_powersetCard, G.card_neighborFinset_eq_degree] using
    measureReal_prescribedTrials_biUnion_le witnesses support value k (fun s hs => by
      rw [show support s = s.map emb from rfl, Finset.card_map]
      exact (Finset.mem_powersetCard.mp hs).2)

/-- Overloads require disjoint witnesses among the unfixed coordinates.
This bounds the intersection with the event specifying the fixed trials.
The colorings at the inspection times may depend on the trials. -/
theorem measureReal_joint_free_trialHits_ge_le [DecidableEq V] {t : ℕ} (centers : Finset V)
    (scheduled : V → Fin t) (state : (V → Fin t → P) → Fin t → V → Option P) (k : ℕ)
    (fixed : Finset (V × Fin t)) (fixedColor : V × Fin t → P)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v) :
    (uniformTrials V P t).real
      (prescribedTrials fixed fixedColor ∩ {x | ∀ u ∈ centers, k ≤
        ((trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed)).card}) ≤
      (∏ u : centers, ((G.degree u).choose k : ℝ)) *
        (1 / (Fintype.card P : ℝ)) ^ (fixed.card + centers.card * k) := by
  classical
  let choices (u : centers) := (G.neighborFinset u).powersetCard k
  let Witness := (u : centers) → ↥(choices u)
  let emb (u : centers) : V ↪ V × Fin t :=
    ⟨fun v => (v, scheduled u), fun _ _ h => congrArg Prod.fst h⟩
  let lifted (w : Witness) (u : centers) := (w u).val.map (emb u)
  let fresh (w : Witness) := Finset.univ.biUnion (lifted w)
  let witnesses := (Finset.univ : Finset Witness).filter fun w =>
    Disjoint fixed (fresh w) ∧ Pairwise (fun u v => Disjoint (lifted w u) (lifted w v))
  let support (w : Witness) := fixed ∪ fresh w
  let value (w : Witness) (j : V × Fin t) : P :=
    if j ∈ fixed then fixedColor j
    else if h : ∃ u, j ∈ lifted w u then label ↑(Classical.choose h) j.1 else fixedColor j
  have hSize (w : Witness) (hw : w ∈ witnesses) : (support w).card =
      fixed.card + centers.card * k := by
    obtain ⟨hDisjoint, hPair⟩ := (Finset.mem_filter.mp hw).2
    have hCard (u : centers) : (lifted w u).card = k := by
      rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp (w u).property).2
    change (fixed ∪ Finset.univ.biUnion (lifted w)).card = _
    rw [Finset.card_union_of_disjoint hDisjoint,
      Finset.card_biUnion (fun u _ v _ huv => hPair huv)]
    simp [hCard]
  have hWitnessCount : (witnesses.card : ℝ) ≤ ∏ u : centers, ((G.degree u).choose k : ℝ) := by
    have hCount : Fintype.card Witness = ∏ u : centers, (G.degree u).choose k := by
      change Fintype.card ((u : centers) → ↥(choices u)) = _
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe, choices, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    exact_mod_cast (Finset.card_le_univ witnesses).trans_eq hCount
  have hSub : (prescribedTrials fixed fixedColor ∩ {x | ∀ u ∈ centers, k ≤
        ((trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed)).card}) ⊆
      ⋃ w ∈ witnesses, prescribedTrials (support w) (value w) := by
    rintro x ⟨hFixed, hx⟩
    have hPick (u : centers) : ∃ a : ↥(choices u),
        a.val ⊆ (trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed) := by
      obtain ⟨s, hs, hCard⟩ := Finset.exists_subset_card_eq (hx u u.property)
      exact ⟨⟨s, Finset.mem_powersetCard.mpr
        ⟨hs.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), hCard⟩⟩, hs⟩
    choose pick hPick using hPick
    let w : Witness := pick
    have hHit (u : centers) (j : V × Fin t) (hj : j ∈ lifted w u) :
        j ∉ fixed ∧ G.Adj u j.1 ∧ x j.1 j.2 = label u j.1 := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hj
      change (v, scheduled u) = j at heq
      cases heq
      obtain ⟨hHit, hFree⟩ := Finset.mem_filter.mp (hPick u hv)
      obtain ⟨hAdj, _, hColor⟩ := Finset.mem_filter.mp hHit
      exact ⟨hFree, (G.mem_neighborFinset _ _).mp hAdj, hColor⟩
    have hDisjoint : Disjoint fixed (fresh w) := by
      refine Finset.disjoint_left.mpr fun j hFixed' hFresh => ?_
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hFresh
      exact (hHit u j hu).1 hFixed'
    have hPair : Pairwise (fun u v => Disjoint (lifted w u) (lifted w v)) := by
      intro u v huv
      refine Finset.disjoint_left.mpr fun j hu hv => ?_
      obtain ⟨_, adjU, colorU⟩ := hHit u j hu
      obtain ⟨_, adjV, colorV⟩ := hHit v j hv
      exact uniqueLabel j.1 u v adjU adjV (fun h => huv (Subtype.ext h)) (colorU.symm.trans colorV)
    have hw : w ∈ witnesses := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDisjoint, hPair⟩
    refine Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, ?_⟩⟩
    intro j hj
    have hj' : j ∈ fixed ∪ fresh w := hj
    change x j.1 j.2 = value w j
    by_cases hF : j ∈ fixed
    · simpa only [value, if_pos hF] using (hFixed j hF)
    · have hFresh := (Finset.mem_union.mp hj').resolve_left hF
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hFresh
      have hFound : ∃ u, j ∈ lifted w u := ⟨u, hu⟩
      dsimp only [value]
      rw [if_neg hF, dif_pos hFound]
      exact (hHit _ j (Classical.choose_spec hFound)).2.2
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans <|
    (measureReal_prescribedTrials_biUnion_le witnesses support value _ hSize).trans <|
      mul_le_mul_of_nonneg_right hWitnessCount (pow_nonneg (by positivity) _)

/-- For each center, `k` further hits cost a factor at most `1/k!`,
uniformly over any prescribed choices at the other coordinates. -/
theorem measureReal_joint_free_trialHits_le_factorial [DecidableEq V] {t : ℕ} (centers : Finset V)
    (scheduled : V → Fin t) (state : (V → Fin t → P) → Fin t → V → Option P) (k : ℕ)
    (fixed : Finset (V × Fin t)) (fixedColor : V × Fin t → P)
    (uniqueLabel : ∀ v u w, G.Adj u v → G.Adj w v → u ≠ w → label u v ≠ label w v)
    (degreeBound : ∀ u ∈ centers, G.degree u ≤ Fintype.card P) :
    (uniformTrials V P t).real
      (prescribedTrials fixed fixedColor ∩ {x | ∀ u ∈ centers, k ≤
        ((trialHits G label (state x (scheduled u)) (fun v => x v (scheduled u)) u).filter
          (fun v => (v, scheduled u) ∉ fixed)).card}) ≤
      (uniformTrials V P t).real (prescribedTrials fixed fixedColor) *
        (1 / (k.factorial : ℝ)) ^ centers.card := by
  classical
  let p : ℝ := 1 / (Fintype.card P : ℝ)
  have hp : 0 ≤ p := by positivity
  have hChoose (u : centers) : ((G.degree u).choose k : ℝ) * p ^ k ≤ 1 / (k.factorial : ℝ) := by
    have hDeg : (G.degree u : ℝ) ≤ Fintype.card P := by exact_mod_cast degreeBound u u.property
    have hQ : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    calc
      ((G.degree u).choose k : ℝ) * p ^ k ≤
          (((Fintype.card P : ℝ) ^ k / (k.factorial : ℝ)) * p ^ k) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
        apply (Nat.choose_le_pow_div k _).trans
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDeg _) (by positivity)
      _ = 1 / (k.factorial : ℝ) := by
        dsimp only [p]
        rw [one_div_pow]
        field_simp
  have hProd : (∏ u : centers, ((G.degree u).choose k : ℝ) * p ^ k) ≤
      (1 / (k.factorial : ℝ)) ^ centers.card := by
    calc
      (∏ u : centers, ((G.degree u).choose k : ℝ) * p ^ k) ≤
          ∏ _ : centers, (1 / (k.factorial : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => mul_nonneg (by positivity) (pow_nonneg hp _))
          (fun u _ => hChoose u)
      _ = _ := by simp
  refine (measureReal_joint_free_trialHits_ge_le G label centers scheduled state k fixed
    fixedColor uniqueLabel).trans ?_
  rw [measureReal_prescribedTrials]
  change (∏ u : centers, ((G.degree u).choose k : ℝ)) * p ^ (fixed.card + centers.card * k) ≤ _
  rw [pow_add, Nat.mul_comm centers.card k, pow_mul]
  have hSplit : (∏ u : centers, ((G.degree u).choose k : ℝ)) * (p ^ fixed.card * (p ^ k) ^ centers.card) =
      p ^ fixed.card * ∏ u : centers, ((G.degree u).choose k : ℝ) * p ^ k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    ring
  rw [hSplit]
  exact mul_le_mul_of_nonneg_left hProd (pow_nonneg hp _)

end MolloyReed.Sparsification
