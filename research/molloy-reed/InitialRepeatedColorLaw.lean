import InitialPalette
import InitialSelectionPruning

/-! The repeated-color tail for the actual class partition, with the
palette and omission sizes supplied by the regular-graph construction. -/

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupFintype InitialClassPartition.groupDecidableEq

scoped instance assignmentEmbeddingMeasurableSpace {S T : Type*} : MeasurableSpace (S ↪ T) := ⊤

scoped instance assignmentEmbeddingMeasurableSingleton {S T : Type*} :
    MeasurableSingletonClass (S ↪ T) := ⟨fun _ => trivial⟩

private instance assignmentPermutationNonempty (S : Type*) : Nonempty (S ↪ S) :=
  ⟨Function.Embedding.refl S⟩

abbrev InitialSample (P : InitialClassPartition G d) (label : V → V → Fin (d + 1)) (gap limit : ℕ) :=
  (∀ j, P.Slot j ↪ P.Slot j) × (∀ j, P.Slot j ↪ P.Palette label gap limit j)

/-- Omission permutations and palette assignments are independently
uniform, each within its group. -/
noncomputable def initialLaw (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j)) :
    Measure (P.InitialSample label gap limit) := by
  letI (j : P.Group) : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  exact (uniformGroups P.Slot P.Slot).prod (uniformGroups P.Slot (P.Palette label gap limit))

instance (P : InitialClassPartition G d) (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j)) :
    IsProbabilityMeasure (P.initialLaw label gap limit fit) := by
  let assignmentNonempty (j : P.Group) : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  unfold initialLaw
  infer_instance

abbrev GroupSample (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (j : P.Group) :=
  (P.Slot j ↪ P.Slot j) × (P.Slot j ↪ P.Palette label gap limit j)

/-- Regroup the two assignments as one coordinate per group. -/
def groupSampleEquiv (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) : (∀ j, P.GroupSample label gap limit j) ≃ P.InitialSample label gap limit where
  toFun s := (fun j => (s j).1, fun j => (s j).2)
  invFun s j := (s.1 j, s.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each group independently draws its omission permutation and its
palette assignment. -/
noncomputable def groupSampleLaw (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j))
    (j : P.Group) : Measure (P.GroupSample label gap limit j) := by
  letI : Nonempty (P.Slot j ↪ P.Palette label gap limit j) := Function.Embedding.nonempty_of_card_le (fit j)
  exact (uniformInjection (P.Slot j) (P.Slot j)).prod (uniformInjection (P.Slot j) (P.Palette label gap limit j))

instance (P : InitialClassPartition G d) (label : V → V → Fin (d + 1)) (gap limit : ℕ)
    (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j)) (j : P.Group) :
    IsProbabilityMeasure (P.groupSampleLaw label gap limit fit j) := by
  let : Nonempty (P.Slot j ↪ P.Palette label gap limit j) := Function.Embedding.nonempty_of_card_le (fit j)
  unfold groupSampleLaw
  infer_instance

private theorem singleton_pi {I : Type*} {T : I → Type*} (s : ∀ j, T j) :
    ({s} : Set (∀ j, T j)) = Set.univ.pi (fun j => {s j}) := by
  ext z
  simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies, funext_iff]

/-- Regrouping the samples preserves the Phase 1 law. -/
theorem map_groupSampleEquiv_pi (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit : ℕ) (fit : ∀ j, Fintype.card (P.Slot j) ≤ Fintype.card (P.Palette label gap limit j)) :
    (Measure.pi (P.groupSampleLaw label gap limit fit)).map (P.groupSampleEquiv label gap limit) =
      P.initialLaw label gap limit fit := by
  let assignmentNonempty (j : P.Group) : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  let μ (j : P.Group) := uniformInjection (P.Slot j) (P.Slot j)
  let ν (j : P.Group) := uniformInjection (P.Slot j) (P.Palette label gap limit j)
  let e := P.groupSampleEquiv label gap limit
  apply Measure.ext_of_singleton
  intro s
  change (Measure.pi (fun j => (μ j).prod (ν j))).map e {s} = (Measure.pi μ).prod (Measure.pi ν) {s}
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton s)]
  have hPre : e ⁻¹' {s} = {e.symm s} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.eq_symm_apply]
  rw [hPre, singleton_pi (e.symm s), Measure.pi_pi, ← Set.singleton_prod_singleton, Measure.prod_prod,
    singleton_pi s.1, singleton_pi s.2,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  change (μ j).prod (ν j) {(s.1 j, s.2 j)} = μ j {s.1 j} * ν j {s.2 j}
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

/-- The true colors left after class omission and initial conflict and
reject removal. -/
noncomputable def initialTruePaint (P : InitialClassPartition G d) (label : V → V → Fin (d + 1))
    (gap limit F : ℕ) (seed : ∀ j, Finset (P.Slot j)) (sample : P.InitialSample label gap limit)
    (v : V) : Option (Fin (d + 1)) :=
  truePaintAfterInitialPruning G P.vertices P.classOf label
    (classesAfterOmission seed sample.1) (P.paletteEmbedding label gap limit)
    (2 * (101 + F) * (20000 * F ^ 2)) sample.2 (P.classOf v)

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- One fixed choice of seeds works for every neighborhood that needs
repeated colors. The failure bound depends only on the degree and the
targets for clean colors and erased colors. -/
theorem exists_seed_repeatedColors_tail (P : InitialClassPartition G d)
    (label : V → V → Fin (d + 1)) (gap limit : ℕ) (reg : G.IsRegularOfDegree d)
    (large : 4000000 ≤ d) (hd : 0 < d)
    (smallGap : 2000000 * gap ≤ d) (smallLimit : 2 * limit ≤ d)
    (enough : 28 * gap * (limit + 4 * gap + 1) + 13 * gap ≤ d)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (F n t : ℕ) (hF : 0 < F) (fraction : d + 1 ≤ F * n)
    (target : 4 * (t : ℝ) ≤ ((d : ℝ) ^ 2 / 144000000) *
      (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2) :
    let fit := fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).1
    ∃ seed : ∀ j, Finset (P.Slot j),
      (∀ j, (seed j).card = if P.dense j then d / 5000 else 0) ∧
      ∀ x, P.needsRepeatedColors x →
        (P.initialLaw label gap limit fit).real {sample | (InitialRejects.repeatedColorsIn
          (P.initialTruePaint label gap limit F seed sample) (G.neighborFinset x) Finset.univ).card < t - n} ≤
          Real.exp (-(d : ℝ) / (512 * (144000000 : ℝ) ^ 2)) +
            (Real.exp (-((t : ℝ) ^ 2) / (131144 * (d : ℝ))) + 2 * (3 / 4 : ℝ) ^ n) := by
  classical
  let fit := fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).1
  let assignmentNonempty (j : P.Group) : Nonempty (P.Slot j ↪ P.Palette label gap limit j) :=
    Function.Embedding.nonempty_of_card_le (fit j)
  have hPaletteLower (j : P.Group) :
      d - (d / 250000 + d / 100000) ≤ Fintype.card (P.Palette label gap limit j) :=
    (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).2.1
  have hPaletteHalf (j : P.Group) : (d : ℝ) / 2 ≤ (Fintype.card (P.Palette label gap limit j) : ℝ) := by
    have hj := hPaletteLower j
    have hHalf : d ≤ 2 * Fintype.card (P.Palette label gap limit j) := by omega
    have hr : (d : ℝ) ≤ 2 * (Fintype.card (P.Palette label gap limit j) : ℝ) := by exact_mod_cast hHalf
    linarith
  let paletteNonempty (j : P.Group) : Nonempty (P.Palette label gap limit j) :=
    Fintype.card_pos_iff.mp (by
      have hj := hPaletteLower j
      omega)
  obtain ⟨seed, hCounts, hDense, hSlack⟩ := P.exists_omissionSeed label gap limit (by omega) reg
    smallGap smallLimit enough
  refine ⟨seed, hCounts, ?_⟩
  intro x hx
  let pairs := P.neighborhoodPairs x
  let common := sharedPairColors (A := P.Slot) (P.paletteEmbedding label gap limit) Finset.univ
  let N := G.neighborFinset x
  have hCardN : N.card = d := reg.degree_eq x
  have hPairs : d ^ 2 ≤ 144000000 * pairs.card := P.card_neighborhoodPairs reg large x hx
  have hReal : (d : ℝ) ^ 2 ≤ 144000000 * (pairs.card : ℝ) := by exact_mod_cast hPairs
  have hCount : (d : ℝ) ^ 2 / 144000000 ≤ (pairs.card : ℝ) :=
    (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hNonempty : pairs.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    rw [Nat.le_zero.mp h, mul_zero] at hPairs
    exact (Nat.not_le_of_lt (Nat.pow_pos hd)) hPairs)
  have hPair (p : Sigma P.Slot × Sigma P.Slot) (hp : p ∈ pairs) :
      p.1 ∈ N.image P.classOf ∧ p.2 ∈ N.image P.classOf ∧ p.1.1 ≠ p.2.1 ∧
        ¬ ClassAdjacent G P.vertices p.1 p.2 := mem_stronglyNonadjacentNeighborhoodPairs.mp hp
  have hTarget : 4 * (t : ℝ) ≤ (pairs.card : ℝ) *
      (((d / 2 : ℕ) : ℝ) * (Real.exp (20 * Real.log (1 / 10000)) / ((d + 1 : ℕ) : ℝ) ^ 2)) / 2 :=
    target.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCount (by positivity)) (by norm_num))
  have hTail := measureReal_few_trueRepeated_after_initial_selection_and_pruning_le
    G P.vertices P.classOf P.belongs P.cover (fun q => (P.class_properties q).1)
    (fun q => (P.class_properties q).2) label proper symmetric (P.paletteEmbedding label gap limit)
    N Finset.univ pairs seed common d F n t hd hF (fun v => (reg.degree_eq v).le) hCardN.le
    (fun j => by rw [hCounts j]; split_ifs <;> omega) hDense hPaletteHalf fit hNonempty
    (fun p hp => (hPair p hp).2.2.1) (fun p hp => (hPair p hp).2.2.2)
    (fun p hp => ⟨(hPair p hp).1, (hPair p hp).2.1⟩) (fun _ _ => Finset.subset_univ _)
    (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using fraction)
    (fun _ _ _ ha => (mem_sharedPairColors.mp ha).2) (d / 2) (d + 1)
    (fun p _ => card_sharedPairColors_half_degree d (by omega) (P.paletteEmbedding label gap limit) hPaletteLower p)
    (fun j => (P.palette_bounds label gap limit hd reg smallGap smallLimit enough j).2.2)
    (1 / 10000) (by norm_num) (by norm_num) hSlack hTarget
  refine hTail.trans (add_le_add ?_ (le_refl _))
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ Real.exp (-(((d : ℝ) ^ 2 / 144000000) ^ 2) / (512 * (d : ℝ) ^ 3)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      apply neg_le_neg
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hCount 2) (by positivity)
    _ = _ := by
      congr 1
      field_simp [hD.ne']

end MolloyReed.RandomClassColors.InitialClassPartition
