import PermutationExposure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A lower bound for one eligible pair contributing a repeated color in
the initial Molloy–Reed coloring, §4, Lemma 4.4. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory ProbabilityTheory

section Marginals

variable {A C P : Type*} [Fintype C] [Fintype (A ↪ C)] [Nonempty (A ↪ C)]
variable [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]

/-- Every allowed color has the same marginal probability at a class. -/
theorem measureReal_at_eq (s : A) (a : C) :
    (uniformInjection A C).real {f | f s = a} = 1 / (Fintype.card C : ℝ) := by
  classical
  let _ : Fintype (Unit ↪ C) := Fintype.ofFinite _
  let site : Unit ↪ A := ⟨fun _ => s, fun _ _ _ => Subsingleton.elim _ _⟩
  let color : Unit ↪ C := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
  have hEvent : {f : A ↪ C | ∀ i, f (site i) = color i} = {f | f s = a} := by
    ext f
    constructor
    · exact fun h => h ()
    · exact fun h _ => h
  have h := measureReal_prescribed_injection site color
  rwa [hEvent, Fintype.card_unit, Nat.descFactorial_one] at h

/-- Since the assignment is injective, the events that different classes
receive the same given color are disjoint. -/
theorem measureReal_avoid_color_eq [DecidableEq A] (blocked : Finset A) (a : C) :
    (uniformInjection A C).real {f | ∀ s ∈ blocked, f s ≠ a} =
      1 - (blocked.card : ℝ) / (Fintype.card C : ℝ) := by
  let hit (s : A) : Set (A ↪ C) := {f | f s = a}
  let used := ⋃ s ∈ blocked, hit s
  have hDisj : Set.PairwiseDisjoint (blocked : Set A) hit := by
    intro u _ v _ hne
    apply Set.disjoint_left.mpr
    intro f hfu hfv
    exact hne (f.injective (hfu.trans hfv.symm))
  have hUsed : (uniformInjection A C).real used =
      (blocked.card : ℝ) / (Fintype.card C : ℝ) := by
    rw [show used = ⋃ s ∈ blocked, hit s from rfl,
      measureReal_biUnion_finset hDisj (fun s _ => (Set.to_countable (hit s)).measurableSet)]
    simp_rw [show ∀ s, (uniformInjection A C).real (hit s) = 1 / (Fintype.card C : ℝ)
      from fun s => measureReal_at_eq s a]
    simp [div_eq_mul_inv]
  have hEvent : {f : A ↪ C | ∀ s ∈ blocked, f s ≠ a} = usedᶜ := by
    ext f
    simp [used, hit, Set.mem_compl_iff]
  rw [hEvent, probReal_compl_eq_one_sub (Set.to_countable used).measurableSet, hUsed]

private theorem one_sub_ge_exp_of_slack {slack x : ℝ}
    (hSlack : 0 < slack) (hHalf : slack ≤ 1 / 2) (hx : 0 ≤ x) (hcap : x ≤ 1 - slack) :
    Real.exp (-((-2 * Real.log slack) * x)) ≤ 1 - x := by
  let u := x / (1 - slack)
  have hDen : 0 < 1 - slack := by linarith
  have hu0 : 0 ≤ u := div_nonneg hx hDen.le
  have hu1 : u ≤ 1 := (div_le_one hDen).mpr hcap
  have hu2 : u ≤ 2 * x := calc
    _ ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    _ = _ := by ring
  have hMix : (1 - u) * 1 + u * slack = 1 - x := by
    have h : u * (1 - slack) = x := div_mul_cancel₀ x hDen.ne'
    linarith
  have hLog := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show slack ∈ Set.Ioi 0 from hSlack) (sub_nonneg.mpr hu1) hu0 (by ring : (1 - u) + u = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hMix] at hLog
  have hNonpos : Real.log slack ≤ 0 := Real.log_nonpos hSlack.le (by linarith)
  calc
    _ = Real.exp ((2 * x) * Real.log slack) := by
      congr 1
      ring
    _ ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_right hu2 hNonpos).trans hLog)
    _ = _ := Real.exp_log (by linarith)

/-- The chance that all designated classes avoid a color is bounded below
even when the color is absent from this group's allowed palette. -/
theorem measureReal_avoid_global_color_ge [DecidableEq A] (color : C ↪ P)
    (blocked : Finset A) (a : P) (slack : ℝ) (hSlack : 0 < slack) (hHalf : slack ≤ 1 / 2)
    (hcap : (blocked.card : ℝ) / (Fintype.card C : ℝ) ≤ 1 - slack) :
    Real.exp (-((-2 * Real.log slack) * ((blocked.card : ℝ) / (Fintype.card C : ℝ)))) ≤
      (uniformInjection A C).real {f | ∀ s ∈ blocked, color (f s) ≠ a} := by
  by_cases ha : ∃ c : C, color c = a
  · obtain ⟨c, hc⟩ := ha
    have hEvent : {f : A ↪ C | ∀ s ∈ blocked, color (f s) ≠ a} =
        {f | ∀ s ∈ blocked, f s ≠ c} := by
      ext f
      simp only [Set.mem_ofPred_eq, ← hc]
      exact ⟨fun h s hs he => h s hs (congrArg color he),
        fun h s hs he => h s hs (color.injective he)⟩
    rw [hEvent, measureReal_avoid_color_eq]
    exact one_sub_ge_exp_of_slack hSlack hHalf (by positivity) hcap
  · have hEvent : {f : A ↪ C | ∀ s ∈ blocked, color (f s) ≠ a} = Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun s _ h => ha ⟨f s, h⟩
    rw [hEvent, probReal_univ, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hRate : 0 ≤ -2 * Real.log slack :=
      mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hSlack.le (by linarith))
    have he : (0 : ℝ) ≤ (-2 * Real.log slack) * ((blocked.card : ℝ) / (Fintype.card C : ℝ)) := by positivity
    linarith

end Marginals

section Pairs

variable {J P : Type*} [Fintype J] [DecidableEq J] {A C : J → Type*}
variable [∀ j, Fintype (C j)] [∀ j, DecidableEq (A j)]
variable [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

/-- Force one color on two classes in distinct groups. Check the avoidance
conditions only in the other groups, since injectivity already excludes
that color from every other class in the two forced groups. -/
def cleanPair (color : ∀ j, C j ↪ P) {i j : J} (s : A i) (t : A j)
    (blocked : ∀ k, Finset (A k)) (a : P) : Set (∀ k, A k ↪ C k) :=
  {f | color i (f i s) = a ∧ color j (f j t) = a ∧
    ∀ k, k ≠ i → k ≠ j → ∀ w ∈ blocked k, color k (f k w) ≠ a}

/-- A prescribed common color has a uniform lower probability of appearing
as a clean repeated color, even with different permitted palettes. -/
theorem measureReal_cleanPair_ge (color : ∀ j, C j ↪ P) {i j : J} (hne : i ≠ j)
    (s : A i) (t : A j) (blocked : ∀ k, Finset (A k)) (a : P)
    (commonI : ∃ ci : C i, color i ci = a) (commonJ : ∃ cj : C j, color j cj = a)
    (slack budget : ℝ) (hSlack : 0 < slack) (hHalf : slack ≤ 1 / 2)
    (hcap : ∀ k, k ≠ i → k ≠ j →
      ((blocked k).card : ℝ) / (Fintype.card (C k) : ℝ) ≤ 1 - slack)
    (hbudget : (∑ k ∈ (Finset.univ.erase i).erase j,
      ((blocked k).card : ℝ) / (Fintype.card (C k) : ℝ)) ≤ budget) :
    Real.exp (-((-2 * Real.log slack) * budget)) / ((Fintype.card (C i) : ℝ) * (Fintype.card (C j) : ℝ)) ≤
      (uniformGroups A C).real (cleanPair color s t blocked a) := by
  obtain ⟨ci, hci⟩ := commonI
  obtain ⟨cj, hcj⟩ := commonJ
  let groupEvent (k : J) : Set (A k ↪ C k) :=
    if h : k = i then {f | f (cast (congrArg A h.symm) s) = cast (congrArg C h.symm) ci}
    else if h' : k = j then {f | f (cast (congrArg A h'.symm) t) = cast (congrArg C h'.symm) cj}
    else {f | ∀ w ∈ blocked k, color k (f w) ≠ a}
  have hEvent : cleanPair color s t blocked a = Set.univ.pi groupEvent := by
    ext f
    simp only [cleanPair, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hf k
      by_cases hi : k = i
      · subst k
        simpa [groupEvent, ← hci, (color i).apply_eq_iff_eq] using hf.1
      by_cases hj : k = j
      · subst k
        simpa [groupEvent, hi, ← hcj, (color j).apply_eq_iff_eq] using hf.2.1
      · simpa [groupEvent, hi, hj] using hf.2.2 k hi hj
    · intro hf
      refine ⟨?_, ?_, ?_⟩
      · have h : f i s = ci := by simpa [groupEvent] using hf i
        rw [h, hci]
      · have h : f j t = cj := by simpa [groupEvent, hne.symm] using hf j
        rw [h, hcj]
      · intro k hi hj
        simpa [groupEvent, hi, hj] using hf k
  let mass (k : J) := (uniformInjection (A k) (C k)).real (groupEvent k)
  let other := (Finset.univ.erase i).erase j
  let ratio (k : J) := ((blocked k).card : ℝ) / (Fintype.card (C k) : ℝ)
  have hI : mass i = 1 / (Fintype.card (C i) : ℝ) := by
    simpa [mass, groupEvent] using measureReal_at_eq s ci
  have hJ : mass j = 1 / (Fintype.card (C j) : ℝ) := by
    simpa [mass, groupEvent, hne.symm] using measureReal_at_eq t cj
  have hOther : Real.exp (-((-2 * Real.log slack) * budget)) ≤ ∏ k ∈ other, mass k := calc
    _ ≤ Real.exp (∑ k ∈ other, -((-2 * Real.log slack) * ratio k)) := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hRate : 0 ≤ -2 * Real.log slack :=
        mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hSlack.le (by linarith))
      exact neg_le_neg (mul_le_mul_of_nonneg_left hbudget hRate)
    _ = ∏ k ∈ other, Real.exp (-((-2 * Real.log slack) * ratio k)) := Real.exp_sum _ _
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
      intro k hk
      obtain ⟨hj, hk'⟩ := Finset.mem_erase.mp hk
      have hi := (Finset.mem_erase.mp hk').1
      have h := measureReal_avoid_global_color_ge (color k) (blocked k) a slack hSlack hHalf (hcap k hi hj)
      simpa [mass, groupEvent, hi, hj, ratio] using h
  rw [hEvent, uniformGroups, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  change Real.exp (-((-2 * Real.log slack) * budget)) / _ ≤ ∏ k, mass k
  have hjMem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase Finset.univ mass (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) mass hjMem, hI, hJ]
  calc
    _ = (1 / (Fintype.card (C i) : ℝ)) *
        ((1 / (Fintype.card (C j) : ℝ)) * Real.exp (-((-2 * Real.log slack) * budget))) := by
      rw [← mul_assoc, one_div_mul_one_div, one_div_mul_eq_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOther (by positivity)) (by positivity)

/-- The events for distinct common colors are disjoint, so the probability
of a repeated color grows linearly with the size of the shared palette. -/
theorem measureReal_cleanPair_some_ge (color : ∀ j, C j ↪ P) {i j : J} (hne : i ≠ j)
    (s : A i) (t : A j) (blocked : ∀ k, Finset (A k)) (common : Finset P)
    (available : ∀ a ∈ common, (∃ ci : C i, color i ci = a) ∧ ∃ cj : C j, color j cj = a)
    (slack budget : ℝ) (hSlack : 0 < slack) (hHalf : slack ≤ 1 / 2)
    (hcap : ∀ k, k ≠ i → k ≠ j →
      ((blocked k).card : ℝ) / (Fintype.card (C k) : ℝ) ≤ 1 - slack)
    (hbudget : (∑ k ∈ (Finset.univ.erase i).erase j,
      ((blocked k).card : ℝ) / (Fintype.card (C k) : ℝ)) ≤ budget) :
    (common.card : ℝ) *
      (Real.exp (-((-2 * Real.log slack) * budget)) / ((Fintype.card (C i) : ℝ) * (Fintype.card (C j) : ℝ))) ≤
      (uniformGroups A C).real {f | ∃ a ∈ common, f ∈ cleanPair color s t blocked a} := by
  let events := cleanPair color s t blocked
  have hDisj : Set.PairwiseDisjoint (common : Set P) events := by
    intro a _ b _ hne
    apply Set.disjoint_left.mpr
    intro f ha hb
    exact hne (ha.1.symm.trans hb.1)
  have hUnion : {f | ∃ a ∈ common, f ∈ cleanPair color s t blocked a} =
      ⋃ a ∈ common, events a := by
    ext f
    simp [events]
  rw [hUnion, measureReal_biUnion_finset hDisj (fun a _ => (Set.to_countable (events a)).measurableSet)]
  calc
    _ = ∑ _ ∈ common,
        Real.exp (-((-2 * Real.log slack) * budget)) / ((Fintype.card (C i) : ℝ) * (Fintype.card (C j) : ℝ)) := by simp
    _ ≤ _ := Finset.sum_le_sum fun a ha =>
      measureReal_cleanPair_ge color hne s t blocked a (available a ha).1 (available a ha).2 slack budget hSlack hHalf hcap hbudget

/-- The successful pairs in a specified collection for one assignment. -/
noncomputable def cleanPairs (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j) :
    Finset (Sigma A × Sigma A) :=
  open Classical in
  pairs.filter fun p => ∃ a ∈ common p, f ∈ cleanPair color p.1.2 p.2.2 (blocked p) a

/-- Summing the pair probabilities gives a linear expected count when
there are quadratically many eligible pairs and a large shared palette. -/
theorem integral_cleanPairs_card_ge [∀ k, Nonempty (C k)]
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (available : ∀ p ∈ pairs, ∀ a ∈ common p,
      (∃ ci : C p.1.1, color p.1.1 ci = a) ∧ ∃ cj : C p.2.1, color p.2.1 cj = a)
    (lower upper : ℕ) (hLower : ∀ p ∈ pairs, lower ≤ (common p).card)
    (hUpper : ∀ k, Fintype.card (C k) ≤ upper) (slack budget : ℝ) (hSlack : 0 < slack) (hHalf : slack ≤ 1 / 2)
    (hcap : ∀ p ∈ pairs, ∀ k, k ≠ p.1.1 → k ≠ p.2.1 →
      ((blocked p k).card : ℝ) / (Fintype.card (C k) : ℝ) ≤ 1 - slack)
    (hbudget : ∀ p ∈ pairs, (∑ k ∈ (Finset.univ.erase p.1.1).erase p.2.1,
      ((blocked p k).card : ℝ) / (Fintype.card (C k) : ℝ)) ≤ budget) :
    (pairs.card : ℝ) * ((lower : ℝ) * (Real.exp (-((-2 * Real.log slack) * budget)) / (upper : ℝ) ^ 2)) ≤
      ∫ f, ((cleanPairs color pairs blocked common f).card : ℝ) ∂(uniformGroups A C) := by
  classical
  let law := uniformGroups A C
  let event (p : Sigma A × Sigma A) : Set (∀ j, A j ↪ C j) :=
    {f | ∃ a ∈ common p, f ∈ cleanPair color p.1.2 p.2.2 (blocked p) a}
  have hMeas (p : Sigma A × Sigma A) : MeasurableSet (event p) :=
    (Set.to_countable _).measurableSet
  have hCount (f : ∀ j, A j ↪ C j) :
      ((cleanPairs color pairs blocked common f).card : ℝ) =
        ∑ p ∈ pairs, (event p).indicator (1 : (∀ j, A j ↪ C j) → ℝ) f := by
    simp only [Set.indicator_apply, Pi.one_apply]
    exact (Finset.sum_boole _ _).symm
  have hIntegral :
      (∫ f, ((cleanPairs color pairs blocked common f).card : ℝ) ∂law) =
        ∑ p ∈ pairs, law.real (event p) := by
    simp_rw [hCount]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun p _ => integral_indicator_one (hMeas p)
    · exact fun p _ => (integrable_const (1 : ℝ)).indicator (hMeas p)
  have hProbability (p : Sigma A × Sigma A) (hp : p ∈ pairs) :
      (lower : ℝ) * (Real.exp (-((-2 * Real.log slack) * budget)) / (upper : ℝ) ^ 2) ≤ law.real (event p) := by
    have hI : (0 : ℝ) < Fintype.card (C p.1.1) := by exact_mod_cast Fintype.card_pos
    have hJ : (0 : ℝ) < Fintype.card (C p.2.1) := by exact_mod_cast Fintype.card_pos
    have hBound (k : J) : (Fintype.card (C k) : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hUpper k
    have hDen : (Fintype.card (C p.1.1) : ℝ) * (Fintype.card (C p.2.1) : ℝ) ≤ (upper : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hBound _) (hBound _) hJ.le (hI.le.trans (hBound _))
    have hSize : (lower : ℝ) ≤ ((common p).card : ℝ) := by exact_mod_cast hLower p hp
    calc
      _ ≤ ((common p).card : ℝ) *
          (Real.exp (-((-2 * Real.log slack) * budget)) / (upper : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hSize (by positivity)
      _ ≤ ((common p).card : ℝ) * (Real.exp (-((-2 * Real.log slack) * budget)) /
          ((Fintype.card (C p.1.1) : ℝ) * (Fintype.card (C p.2.1) : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (mul_pos hI hJ) hDen) (by positivity)
      _ ≤ _ := measureReal_cleanPair_some_ge color (different p hp) p.1.2 p.2.2 (blocked p)
        (common p) (available p hp) slack budget hSlack hHalf (hcap p hp) (hbudget p hp)
  rw [hIntegral]
  calc
    _ = ∑ _ ∈ pairs, (lower : ℝ) * (Real.exp (-((-2 * Real.log slack) * budget)) / (upper : ℝ) ^ 2) := by simp
    _ ≤ _ := Finset.sum_le_sum hProbability

end Pairs

section PairCounts

variable {J P : Type*} {A C : J → Type*}

/-- When all other neighboring classes are blocked, the two designated
classes are the only occurrences of the color among those neighbors. -/
theorem cleanPair_unique_neighbor_sites (color : ∀ j, C j ↪ P)
    {i j : J} {s : A i} {t : A j} {blocked : ∀ k, Finset (A k)} {a : P}
    {f : ∀ k, A k ↪ C k} (hPair : f ∈ cleanPair color s t blocked a)
    (w : Sigma A) (hBlocked : w.1 ≠ i → w.1 ≠ j → w.2 ∈ blocked w.1)
    (hColor : color w.1 (f w.1 w.2) = a) :
    w = ⟨i, s⟩ ∨ w = ⟨j, t⟩ := by
  obtain ⟨k, w⟩ := w
  by_cases hi : k = i
  · subst k
    exact Or.inl (congrArg (Sigma.mk i)
      ((f i).injective ((color i).injective (hColor.trans hPair.1.symm))))
  by_cases hj : k = j
  · subst k
    exact Or.inr (congrArg (Sigma.mk j)
      ((f j).injective ((color j).injective (hColor.trans hPair.2.1.symm))))
  exact (hPair.2.2 k hi hj w (hBlocked hi hj) hColor).elim

/-- Distinct colors contributed by the successful pairs. -/
noncomputable def cleanRepeatedColors [DecidableEq P] (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j) : Finset P :=
  (cleanPairs color pairs blocked common f).image fun p => color p.1.1 (f p.1.1 p.1.2)

/-- A color contributes precisely when it is clean on some eligible pair. -/
theorem mem_cleanRepeatedColors [DecidableEq P] (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j) (a : P) :
    a ∈ cleanRepeatedColors color pairs blocked common f ↔
      ∃ p ∈ pairs, a ∈ common p ∧ f ∈ cleanPair color p.1.2 p.2.2 (blocked p) a := by
  classical
  constructor
  · intro ha
    obtain ⟨p, hp, hpA⟩ := Finset.mem_image.mp ha
    obtain ⟨hpPairs, b, hb, hClean⟩ := Finset.mem_filter.mp hp
    have hab : b = a := hClean.1.symm.trans hpA
    subst b
    exact ⟨p, hpPairs, hb, hClean⟩
  · rintro ⟨p, hpPairs, ha, hClean⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpPairs, a, ha, hClean⟩, hClean.1⟩

/-- Clean-pair membership depends only on where the specified color occurs. -/
theorem mem_cleanPair_congr (color : ∀ j, C j ↪ P) {i j : J} (s : A i) (t : A j)
    (blocked : ∀ k, Finset (A k)) (a : P) {f g : ∀ j, A j ↪ C j}
    (left : color i (f i s) = a ↔ color i (g i s) = a)
    (right : color j (f j t) = a ↔ color j (g j t) = a)
    (agree : ∀ k, k ≠ i → k ≠ j → ∀ w ∈ blocked k,
      color k (f k w) = a ↔ color k (g k w) = a) :
    f ∈ cleanPair color s t blocked a ↔ g ∈ cleanPair color s t blocked a := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  refine and_congr left (and_congr right ?_)
  exact forall_congr' fun k => imp_congr_right fun hi => imp_congr_right fun hj =>
    forall_congr' fun w => imp_congr_right fun hw => not_congr (agree k hi hj w hw)

theorem abs_card_sub_le_of_sdiff_subset [DecidableEq P] {left right changed : Finset P}
    (hLeft : left \ right ⊆ changed) (hRight : right \ left ⊆ changed) :
    |(left.card : ℝ) - right.card| ≤ changed.card := by
  have hLeftCard := Finset.card_le_card hLeft
  have hRightCard := Finset.card_le_card hRight
  have hLeftNat : left.card ≤ right.card + changed.card := by
    have h := Finset.card_le_card_sdiff_add_card (s := left) (t := right)
    omega
  have hRightNat : right.card ≤ left.card + changed.card := by
    have h := Finset.card_le_card_sdiff_add_card (s := right) (t := left)
    omega
  have hLeftReal : (left.card : ℝ) ≤ right.card + changed.card := by exact_mod_cast hLeftNat
  have hRightReal : (right.card : ℝ) ≤ left.card + changed.card := by exact_mod_cast hRightNat
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Changing the locations of at most `changed.card` colors changes the
number of distinct clean repeated colors by at most that amount. -/
theorem abs_card_cleanRepeatedColors_sub_le [DecidableEq P] (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f g : ∀ j, A j ↪ C j)
    (changed : Finset P)
    (agree : ∀ a ∉ changed, ∀ k w, color k (f k w) = a ↔ color k (g k w) = a) :
    |((cleanRepeatedColors color pairs blocked common f).card : ℝ) -
      (cleanRepeatedColors color pairs blocked common g).card| ≤ (changed.card : ℝ) := by
  let left := cleanRepeatedColors color pairs blocked common f
  let right := cleanRepeatedColors color pairs blocked common g
  have hAgree (a : P) (ha : a ∉ changed) : a ∈ left ↔ a ∈ right := by
    simp only [left, right, mem_cleanRepeatedColors]
    exact exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ =>
      mem_cleanPair_congr color p.1.2 p.2.2 (blocked p) a (agree a ha _ _) (agree a ha _ _)
        (fun k _ _ w _ => agree a ha k w)
  have hLeft : left \ right ⊆ changed := by
    intro a ha
    by_contra hNot
    obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp ha
    exact hOut ((hAgree a hNot).mp hIn)
  have hRight : right \ left ⊆ changed := by
    intro a ha
    by_contra hNot
    obtain ⟨hIn, hOut⟩ := Finset.mem_sdiff.mp ha
    exact hOut ((hAgree a hNot).mpr hIn)
  exact abs_card_sub_le_of_sdiff_subset hLeft hRight

/-- Eligible pairs with equal endpoint colors and a changed blocking slot
in a different group carrying that color in at least one assignment. -/
noncomputable def affectedCleanPairs (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (f g : ∀ j, A j ↪ C j) (j : J) (affected : Finset (A j)) : Finset (Sigma A × Sigma A) :=
  open Classical in
  pairs.filter fun p => j ≠ p.1.1 ∧ j ≠ p.2.1 ∧
    color p.1.1 (f p.1.1 p.1.2) = color p.2.1 (f p.2.1 p.2.2) ∧
    ∃ w ∈ affected, w ∈ blocked p j ∧ (color j (f j w) = color p.1.1 (f p.1.1 p.1.2) ∨
      color j (g j w) = color p.1.1 (f p.1.1 p.1.2))

/-- If a change is confined to one group's slots outside the endpoints,
each changed repeated color has a witness among the affected pairs. -/
theorem abs_card_cleanRepeatedColors_sub_le_affected [DecidableEq P] (color : ∀ j, C j ↪ P)
    (pairs : Finset (Sigma A × Sigma A)) (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f g : ∀ j, A j ↪ C j)
    (j : J) (affected : Finset (A j)) (agreeOther : ∀ k, k ≠ j → f k = g k)
    (agreeUnchanged : ∀ w ∉ affected, f j w = g j w)
    (outside : ∀ p ∈ pairs, ∀ w ∈ affected, p.1 ≠ ⟨j, w⟩ ∧ p.2 ≠ ⟨j, w⟩) :
    |((cleanRepeatedColors color pairs blocked common f).card : ℝ) -
      (cleanRepeatedColors color pairs blocked common g).card| ≤
        (affectedCleanPairs color pairs blocked f g j affected).card := by
  classical
  let assigned (x : Sigma A) := color x.1 (f x.1 x.2)
  let assigned' (x : Sigma A) := color x.1 (g x.1 x.2)
  let affectedPairs := affectedCleanPairs color pairs blocked f g j affected
  let changed := affectedPairs.image fun p => assigned p.1
  let left := cleanRepeatedColors color pairs blocked common f
  let right := cleanRepeatedColors color pairs blocked common g
  have hAssigned (x : Sigma A) (hx : ∀ w ∈ affected, x ≠ ⟨j, w⟩) : assigned x = assigned' x := by
    obtain ⟨k, w⟩ := x
    by_cases hk : k = j
    · subst k
      exact congrArg (color j) (agreeUnchanged w (fun hw => hx w hw rfl))
    · exact congrArg (fun assign : A k ↪ C k => color k (assign w)) (agreeOther k hk)
  have hUnchanged (a : P) (ha : a ∉ changed) (p : Sigma A × Sigma A) (hp : p ∈ pairs)
      (hL : assigned p.1 = a) (hR : assigned p.2 = a) :
      f ∈ cleanPair color p.1.2 p.2.2 (blocked p) a ↔ g ∈ cleanPair color p.1.2 p.2.2 (blocked p) a := by
    have hLeft := hAssigned p.1 fun w hw => (outside p hp w hw).1
    have hRight := hAssigned p.2 fun w hw => (outside p hp w hw).2
    refine mem_cleanPair_congr color p.1.2 p.2.2 (blocked p) a
      (by
        change assigned p.1 = a ↔ assigned' p.1 = a
        rw [hLeft])
      (by
        change assigned p.2 = a ↔ assigned' p.2 = a
        rw [hRight]) ?_
    intro k hk₁ hk₂ w hw
    by_cases hk : k = j
    · subst k
      by_cases hAffected : w ∈ affected
      · have hOut (hit : color j (f j w) = a ∨ color j (g j w) = a) : False := by
          apply ha
          refine Finset.mem_image.mpr ⟨p, ?_, hL⟩
          have hHit : color j (f j w) = assigned p.1 ∨ color j (g j w) = assigned p.1 := by
            rwa [hL]
          simp only [affectedPairs, affectedCleanPairs, Finset.mem_filter]
          exact ⟨hp, hk₁, hk₂, hL.trans hR.symm, w, hAffected, hw, hHit⟩
        exact ⟨fun he => (hOut (Or.inl he)).elim, fun he => (hOut (Or.inr he)).elim⟩
      · rw [agreeUnchanged w hAffected]
    · rw [agreeOther k hk]
  have hAgree (a : P) (ha : a ∉ changed) : a ∈ left ↔ a ∈ right := by
    simp only [left, right, mem_cleanRepeatedColors]
    refine exists_congr fun p => and_congr_right fun hp => and_congr_right fun _ => ?_
    constructor
    · intro hf
      exact (hUnchanged a ha p hp hf.1 hf.2.1).mp hf
    · intro hg
      have hLeft := hAssigned p.1 fun w hw => (outside p hp w hw).1
      have hRight := hAssigned p.2 fun w hw => (outside p hp w hw).2
      exact (hUnchanged a ha p hp (hLeft.trans hg.1) (hRight.trans hg.2.1)).mpr hg
  have hFirst : left \ right ⊆ changed := fun a h => by
    by_contra ha
    obtain ⟨hL, hR⟩ := Finset.mem_sdiff.mp h
    exact hR ((hAgree a ha).mp hL)
  have hSecond : right \ left ⊆ changed := fun a h => by
    by_contra ha
    obtain ⟨hR, hL⟩ := Finset.mem_sdiff.mp h
    exact hL ((hAgree a ha).mpr hR)
  exact (abs_card_sub_le_of_sdiff_subset hFirst hSecond).trans (by exact_mod_cast Finset.card_image_le)

/-- Swapping two palette colors within one group changes the number of
distinct clean repeated colors by at most two. -/
theorem abs_card_cleanRepeatedColors_swap_le [DecidableEq J] [DecidableEq P]
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j) (j : J)
    [DecidableEq (C j)] (a b : C j) :
    |((cleanRepeatedColors color pairs blocked common f).card : ℝ) -
      (cleanRepeatedColors color pairs blocked common
        (Function.update f j (swapColors a b (f j)))).card| ≤ 2 := by
  let changed : Finset P := {color j a, color j b}
  have hCardNat : changed.card ≤ 2 := Finset.card_le_two
  have hCard : (changed.card : ℝ) ≤ 2 := by exact_mod_cast hCardNat
  refine (abs_card_cleanRepeatedColors_sub_le color pairs blocked common _ _ changed ?_).trans hCard
  intro c hc k w
  by_cases hj : k = j
  · subst k
    rw [Function.update_self, swapColors_apply]
    have ha : color j a ≠ c := fun h => hc (h ▸ Finset.mem_insert_self _ _)
    have hb : color j b ≠ c := fun h => hc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_cases hA : f j w = a
    · simp [hA, ha, hb]
    by_cases hB : f j w = b
    · simp [hB, ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne hA hB]
  · rw [Function.update_of_ne hj]

/-- Conditional means of the clean repeated-color count in a single exposed
group differ by at most two for any pair of available next colors. -/
theorem abs_exposureAverage_cleanRepeatedColors_sub_le [DecidableEq J] [DecidableEq P]
    (color : ∀ j, C j ↪ P) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j) (j : J)
    [DecidableEq (C j)] [Fintype (A j ↪ C j)] (prior : Finset (A j)) (known : A j → C j)
    (v : A j) (a b : C j) (unusedA : ∀ w ∈ prior, known w ≠ a) (unusedB : ∀ w ∈ prior, known w ≠ b) :
    let stat (g : A j ↪ C j) : ℝ :=
      (cleanRepeatedColors color pairs blocked common (Function.update f j g)).card
    |exposureAverage prior known v a stat - exposureAverage prior known v b stat| ≤ 2 := by
  dsimp only
  let stat (g : A j ↪ C j) : ℝ :=
    (cleanRepeatedColors color pairs blocked common (Function.update f j g)).card
  apply (abs_exposureAverage_sub_le prior known v a b unusedA unusedB stat).trans
  let _ : Fintype ↥(exposureFiber prior known v a) := Fintype.ofFinite _
  unfold exposureAverage finiteAverage
  have hPoint (g : A j ↪ C j) : |stat g - stat (swapColors a b g)| ≤ 2 := by
    have h := abs_card_cleanRepeatedColors_swap_le color pairs blocked common (Function.update f j g) j a b
    simpa only [stat, Function.update_self, Function.update_idem] using h
  calc
    _ ≤ (∑ _ : ↥(exposureFiber prior known v a), (2 : ℝ)) /
        (Fintype.card ↥(exposureFiber prior known v a) : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => hPoint g.val) (by positivity)
    _ = (2 : ℝ) * ((Fintype.card ↥(exposureFiber prior known v a) : ℝ) /
        (Fintype.card ↥(exposureFiber prior known v a) : ℝ)) := by
      simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ ≤ 2 := by
      exact mul_le_of_le_one_right (by norm_num) (div_self_le_one _)

/-- Each successful color is counted by at most two ordered pairs. -/
theorem card_cleanPairs_le_twice_colors [DecidableEq P] (color : ∀ j, C j ↪ P)
    (neighbors : Finset (Sigma A)) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P) (f : ∀ j, A j ↪ C j)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (hBlocked : ∀ p ∈ pairs, ∀ w ∈ neighbors, w.1 ≠ p.1.1 → w.1 ≠ p.2.1 → w.2 ∈ blocked p w.1) :
    (cleanPairs color pairs blocked common f).card ≤
      2 * (cleanRepeatedColors color pairs blocked common f).card := by
  classical
  let good := cleanPairs color pairs blocked common f
  let assigned (w : Sigma A) := color w.1 (f w.1 w.2)
  let hue (p : Sigma A × Sigma A) := assigned p.1
  let distinct := cleanRepeatedColors color pairs blocked common f
  have hFiber (a : P) (ha : a ∈ distinct) : (good.filter fun p => hue p = a).card ≤ 2 := by
    obtain ⟨p, hp, hpA⟩ := Finset.mem_image.mp ha
    obtain ⟨hpPairs, ap, _, hpClean⟩ := Finset.mem_filter.mp hp
    have hpCleanA : f ∈ cleanPair color p.1.2 p.2.2 (blocked p) a := by
      have hEq : ap = a := hpClean.1.symm.trans hpA
      exact hEq ▸ hpClean
    refine (Finset.card_le_card (t := {p, (p.2, p.1)}) ?_).trans Finset.card_le_two
    intro q hq
    obtain ⟨hqGood, hqA⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqPairs, aq, _, hqClean⟩ := Finset.mem_filter.mp hqGood
    have hqLeft : assigned q.1 = a := hqA
    have hqRight : assigned q.2 = a := hqClean.2.1.trans (hqClean.1.symm.trans hqA)
    have hLeft := cleanPair_unique_neighbor_sites color hpCleanA q.1
      (hBlocked p hpPairs q.1 (inNeighbors q hqPairs).1) hqLeft
    have hRight := cleanPair_unique_neighbor_sites color hpCleanA q.2
      (hBlocked p hpPairs q.2 (inNeighbors q hqPairs).2) hqRight
    have hNe : q.1 ≠ q.2 := fun h => different q hqPairs (congrArg Sigma.fst h)
    rcases hLeft with h | h <;> rcases hRight with h' | h'
    · exact (hNe (h.trans h'.symm)).elim
    · have hqp : q = p := Prod.ext h h'
      rw [hqp]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext h h'))
    · exact (hNe (h.trans h'.symm)).elim
  change good.card ≤ 2 * distinct.card
  calc
    good.card = ∑ a ∈ distinct, (good.filter fun p => hue p = a).card :=
      Finset.card_eq_sum_card_image hue good
    _ ≤ ∑ _ ∈ distinct, 2 := Finset.sum_le_sum hFiber
    _ = _ := by simp [Nat.mul_comm]

end PairCounts

section Expectations

variable {J P : Type*} [Fintype J] [DecidableEq J] {A C : J → Type*}
variable [∀ j, Fintype (C j)] [∀ j, DecidableEq (A j)]
variable [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

/-- The expected number of distinct clean repeated colors is at least
half the expected count of successful ordered pairs. -/
theorem integral_cleanRepeatedColors_card_ge [DecidableEq P] [∀ k, Nonempty (C k)]
    (color : ∀ j, C j ↪ P) (neighbors : Finset (Sigma A)) (pairs : Finset (Sigma A × Sigma A))
    (blocked : (Sigma A × Sigma A) → ∀ k, Finset (A k))
    (common : (Sigma A × Sigma A) → Finset P)
    (inNeighbors : ∀ p ∈ pairs, p.1 ∈ neighbors ∧ p.2 ∈ neighbors)
    (different : ∀ p ∈ pairs, p.1.1 ≠ p.2.1)
    (hBlocked : ∀ p ∈ pairs, ∀ w ∈ neighbors, w.1 ≠ p.1.1 → w.1 ≠ p.2.1 → w.2 ∈ blocked p w.1)
    (available : ∀ p ∈ pairs, ∀ a ∈ common p,
      (∃ ci : C p.1.1, color p.1.1 ci = a) ∧ ∃ cj : C p.2.1, color p.2.1 cj = a)
    (lower upper : ℕ) (hLower : ∀ p ∈ pairs, lower ≤ (common p).card)
    (hUpper : ∀ k, Fintype.card (C k) ≤ upper) (slack budget : ℝ) (hSlack : 0 < slack) (hHalf : slack ≤ 1 / 2)
    (hcap : ∀ p ∈ pairs, ∀ k, k ≠ p.1.1 → k ≠ p.2.1 →
      ((blocked p k).card : ℝ) / (Fintype.card (C k) : ℝ) ≤ 1 - slack)
    (hbudget : ∀ p ∈ pairs, (∑ k ∈ (Finset.univ.erase p.1.1).erase p.2.1,
      ((blocked p k).card : ℝ) / (Fintype.card (C k) : ℝ)) ≤ budget) :
    (pairs.card : ℝ) * ((lower : ℝ) * (Real.exp (-((-2 * Real.log slack) * budget)) / (upper : ℝ) ^ 2)) / 2 ≤
      ∫ f, ((cleanRepeatedColors color pairs blocked common f).card : ℝ) ∂(uniformGroups A C) := by
  let law := uniformGroups A C
  let pairCount (f : ∀ j, A j ↪ C j) : ℝ := (cleanPairs color pairs blocked common f).card
  let colorCount (f : ∀ j, A j ↪ C j) : ℝ := (cleanRepeatedColors color pairs blocked common f).card
  have hPoint (f : ∀ j, A j ↪ C j) : pairCount f ≤ 2 * colorCount f := by
    change ((cleanPairs color pairs blocked common f).card : ℝ) ≤
      2 * ((cleanRepeatedColors color pairs blocked common f).card : ℝ)
    exact_mod_cast card_cleanPairs_le_twice_colors color neighbors pairs blocked common f
      inNeighbors different hBlocked
  have hCompare : (∫ f, pairCount f ∂law) ≤ ∫ f, 2 * colorCount f ∂law :=
    integral_mono Integrable.of_finite Integrable.of_finite hPoint
  rw [integral_const_mul] at hCompare
  have hExpectation := integral_cleanPairs_card_ge color pairs blocked common
    different available lower upper hLower hUpper slack budget hSlack hHalf hcap hbudget
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact hExpectation.trans (by simpa only [mul_comm] using hCompare)

end Expectations

end MolloyReed.RandomClassColors
