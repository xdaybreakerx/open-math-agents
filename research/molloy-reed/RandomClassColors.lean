import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The probability of prescribing colors on several classes in the first
phase of Molloy and Reed's total coloring construction, §4, Lemma 4.1. -/

namespace MolloyReed.RandomClassColors

open MeasureTheory ProbabilityTheory

/-- The uniform law on injections from classes to their allowed palette. -/
noncomputable def uniformInjection (A C : Type*) [Fintype (A ↪ C)] [Nonempty (A ↪ C)]
    [MeasurableSpace (A ↪ C)] : Measure (A ↪ C) :=
  (PMF.uniformOfFintype (A ↪ C)).toMeasure

instance {A C : Type*} [Fintype (A ↪ C)] [Nonempty (A ↪ C)] [MeasurableSpace (A ↪ C)] :
    IsProbabilityMeasure (uniformInjection A C) := by
  unfold uniformInjection
  infer_instance

open scoped Classical in
private theorem restriction_fibers_card {I A C : Type*} [Fintype I]
    [Fintype (A ↪ C)] (sites : I ↪ A) (p q : I ↪ C) :
    ((Finset.univ : Finset (A ↪ C)).filter fun f => sites.trans f = p).card =
      ((Finset.univ : Finset (A ↪ C)).filter fun f => sites.trans f = q).card := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q p.injective q.injective
  let e : (A ↪ C) ≃ (A ↪ C) := Equiv.embeddingCongr (Equiv.refl A) σ
  have hEval (f : A ↪ C) (i : I) : (sites.trans (e f)) i = σ ((sites.trans f) i) := rfl
  have hIff (f : A ↪ C) : sites.trans f = p ↔ sites.trans (e f) = q := by
    constructor
    · intro hf
      ext i
      rw [hEval, hf, hσ]
    · intro hf
      ext i
      apply σ.injective
      rw [← hEval, hf, hσ]
  let f₁ := (Finset.univ : Finset (A ↪ C)).filter fun f => sites.trans f = p
  let f₂ := (Finset.univ : Finset (A ↪ C)).filter fun f => sites.trans f = q
  let e' : ↥f₁ ≃ ↥f₂ := e.subtypeEquiv fun f => by simpa [f₁, f₂] using hIff f
  simpa only [Fintype.card_coe] using Fintype.card_congr e'

/-- The restriction of a uniform injection to specified classes has the
uniform law on their injective color prescriptions. -/
theorem measureReal_prescribed_injection {I A C : Type*} [Fintype I] [Fintype C]
    [Fintype (A ↪ C)] [Nonempty (A ↪ C)] [Fintype (I ↪ C)]
    [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]
    (sites : I ↪ A) (p : I ↪ C) :
    (uniformInjection A C).real {f | ∀ i, f (sites i) = p i} =
      1 / ((Fintype.card C).descFactorial (Fintype.card I) : ℝ) := by
  classical
  let fibers (q : I ↪ C) : Finset (A ↪ C) :=
    Finset.univ.filter fun f => sites.trans f = q
  let fiberCard := (fibers p).card
  have hSame (q : I ↪ C) : (fibers q).card = fiberCard := restriction_fibers_card sites q p
  have hTotal : Fintype.card (A ↪ C) = Fintype.card (I ↪ C) * fiberCard := calc
    _ = ∑ q : I ↪ C, (fibers q).card := by
      simpa only [Finset.card_univ, fibers] using Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (A ↪ C))) (t := (Finset.univ : Finset (I ↪ C)))
        (f := fun f => sites.trans f) (fun _ _ => Finset.mem_univ _)
    _ = _ := by simp [hSame]
  have hPos : 0 < fiberCard := by
    have hn : 0 < Fintype.card (A ↪ C) := Fintype.card_pos
    by_contra! hz
    simp [show fiberCard = 0 by omega] at hTotal
  have hEvent : {f : A ↪ C | ∀ i, f (sites i) = p i} = (fibers p : Set (A ↪ C)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, fibers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Function.Embedding.ext h, fun h i => congrArg (fun g : I ↪ C => g i) h⟩
  unfold uniformInjection
  rw [hEvent, Measure.real, PMF.toMeasure_uniformOfFintype_apply _
    (Set.to_countable (fibers p : Set (A ↪ C))).measurableSet]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  change (fiberCard : ℝ) / (Fintype.card (A ↪ C) : ℝ) = _
  rw [hTotal, Nat.cast_mul, Fintype.card_embedding_eq]
  have hn : (fiberCard : ℝ) ≠ 0 := by exact_mod_cast hPos.ne'
  rw [mul_comm, div_mul_eq_div_div, div_self hn]

/-- A prescription with repeated colors on different classes is impossible. -/
theorem measureReal_prescribed_eq_zero {I A C : Type*} [Fintype (A ↪ C)] [Nonempty (A ↪ C)]
    [MeasurableSpace (A ↪ C)] (sites : I ↪ A) (p : I → C)
    (h : ¬Function.Injective p) :
    (uniformInjection A C).real {f | ∀ i, f (sites i) = p i} = 0 := by
  have hEmpty : {f : A ↪ C | ∀ i, f (sites i) = p i} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    apply h
    intro i j he
    exact sites.injective (f.injective ((hf i).trans (he.trans (hf j).symm)))
  simp [hEmpty]

private theorem descFactorial_ge_scaled_pow (n k : ℕ) (hle : k ≤ n) :
    ((n : ℝ) / 3) ^ k ≤ (n.descFactorial k : ℝ) := by
  by_cases hz : k = 0
  · simp [hz]
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hn : (k : ℝ) ≤ n := by exact_mod_cast hle
  have hExp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := calc
    _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hFact : ((k : ℝ) / 3) ^ k ≤ (k.factorial : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
    exact (Real.pow_div_factorial_le_exp (k : ℝ) hk.le k).trans hExp
  have hProd : ((n : ℝ) / k) ^ k * (k.factorial : ℝ) ≤ (n.descFactorial k : ℝ) := by
    rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range n k,
      Nat.descFactorial_eq_prod_range k k, Nat.cast_prod, Nat.cast_prod]
    rw [← show (∏ _ ∈ Finset.range k, (n : ℝ) / k) = ((n : ℝ) / k) ^ k by simp [div_pow],
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro i hi
    have hik := (Finset.mem_range.mp hi).le
    have hin := hik.trans hle
    rw [Nat.cast_sub hik, Nat.cast_sub hin, div_mul_eq_mul_div]
    apply (div_le_iff₀ hk).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (i : ℝ) by positivity)]
  calc
    ((n : ℝ) / 3) ^ k = ((n : ℝ) / k) ^ k * ((k : ℝ) / 3) ^ k := by
      rw [← mul_pow]
      congr 1
      have hk' := hk.ne'
      field_simp
    _ ≤ ((n : ℝ) / k) ^ k * (k.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hFact (by positivity)
    _ ≤ _ := hProd

/-- A bound per prescribed class, valid even for large prescriptions. -/
theorem measureReal_prescribed_le {I A C : Type*} [Fintype I] [Fintype C]
    [Fintype (A ↪ C)] [Nonempty (A ↪ C)] [Fintype (I ↪ C)]
    [MeasurableSpace (A ↪ C)] [MeasurableSingletonClass (A ↪ C)]
    (sites : I ↪ A) (p : I → C) (lower : ℕ) (hLower : 0 < lower)
    (largePalette : lower ≤ Fintype.card C) :
    (uniformInjection A C).real {f | ∀ i, f (sites i) = p i} ≤
      (3 / (lower : ℝ)) ^ Fintype.card I := by
  by_cases hp : Function.Injective p
  · let colors : I ↪ C := ⟨p, hp⟩
    change (uniformInjection A C).real {f | ∀ i, f (sites i) = colors i} ≤ _
    rw [measureReal_prescribed_injection]
    have hSites := Fintype.card_le_of_injective colors colors.injective
    have hBase : (0 : ℝ) < (lower : ℝ) / 3 := by positivity
    have hPow : ((lower : ℝ) / 3) ^ Fintype.card I ≤
        ((Fintype.card C).descFactorial (Fintype.card I) : ℝ) := by
      refine (pow_le_pow_left₀ hBase.le (div_le_div_of_nonneg_right ?_ (by norm_num)) _).trans
        (descFactorial_ge_scaled_pow _ _ hSites)
      exact_mod_cast largePalette
    have hInv := one_div_le_one_div_of_le (pow_pos hBase _) hPow
    rw [← one_div_pow, one_div_div] at hInv
    exact hInv
  · rw [measureReal_prescribed_eq_zero sites p hp]
    positivity

/-- Independent palette assignments to the different groups of classes. -/
noncomputable def uniformGroups {J : Type*} [Fintype J] (A C : J → Type*)
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] : Measure (∀ j, A j ↪ C j) :=
  Measure.pi fun j => uniformInjection (A j) (C j)

instance {J : Type*} [Fintype J] {A C : J → Type*}
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] : IsProbabilityMeasure (uniformGroups A C) := by
  unfold uniformGroups
  infer_instance

/-- The joint probability bound for prescribed classes in independent
groups. A sparse vertex can be represented by a group with one class. -/
theorem measureReal_group_prescriptions_le {J : Type*} [Fintype J] {I A C : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, Fintype (C j)]
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)] [∀ j, Fintype (I j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    (sites : ∀ j, I j ↪ A j) (p : ∀ j, I j → C j)
    (lower : ℕ) (hLower : 0 < lower) (largePalette : ∀ j, lower ≤ Fintype.card (C j)) :
    (uniformGroups A C).real {f | ∀ j i, f j (sites j i) = p j i} ≤
      (3 / (lower : ℝ)) ^ (∑ j, Fintype.card (I j)) := by
  let event (j : J) : Set (A j ↪ C j) := {f | ∀ i, f (sites j i) = p j i}
  have hEvent : {f : ∀ j, A j ↪ C j | ∀ j i, f j (sites j i) = p j i} =
      Set.univ.pi event := by ext f; simp [event, Set.mem_pi]
  rw [hEvent, uniformGroups, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
    (fun j _ => measureReal_prescribed_le (sites j) (p j) lower hLower (largePalette j))

/-- A prescription given in arbitrary order, with each class specified at
most once. The exponent is the number of specified classes. -/
theorem measureReal_distinct_prescriptions_le {J D : Type*} [Fintype J] [Fintype D]
    {A C : J → Type*} [∀ j, Fintype (C j)]
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    (slots : D ↪ Sigma A) (desired : ∀ w : D, C (slots w).1)
    (lower : ℕ) (hLower : 0 < lower) (largePalette : ∀ j, lower ≤ Fintype.card (C j)) :
    (uniformGroups A C).real {f | ∀ w, f (slots w).1 (slots w).2 = desired w} ≤
      (3 / (lower : ℝ)) ^ Fintype.card D := by
  classical
  let I (j : J) := {w : D // (slots w).1 = j}
  let (j : J) : Fintype (I j) := Fintype.ofFinite (I j)
  let (j : J) : Fintype (I j ↪ C j) := Fintype.ofFinite (I j ↪ C j)
  let index (j : J) (w : I j) : A j := cast (congrArg A w.property) (slots w.val).2
  let p (j : J) (w : I j) : C j := cast (congrArg C w.property) (desired w.val)
  have hSlot (j : J) (w : I j) : (⟨j, index j w⟩ : Sigma A) = slots w.val := by
    apply Sigma.ext w.property.symm
    exact cast_heq _ _
  let sites (j : J) : I j ↪ A j := ⟨index j, fun u w h =>
    Subtype.ext (slots.injective ((hSlot j u).symm.trans ((congrArg (Sigma.mk j) h).trans (hSlot j w))))⟩
  have hEvent : {f : ∀ j, A j ↪ C j | ∀ w, f (slots w).1 (slots w).2 = desired w} =
      {f | ∀ j i, f j (sites j i) = p j i} := by
    ext f
    constructor
    · intro hf j w
      obtain ⟨w, hw⟩ := w
      cases hw
      exact hf w
    · intro hf w
      exact hf (slots w).1 ⟨w, rfl⟩
  have hCount : (∑ j, Fintype.card (I j)) = Fintype.card D := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun w : D => (slots w).1))
  rw [hEvent, ← hCount]
  exact measureReal_group_prescriptions_le sites p lower hLower largePalette

open scoped Classical in
/-- A reject witness requires a specified color at its class. If different
witnesses in the same class require different colors, at most
\(\binom{|N|}{k}(3/\mathit{lower})^k\) of the mass has \(k\) or more hits. -/
theorem measureReal_many_prescribed_hits_le {J W : Type*} [Fintype J] [DecidableEq W]
    {A C : J → Type*} [∀ j, Fintype (C j)]
    [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
    [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]
    (N : Finset W) (slot : W → Sigma A) (desired : ∀ w : W, C (slot w).1)
    (distinct : Set.InjOn (fun w => (slot w, (⟨(slot w).1, desired w⟩ : Sigma C))) (N : Set W))
    (k lower : ℕ) (hLower : 0 < lower) (largePalette : ∀ j, lower ≤ Fintype.card (C j)) :
    (uniformGroups A C).real {f | k ≤ (N.filter fun w => f (slot w).1 (slot w).2 = desired w).card} ≤
      (N.card.choose k : ℝ) * (3 / (lower : ℝ)) ^ k := by
  classical
  let event (B : Finset W) : Set (∀ j, A j ↪ C j) :=
    {f | ∀ w ∈ B, f (slot w).1 (slot w).2 = desired w}
  let witnesses := N.powersetCard k
  let law := uniformGroups A C
  have hSub : {f | k ≤ (N.filter fun w => f (slot w).1 (slot w).2 = desired w).card} ⊆
      ⋃ B ∈ witnesses, event B := by
    intro f hf
    obtain ⟨B, hB, hCard⟩ := Finset.exists_subset_card_eq hf
    refine Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hB.trans (Finset.filter_subset _ _), hCard⟩, ?_⟩⟩
    intro w hw
    exact (Finset.mem_filter.mp (hB hw)).2
  have hBound (B : Finset W) (hB : B ∈ witnesses) : law.real (event B) ≤ (3 / (lower : ℝ)) ^ k := by
    obtain ⟨hBN, hBk⟩ := Finset.mem_powersetCard.mp hB
    by_cases hSlots : Set.InjOn slot (B : Set W)
    · let sites : ↥B ↪ Sigma A := ⟨fun w => slot w.val, fun u v h =>
        Subtype.ext (hSlots u.property v.property h)⟩
      have hEvent : event B = {f | ∀ w : B, f (sites w).1 (sites w).2 = desired w.val} := by
        ext f
        exact ⟨fun h w => h w.val w.property, fun h w hw => h ⟨w, hw⟩⟩
      rw [hEvent, ← hBk, ← Fintype.card_coe B]
      exact measureReal_distinct_prescriptions_le sites (fun w => desired w.val) lower hLower largePalette
    · have hEmpty : event B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro f hf
        apply hSlots
        intro u hu v hv he
        apply distinct (hBN hu) (hBN hv)
        refine Prod.ext he ?_
        have hEval (w : W) (hw : w ∈ B) :
            (⟨(slot w).1, desired w⟩ : Sigma C) =
              ⟨(slot w).1, f (slot w).1 (slot w).2⟩ := by rw [hf w hw]
        change (⟨(slot u).1, desired u⟩ : Sigma C) = ⟨(slot v).1, desired v⟩
        rw [hEval u hu, hEval v hv]
        exact congrArg (fun s : Sigma A => (⟨s.1, f s.1 s.2⟩ : Sigma C)) he
      rw [hEmpty, measureReal_empty]
      positivity
  refine ((measureReal_mono (μ := law) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le witnesses event)).trans ?_
  calc
    ∑ B ∈ witnesses, law.real (event B) ≤ ∑ _ ∈ witnesses, (3 / (lower : ℝ)) ^ k :=
      Finset.sum_le_sum hBound
    _ = _ := by simp [witnesses, Finset.card_powersetCard, nsmul_eq_mul]

/-- With a palette at least half as large as the set of potential reject
witnesses, the binomial tail bound is at most \(6^k/k!\). -/
theorem prescribed_hits_factorial_bound (n k lower : ℕ) (positive : 0 < lower)
    (size : n ≤ 2 * lower) :
    (n.choose k : ℝ) * (3 / (lower : ℝ)) ^ k ≤ 6 ^ k / (k.factorial : ℝ) := by
  have hLower : (0 : ℝ) < lower := by exact_mod_cast positive
  have hSize : (n : ℝ) ≤ 2 * (lower : ℝ) := by exact_mod_cast size
  have hBase : (n : ℝ) * (3 / (lower : ℝ)) ≤ 6 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hLower).mpr (by linarith)
  calc
    _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (3 / (lower : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (by positivity)
    _ = ((n : ℝ) * (3 / (lower : ℝ))) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hBase _) (by positivity)

end MolloyReed.RandomClassColors
