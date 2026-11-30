import RandomClassColors
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Reject removal for the initial random coloring in Molloy and Reed's
total coloring proof, §4, Lemma 4.2. -/

namespace MolloyReed.InitialRejects

open MeasureTheory ProbabilityTheory

variable {Ω K P E V : Type*}

/-- An upper bound for simultaneously prescribing colors at distinct classes.
A class may be left uncolored in the sample. -/
def PrescriptionBound [MeasurableSpace Ω] (law : Measure Ω)
    (paint : Ω → K → Option P) (q : ℝ) : Prop :=
  ∀ (X : Finset K) (desired : K → P),
    law.real {ω | ∀ c ∈ X, paint ω c = some (desired c)} ≤ q ^ X.card

/-- Increasing the bound on each prescribed class preserves the joint bound. -/
theorem PrescriptionBound.mono [MeasurableSpace Ω] {law : Measure Ω}
    {paint : Ω → K → Option P} {q q' : ℝ} (h : PrescriptionBound law paint q)
    (hq : 0 ≤ q) (hle : q ≤ q') : PrescriptionBound law paint q' :=
  fun X desired => (h X desired).trans (pow_le_pow_left₀ hq hle _)

section RandomAssignments

variable {J : Type*} [Fintype J] {A C : J → Type*}
variable [∀ j, Fintype (C j)] [∀ j, Fintype (A j ↪ C j)] [∀ j, Nonempty (A j ↪ C j)]
variable [∀ j, MeasurableSpace (A j ↪ C j)] [∀ j, MeasurableSingletonClass (A j ↪ C j)]

/-- Independent uniform assignments to class palettes satisfy the
prescription bound even after some of their colors are withheld. -/
theorem prescriptionBound_uniformGroups (color : ∀ j, C j ↪ P)
    (keep : (∀ j, A j ↪ C j) → Sigma A → Bool)
    (lower : ℕ) (hLower : 0 < lower) (largePalette : ∀ j, lower ≤ Fintype.card (C j)) :
    PrescriptionBound (RandomClassColors.uniformGroups A C)
      (fun f c => if keep f c then some (color c.1 (f c.1 c.2)) else none)
      (3 / (lower : ℝ)) := by
  intro X desired
  let event : Set (∀ j, A j ↪ C j) :=
    {f | ∀ c ∈ X, (if keep f c then some (color c.1 (f c.1 c.2)) else none) = some (desired c)}
  change (RandomClassColors.uniformGroups A C).real event ≤ _
  by_cases hEvent : event.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hEvent
    let sites : X ↪ Sigma A := ⟨Subtype.val, Subtype.val_injective⟩
    let prescribed (c : X) := f₀ c.val.1 c.val.2
    have hSub : event ⊆ {f | ∀ c : X, f (sites c).1 (sites c).2 = prescribed c} := by
      intro f hf c
      have hEq₀ := hf₀ c.val c.property
      have hEq := hf c.val c.property
      split at hEq₀ <;> split at hEq
      · exact (color c.val.1).injective (Option.some.inj (hEq.trans hEq₀.symm))
      all_goals simp_all
    refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
    rw [← Fintype.card_coe X]
    exact RandomClassColors.measureReal_distinct_prescriptions_le
      sites prescribed lower hLower largePalette
  · rw [Set.not_nonempty_iff_eq_empty.mp hEvent, measureReal_empty]
    positivity

end RandomAssignments

section Witnesses

variable [DecidableEq K] [DecidableEq E] [MeasurableSpace Ω]

/-- The potential rejects that occur for one sample. -/
noncomputable def realizedRejects (E₀ : Finset E) (source : E → K) (label : E → P)
    (paint : Ω → K → Option P) (ω : Ω) : Finset E :=
  open Classical in
  E₀.filter fun e => paint ω (source e) = some (label e)

omit [DecidableEq K] [DecidableEq E] [MeasurableSpace Ω] in
theorem mem_realizedRejects (E₀ : Finset E) (source : E → K) (label : E → P)
    (paint : Ω → K → Option P) (ω : Ω) (e : E) :
    e ∈ realizedRejects E₀ source label paint ω ↔ e ∈ E₀ ∧ paint ω (source e) = some (label e) := by
  classical
  exact Finset.mem_filter

omit [DecidableEq E] in
private theorem card_le_class_capacity (S : Finset E) (source : E → K) (b : ℕ)
    (h : ∀ c ∈ S.image source, (S.filter fun e => source e = c).card ≤ b) :
    S.card ≤ b * (S.image source).card := calc
  _ = ∑ c ∈ S.image source, (S.filter fun e => source e = c).card :=
    Finset.card_eq_sum_card_image source S
  _ ≤ ∑ _ ∈ S.image source, b := Finset.sum_le_sum h
  _ = _ := by simp [Nat.mul_comm]

private theorem exists_distinct_sources (S : Finset E) (source : E → K) (k : ℕ)
    (large : k ≤ (S.image source).card) :
    ∃ B ⊆ S, B.card = k ∧ Set.InjOn source (B : Set E) := by
  classical
  obtain ⟨C, hC, hSize⟩ := Finset.exists_subset_card_eq large
  have hex (c : C) : ∃ e ∈ S, source e = c.val := Finset.mem_image.mp (hC c.property)
  choose witness hWitness using hex
  have hInj : Function.Injective witness := by
    intro c c' he
    apply Subtype.ext
    exact (hWitness c).2.symm.trans ((congrArg source he).trans (hWitness c').2)
  let B := C.attach.image witness
  refine ⟨B, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    exact (hWitness c).1
  · rw [show B = C.attach.image witness from rfl, Finset.card_image_of_injective _ hInj,
      Finset.card_attach, hSize]
  · intro e he f hf hef
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hf
    rw [(hWitness c).2, (hWitness c').2] at hef
    exact congrArg witness (Subtype.ext hef)

/-- An event that prescribes colors in a fixed set of classes and requires
many rejects outside it can be witnessed by prescribing additional
distinct classes. -/
theorem measureReal_prescription_and_rejects_le
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P)
    (q : ℝ) (hq : 0 ≤ q) (hPaint : PrescriptionBound law paint q)
    (X : Finset K) (desired : K → P) (E₀ : Finset E) (source : E → K) (label : E → P)
    (b k : ℕ) (hb : 0 < b) (outside : ∀ e ∈ E₀, source e ∉ X)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ b) :
    law.real {ω | (∀ c ∈ X, paint ω c = some (desired c)) ∧
      b * k ≤ (realizedRejects E₀ source label paint ω).card} ≤
      (E₀.card.choose k : ℝ) * q ^ (X.card + k) := by
  classical
  let witnesses := (E₀.powersetCard k).filter fun (B : Finset E) => Set.InjOn source (B : Set E)
  let event (B : Finset E) : Set Ω := {ω |
    (∀ c ∈ X, paint ω c = some (desired c)) ∧
      (∀ e ∈ B, paint ω (source e) = some (label e))}
  have hSub : {ω | (∀ c ∈ X, paint ω c = some (desired c)) ∧
      b * k ≤ (realizedRejects E₀ source label paint ω).card} ⊆ ⋃ B ∈ witnesses, event B := by
    intro ω hω
    let S := realizedRejects E₀ source label paint ω
    obtain ⟨hFixed, hCount⟩ := hω
    have hMany : k ≤ (S.image source).card :=
      Nat.le_of_mul_le_mul_left (hCount.trans
        (card_le_class_capacity S source b fun c _ => capacity ω c)) hb
    obtain ⟨B, hB, hCard, hInj⟩ := exists_distinct_sources S source k hMany
    have hBE : B ⊆ E₀ := hB.trans (Finset.filter_subset _ _)
    refine Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hBE, hCard⟩, hInj⟩, hFixed, ?_⟩⟩
    exact fun e he => (Finset.mem_filter.mp (hB he)).2
  have hProb (B : Finset E) (hB : B ∈ witnesses) : law.real (event B) ≤ q ^ (X.card + k) := by
    obtain ⟨hB, hInj⟩ := Finset.mem_filter.mp hB
    obtain ⟨hBE, hBCard⟩ := Finset.mem_powersetCard.mp hB
    have hDisj : Disjoint X (B.image source) := by
      apply Finset.disjoint_left.mpr
      intro c hc hIm
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hIm
      exact outside e (hBE he) hc
    let req (c : K) : P := if h : ∃ e ∈ B, source e = c then label (Classical.choose h) else desired c
    have hContain : event B ⊆ {ω | ∀ c ∈ X ∪ B.image source, paint ω c = some (req c)} := by
      intro ω hω c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · have h : ¬∃ e ∈ B, source e = c := fun ⟨e, he, hec⟩ =>
          outside e (hBE he) (hec.symm ▸ hc)
        simpa [req, h] using hω.1 c hc
      · have h : ∃ e ∈ B, source e = c := Finset.mem_image.mp hc
        have hs := (Classical.choose_spec h).2
        have hHit := hω.2 (Classical.choose h) (Classical.choose_spec h).1
        rw [hs] at hHit
        simpa [req, h] using hHit
    refine (measureReal_mono hContain (measure_ne_top _ _)).trans ?_
    have hUnion : (X ∪ B.image source).card = X.card + k := by
      rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injOn hInj, hBCard]
    rw [← hUnion]
    exact hPaint (X ∪ B.image source) req
  have hCount : (witnesses.card : ℝ) ≤ (E₀.card.choose k : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard _ _)
  refine ((measureReal_mono (μ := law) hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le witnesses event)).trans ?_
  calc
    ∑ B ∈ witnesses, law.real (event B) ≤ ∑ _ ∈ witnesses, q ^ (X.card + k) :=
      Finset.sum_le_sum hProb
    _ = (witnesses.card : ℝ) * q ^ (X.card + k) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCount (pow_nonneg hq _)

/-- The bound for prescribed classes and a fixed set of overloaded
vertices. The prescribed classes can account for at most their own
capacity, so the rest of the overload needs separate witnesses. -/
theorem measureReal_prescriptions_and_overloads_le [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P)
    (q : ℝ) (hq : 0 ≤ q) (hPaint : PrescriptionBound law paint q)
    (X : Finset K) (desired : K → P) (E₀ : Finset E) (source : E → K)
    (target : E → V) (label : E → P) (R : Finset V) (d b threshold k : ℕ) (hb : 0 < b)
    (degree : ∀ v ∈ R, (E₀.filter fun e => target e = v).card ≤ d)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ b)
    (enough : b * (X.card + k) ≤ threshold * R.card) :
    law.real {ω | (∀ c ∈ X, paint ω c = some (desired c)) ∧
      ∀ v ∈ R, threshold ≤ ((realizedRejects E₀ source label paint ω).filter
        fun e => target e = v).card} ≤
      ((d * R.card).choose k : ℝ) * q ^ (X.card + k) := by
  classical
  let extra := E₀.filter fun e => target e ∈ R ∧ source e ∉ X
  have hExtraSub : extra ⊆ E₀ := Finset.filter_subset _ _
  have hExtraCard : extra.card ≤ d * R.card := calc
    _ = ∑ v ∈ R, (extra.filter fun e => target e = v).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun _ he => (Finset.mem_filter.mp he).2.1 : Set.MapsTo target (extra : Set E) (R : Set V))
    _ ≤ ∑ _ ∈ R, d := Finset.sum_le_sum fun v hv =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hExtraSub)).trans (degree v hv)
    _ = _ := by simp [Nat.mul_comm]
  have hExtraCapacity (ω : Ω) (c : K) :
      ((realizedRejects extra source label paint ω).filter fun e => source e = c).card ≤ b := by
    have hSub : realizedRejects extra source label paint ω ⊆ realizedRejects E₀ source label paint ω :=
      Finset.filter_subset_filter _ hExtraSub
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans (capacity ω c)
  have hEvent : {ω | (∀ c ∈ X, paint ω c = some (desired c)) ∧
      ∀ v ∈ R, threshold ≤ ((realizedRejects E₀ source label paint ω).filter
        fun e => target e = v).card} ⊆
      {ω | (∀ c ∈ X, paint ω c = some (desired c)) ∧
        b * k ≤ (realizedRejects extra source label paint ω).card} := by
    intro ω hω
    obtain ⟨hFixed, hOver⟩ := hω
    let all := realizedRejects E₀ source label paint ω
    let inside := all.filter fun e => target e ∈ R
    let old := inside.filter fun e => source e ∈ X
    let new := inside.filter fun e => source e ∉ X
    have hTotal : threshold * R.card ≤ inside.card := calc
      _ = ∑ _ ∈ R, threshold := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ R, (inside.filter fun e => target e = v).card := by
        apply Finset.sum_le_sum
        intro v hv
        have hSame : inside.filter (fun e => target e = v) = all.filter (fun e => target e = v) := by
          ext e
          simp only [inside, Finset.mem_filter]
          constructor
          · exact fun ⟨⟨he, _⟩, ht⟩ => ⟨he, ht⟩
          · exact fun ⟨he, ht⟩ => ⟨⟨he, ht.symm ▸ hv⟩, ht⟩
        rw [hSame]
        exact hOver v hv
      _ = _ := (Finset.card_eq_sum_card_fiberwise
        (fun _ he => (Finset.mem_filter.mp he).2 : Set.MapsTo target (inside : Set E) (R : Set V))).symm
    have hOld : old.card ≤ b * X.card := calc
      _ = ∑ c ∈ X, (old.filter fun e => source e = c).card :=
        Finset.card_eq_sum_card_fiberwise
          (fun _ he => (Finset.mem_filter.mp he).2 : Set.MapsTo source (old : Set E) (X : Set K))
      _ ≤ ∑ _ ∈ X, b := Finset.sum_le_sum fun c _ => by
        have hOldSub : old ⊆ all := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hOldSub)).trans (capacity ω c)
      _ = _ := by simp [Nat.mul_comm]
    have hSplit : old.card + new.card = inside.card :=
      Finset.card_filter_add_card_filter_not (fun e => source e ∈ X)
    have hNew : realizedRejects extra source label paint ω = new := by
      ext e
      simp [new, inside, all, extra, realizedRejects, and_left_comm, and_assoc, and_comm]
    refine ⟨hFixed, ?_⟩
    rw [hNew]
    rw [Nat.mul_add] at enough
    omega
  refine (measureReal_mono hEvent (measure_ne_top _ _)).trans ?_
  refine (measureReal_prescription_and_rejects_le law paint q hq hPaint X desired extra source label b k
    hb (fun e he => (Finset.mem_filter.mp he).2.2) hExtraCapacity).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hExtraCard) (pow_nonneg hq _)

private theorem choose_mul_pow_le (N k : ℕ) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hBase : (N : ℝ) * q ≤ (k : ℝ) * c) : (N.choose k : ℝ) * q ^ k ≤ (3 * c) ^ k := by
  have hExp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := calc
    _ = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc
    _ ≤ ((N : ℝ) ^ k / (k.factorial : ℝ)) * q ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k N) (pow_nonneg hq _)
    _ = ((N : ℝ) * q) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ ((k : ℝ) * c) ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hBase _) (by positivity)
    _ = c ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    _ ≤ c ^ k * 3 ^ k :=
      mul_le_mul_of_nonneg_left
        ((Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k).trans hExp) (pow_nonneg hc _)
    _ = _ := by rw [← mul_pow, mul_comm]

private theorem many_centers_choose_bound (d n r m : ℕ) (hd : 0 < d) (hR : r ≤ n) (hm : 72 ≤ m) :
    ((d * r).choose (m * n) : ℝ) * (6 / (d : ℝ)) ^ (m * n) ≤
      (1 / 4 : ℝ) ^ (m * n) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hR' : (r : ℝ) ≤ n := by exact_mod_cast hR
  have hBase : (↑(d * r : ℕ) : ℝ) * (6 / (d : ℝ)) ≤ (↑(m * n : ℕ) : ℝ) * (1 / 12) := calc
    _ = 6 * (r : ℝ) := by
      rw [Nat.cast_mul]
      have hD' := hD.ne'
      field_simp
    _ ≤ _ := by
      have hM : (72 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ n := by positivity
      simp only [Nat.cast_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) hN]
  simpa only [show (3 : ℝ) * (1 / 12) = 1 / 4 by norm_num] using
    choose_mul_pow_le (d * r) (m * n) (6 / (d : ℝ)) (1 / 12) (by positivity) (by norm_num) hBase

private noncomputable def selectedColors {I : Type*} (edges : I → E)
    (source : E → K) (label : E → P) [Inhabited P] (c : K) : P :=
  open Classical in
  if h : ∃ i, source (edges i) = c then label (edges (Classical.choose h)) else default

omit [DecidableEq E] [MeasurableSpace Ω] in
private theorem selectedColors_agree {I : Type*} [Fintype I] (edges : I → E)
    (source : E → K) (label : E → P) [Inhabited P] (paint : Ω → K → Option P) (ω : Ω)
    (h : ∀ i, paint ω (source (edges i)) = some (label (edges i))) :
    ∀ c ∈ (Finset.univ : Finset I).image (source ∘ edges),
      paint ω c = some (selectedColors edges source label c) := by
  classical
  intro c hc
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
  have hExists : ∃ j, source (edges j) = c := ⟨i, hi⟩
  have hColor := h (Classical.choose hExists)
  rw [Classical.choose_spec hExists] at hColor
  simpa only [selectedColors, dif_pos hExists] using hColor

/-- The many-overloaded-vertices case of Phase 1 reject removal. Each
prescribed class must give a reject into the image of a witness selection.
The result bounds the event that the image has at least one vertex per
L classes and every vertex in it has reached the threshold. -/
theorem measureReal_many_selected_targets_le {B : Type*} [DecidableEq B] [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset B) (E₀ candidates : Finset E) (bucket : E → B)
    (source : E → K) (target : E → V) (label : E → P)
    (d L m : ℕ) (hd : 0 < d) (hm : 72 ≤ m)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ X, (candidates.filter fun e => bucket e = c).card ≤ 2 * d)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | ∃ selected : ∀ c : X, ↥(candidates.filter fun e => bucket e = c.val),
      let R := X.attach.image fun c => target (selected c).val
      X.card ≤ L * R.card ∧ Function.Injective (fun c => source (selected c).val) ∧
      (∀ c, paint ω (source (selected c).val) = some (label (selected c).val)) ∧
      ∀ v ∈ R, (2 * (m + 1) * L) ≤ ((realizedRejects E₀ source label paint ω).filter
        fun e => target e = v).card} ≤
      (12 * (1 / 4 : ℝ) ^ m) ^ X.card := by
  classical
  let choices (c : X) := candidates.filter fun e => bucket e = c.val
  let Selection := ∀ c : X, ↥(choices c)
  let centers (selected : Selection) := X.attach.image fun c => target (selected c).val
  let event (selected : Selection) : Set Ω := {ω |
    X.card ≤ L * (centers selected).card ∧
      Function.Injective (fun c => source (selected c).val) ∧
      (∀ c : X, paint ω (source (selected c).val) = some (label (selected c).val)) ∧
      ∀ v ∈ centers selected, (2 * (m + 1) * L) ≤ ((realizedRejects E₀ source label paint ω).filter
        fun e => target e = v).card}
  have hEvent : {ω | ∃ selected : Selection, ω ∈ event selected} =
      ⋃ selected ∈ (Finset.univ : Finset Selection), event selected := by
    ext ω
    simp
  change law.real {ω | ∃ selected : Selection, ω ∈ event selected} ≤ _
  rw [hEvent]
  have hCount : Fintype.card Selection ≤ (2 * d) ^ X.card := by
    change Fintype.card (∀ c : X, ↥(choices c)) ≤ _
    rw [Fintype.card_pi]
    calc
      _ ≤ ∏ _ : X, 2 * d := Finset.prod_le_prod' fun c _ => by
        rw [Fintype.card_coe]
        exact outgoing c.val c.property
      _ = _ := by simp
  let q : ℝ := 6 / (d : ℝ)
  let k := m * X.card
  have hBound (selected : Selection) : law.real (event selected) ≤
      q ^ X.card * (1 / 4 : ℝ) ^ k := by
    let R := centers selected
    by_cases hWide : X.card ≤ L * R.card ∧ Function.Injective (fun c => source (selected c).val)
    · let edges (c : X) := (selected c).val
      let classes := (Finset.univ : Finset X).image (source ∘ edges)
      let desired := selectedColors edges source label
      have hCard : classes.card = X.card := by
        have hInj : Function.Injective (source ∘ edges) := hWide.2
        rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_coe]
      have hSub : event selected ⊆ {ω |
          (∀ c ∈ classes, paint ω c = some (desired c)) ∧
          ∀ v ∈ R, (2 * (m + 1) * L) ≤ ((realizedRejects E₀ source label paint ω).filter
            fun e => target e = v).card} := by
        intro ω hω
        exact ⟨selectedColors_agree edges source label paint ω hω.2.2.1, hω.2.2.2⟩
      have hEnough : 2 * (classes.card + k) ≤ (2 * (m + 1) * L) * R.card := by
        rw [hCard]
        dsimp [k]
        calc
          2 * (X.card + m * X.card) = (2 * (m + 1)) * X.card := by ring
          _ ≤ (2 * (m + 1)) * (L * R.card) := Nat.mul_le_mul_left _ hWide.1
          _ = _ := by ring
      have hR : R.card ≤ X.card :=
        Finset.card_image_le.trans_eq Finset.card_attach
      refine ((measureReal_mono hSub (measure_ne_top _ _)).trans
        (measureReal_prescriptions_and_overloads_le law paint q (by dsimp [q]; positivity) hPaint
          classes desired E₀ source target label R d 2 (2 * (m + 1) * L) k (by decide)
          (fun v _ => degree v) capacity hEnough)).trans ?_
      rw [hCard, pow_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (many_centers_choose_bound d X.card R.card m hd hR hm)
        (pow_nonneg (by dsimp [q]; positivity) _)
    · have hempty : event selected = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hω => hWide ⟨hω.1, hω.2.1⟩
      rw [hempty, measureReal_empty]
      dsimp [q]
      positivity
  refine (measureReal_biUnion_finset_le (Finset.univ : Finset Selection) event).trans ?_
  calc
    ∑ selected : Selection, law.real (event selected) ≤ ∑ _ : Selection, q ^ X.card * (1 / 4 : ℝ) ^ k :=
      Finset.sum_le_sum fun selected _ => hBound selected
    _ = (Fintype.card Selection : ℝ) * (q ^ X.card * (1 / 4 : ℝ) ^ k) := by simp
    _ ≤ (2 * (d : ℝ)) ^ X.card * (q ^ X.card * (1 / 4 : ℝ) ^ k) := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [q]; positivity)
      exact_mod_cast hCount
    _ = _ := by
      rw [show k = m * X.card from rfl, pow_mul, ← mul_assoc, ← mul_pow, ← mul_pow]
      congr 1
      have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      dsimp [q]
      field_simp
      ring

/-- The many-target bound when the selected edges are indexed by their source classes. -/
theorem measureReal_many_overloaded_vertices_at_le [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset K) (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (d L m : ℕ) (hd : 0 < d) (hm : 72 ≤ m)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ X, (E₀.filter fun e => source e = c).card ≤ 2 * d)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | ∃ selected : ∀ c : X, ↥(E₀.filter fun e => source e = c.val),
      let R := X.attach.image fun c => target (selected c).val
      X.card ≤ L * R.card ∧ (∀ c, paint ω c.val = some (label (selected c).val)) ∧
      ∀ v ∈ R, (2 * (m + 1) * L) ≤ ((realizedRejects E₀ source label paint ω).filter
        fun e => target e = v).card} ≤
      (12 * (1 / 4 : ℝ) ^ m) ^ X.card := by
  refine (measureReal_mono (μ := law) ?_ (measure_ne_top _ _)).trans
    (measureReal_many_selected_targets_le law paint X E₀ E₀ source source target label d L m hd hm
      hPaint degree outgoing capacity)
  intro ω hω
  obtain ⟨pick, hMany, hHits, hOver⟩ := hω
  have hSrc (c : X) : source (pick c).val = c.val := (Finset.mem_filter.mp (pick c).property).2
  exact ⟨pick, hMany, fun u v h => Subtype.ext ((hSrc u).symm.trans (h.trans (hSrc v))),
    fun c => (hSrc c).symm ▸ hHits c, hOver⟩

/-- The witness bound with one overloaded target per hundred classes. -/
theorem measureReal_many_overloaded_vertices_le [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset K) (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (d : ℕ) (hd : 0 < d) (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ X, (E₀.filter fun e => source e = c).card ≤ 2 * d)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | ∃ selected : ∀ c : X, ↥(E₀.filter fun e => source e = c.val),
      let R := X.attach.image fun c => target (selected c).val
      X.card ≤ 100 * R.card ∧ (∀ c, paint ω c.val = some (label (selected c).val)) ∧
      ∀ v ∈ R, 20200 ≤ ((realizedRejects E₀ source label paint ω).filter
        fun e => target e = v).card} ≤
      (12 * (1 / 4 : ℝ) ^ 100) ^ X.card :=
  measureReal_many_overloaded_vertices_at_le law paint X E₀ source target label d 100 100
    hd (by decide) hPaint degree outgoing capacity

omit [DecidableEq E] in
/-- When the selected rejects go to few vertices, one class for each
target suffices to identify the targets. All other selections then come
from a small set of potential edges. -/
theorem measureReal_few_selected_targets_le {B : Type*} [DecidableEq B] [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset B) (E₀ : Finset E) (bucket : E → B)
    (source : E → K) (target : E → V) (label : E → P)
    (d L : ℕ) (hd : 0 < d) (hL : 2 ≤ L) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (size : (X.card : ℝ) ≤ (L : ℝ) * (d : ℝ) * a ^ 2)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (outgoing : ∀ c ∈ X, (E₀.filter fun e => bucket e = c).card ≤ 2 * d)
    (between : ∀ c ∈ X, ∀ v : V, ((E₀.filter fun e => bucket e = c).filter
      fun e => target e = v).card ≤ 2) :
    law.real {ω | ∃ selected : ∀ c : X, ↥(E₀.filter fun e => bucket e = c.val),
      L * (X.attach.image fun c => target (selected c).val).card < X.card ∧
      Function.Injective (fun c => source (selected c).val) ∧
      ∀ c, paint ω (source (selected c).val) = some (label (selected c).val)} ≤ (24 * a) ^ X.card := by
  classical
  let choices (c : X) := E₀.filter fun e => bucket e = c.val
  let Anchor (T : Finset X) := (c : T) → ↥(choices c.val)
  let centers (T : Finset X) (p : Anchor T) := T.attach.image fun c => target (p c).val
  let Rest (T : Finset X) (p : Anchor T) :=
    (c : ↥(Tᶜ)) → ↥((choices c.val).filter fun e => target e ∈ centers T p)
  let Bundle (T : Finset X) := Σ p : Anchor T, Rest T p
  let selectedArc (T : Finset X) (b : Bundle T) (c : X) : E :=
    if h : c ∈ T then (b.1 ⟨c, h⟩).val else (b.2 ⟨c, Finset.mem_compl.mpr h⟩).val
  let atom (T : Finset X) (b : Bundle T) : Set Ω :=
    {ω | Function.Injective (source ∘ selectedArc T b) ∧
      ∀ c : X, paint ω (source (selectedArc T b c)) = some (label (selectedArc T b c))}
  let event (T : Finset X) : Set Ω :=
    {ω | L * T.card < X.card ∧ ∃ b : Bundle T, ω ∈ atom T b}
  have hSub : {ω | ∃ selected : ∀ c : X, ↥(E₀.filter fun e => bucket e = c.val),
      L * (X.attach.image fun c => target (selected c).val).card < X.card ∧
      Function.Injective (fun c => source (selected c).val) ∧
      ∀ c, paint ω (source (selected c).val) = some (label (selected c).val)} ⊆
      ⋃ T ∈ (Finset.univ : Finset (Finset X)), event T := by
    intro ω hω
    obtain ⟨selected, hFew, hSources, hColor⟩ := hω
    let targets (c : X) := target (selected c).val
    let R := X.attach.image targets
    obtain ⟨T, hT, hTCard, hInj⟩ := exists_distinct_sources X.attach targets R.card le_rfl
    have hEq : T.image targets = R := by
      apply Finset.eq_of_subset_of_card_le (Finset.image_subset_image hT)
      rw [Finset.card_image_of_injOn hInj, hTCard]
    let p : Anchor T := fun c => selected c.val
    have hCent : centers T p = R := by
      rw [← hEq]
      ext v
      constructor
      · intro hv
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image.mpr ⟨c.val, c.property, hc⟩
      · intro hv
        obtain ⟨c, hc, hv⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, hv⟩
    let rest : Rest T p := fun c =>
      ⟨(selected c.val).val, Finset.mem_filter.mpr ⟨(selected c.val).property, by
        rw [hCent]
        exact Finset.mem_image.mpr ⟨c.val, Finset.mem_attach _ _, rfl⟩⟩⟩
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr
      ⟨Finset.mem_univ _, ?_, ⟨p, rest⟩, ?_⟩⟩
    · rw [hTCard]
      exact hFew
    · have hPick (c : X) : selectedArc T ⟨p, rest⟩ c = (selected c).val := by
        by_cases hc : c ∈ T
        · simp [selectedArc, hc, p]
        · simp [selectedArc, hc, rest]
      refine ⟨fun c c' h => hSources (by simpa only [Function.comp_apply, hPick] using h), ?_⟩
      intro c
      simpa only [hPick] using hColor c
  have hCount (T : Finset X) : Fintype.card (Bundle T) ≤
      (2 * d) ^ T.card * (2 * T.card) ^ (X.card - T.card) := by
    have hAnchor : Fintype.card (Anchor T) ≤ (2 * d) ^ T.card := by
      change Fintype.card ((c : T) → ↥(choices c.val)) ≤ _
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _ : T, 2 * d := Finset.prod_le_prod' fun c _ => by
          rw [Fintype.card_coe]
          exact outgoing c.val.val c.val.property
        _ = _ := by simp
    have hRest (p : Anchor T) : Fintype.card (Rest T p) ≤
        (2 * T.card) ^ (X.card - T.card) := by
      have hR : (centers T p).card ≤ T.card := Finset.card_image_le.trans_eq Finset.card_attach
      have hOne (c : X) : ((choices c).filter fun e => target e ∈ centers T p).card ≤ 2 * T.card := by
        let edges := (choices c).filter fun e => target e ∈ centers T p
        have hTo : Set.MapsTo target (edges : Set E) (centers T p : Set V) :=
          fun _ he => (Finset.mem_filter.mp he).2
        calc
          edges.card = ∑ v ∈ centers T p, (edges.filter fun e => target e = v).card :=
            Finset.card_eq_sum_card_fiberwise hTo
          _ ≤ ∑ _ ∈ centers T p, 2 := Finset.sum_le_sum fun v _ =>
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
              (between c.val c.property v)
          _ = 2 * (centers T p).card := by simp [Nat.mul_comm]
          _ ≤ _ := Nat.mul_le_mul_left _ hR
      change Fintype.card ((c : ↥(Tᶜ)) → ↥((choices c.val).filter
        fun e => target e ∈ centers T p)) ≤ _
      rw [Fintype.card_pi]
      calc
        _ ≤ ∏ _ : ↥(Tᶜ), 2 * T.card := Finset.prod_le_prod' fun c _ => by
          rw [Fintype.card_coe]
          exact hOne c.val
        _ = _ := by simp [Finset.card_compl]
    change Fintype.card (Σ p : Anchor T, Rest T p) ≤ _
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Anchor T, (2 * T.card) ^ (X.card - T.card) :=
        Finset.sum_le_sum fun p _ => hRest p
      _ = Fintype.card (Anchor T) * (2 * T.card) ^ (X.card - T.card) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hAnchor
  let q : ℝ := 6 / (d : ℝ)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hAtom (T : Finset X) (b : Bundle T) : law.real (atom T b) ≤ q ^ X.card := by
    let edges := selectedArc T b
    by_cases hInj : Function.Injective (source ∘ edges)
    · let classes := (Finset.univ : Finset X).image (source ∘ edges)
      let req := selectedColors edges source label
      have hContain : atom T b ⊆ {ω | ∀ c ∈ classes, paint ω c = some (req c)} :=
        fun ω hω => selectedColors_agree edges source label paint ω hω.2
      have hCard : classes.card = X.card := by
        rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_coe]
      exact (measureReal_mono hContain (measure_ne_top _ _)).trans (hCard ▸ hPaint classes req)
    · have hEmpty : atom T b = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hω => hInj hω.1
      rw [hEmpty, measureReal_empty]
      dsimp [q]
      positivity
  have hEvent (T : Finset X) : law.real (event T) ≤ (12 * a) ^ X.card := by
    by_cases hSmall : L * T.card < X.card
    · have hCover : event T ⊆ ⋃ b ∈ (Finset.univ : Finset (Bundle T)), atom T b := by
        intro ω hω
        obtain ⟨_, b, hb⟩ := hω
        exact Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hb⟩⟩
      have hR : (T.card : ℝ) / (d : ℝ) ≤ a ^ 2 := by
        have hLL : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
        have hSmall' : (L : ℝ) * (T.card : ℝ) < (X.card : ℝ) := by exact_mod_cast hSmall
        have hLe : (T.card : ℝ) ≤ (d : ℝ) * a ^ 2 :=
          le_of_mul_le_mul_left (by simpa [mul_assoc] using (hSmall'.le.trans size)) hLL
        exact (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hLe)
      have hTwo : X.card ≤ 2 * (X.card - T.card) := by
        have hLT : 2 * T.card ≤ L * T.card := Nat.mul_le_mul_right _ hL
        omega
      have hRCap : T.card ≤ X.card := by omega
      have hTotal : T.card + (X.card - T.card) = X.card := Nat.add_sub_of_le hRCap
      refine ((measureReal_mono hCover (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le (Finset.univ : Finset (Bundle T)) (atom T))).trans ?_
      calc
        ∑ b : Bundle T, law.real (atom T b) ≤ ∑ _ : Bundle T, q ^ X.card :=
          Finset.sum_le_sum fun b _ => hAtom T b
        _ = (Fintype.card (Bundle T) : ℝ) * q ^ X.card := by simp
        _ ≤ ((2 * (d : ℝ)) ^ T.card * (2 * (T.card : ℝ)) ^ (X.card - T.card)) *
            q ^ X.card :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hCount T) (by dsimp [q]; positivity)
        _ = (12 : ℝ) ^ X.card * ((T.card : ℝ) / d) ^ (X.card - T.card) := by
          have hPowQ : q ^ X.card = q ^ T.card * q ^ (X.card - T.card) := by
            rw [← pow_add, hTotal]
          have hPow12 : (12 : ℝ) ^ X.card = 12 ^ T.card * 12 ^ (X.card - T.card) := by
            rw [← pow_add, hTotal]
          have hCancel : 2 * (d : ℝ) * q = 12 := by
            dsimp [q]
            have hDN := hD.ne'
            field_simp
            norm_num
          have hRem : 2 * (T.card : ℝ) * q = 12 * ((T.card : ℝ) / d) := by
            dsimp [q]
            ring
          calc
            _ = (2 * (d : ℝ) * q) ^ T.card *
                (2 * (T.card : ℝ) * q) ^ (X.card - T.card) := by
              simp only [hPowQ, mul_pow]
              ring
            _ = _ := by rw [hCancel, hRem, mul_pow, hPow12, mul_assoc]
        _ ≤ (12 : ℝ) ^ X.card * (a ^ 2) ^ (X.card - T.card) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR _) (by positivity)
        _ ≤ (12 : ℝ) ^ X.card * a ^ X.card := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha ha₁ hTwo) (by positivity)
        _ = _ := by rw [mul_pow]
    · have hEmpty : event T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hω => hSmall hω.1
      rw [hEmpty, measureReal_empty]
      positivity
  refine ((measureReal_mono hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le (Finset.univ : Finset (Finset X)) event)).trans ?_
  calc
    ∑ T : Finset X, law.real (event T) ≤ ∑ _ : Finset X, (12 * a) ^ X.card :=
      Finset.sum_le_sum fun T _ => hEvent T
    _ = (2 : ℝ) ^ X.card * (12 * a) ^ X.card := by
      simp [Fintype.card_finset]
    _ = _ := by rw [← mul_pow]; congr 1; ring

omit [DecidableEq E] in
/-- The few-target bound when edges are indexed by their source classes. -/
theorem measureReal_few_reject_targets_le [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset K) (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (d L : ℕ) (hd : 0 < d) (hL : 2 ≤ L) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (size : (X.card : ℝ) ≤ (L : ℝ) * (d : ℝ) * a ^ 2)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (outgoing : ∀ c ∈ X, (E₀.filter fun e => source e = c).card ≤ 2 * d)
    (between : ∀ c ∈ X, ∀ v : V, ((E₀.filter fun e => source e = c).filter
      fun e => target e = v).card ≤ 2) :
    law.real {ω | ∃ selected : ∀ c : X, ↥(E₀.filter fun e => source e = c.val),
      L * (X.attach.image fun c => target (selected c).val).card < X.card ∧
      ∀ c, paint ω c.val = some (label (selected c).val)} ≤ (24 * a) ^ X.card := by
  refine (measureReal_mono (μ := law) ?_ (measure_ne_top _ _)).trans
    (measureReal_few_selected_targets_le law paint X E₀ source source target label d L hd hL a ha ha₁
      size hPaint outgoing between)
  intro ω hω
  obtain ⟨pick, hFew, hHits⟩ := hω
  have hSrc (c : X) : source (pick c).val = c.val := (Finset.mem_filter.mp (pick c).property).2
  exact ⟨pick, hFew, fun u v h => Subtype.ext ((hSrc u).symm.trans (h.trans (hSrc v))),
    fun c => (hSrc c).symm ▸ hHits c⟩

/-- Classes erased to clear every vertex at or above the reject threshold. -/
noncomputable def prunedClasses [DecidableEq V] (paint : Ω → K → Option P)
    (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (threshold : ℕ) (ω : Ω) : Finset K :=
  let hits := realizedRejects E₀ source label paint ω
  (hits.filter fun e => threshold ≤ (hits.filter fun f => target f = target e).card).image source

/-- Keys of the realized rejects that caused an overload, using only the
candidate edges for the keys themselves. All realized rejects count toward
the overload at their target. -/
noncomputable def prunedKeys {B : Type*} [DecidableEq B] [DecidableEq V]
    (paint : Ω → K → Option P) (E₀ candidates : Finset E) (bucket : E → B)
    (source : E → K) (target : E → V) (label : E → P) (threshold : ℕ) (ω : Ω) : Finset B :=
  let hits := realizedRejects E₀ source label paint ω
  (hits.filter fun e => e ∈ candidates ∧ threshold ≤ (hits.filter fun f => target f = target e).card).image bucket

omit [MeasurableSpace Ω] in
private theorem prunedKeys_eq_prunedClasses [DecidableEq V]
    (paint : Ω → K → Option P) (E₀ : Finset E) (source : E → K)
    (target : E → V) (label : E → P) (threshold : ℕ) (ω : Ω) :
    prunedKeys paint E₀ E₀ source source target label threshold ω =
      prunedClasses paint E₀ source target label threshold ω := by
  classical
  unfold prunedKeys prunedClasses
  apply congrArg (fun edges : Finset E => edges.image source)
  apply Finset.ext
  intro e
  simp only [Finset.mem_filter, mem_realizedRejects]
  exact ⟨fun ⟨he, _, h⟩ => ⟨he, h⟩, fun ⟨he, h⟩ => ⟨he, he.1, h⟩⟩

/-- The colors in a fixed palette that are erased from a set of classes. -/
noncomputable def erasedColors [DecidableEq V] [DecidableEq P] (paint : Ω → K → Option P)
    (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (threshold : ℕ) (Y : Finset K) (U : Finset P) (ω : Ω) : Finset P :=
  open Classical in
  U.filter fun a => ∃ c ∈ Y,
    c ∈ prunedClasses paint E₀ source target label threshold ω ∧ paint ω c = some a

omit [MeasurableSpace Ω] in
theorem erasedColors_eq_inter_prunedKeys [DecidableEq V] [DecidableEq P]
    (paint : Ω → K → Option P) (E₀ : Finset E) (source : E → K)
    (target : E → V) (label : E → P) (threshold : ℕ) (Y : Finset K) (U : Finset P) (ω : Ω) :
    erasedColors paint E₀ source target label threshold Y U ω =
      U ∩ prunedKeys paint E₀ (E₀.filter fun e => source e ∈ Y) label source target label threshold ω := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨haU, c, hcY, hcPruned, hcColor⟩ := Finset.mem_filter.mp ha
    obtain ⟨e, he, hSource⟩ := Finset.mem_image.mp hcPruned
    obtain ⟨heHit, heOver⟩ := Finset.mem_filter.mp he
    obtain ⟨heE, heColor⟩ := (mem_realizedRejects ..).mp heHit
    rw [hSource] at heColor
    have hLabel := Option.some.inj (heColor.symm.trans hcColor)
    exact Finset.mem_inter.mpr ⟨haU, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨heHit, Finset.mem_filter.mpr ⟨heE, hSource.symm ▸ hcY⟩, heOver⟩, hLabel⟩⟩
  · intro ha
    obtain ⟨haU, ha⟩ := Finset.mem_inter.mp ha
    obtain ⟨e, he, hLabel⟩ := Finset.mem_image.mp ha
    obtain ⟨heHit, heY, heOver⟩ := Finset.mem_filter.mp he
    have hSource : source e ∈ prunedClasses paint E₀ source target label threshold ω :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heHit, heOver⟩, rfl⟩
    have heColor := ((mem_realizedRejects ..).mp heHit).2
    rw [hLabel] at heColor
    exact Finset.mem_filter.mpr ⟨haU, source e, (Finset.mem_filter.mp heY).2, hSource, heColor⟩

/-- A fixed set of keys is very unlikely to be covered by erased colors.
The threshold depends only on the requested bound, independently of
the degree and the number of vertices. -/
theorem measureReal_all_pruned_keys_le {B : Type*} [DecidableEq B] [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset B) (E₀ candidates : Finset E) (bucket : E → B)
    (source : E → K) (target : E → V) (label : E → P)
    (compatible : ∀ ω e f, paint ω (source e) = some (label e) →
      paint ω (source f) = some (label f) → source e = source f → bucket e = bucket f)
    (d F : ℕ) (hd : 0 < d) (hF : 0 < F) (size : X.card ≤ 2 * d)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ X, (candidates.filter fun e => bucket e = c).card ≤ 2 * d)
    (between : ∀ c ∈ X, ∀ v : V, ((candidates.filter fun e => bucket e = c).filter
      fun e => target e = v).card ≤ 2)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | X ⊆ prunedKeys paint E₀ candidates bucket source target label
      (2 * (101 + F) * (20000 * F ^ 2)) ω} ≤
      2 * (1 / (4 * (F : ℝ))) ^ X.card := by
  classical
  let L := 20000 * F ^ 2
  let m := 100 + F
  let threshold := 2 * (m + 1) * L
  let a : ℝ := 1 / (100 * (F : ℝ))
  let β : ℝ := 1 / (4 * (F : ℝ))
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have hFone : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hL : 2 ≤ L := by
    dsimp [L]
    have hPow : 0 < F ^ 2 := by positivity
    omega
  have hm : 72 ≤ m := by dsimp [m]; omega
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hSize : (X.card : ℝ) ≤ (L : ℝ) * (d : ℝ) * a ^ 2 := calc
    _ ≤ 2 * (d : ℝ) := by exact_mod_cast size
    _ = _ := by
      simp only [L, a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hnz := hFpos.ne'
      field_simp
      ring
  have hβSmall : 24 * a ≤ β := by
    dsimp [a, β]
    rw [mul_one_div]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hβBig : 12 * (1 / 4 : ℝ) ^ m ≤ β := by
    have hPow : (F : ℝ) ≤ (4 : ℝ) ^ F := by
      have hNat : F ≤ 4 ^ F :=
        (Nat.le_of_lt (Nat.lt_two_pow_self (n := F))).trans (Nat.pow_le_pow_left (by decide) _)
      exact_mod_cast hNat
    rw [one_div_pow, mul_one_div]
    dsimp only [β]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      12 * (4 * (F : ℝ)) ≤ 48 * (4 : ℝ) ^ F := by linarith
      _ ≤ (4 : ℝ) ^ 100 * (4 : ℝ) ^ F :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 * (4 : ℝ) ^ m := by
        change _ = 1 * (4 : ℝ) ^ (100 + F)
        rw [pow_add, one_mul]
  let Selection := ∀ c : X, ↥(candidates.filter fun e => bucket e = c.val)
  let centers (sel : Selection) := X.attach.image fun c => target (sel c).val
  let few : Set Ω := {ω | ∃ sel : Selection, L * (centers sel).card < X.card ∧
    Function.Injective (fun c => source (sel c).val) ∧
    ∀ c, paint ω (source (sel c).val) = some (label (sel c).val)}
  let many : Set Ω := {ω | ∃ sel : Selection, X.card ≤ L * (centers sel).card ∧
    Function.Injective (fun c => source (sel c).val) ∧
    (∀ c, paint ω (source (sel c).val) = some (label (sel c).val)) ∧
    ∀ v ∈ centers sel, threshold ≤ ((realizedRejects E₀ source label paint ω).filter
      fun e => target e = v).card}
  have hCover : {ω | X ⊆ prunedKeys paint E₀ candidates bucket source target label threshold ω} ⊆ few ∪ many := by
    intro ω hω
    let pruned := prunedKeys paint E₀ candidates bucket source target label threshold ω
    let hits := realizedRejects E₀ source label paint ω
    have hPick (c : X) : ∃ e : E,
        (e ∈ candidates ∧ bucket e = c.val) ∧
        paint ω (source e) = some (label e) ∧
        threshold ≤ (hits.filter fun f => target f = target e).card := by
      have hc : c.val ∈ pruned := hω c.property
      obtain ⟨e, he, hec⟩ := Finset.mem_image.mp hc
      obtain ⟨heHit, heCand, heThreshold⟩ := Finset.mem_filter.mp he
      obtain ⟨_, heColor⟩ := Finset.mem_filter.mp heHit
      exact ⟨e, ⟨heCand, hec⟩, heColor, heThreshold⟩
    choose pick hPick using hPick
    let sel : Selection := fun c => ⟨pick c, Finset.mem_filter.mpr (hPick c).1⟩
    have hInj : Function.Injective (fun c => source (sel c).val) := by
      intro u v he
      have hBucket := compatible ω (pick u) (pick v) (hPick u).2.1 (hPick v).2.1 he
      exact Subtype.ext (((hPick u).1.2).symm.trans (hBucket.trans (hPick v).1.2))
    by_cases hSplit : L * (centers sel).card < X.card
    · exact Or.inl ⟨sel, hSplit, hInj, fun c => (hPick c).2.1⟩
    · apply Or.inr
      refine ⟨sel, le_of_not_gt hSplit, hInj, fun c => (hPick c).2.1, ?_⟩
      intro v hv
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hPick c).2.2
  have hFew : law.real few ≤ β ^ X.card :=
    (measureReal_few_selected_targets_le law paint X candidates bucket source target label d L hd hL a ha ha₁
      hSize hPaint outgoing between).trans (pow_le_pow_left₀ (by positivity) hβSmall _)
  have hMany : law.real many ≤ β ^ X.card :=
    (measureReal_many_selected_targets_le law paint X E₀ candidates bucket source target label d L m hd hm
      hPaint degree outgoing capacity).trans (pow_le_pow_left₀ (by positivity) hβBig _)
  have h := ((measureReal_mono hCover (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add hFew hMany)
  have hTh : threshold = 2 * (101 + F) * (20000 * F ^ 2) := by dsimp [threshold, m, L]; ring
  rwa [hTh, ← two_mul] at h

/-- The joint pruning bound for a fixed set of classes. -/
theorem measureReal_all_pruned_le [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (X : Finset K) (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (d F : ℕ) (hd : 0 < d) (hF : 0 < F) (size : X.card ≤ 2 * d)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ X, (E₀.filter fun e => source e = c).card ≤ 2 * d)
    (between : ∀ c ∈ X, ∀ v : V, ((E₀.filter fun e => source e = c).filter
      fun e => target e = v).card ≤ 2)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | X ⊆ prunedClasses paint E₀ source target label
      (2 * (101 + F) * (20000 * F ^ 2)) ω} ≤
      2 * (1 / (4 * (F : ℝ))) ^ X.card := by
  simpa only [prunedKeys_eq_prunedClasses] using
    measureReal_all_pruned_keys_le law paint X E₀ E₀ source source target label
      (fun _ _ _ _ _ h => h) d F hd hF size hPaint degree outgoing between capacity

/-- Among at most twice the degree many keys, erasing at least an
inverse-F fraction in the initial round has exponentially small probability. -/
theorem measureReal_many_keys_pruned_le {B : Type*} [DecidableEq B] [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (Y : Finset B) (E₀ candidates : Finset E) (bucket : E → B)
    (source : E → K) (target : E → V) (label : E → P)
    (compatible : ∀ ω e f, paint ω (source e) = some (label e) →
      paint ω (source f) = some (label f) → source e = source f → bucket e = bucket f)
    (d F n : ℕ) (hd : 0 < d) (hF : 0 < F) (size : Y.card ≤ 2 * d) (fraction : Y.card ≤ F * n)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ Y, (candidates.filter fun e => bucket e = c).card ≤ 2 * d)
    (between : ∀ c ∈ Y, ∀ v : V, ((candidates.filter fun e => bucket e = c).filter
      fun e => target e = v).card ≤ 2)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | n ≤ (Y ∩ prunedKeys paint E₀ candidates bucket source target label
      (2 * (101 + F) * (20000 * F ^ 2)) ω).card} ≤ 2 * (3 / 4 : ℝ) ^ n := by
  classical
  let pruned := prunedKeys paint E₀ candidates bucket source target label (2 * (101 + F) * (20000 * F ^ 2))
  let event (X : Finset B) : Set Ω := {ω | X ⊆ pruned ω}
  let family := Y.powersetCard n
  let β : ℝ := 1 / (4 * (F : ℝ))
  have hSub : {ω | n ≤ (Y ∩ pruned ω).card} ⊆ ⋃ X ∈ family, event X := by
    intro ω hω
    obtain ⟨X, hX, hCard⟩ := Finset.exists_subset_card_eq hω
    exact Set.mem_iUnion.mpr ⟨X, Set.mem_iUnion.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hX.trans Finset.inter_subset_left, hCard⟩,
        hX.trans Finset.inter_subset_right⟩⟩
  have hEach (X : Finset B) (hX : X ∈ family) : law.real (event X) ≤ 2 * β ^ n := by
    obtain ⟨hXY, hCard⟩ := Finset.mem_powersetCard.mp hX
    rw [← hCard]
    exact measureReal_all_pruned_keys_le law paint X E₀ candidates bucket source target label compatible d F hd hF
      ((Finset.card_le_card hXY).trans size) hPaint degree (fun c hc => outgoing c (hXY hc))
      (fun c hc => between c (hXY hc)) capacity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hBase : (Y.card : ℝ) * β ≤ (n : ℝ) * (1 / 4) := by
    have hF' : (0 : ℝ) < F := by exact_mod_cast hF
    have hFrac : (Y.card : ℝ) ≤ (F : ℝ) * (n : ℝ) := by exact_mod_cast fraction
    dsimp [β]
    rw [mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hChoose : (Y.card.choose n : ℝ) * β ^ n ≤ (3 / 4 : ℝ) ^ n := by
    simpa only [show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num] using
      choose_mul_pow_le Y.card n β (1 / 4) hβ (by norm_num) hBase
  refine ((measureReal_mono hSub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le family event)).trans ?_
  calc
    ∑ X ∈ family, law.real (event X) ≤ ∑ _ ∈ family, 2 * β ^ n := Finset.sum_le_sum hEach
    _ = 2 * ((Y.card.choose n : ℝ) * β ^ n) := by
      simp [family]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hChoose (by norm_num)

/-- The exponential pruning bound on a set of initial classes. -/
theorem measureReal_many_classes_pruned_le [DecidableEq V]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (Y : Finset K) (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (d F n : ℕ) (hd : 0 < d) (hF : 0 < F) (size : Y.card ≤ 2 * d) (fraction : Y.card ≤ F * n)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ)))
    (degree : ∀ v : V, (E₀.filter fun e => target e = v).card ≤ d)
    (outgoing : ∀ c ∈ Y, (E₀.filter fun e => source e = c).card ≤ 2 * d)
    (between : ∀ c ∈ Y, ∀ v : V, ((E₀.filter fun e => source e = c).filter
      fun e => target e = v).card ≤ 2)
    (capacity : ∀ ω c, ((realizedRejects E₀ source label paint ω).filter
      fun e => source e = c).card ≤ 2) :
    law.real {ω | n ≤ (Y ∩ prunedClasses paint E₀ source target label
      (2 * (101 + F) * (20000 * F ^ 2)) ω).card} ≤ 2 * (3 / 4 : ℝ) ^ n := by
  simpa only [prunedKeys_eq_prunedClasses] using
    measureReal_many_keys_pruned_le law paint Y E₀ E₀ source source target label
      (fun _ _ _ _ _ h => h) d F n hd hF size fraction hPaint degree outgoing between capacity

omit [DecidableEq E] [MeasurableSpace Ω] in
/-- Remove the colors of the classes whose rejects caused an overload. -/
noncomputable def prunePaint [DecidableEq V] (paint : Ω → K → Option P)
    (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (threshold : ℕ) (ω : Ω) (c : K) : Option P :=
  if c ∈ prunedClasses paint E₀ source target label threshold ω then none else paint ω c

omit [DecidableEq E] [MeasurableSpace Ω] in
/-- After erasing those classes, every vertex is below the reject threshold. -/
theorem rejects_after_pruning_lt [DecidableEq V] (paint : Ω → K → Option P)
    (E₀ : Finset E) (source : E → K) (target : E → V) (label : E → P)
    (threshold : ℕ) (positive : 0 < threshold) (ω : Ω) (v : V) :
    ((realizedRejects E₀ source label (prunePaint paint E₀ source target label threshold) ω).filter
      fun e => target e = v).card < threshold := by
  classical
  let before := realizedRejects E₀ source label paint ω
  let after := realizedRejects E₀ source label (prunePaint paint E₀ source target label threshold) ω
  have hKeep (e : E) (he : e ∈ after) :
      e ∈ before ∧ source e ∉ prunedClasses paint E₀ source target label threshold ω := by
    obtain ⟨heE, heColor⟩ := Finset.mem_filter.mp he
    by_cases hPruned : source e ∈ prunedClasses paint E₀ source target label threshold ω
    · simp [prunePaint, hPruned] at heColor
    · exact ⟨Finset.mem_filter.mpr ⟨heE, by simpa [prunePaint, hPruned] using heColor⟩, hPruned⟩
  by_cases hOver : threshold ≤ (before.filter fun e => target e = v).card
  · have hEmpty : (after.filter fun e => target e = v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heAfter, hev⟩ := Finset.mem_filter.mp he
      obtain ⟨heBefore, heNot⟩ := hKeep e heAfter
      apply heNot
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heBefore, hev.symm ▸ hOver⟩, rfl⟩
    change (after.filter fun e => target e = v).card < _
    simpa [hEmpty] using positive
  · exact (Finset.card_le_card (Finset.filter_subset_filter _
      (fun e he => (hKeep e he).1))).trans_lt (lt_of_not_ge hOver)

omit [DecidableEq E] [MeasurableSpace Ω] in
/-- Only colors actually erased from the neighborhood can lose their
repeated appearances during reject removal. -/
theorem repeated_colors_survive_pruning {W : Type*} [DecidableEq V] [DecidableEq P]
    (paint : Ω → K → Option P) (E₀ : Finset E) (source : E → K)
    (target : E → V) (label : E → P) (threshold : ℕ) (ω : Ω)
    (classOf : W → K) (neighbors : Finset W) (palette repeated : Finset P)
    (inPalette : repeated ⊆ palette)
    (repeats : ∀ a ∈ repeated, ∃ u ∈ neighbors, ∃ v ∈ neighbors,
      u ≠ v ∧ paint ω (classOf u) = some a ∧ paint ω (classOf v) = some a) :
    ∃ survivors ⊆ repeated,
      repeated.card - (erasedColors paint E₀ source target label threshold
        (neighbors.image classOf) palette ω).card ≤ survivors.card ∧
      ∀ a ∈ survivors, ∃ u ∈ neighbors, ∃ v ∈ neighbors,
        u ≠ v ∧
        prunePaint paint E₀ source target label threshold ω (classOf u) = some a ∧
        prunePaint paint E₀ source target label threshold ω (classOf v) = some a := by
  let erased := erasedColors paint E₀ source target label threshold (neighbors.image classOf) palette ω
  refine ⟨repeated \ erased, Finset.sdiff_subset, ?_, ?_⟩
  · have hSplit := Finset.card_sdiff_add_card_inter repeated erased
    have hInter : (repeated ∩ erased).card ≤ erased.card := Finset.card_le_card Finset.inter_subset_right
    change repeated.card - erased.card ≤ (repeated \ erased).card
    omega
  · intro a ha
    obtain ⟨haRep, haKeep⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨u, hu, v, hv, hne, hue, hve⟩ := repeats a haRep
    have hKeep (w : W) (hw : w ∈ neighbors) (hColor : paint ω (classOf w) = some a) :
        prunePaint paint E₀ source target label threshold ω (classOf w) = some a := by
      have hNot : classOf w ∉ prunedClasses paint E₀ source target label threshold ω := by
        intro hErase
        exact haKeep (Finset.mem_filter.mpr
          ⟨inPalette haRep, classOf w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, hErase, hColor⟩)
      simpa [prunePaint, hNot] using hColor
    exact ⟨u, hu, v, hv, hne, hKeep u hu hue, hKeep v hv hve⟩

/-- Palette colors that occur at two distinct vertices in a finite set. -/
noncomputable def repeatedColorsIn {W : Type*} [DecidableEq W] [DecidableEq P]
    (assignment : W → Option P) (neighbors : Finset W) (palette : Finset P) : Finset P :=
  palette.filter fun a => ∃ u ∈ neighbors, ∃ v ∈ neighbors,
    u ≠ v ∧ assignment u = some a ∧ assignment v = some a

end Witnesses

section Graph

open SimpleGraph

variable [Fintype V] [DecidableEq V] [DecidableEq K]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each graph edge can cause an incoming reject from either endpoint.
The first coordinate is the endpoint whose color is being tested. -/
def graphRejectArcs : Finset (V × V) :=
  ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter fun e => G.Adj e.1 e.2

private theorem graphRejectArcs_target_card_le (v : V) :
    ((graphRejectArcs G).filter fun e => e.2 = v).card ≤ G.degree v := by
  change ((graphRejectArcs G).filter fun e => e.2 = v).card ≤ (G.neighborFinset v).card
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨he, hev⟩ := Finset.mem_filter.mp he
    have hAdj := (Finset.mem_filter.mp he).2
    exact (G.mem_neighborFinset v e.1).mpr (hev ▸ hAdj.symm)
  · intro e he f hf heq
    exact Prod.ext heq ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

private theorem graphRejectArcs_source_card_le (u : V) :
    ((graphRejectArcs G).filter fun e => e.1 = u).card ≤ G.degree u := by
  apply Finset.card_le_card_of_injOn Prod.swap _ _ |>.trans (graphRejectArcs_target_card_le G u)
  · intro e he
    obtain ⟨he, heu⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp he).2.symm⟩, heu⟩
  · exact fun _ _ _ _ h => Prod.swap_injective h

/-- There are at most two degrees' worth of potential reject witnesses
from any class of size at most two. -/
theorem graphRejectArcs_class_card_le (classOf : V → K) (d : ℕ)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ 2)
    (c : K) :
    ((graphRejectArcs G).filter fun e => classOf e.1 = c).card ≤ 2 * d := by
  let members := (Finset.univ : Finset V).filter fun v => classOf v = c
  let arcs := (graphRejectArcs G).filter fun e => classOf e.1 = c
  have hTo : Set.MapsTo Prod.fst (arcs : Set (V × V)) (members : Set V) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  calc
    arcs.card = ∑ v ∈ members, (arcs.filter fun e => e.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise hTo
    _ ≤ ∑ _ ∈ members, d := by
      apply Finset.sum_le_sum
      intro v _
      exact (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.filter_subset _ _))).trans ((graphRejectArcs_source_card_le G v).trans (maxDegree v))
    _ = members.card * d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (classSize c)

/-- At most two edges go from a class of at most two vertices to any
fixed vertex. -/
theorem graphRejectArcs_between_card_le (classOf : V → K)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ 2)
    (c : K) (v : V) :
    (((graphRejectArcs G).filter fun e => classOf e.1 = c).filter fun e => e.2 = v).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans (classSize c)
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
  · intro e he f hf heq
    exact Prod.ext heq ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)

/-- Proper edge labels allow a vertex to cause at most one reject, so a
class contributes at most as many rejects as it has vertices. -/
theorem graph_reject_class_capacity (paint : Ω → K → Option P) (classOf : V → K)
    (label : V → V → P) (b : ℕ)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ b)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (ω : Ω) (c : K) :
    ((realizedRejects (graphRejectArcs G) (classOf ∘ Prod.fst) (fun e => label e.1 e.2) paint ω).filter
      fun e => classOf e.1 = c).card ≤ b := by
  classical
  let hits := (realizedRejects (graphRejectArcs G) (classOf ∘ Prod.fst)
    (fun e => label e.1 e.2) paint ω).filter fun e => classOf e.1 = c
  have hTo : Set.MapsTo Prod.fst (hits : Set (V × V))
      (((Finset.univ : Finset V).filter fun v => classOf v = c) : Set V) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  have hOne : Set.InjOn Prod.fst (hits : Set (V × V)) := by
    intro e he f hf hFirst
    obtain ⟨he, hec⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, hfc⟩ := Finset.mem_filter.mp hf
    obtain ⟨heAdj, heColor⟩ := Finset.mem_filter.mp he
    obtain ⟨hfAdj, hfColor⟩ := Finset.mem_filter.mp hf
    have eAdj := (Finset.mem_filter.mp heAdj).2
    have fAdj := (Finset.mem_filter.mp hfAdj).2
    apply Prod.ext hFirst
    by_contra hSecond
    apply proper e.1 e.2 f.2 eAdj (hFirst.symm ▸ fAdj) hSecond
    have heq : paint ω (classOf e.1) = paint ω (classOf f.1) := by rw [hFirst]
    have hLabels : label e.1 e.2 = label f.1 f.2 :=
      Option.some.inj (heColor.symm.trans (heq.trans hfColor))
    simpa only [hFirst] using hLabels
  exact (Finset.card_le_card_of_injOn Prod.fst hTo hOne).trans (classSize c)

/-- The overload bound for a graph colored in classes of at most two
vertices. The conditioning prescribes their colors only on a fixed set
of classes. -/
theorem measureReal_graph_prescriptions_and_overloads_le [MeasurableSpace Ω]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P)
    (q : ℝ) (hq : 0 ≤ q) (hPaint : PrescriptionBound law paint q)
    (classOf : V → K) (label : V → V → P)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ 2)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (X : Finset K) (desired : K → P) (R : Finset V) (d threshold k : ℕ)
    (maxDegree : ∀ v, G.degree v ≤ d)
    (enough : 2 * (X.card + k) ≤ threshold * R.card) :
    law.real {ω | (∀ c ∈ X, paint ω c = some (desired c)) ∧ ∀ v ∈ R, threshold ≤
      ((realizedRejects (graphRejectArcs G) (classOf ∘ Prod.fst) (fun e => label e.1 e.2) paint ω).filter
        fun e => e.2 = v).card} ≤
      ((d * R.card).choose k : ℝ) * q ^ (X.card + k) :=
  measureReal_prescriptions_and_overloads_le law paint q hq hPaint X desired (graphRejectArcs G)
    (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) R d 2 threshold k (by decide)
    (fun v _ => (graphRejectArcs_target_card_le G v).trans (maxDegree v))
    (graph_reject_class_capacity G paint classOf label 2 classSize proper) enough

/-- Exponential reject-removal bound for the first random coloring of a
graph with classes of size at most two. -/
theorem measureReal_graph_many_classes_pruned_le [MeasurableSpace Ω]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (classOf : V → K) (label : V → V → P)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ 2)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (Y : Finset K) (d F n : ℕ) (hd : 0 < d) (hF : 0 < F)
    (maxDegree : ∀ v, G.degree v ≤ d) (size : Y.card ≤ 2 * d) (fraction : Y.card ≤ F * n)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ))) :
    law.real {ω | n ≤ (Y ∩ prunedClasses paint (graphRejectArcs G)
      (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2)
      (2 * (101 + F) * (20000 * F ^ 2)) ω).card} ≤ 2 * (3 / 4 : ℝ) ^ n :=
  measureReal_many_classes_pruned_le law paint Y (graphRejectArcs G)
    (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2) d F n hd hF size fraction hPaint
    (fun v => (graphRejectArcs_target_card_le G v).trans (maxDegree v))
    (fun c _ => graphRejectArcs_class_card_le G classOf d maxDegree classSize c)
    (fun c _ v => graphRejectArcs_between_card_le G classOf classSize c v)
    (graph_reject_class_capacity G paint classOf label 2 classSize proper)

/-- The exponential bound for erasing colors from a fixed palette and a
fixed collection of classes. A larger degree cap can accommodate a
collection containing one more class than the graph's maximum degree. -/
theorem measureReal_graph_many_colors_erased_le [MeasurableSpace Ω] [DecidableEq P]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (classOf : V → K) (label : V → V → P)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ 2)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (Y : Finset K) (U : Finset P) (d F n : ℕ) (hd : 0 < d) (hF : 0 < F)
    (maxDegree : ∀ v, G.degree v ≤ d) (classBound : Y.card ≤ d)
    (paletteBound : U.card ≤ 2 * d) (fraction : U.card ≤ F * n)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ))) :
    law.real {ω | n ≤ (erasedColors paint (graphRejectArcs G)
      (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2)
      (2 * (101 + F) * (20000 * F ^ 2)) Y U ω).card} ≤ 2 * (3 / 4 : ℝ) ^ n := by
  classical
  let candidates := (graphRejectArcs G).filter fun e => classOf e.1 ∈ Y
  let members := (Finset.univ : Finset V).filter fun v => classOf v ∈ Y
  have hMembers : members.card ≤ 2 * d := calc
    _ = ∑ c ∈ Y, (members.filter fun v => classOf v = c).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun _ hv => (Finset.mem_filter.mp hv).2 : Set.MapsTo classOf (members : Set V) (Y : Set K))
    _ ≤ ∑ _ ∈ Y, 2 := Finset.sum_le_sum fun c _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (classSize c)
    _ = 2 * Y.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ classBound
  have hOutgoing (a : P) : (candidates.filter fun e => label e.1 e.2 = a).card ≤ 2 * d := by
    refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans hMembers
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩
    · intro e he f hf hFirst
      obtain ⟨he, heColor⟩ := Finset.mem_filter.mp he
      obtain ⟨hf, hfColor⟩ := Finset.mem_filter.mp hf
      have heAdj := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hfAdj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      apply Prod.ext hFirst
      by_contra hSecond
      apply proper e.1 e.2 f.2 heAdj (hFirst.symm ▸ hfAdj) hSecond
      have hSame := heColor.trans hfColor.symm
      simpa only [hFirst] using hSame
  have hBetween (a : P) (v : V) :
      ((candidates.filter fun e => label e.1 e.2 = a).filter fun e => e.2 = v).card ≤ 2 := by
    apply le_trans (b := 1) _ (by decide)
    apply Finset.card_le_one.mpr
    intro e he f hf
    obtain ⟨he, hev⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, hfv⟩ := Finset.mem_filter.mp hf
    obtain ⟨he, heColor⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, hfColor⟩ := Finset.mem_filter.mp hf
    have heAdj := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hfAdj := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    have heV : G.Adj v e.1 := hev ▸ heAdj.symm
    have hfV : G.Adj v f.1 := hfv ▸ hfAdj.symm
    apply Prod.ext _ (hev.trans hfv.symm)
    by_contra hFirst
    apply proper v e.1 f.1 heV hfV hFirst
    have heSym := (symmetric e.1 e.2 heAdj).symm.trans heColor
    have hfSym := (symmetric f.1 f.2 hfAdj).symm.trans hfColor
    rw [hev] at heSym
    rw [hfv] at hfSym
    exact heSym.trans hfSym.symm
  have hCompatibility (ω : Ω) (e f : V × V)
      (he : paint ω (classOf e.1) = some (label e.1 e.2))
      (hf : paint ω (classOf f.1) = some (label f.1 f.2)) (hClass : classOf e.1 = classOf f.1) :
      label e.1 e.2 = label f.1 f.2 := by
    rw [hClass] at he
    exact Option.some.inj (he.symm.trans hf)
  simp only [erasedColors_eq_inter_prunedKeys]
  exact measureReal_many_keys_pruned_le law paint U (graphRejectArcs G) candidates
    (fun e => label e.1 e.2) (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2)
    hCompatibility d F n hd hF paletteBound fraction hPaint
    (fun v => (graphRejectArcs_target_card_le G v).trans (maxDegree v))
    (fun a _ => hOutgoing a) (fun a _ v => hBetween a v)
    (graph_reject_class_capacity G paint classOf label 2 classSize proper)

/-- The failure probability for repeated colors after reject removal is
bounded by the failure probability before removal plus the erased-color tail. -/
theorem measureReal_few_repeated_after_pruning_le [MeasurableSpace Ω] [DecidableEq P]
    (law : Measure Ω) [IsFiniteMeasure law] (paint : Ω → K → Option P) [Inhabited P]
    (classOf : V → K) (label : V → V → P)
    (classSize : ∀ c, ((Finset.univ : Finset V).filter fun v => classOf v = c).card ≤ 2)
    (proper : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → label v u ≠ label v w)
    (symmetric : ∀ v u, G.Adj v u → label v u = label u v)
    (neighbors : Finset V) (palette : Finset P) (d F n t : ℕ) (hd : 0 < d) (hF : 0 < F)
    (maxDegree : ∀ v, G.degree v ≤ d) (neighborBound : neighbors.card ≤ d)
    (paletteBound : palette.card ≤ 2 * d) (fraction : palette.card ≤ F * n)
    (hPaint : PrescriptionBound law paint (6 / (d : ℝ))) :
    law.real {ω | (repeatedColorsIn
      (fun v => prunePaint paint (graphRejectArcs G) (classOf ∘ Prod.fst) Prod.snd (fun e => label e.1 e.2)
        (2 * (101 + F) * (20000 * F ^ 2)) ω (classOf v)) neighbors palette).card < t - n} ≤
      law.real {ω | (repeatedColorsIn (fun v => paint ω (classOf v)) neighbors palette).card < t}
        + 2 * (3 / 4 : ℝ) ^ n := by
  let E₀ := graphRejectArcs G
  let source := classOf ∘ (Prod.fst : V × V → V)
  let edgeLabel (e : V × V) := label e.1 e.2
  let threshold := 2 * (101 + F) * (20000 * F ^ 2)
  let Y := neighbors.image classOf
  let erased := erasedColors paint E₀ source Prod.snd edgeLabel threshold Y palette
  let before (ω : Ω) := repeatedColorsIn (fun v => paint ω (classOf v)) neighbors palette
  let after (ω : Ω) := repeatedColorsIn
    (fun v => prunePaint paint E₀ source Prod.snd edgeLabel threshold ω (classOf v)) neighbors palette
  have hErased : law.real {ω | n ≤ (erased ω).card} ≤ 2 * (3 / 4 : ℝ) ^ n :=
    measureReal_graph_many_colors_erased_le G law paint classOf label classSize proper symmetric
      Y palette d F n hd hF maxDegree (Finset.card_image_le.trans neighborBound) paletteBound fraction hPaint
  have hSub : {ω | (after ω).card < t - n} ⊆
      {ω | (before ω).card < t} ∪ {ω | n ≤ (erased ω).card} := by
    intro ω hω
    by_cases hBefore : (before ω).card < t
    · exact Or.inl hBefore
    by_cases hErase : n ≤ (erased ω).card
    · exact Or.inr hErase
    have hRep : ∀ a ∈ before ω, ∃ u ∈ neighbors, ∃ v ∈ neighbors,
        u ≠ v ∧ paint ω (classOf u) = some a ∧ paint ω (classOf v) = some a :=
      fun _ ha => (Finset.mem_filter.mp ha).2
    obtain ⟨survivors, hSubRep, hCount, hSurvive⟩ :=
      repeated_colors_survive_pruning paint E₀ source Prod.snd edgeLabel threshold ω
        classOf neighbors palette (before ω) (Finset.filter_subset _ _) hRep
    have hSurvivors : survivors ⊆ after ω := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hSubRep ha)).1, hSurvive a ha⟩
    have hCards := Finset.card_le_card hSurvivors
    change (before ω).card - (erased ω).card ≤ survivors.card at hCount
    change (after ω).card < t - n at hω
    omega
  exact ((measureReal_mono hSub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)).trans (add_le_add le_rfl hErased)

end Graph

end MolloyReed.InitialRejects
