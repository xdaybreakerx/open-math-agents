import PhaseTwoPlacementIteration
import Mathlib.Logic.Function.DependsOn
import Mathlib.Probability.Moments.Basic

/-! Bound the external color load by a sum of independent, nonnegative
contributions from the groups that can use the color. -/

namespace MolloyReed.DenseColoring

open MeasureTheory ProbabilityTheory

/-- A product of bounded nonnegative group scores has an upper tail
controlled by the sum of their means and the maximal group contribution. -/
theorem measureReal_pi_sum_ge_le_of_bounded
    {J : Type*} [Fintype J] {Ω : J → Type*}
    [∀ j, Finite (Ω j)] [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSingletonClass (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (score : ∀ j, Ω j → ℝ) (B M t : ℝ) (hB : 0 < B)
    (hScore : ∀ j, ∀ᵐ x ∂μ j, 0 ≤ score j x ∧ score j x ≤ B)
    (hMean : (∑ j, ∫ x, score j x ∂μ j) ≤ M) :
    (Measure.pi μ).real {f | t ≤ ∑ j, score j (f j)} ≤
      Real.exp (((Real.exp 1 - 1) * M - t) / B) := by
  classical
  let law := Measure.pi μ
  let X (j : J) (f : ∀ j, Ω j) := score j (f j)
  let a := 1 / B
  let k := (Real.exp 1 - 1) * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hk : 0 ≤ k := by
    dsimp only [k]
    have h := Real.exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
    rw [Real.exp_zero] at h
    exact mul_nonneg (sub_nonneg.mpr h) ha
  have hMeas (j : J) : Measurable (X j) := measurable_of_countable _
  have hIndep : iIndepFun X law :=
    iIndepFun_pi (μ := μ) (X := score) (fun j => (measurable_of_countable (score j)).aemeasurable)
  have hChord (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ B) : Real.exp (a * x) ≤ 1 + k * x := by
    have hax0 : 0 ≤ a * x := mul_nonneg ha hx
    have hax1 : a * x ≤ 1 := by
      dsimp [a]
      rw [one_div_mul_eq_div]
      exact (div_le_iff₀ hB).mpr (by simpa using hxb)
    calc
      _ = Real.exp ((1 - a * x) * 0 + (a * x) * 1) := by ring_nf
      _ ≤ (1 - a * x) * Real.exp 0 + (a * x) * Real.exp 1 :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hax0 (by ring)
      _ = _ := by rw [Real.exp_zero]; dsimp only [k]; ring
  have hIntegral (j : J) : (∫ f, X j f ∂law) = ∫ x, score j x ∂μ j := by
    let eval (f : ∀ j, Ω j) := f j
    have hm := measurePreserving_eval μ j
    change (∫ f, score j (eval f) ∂law) = _
    rw [← integral_map hm.measurable.aemeasurable (measurable_of_countable (score j)).aestronglyMeasurable,
      hm.map_eq]
  have hMgf (j : J) : mgf (X j) law a ≤ Real.exp (k * (∫ x, score j x ∂μ j)) := by
    have hm := measurePreserving_eval μ j
    have hPi : ∀ᵐ f ∂law, 0 ≤ X j f ∧ X j f ≤ B := by
      have hPull : ∀ᵐ x ∂law.map (Function.eval j), 0 ≤ score j x ∧ score j x ≤ B := by
        change ∀ᵐ x ∂(Measure.pi μ).map (Function.eval j), _
        rw [hm.map_eq]
        exact hScore j
      exact (ae_map_iff hm.measurable.aemeasurable (Set.to_countable _).measurableSet).mp hPull
    calc
      _ ≤ ∫ f, (1 + k * X j f) ∂law := integral_mono_ae Integrable.of_finite Integrable.of_finite
        (hPi.mono fun f hf => hChord _ hf.1 hf.2)
      _ = 1 + k * (∫ x, score j x ∂μ j) := by
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, integral_const_mul,
          hIntegral]
        simp
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (k * (∫ x, score j x ∂μ j))
  have hTail := measure_ge_le_exp_mul_mgf (X := ∑ j, X j) (μ := law) t ha Integrable.of_finite
  rw [hIndep.mgf_sum hMeas] at hTail
  calc
    _ ≤ Real.exp (-a * t) * ∏ j, mgf (X j) law a := by
      simpa only [Finset.sum_apply] using hTail
    _ ≤ Real.exp (-a * t) * ∏ j, Real.exp (k * (∫ x, score j x ∂μ j)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      exact Finset.prod_le_prod (fun j _ => mgf_nonneg) (fun j _ => hMgf j)
    _ = Real.exp (-a * t + k * ∑ j, ∫ x, score j x ∂μ j) := by
      rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]
    _ ≤ Real.exp (-a * t + k * M) := Real.exp_le_exp.mpr
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hMean hk))
    _ = _ := by dsimp only [a, k]; ring_nf

end MolloyReed.DenseColoring

namespace MolloyReed.RandomClassColors.InitialClassPartition

open MeasureTheory MolloyReed.DenseColoring
open scoped MolloyReed.DenseColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

attribute [local instance] InitialClassPartition.groupDecidableEq InitialClassPartition.groupFintype

/-- Count edges into the target from the eligible vertices of one class. -/
def externalClassLoad (P : InitialClassPartition G d) (target sources : Finset V)
    (q : Sigma P.Slot) : ℕ :=
  ∑ v ∈ P.vertices q ∩ sources, insideDegree G target v

theorem externalClassLoad_le (P : InitialClassPartition G d) (target sources : Finset V)
    (b : ℕ) (hLight : ∀ v ∈ sources, insideDegree G target v ≤ b) (q : Sigma P.Slot) :
    P.externalClassLoad target sources q ≤ 2 * b := by
  calc
    _ ≤ ∑ _ ∈ P.vertices q ∩ sources, b := Finset.sum_le_sum fun v hv => hLight v (Finset.mem_inter.mp hv).2
    _ = (P.vertices q ∩ sources).card * b := by simp
    _ ≤ (P.vertices q).card * b := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)
    _ ≤ _ := Nat.mul_le_mul_right _ (P.class_properties q).1

theorem sum_externalClassLoad_le_cut (P : InitialClassPartition G d)
    (target sources : Finset V) (hApart : Disjoint target sources) (slots : ∀ j, Finset (P.Slot j)) :
    (∑ j, ∑ w ∈ slots j, P.externalClassLoad target sources ⟨j, w⟩) ≤ cutSize G target := by
  classical
  have hFiber (q : Sigma P.Slot) :
      P.vertices q ∩ sources = sources.filter (fun v => P.classOf v = q) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, P.belongs q v h.1⟩, fun h => ⟨h.2 ▸ P.cover v, h.1⟩⟩
  calc
    _ ≤ ∑ j, ∑ w : P.Slot j, P.externalClassLoad target sources ⟨j, w⟩ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ q : Sigma P.Slot, P.externalClassLoad target sources q := by rw [Fintype.sum_sigma]
    _ = ∑ v ∈ sources, insideDegree G target v := by
      simp only [externalClassLoad, hFiber]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = ∑ v ∈ target, insideDegree G sources v := sum_insideDegree_comm G sources target
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxNear, hxSource⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxNear, fun hxTarget => Finset.disjoint_left.mp hApart hxTarget hxSource⟩

/-- Only classes that were available to receive a new color are counted. -/
noncomputable def groupNewExternalColorLoad (P : InitialClassPartition G d) (target sources : Finset V)
    (j : P.Group) (slots : Finset (P.Slot j)) (c : Fin (d + 1)) (s : P.DenseState j) : ℝ :=
  ∑ w ∈ slots, if s.paint w = some c then (P.externalClassLoad target sources ⟨j, w⟩ : ℝ) else 0

theorem groupNewExternalColorLoad_mem_Icc (P : InitialClassPartition G d) (target sources : Finset V)
    (j : P.Group) (slots : Finset (P.Slot j)) (c : Fin (d + 1)) (s : P.DenseState j) (b : ℕ)
    (hLight : ∀ v ∈ sources, insideDegree G target v ≤ b)
    (hInj : ∀ w w' a, s.paint w = some a → s.paint w' = some a → w = w') :
    P.groupNewExternalColorLoad target sources j slots c s ∈ Set.Icc 0 (2 * (b : ℝ)) := by
  let hits := slots.filter fun w => s.paint w = some c
  have hCard : hits.card ≤ 1 := Finset.card_le_one.mpr fun w hw z hz =>
    hInj w z c (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hz).2
  have hScore : P.groupNewExternalColorLoad target sources j slots c s =
      ∑ w ∈ hits, (P.externalClassLoad target sources ⟨j, w⟩ : ℝ) := by
    rw [groupNewExternalColorLoad, Finset.sum_filter]
  rw [hScore]
  exact ⟨Finset.sum_nonneg fun w _ => Nat.cast_nonneg _, calc
    _ ≤ ∑ _ ∈ hits, (2 * (b : ℝ)) :=
      Finset.sum_le_sum fun w _ => by exact_mod_cast P.externalClassLoad_le target sources b hLight ⟨j, w⟩
    _ = (hits.card : ℝ) * (2 * b) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (by positivity : 0 ≤ (2 : ℝ) * b)
      simpa only [Nat.cast_one, one_mul] using h⟩

theorem integral_groupNewExternalColorLoad_le (P : InitialClassPartition G d) (target sources : Finset V)
    (j : P.Group) (slots : Finset (P.Slot j)) (c : Fin (d + 1))
    (μ : Measure (P.DenseState j)) [IsProbabilityMeasure μ] (q : ℝ)
    (hPlacement : ∀ w ∈ slots, μ.real {s | s.paint w = some c} ≤ q) :
    (∫ s, P.groupNewExternalColorLoad target sources j slots c s ∂μ) ≤
      q * (∑ w ∈ slots, (P.externalClassLoad target sources ⟨j, w⟩ : ℝ)) := by
  have hTerm (w : P.Slot j) :
      (∫ s, (if s.paint w = some c then (P.externalClassLoad target sources ⟨j, w⟩ : ℝ) else 0) ∂μ) =
        μ.real {s | s.paint w = some c} * (P.externalClassLoad target sources ⟨j, w⟩ : ℝ) := by
    let event : Set (P.DenseState j) := {s | s.paint w = some c}
    rw [show (fun s : P.DenseState j => if s.paint w = some c then
      (P.externalClassLoad target sources ⟨j, w⟩ : ℝ) else 0) =
      event.indicator (fun _ => (P.externalClassLoad target sources ⟨j, w⟩ : ℝ)) by
        funext s; by_cases h : s.paint w = some c <;> simp [event, h]]
    rw [integral_indicator_const _ (Set.to_countable event).measurableSet, smul_eq_mul]
  unfold groupNewExternalColorLoad
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  rw [hTerm]
  exact mul_le_mul_of_nonneg_right (hPlacement w hw) (by positivity)

/-- Target vertices reached from a class that acquired the specified
color in Phase 2, with outside sources restricted to a chosen set. -/
noncomputable def newExternalColorNeighbors (P : InitialClassPartition G d) (target sources : Finset V)
    (slots : ∀ j, Finset (P.Slot j)) (c : Fin (d + 1)) (state : ∀ j, P.DenseState j) : Finset V :=
  open Classical in
  target.filter fun v => ∃ w ∈ sources, G.Adj v w ∧
    (P.classOf w).2 ∈ slots (P.classOf w).1 ∧ P.assembledDensePaint state w = some c

/-- The groups of the sources adjacent to at least one target vertex. -/
def externalColorGroups (P : InitialClassPartition G d) (target sources : Finset V) :
    Finset P.Group :=
  (sources.filter fun w => ∃ v ∈ target, G.Adj v w).image (fun w => (P.classOf w).1)

/-- Only source groups meeting an edge into the target can affect its new color coverage. -/
theorem newExternalColorNeighbors_dependsOn (P : InitialClassPartition G d)
    (target sources : Finset V) (slots : ∀ j, Finset (P.Slot j)) (c : Fin (d + 1)) :
    DependsOn (P.newExternalColorNeighbors target sources slots c)
      (P.externalColorGroups target sources : Set P.Group) := by
  classical
  intro left right agree
  ext v
  simp only [newExternalColorNeighbors, Finset.mem_filter]
  have hPaint (hv : v ∈ target) (w : V) (hw : w ∈ sources) (hAdj : G.Adj v w) :
      P.assembledDensePaint left w = P.assembledDensePaint right w := by
    have hMem : (P.classOf w).1 ∈ P.externalColorGroups target sources :=
      Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, v, hv, hAdj⟩, rfl⟩
    exact congrArg (fun s : P.DenseState (P.classOf w).1 => s.paint (P.classOf w).2)
      (agree _ hMem)
  constructor
  · rintro ⟨hv, w, hw, hAdj, hSlot, hColor⟩
    exact ⟨hv, w, hw, hAdj, hSlot, (hPaint hv w hw hAdj).symm.trans hColor⟩
  · rintro ⟨hv, w, hw, hAdj, hSlot, hColor⟩
    exact ⟨hv, w, hw, hAdj, hSlot, (hPaint hv w hw hAdj).trans hColor⟩

/-- Tests targeting the blocks of two sufficiently distant vertices use disjoint source groups. -/
theorem externalColorGroups_disjoint_of_edist_gt (P : InitialClassPartition G d)
    (large : 10000 ≤ d) {x y : V} (far : 8 < G.edist x y) (sourcesAtX sourcesAtY : Finset V) :
    Disjoint (P.externalColorGroups (P.block (P.classOf x).1) sourcesAtX)
      (P.externalColorGroups (P.block (P.classOf y).1) sourcesAtY) := by
  refine Finset.disjoint_left.mpr ?_
  intro j hjx hjy
  obtain ⟨s, hs, hGroupS⟩ := Finset.mem_image.mp hjx
  obtain ⟨t, ht, hGroupT⟩ := Finset.mem_image.mp hjy
  obtain ⟨_, u, hu, hus⟩ := Finset.mem_filter.mp hs
  obtain ⟨_, v, hv, hvt⟩ := Finset.mem_filter.mp ht
  have hxu : G.edist x u ≤ 2 :=
    P.edist_le_two_of_same_group large ((P.memBlock _ _).mp hu).symm
  have hst : G.edist s t ≤ 2 := P.edist_le_two_of_same_group large (hGroupS.trans hGroupT.symm)
  have hvy : G.edist v y ≤ 2 := P.edist_le_two_of_same_group large ((P.memBlock _ _).mp hv)
  have hUS : G.edist u s ≤ 1 := (G.edist_eq_one_iff_adj.mpr hus).le
  have hTV : G.edist t v ≤ 1 := (G.edist_eq_one_iff_adj.mpr hvt.symm).le
  have hXY : G.edist x y ≤ 2 + (1 + (2 + (1 + 2))) :=
    G.edist_triangle.trans (add_le_add hxu <|
      G.edist_triangle.trans (add_le_add hUS <|
        G.edist_triangle.trans (add_le_add hst <|
          G.edist_triangle.trans (add_le_add hTV hvy))))
  have hEight : (2 + (1 + (2 + (1 + 2))) : ℕ∞) = 8 := by decide
  exact far.not_ge (hEight ▸ hXY)

theorem card_newExternalColorNeighbors_le (P : InitialClassPartition G d) (target sources : Finset V)
    (slots : ∀ j, Finset (P.Slot j)) (c : Fin (d + 1)) (state : ∀ j, P.DenseState j) :
    ((P.newExternalColorNeighbors target sources slots c state).card : ℝ) ≤
      ∑ j, P.groupNewExternalColorLoad target sources j (slots j) c (state j) := by
  classical
  let active := (Finset.univ : Finset (Sigma P.Slot)).filter fun q =>
    q.2 ∈ slots q.1 ∧ (state q.1).paint q.2 = some c
  let reached (q : Sigma P.Slot) := (P.vertices q ∩ sources).biUnion fun w => G.neighborFinset w ∩ target
  have hCover : P.newExternalColorNeighbors target sources slots c state ⊆ active.biUnion reached := by
    intro v hv
    obtain ⟨hvTarget, w, hwSource, hvw, hwSlot, hwColor⟩ := Finset.mem_filter.mp hv
    let q := P.classOf w
    have hActive : q ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwSlot, hwColor⟩
    exact Finset.mem_biUnion.mpr ⟨q, hActive, Finset.mem_biUnion.mpr
      ⟨w, Finset.mem_inter.mpr ⟨P.cover w, hwSource⟩,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvw.symm, hvTarget⟩⟩⟩
  have hCount : (P.newExternalColorNeighbors target sources slots c state).card ≤
      ∑ q ∈ active, P.externalClassLoad target sources q := by
    refine (Finset.card_le_card hCover).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun q _ => Finset.card_biUnion_le
  calc
    _ ≤ ∑ q ∈ active, (P.externalClassLoad target sources q : ℝ) := by exact_mod_cast hCount
    _ = ∑ q : Sigma P.Slot, if q.2 ∈ slots q.1 ∧ (state q.1).paint q.2 = some c then
          (P.externalClassLoad target sources q : ℝ) else 0 := by rw [Finset.sum_filter]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      have hSlots : (Finset.univ : Finset (P.Slot j)).filter (fun w => w ∈ slots j) = slots j := by
        ext
        simp
      rw [groupNewExternalColorLoad, ← hSlots, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∈ slots j <;> by_cases hPaint : (state j).paint w = some c <;> simp [hw, hPaint]

/-- Independent final group colorings control the number of target
vertices that see a specified newly assigned color from a light source. -/
theorem measureReal_newExternalColorNeighbors_ge_le (P : InitialClassPartition G d)
    (target sources : Finset V) (hApart : Disjoint target sources) (b : ℕ) (hb : 0 < b)
    (hLight : ∀ v ∈ sources, insideDegree G target v ≤ b)
    (slots : ∀ j, Finset (P.Slot j)) (c : Fin (d + 1)) (q t : ℝ) (hq : 0 ≤ q)
    (μ : ∀ j, Measure (P.DenseState j)) [∀ j, IsProbabilityMeasure (μ j)]
    (hInj : ∀ j, ∀ᵐ s ∂μ j, ∀ w w' a, s.paint w = some a → s.paint w' = some a → w = w')
    (hPlacement : ∀ j w, w ∈ slots j → (μ j).real {s | s.paint w = some c} ≤ q) :
    (Measure.pi μ).real
        {state | t ≤ (P.newExternalColorNeighbors target sources slots c state).card} ≤
      Real.exp (((Real.exp 1 - 1) * (q * (cutSize G target : ℝ)) - t) / (2 * (b : ℝ))) := by
  let score (j : P.Group) := P.groupNewExternalColorLoad target sources j (slots j) c
  have hB : 0 < (2 : ℝ) * b := by exact_mod_cast (show 0 < 2 * b by omega)
  have hScore (j : P.Group) : ∀ᵐ s ∂μ j, 0 ≤ score j s ∧ score j s ≤ 2 * (b : ℝ) :=
    (hInj j).mono fun s hs => P.groupNewExternalColorLoad_mem_Icc target sources j (slots j) c s b hLight hs
  have hMean : (∑ j, ∫ x, score j x ∂μ j) ≤ q * (cutSize G target : ℝ) := by
    calc
      _ ≤ ∑ j, q * ∑ w ∈ slots j, (P.externalClassLoad target sources ⟨j, w⟩ : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          P.integral_groupNewExternalColorLoad_le target sources j (slots j) c (μ j) q (hPlacement j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hq
        exact_mod_cast P.sum_externalClassLoad_le_cut target sources hApart slots
  refine (measureReal_mono (s₂ := {state | t ≤ ∑ j, score j (state j)})
    ?_ (measure_ne_top (Measure.pi μ) _)).trans
      (measureReal_pi_sum_ge_le_of_bounded μ score (2 * (b : ℝ)) _ t hB hScore hMean)
  intro state h
  exact (show t ≤ (P.newExternalColorNeighbors target sources slots c state).card from h).trans
    (P.card_newExternalColorNeighbors_le target sources slots c state)

end MolloyReed.RandomClassColors.InitialClassPartition
