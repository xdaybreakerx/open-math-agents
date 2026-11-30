import BSDKummerNorm
import BSDQuadraticNorm
import BSDUnramifiedPointNorm
import BSDRamifiedPointNorm

/-! The norm criterion on geometric elliptic-curve points over a local ground field. -/

namespace BSDLocalKummerNorm

open WeierstrassCurve Affine BSDQuadraticTwist
open scoped Classical

universe u v

variable {F : Type u} [Field F] [CharZero F]

local notation "Ω" => AlgebraicClosure F
local notation "G" => (Ω ≃ₐ[F] Ω)

private noncomputable def pointAction (W : Affine F) :
    G →* Multiplicative (AddAut ((W⁄Ω).Point)) where
  toFun σ := Multiplicative.ofAdd
    { toFun := Point.map (W' := W) σ.toAlgHom
      invFun := Point.map (W' := W) σ.symm.toAlgHom
      left_inv := by
        intro P
        rw [Point.map_map, AlgEquiv.symm_comp, Point.map_id']
      right_inv := by
        intro P
        rw [Point.map_map, AlgEquiv.comp_symm, Point.map_id']
      map_add' := map_add _ }
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    ext P
    exact Point.map_id' P
  map_mul' σ τ := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    apply congrArg Multiplicative.ofAdd
    ext P
    change Point.map (W' := W) (σ * τ).toAlgHom P =
      Point.map (W' := W) σ.toAlgHom (Point.map (W' := W) τ.toAlgHom P)
    rw [Point.map_map]
    rfl

omit [CharZero F] in
private theorem root_action {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d) (σ : G) :
    σ r = r ∨ σ r = -r := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hs, σ.commutes])

omit [CharZero F] in
private theorem fixes_root_iff (r : Ω) (σ : G) :
    σ ∈ (IntermediateField.adjoin F ({r} : Set Ω)).fixingSubgroup ↔ σ r = r := by
  let E := IntermediateField.adjoin F ({r} : Set Ω)
  constructor
  · intro h
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp h r
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton r))
  · intro h
    have he : σ.toAlgHom.comp E.val = E.val := by
      apply IntermediateField.adjoin_algHom_ext F
      intro x hx
      have hx' : x = r := Set.mem_singleton_iff.mp hx
      subst x
      exact h
    apply (IntermediateField.mem_fixingSubgroup_iff E σ).mpr
    intro x hx
    exact DFunLike.congr_fun he ⟨x, hx⟩

private theorem exists_moves_root {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (hns : ¬ ∃ x : F, x^2 = d) : ∃ τ : G, τ r ≠ r := by
  by_contra! h
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr h
  apply hns
  refine ⟨a, (algebraMap F Ω).injective ?_⟩
  rw [map_pow, ha, hs]

private theorem point_over_intermediate_iff (W : Affine F) (E : IntermediateField F Ω)
    (P : (W⁄Ω).Point) :
    (∀ σ ∈ E.fixingSubgroup, Point.map (W' := W) σ.toAlgHom P = P) ↔
    ∃ Q : (W⁄E).Point, Point.map (W' := W) E.val Q = P := by
  constructor
  · intro hP
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      have hxy (σ : G) (hσ : σ ∈ E.fixingSubgroup) : σ x = x ∧ σ y = y := by
        have he := hP σ hσ
        rw [Point.map_some, Point.some.injEq] at he
        exact he
      have hx : x ∈ E := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
        exact fun σ hσ => (hxy σ hσ).1
      have hy : y ∈ E := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
        exact fun σ hσ => (hxy σ hσ).2
      have h' : (W⁄E).Nonsingular ⟨x,hx⟩ ⟨y,hy⟩ :=
        (W.baseChange_nonsingular E.val.injective _ _).mp h
      exact ⟨.some _ _ h', rfl⟩
  · rintro ⟨Q, rfl⟩ σ hσ
    rw [Point.map_map]
    have he : σ.toAlgHom.comp E.val = E.val := by
      ext x
      exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ x.val x.property
    rw [he]

/-- Two Kummer classes agree after identifying the two-torsion modules.
The twist's division point has a double defined over the ground field. -/
def SharedLocalKummer (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (P : W.Point) : Prop :=
  let e := pointEquivTwist W hr hs
  ∃ (U T : (W⁄Ω).Point) (V : ((twist W d)⁄Ω).Point),
    (2 : ℕ) • U = Point.map (W' := W) (Algebra.ofId F Ω) P ∧ (2 : ℕ) • T = 0 ∧
    (∀ σ : G, Point.map (W' := twist W d) σ.toAlgHom ((2 : ℕ) • V) = (2 : ℕ) • V) ∧
    ∀ σ : G, (Point.map (W' := W) σ.toAlgHom U - U) -
      e.symm (Point.map (W' := twist W d) σ.toAlgHom V - V) =
      Point.map (W' := W) σ.toAlgHom T - T

private theorem twistAct_transport (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (σ : G) (P : (W⁄Ω).Point) :
    Point.map (W' := twist W d) σ.toAlgHom (pointEquivTwist W hr hs P) =
      pointEquivTwist W hr hs
        (BSDKummerNorm.twistAct (pointAction W) (IntermediateField.adjoin F ({r} : Set Ω)).fixingSubgroup σ P) := by
  rw [pointEquivTwist_action, BSDKummerNorm.twistAct]
  by_cases h : σ r = r
  · rw [if_pos h, if_pos ((fixes_root_iff r σ).mpr h)]
    rfl
  · rw [if_neg h, if_neg (fun he => h ((fixes_root_iff r σ).mp he)), map_neg]
    rfl

private theorem twistAct_transport_symm (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (σ : G) (P : ((twist W d)⁄Ω).Point) :
    Point.map (W' := W) σ.toAlgHom ((pointEquivTwist W hr hs).symm P) =
      (pointEquivTwist W hr hs).symm
        (BSDKummerNorm.twistAct (pointAction (twist W d))
          (IntermediateField.adjoin F ({r} : Set Ω)).fixingSubgroup σ P) := by
  let e := pointEquivTwist W hr hs
  have h := pointEquivTwist_action W hr hs σ (e.symm P)
  change Point.map (W' := twist W d) σ.toAlgHom (e (e.symm P)) = _ at h
  rw [e.apply_symm_apply] at h
  apply e.injective
  change e (Point.map (W' := W) σ.toAlgHom (e.symm P)) = e (e.symm _)
  rw [e.apply_symm_apply, BSDKummerNorm.twistAct]
  by_cases hf : σ r = r
  · rw [if_pos hf] at h
    rw [if_pos ((fixes_root_iff r σ).mpr hf)]
    exact h.symm
  · rw [if_neg hf] at h
    rw [if_neg (fun he => hf ((fixes_root_iff r σ).mp he))]
    change e (Point.map (W' := W) σ.toAlgHom (e.symm P)) = -(Point.map (W' := twist W d) σ.toAlgHom P)
    change Point.map (W' := twist W d) σ.toAlgHom P = -e (Point.map (W' := W) σ.toAlgHom (e.symm P)) at h
    rw [h, neg_neg]

omit [CharZero F] in
private theorem quadratic_action_conditions {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (τ : G) (hτ : τ r ≠ r) :
    let H := (IntermediateField.adjoin F ({r} : Set Ω)).fixingSubgroup
    τ ∉ H ∧ τ*τ ∈ H ∧ (∀ g : G, g ∈ H ∨ τ⁻¹*g ∈ H) := by
  intro H
  have ht : τ r = -r := (root_action hs τ).resolve_left hτ
  refine ⟨fun h => hτ ((fixes_root_iff r τ).mp h), (fixes_root_iff r _).mpr ?_, fun g => ?_⟩
  · change τ (τ r) = r
    rw [ht, map_neg, ht, neg_neg]
  · rcases root_action hs g with (hg | hg)
    · exact Or.inl ((fixes_root_iff r g).mpr hg)
    · apply Or.inr ((fixes_root_iff r _).mpr ?_)
      change τ.symm (g r) = r
      rw [hg, ← ht, AlgEquiv.symm_apply_apply]

/-- The Kummer overlap at a nonsplit quadratic place is detected by the
sum of an extension point and its conjugate. -/
theorem sharedLocalKummer_iff_geometricNorm (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (τ : G) (hτ : τ r ≠ r) (P : W.Point) :
    SharedLocalKummer W hr hs P ↔
    ∃ Q : (W⁄(IntermediateField.adjoin F ({r} : Set Ω))).Point,
      let R := Point.map (W' := W) (IntermediateField.adjoin F ({r} : Set Ω)).val Q
      R + Point.map (W' := W) τ.toAlgHom R = Point.map (W' := W) (Algebra.ofId F Ω) P := by
  let E := IntermediateField.adjoin F ({r} : Set Ω)
  let H := E.fixingSubgroup
  let e := pointEquivTwist W hr hs
  obtain ⟨htH, hsq, hind⟩ := quadratic_action_conditions hs τ hτ
  have : (W⁄Ω).IsElliptic := inferInstanceAs (W.map (algebraMap F Ω)).IsElliptic
  have hhalf : Function.Surjective (fun X : (W⁄Ω).Point => (2 : ℕ) • X) :=
    BSDContinuousCohomology.power_two_smul_surjective (W⁄Ω) 1
  have hp (g : G) : Point.map (W' := W) g.toAlgHom
      (Point.map (W' := W) (Algebra.ofId F Ω) P) = Point.map (W' := W) (Algebra.ofId F Ω) P :=
    Point.map_baseChange (W' := W) g.toAlgHom P
  have hMain := BSDKummerNorm.shared_class_iff_norm (pointAction W) H τ htH hsq hind hhalf
    (Point.map (W' := W) (Algebra.ofId F Ω) P) hp
  refine Iff.trans ?_ (hMain.trans ?_)
  · constructor
    · rintro ⟨U, T, V, hU, hT, hV, he⟩
      let V' := e.symm V
      have hV' : e V' = V := e.apply_symm_apply _
      refine ⟨U, V', T, hU, hT, ?_, ?_⟩
      · intro g
        apply e.injective
        rw [← twistAct_transport W hr hs, map_nsmul, map_nsmul, hV']
        simpa only [map_nsmul] using hV g
      · intro g
        have hg := he g
        rw [← hV', twistAct_transport W hr hs, ← map_sub, e.symm_apply_apply] at hg
        exact hg
    · rintro ⟨U, V, T, hU, hT, hV, he⟩
      refine ⟨U, T, e V, hU, hT, ?_, ?_⟩
      · intro g
        rw [← map_nsmul, twistAct_transport W hr hs, hV g]
      · intro g
        rw [twistAct_transport W hr hs, ← map_sub, e.symm_apply_apply]
        exact he g
  · constructor
    · rintro ⟨R, hR, hN⟩
      obtain ⟨Q, rfl⟩ := (point_over_intermediate_iff W E R).mp hR
      exact ⟨Q, hN⟩
    · rintro ⟨Q, hQ⟩
      exact ⟨_, (point_over_intermediate_iff W E _).mpr ⟨Q, rfl⟩, hQ⟩


/-- When the local square class is trivial, the two Kummer images agree
on every point of the original curve. -/
theorem sharedLocalKummer_of_square (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (h : ∃ a : F, a^2 = d) (P : W.Point) :
    SharedLocalKummer W hr hs P := by
  obtain ⟨a, ha⟩ := h
  have he : r^2 = (algebraMap F Ω a)^2 := by rw [← map_pow, ha, hs]
  have hfix (g : G) : g r = r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h, g.commutes]
    · rw [h, map_neg, g.commutes]
  let e := pointEquivTwist W hr hs
  have intertwines (g : G) (Q : (W⁄Ω).Point) :
      Point.map (W' := twist W d) g.toAlgHom (e Q) = e (Point.map (W' := W) g.toAlgHom Q) := by
    rw [pointEquivTwist_action W hr hs, if_pos (hfix g)]
  have : (W⁄Ω).IsElliptic := inferInstanceAs (W.map (algebraMap F Ω)).IsElliptic
  obtain ⟨U, hu⟩ := BSDContinuousCohomology.power_two_smul_surjective (W⁄Ω) 1
    (Point.map (W' := W) (Algebra.ofId F Ω) P)
  change (2 : ℕ) • U = Point.map (W' := W) (Algebra.ofId F Ω) P at hu
  refine ⟨U, 0, e U, hu, nsmul_zero _, ?_, ?_⟩
  · intro g
    rw [← map_nsmul, intertwines, hu]
    exact congrArg e (Point.map_baseChange (W' := W) g.toAlgHom P)
  · intro g
    rw [intertwines, ← e.map_sub, e.symm_apply_apply, sub_self, map_zero, sub_self]

open Polynomial

private noncomputable abbrev rootField (r : Ω) := IntermediateField.adjoin F ({r} : Set Ω)

omit [CharZero F] in
private theorem rootField_quadratic {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (hns : ¬ ∃ x : F, x^2 = d) : Algebra.IsQuadraticExtension F (rootField r) := by
  have hi : IsIntegral F r := Algebra.IsIntegral.isIntegral r
  refine ⟨?_⟩
  rw [IntermediateField.adjoin.finrank hi]
  have hlow : 2 ≤ (minpoly F r).natDegree := (minpoly.two_le_natDegree_iff hi).mpr (by
    rintro ⟨a, ha⟩
    exact hns ⟨a, (algebraMap F Ω).injective (by rw [map_pow, ha, hs])⟩)
  have hd : minpoly F r ∣ X^2 - C d := minpoly.dvd F r (by
    simp [hs])
  have hhigh : (minpoly F r).natDegree ≤ 2 := by
    simpa only [natDegree_X_pow_sub_C] using
      natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero (by decide) d)
  exact Nat.le_antisymm hhigh hlow

omit [CharZero F] in
private theorem restrict_ne_one {r : Ω} [Normal F (rootField r)] (τ : G) (hτ : τ r ≠ r) :
    τ.restrictNormal (rootField r) ≠ 1 := by
  intro he
  apply hτ
  have hr : r ∈ rootField r := IntermediateField.subset_adjoin _ _ (Set.mem_singleton r)
  have hh := (AlgEquiv.restrictNormal_apply (rootField r) τ ⟨r, hr⟩).symm
  rw [he] at hh
  exact hh

private theorem quadratic_automorphisms {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) :
    ∀ τ : E ≃ₐ[F] E, τ = 1 ∨ τ = σ := by
  have hc : Nat.card (E ≃ₐ[F] E) = 2 :=
    (IsGalois.card_aut_eq_finrank F E).trans (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  obtain ⟨_, _, huniq⟩ := (Nat.card_eq_two_iff' 1).mp hc
  intro τ
  by_cases ht : τ = 1
  · exact Or.inl ht
  · exact Or.inr ((huniq τ ht).trans (huniq σ hσ).symm)

private theorem quadratic_square {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) : σ*σ = 1 := by
  rcases quadratic_automorphisms σ hσ (σ*σ) with h | h
  · exact h
  · exact False.elim (hσ (mul_right_cancel (by simpa only [one_mul] using h : σ*σ = 1*σ)))

/-- Norm for the field generated by a square root of a nonsquare. -/
noncomputable def localNorm (W : Affine F) {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (hns : ¬ ∃ x : F, x^2 = d) : (W⁄(rootField r)).Point →+ W.Point := by
  letI := rootField_quadratic hs hns
  let τ := Classical.choose (exists_moves_root hs hns)
  have hτ : τ r ≠ r := Classical.choose_spec (exists_moves_root hs hns)
  let σ := τ.restrictNormal (rootField r)
  have hσ : σ ≠ 1 := restrict_ne_one τ hτ
  exact BSDQuadraticNorm.pointNorm W σ (quadratic_square σ hσ) (quadratic_automorphisms σ hσ)

private theorem localNorm_baseChange (W : Affine F) {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (hns : ¬ ∃ x : F, x^2 = d) (Q : (W⁄(rootField r)).Point) :
    letI : Algebra.IsQuadraticExtension F (rootField r) := rootField_quadratic hs hns
    let τ := Classical.choose (exists_moves_root hs hns)
    let σ := τ.restrictNormal (rootField r)
    Point.map (W' := W) (Algebra.ofId F (rootField r)) (localNorm W hs hns Q) =
      Q + Point.map (W' := W) σ.toAlgHom Q := by
  let := rootField_quadratic hs hns
  let τ := Classical.choose (exists_moves_root hs hns)
  have hτ : τ r ≠ r := Classical.choose_spec (exists_moves_root hs hns)
  let σ := τ.restrictNormal (rootField r)
  have hσ : σ ≠ 1 := restrict_ne_one τ hτ
  exact BSDQuadraticNorm.baseChange_pointNorm W σ (quadratic_square σ hσ) (quadratic_automorphisms σ hσ) Q

private theorem localNorm_embeds (W : Affine F) {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (hns : ¬ ∃ x : F, x^2 = d) (Q : (W⁄(rootField r)).Point) :
    let τ := Classical.choose (exists_moves_root hs hns)
    let R := Point.map (W' := W) (rootField r).val Q
    Point.map (W' := W) (Algebra.ofId F Ω) (localNorm W hs hns Q) =
      R + Point.map (W' := W) τ.toAlgHom R := by
  let E := rootField r
  let : Algebra.IsQuadraticExtension F E := rootField_quadratic hs hns
  let τ := Classical.choose (exists_moves_root hs hns)
  let σ := τ.restrictNormal E
  have hn : Point.map (W' := W) (Algebra.ofId F E) (localNorm W hs hns Q) =
      Q + Point.map (W' := W) σ.toAlgHom Q := localNorm_baseChange W hs hns Q
  have he : E.val.comp σ.toAlgHom = τ.toAlgHom.comp E.val :=
    AlgHom.ext (AlgEquiv.restrictNormal_commutes τ E)
  change Point.map (W' := W) (Algebra.ofId F Ω) (localNorm W hs hns Q) =
      Point.map (W' := W) E.val Q + Point.map (W' := W) τ.toAlgHom (Point.map (W' := W) E.val Q)
  calc
    _ = Point.map (W' := W) E.val
      (Point.map (W' := W) (Algebra.ofId F E) (localNorm W hs hns Q)) := by
        exact (Point.map_map (W' := W) (Algebra.ofId F E) E.val
          (show (W⁄F).Point from localNorm W hs hns Q)).symm
    _ = _ := by
      rw [hn, map_add, Point.map_map, Point.map_map, he]

/-- A norm on the twisted curve has a Kummer representative coming from
the original curve under the same two-torsion identification. -/
theorem sharedTwistedKummer_of_norm (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (hd : d ≠ 0) (hns : ¬ ∃ x : F, x^2 = d)
    (P : (twist W d).Point) (hP : P ∈ (localNorm (twist W d) hs hns).range) :
    ∃ (U : ((twist W d)⁄Ω).Point) (V : (W⁄Ω).Point),
      (2 : ℕ) • U = Point.map (W' := twist W d) (Algebra.ofId F Ω) P ∧
      (∀ σ : G, Point.map (W' := W) σ.toAlgHom ((2 : ℕ) • V) = (2 : ℕ) • V) ∧
      ∀ σ : G, Point.map (W' := W) σ.toAlgHom V - V =
        (pointEquivTwist W hr hs).symm (Point.map (W' := twist W d) σ.toAlgHom U - U) := by
  let T := twist W d
  let E := rootField r
  let e := pointEquivTwist W hr hs
  let τ := Classical.choose (exists_moves_root hs hns)
  have hτ : τ r ≠ r := Classical.choose_spec (exists_moves_root hs hns)
  obtain ⟨htH, hsq, hind⟩ := quadratic_action_conditions hs τ hτ
  let : T.IsElliptic := twist_isElliptic W hd
  let : (T⁄Ω).IsElliptic := inferInstanceAs (T.map (algebraMap F Ω)).IsElliptic
  let PΩ := Point.map (W' := T) (Algebra.ofId F Ω) P
  have hhalf : Function.Surjective (fun X : (T⁄Ω).Point => (2 : ℕ) • X) :=
    BSDContinuousCohomology.power_two_smul_surjective (T⁄Ω) 1
  obtain ⟨Q, hQ⟩ := hP
  let R := Point.map (W' := T) E.val Q
  have hn : R + Point.map (W' := T) τ.toAlgHom R = PΩ :=
    (localNorm_embeds T hs hns Q).symm.trans (congrArg _ hQ)
  obtain ⟨U, V, hU, hUV⟩ :=
    (BSDKummerNorm.shared_rep_iff_norm (pointAction T) E.fixingSubgroup τ htH hsq hind hhalf PΩ
      (fun σ => Point.map_baseChange (W' := T) σ.toAlgHom P)).mpr
      ⟨R, (point_over_intermediate_iff T E R).mpr ⟨Q, rfl⟩, hn⟩
  have hK (σ : G) : Point.map (W' := W) σ.toAlgHom (e.symm V) - e.symm V =
      e.symm (Point.map (W' := T) σ.toAlgHom U - U) := by
    rw [twistAct_transport_symm W hr hs, ← map_sub]
    exact congrArg e.symm (hUV σ).symm
  refine ⟨U, e.symm V, hU, fun σ => ?_, hK⟩
  have hz := congrArg (fun x => (2 : ℕ) • x) (hK σ)
  have hz0 : (2 : ℕ) • e.symm (Point.map (W' := T) σ.toAlgHom U - U) = 0 := by
    have hfixed : Point.map (W' := T) σ.toAlgHom PΩ = PΩ :=
      Point.map_baseChange (W' := T) σ.toAlgHom P
    rw [← map_nsmul e.symm, nsmul_sub, ← map_nsmul (Point.map (W' := T) σ.toAlgHom),
      hU, hfixed, sub_self, map_zero]
  rw [hz0, nsmul_sub, ← map_nsmul (Point.map (W' := W) σ.toAlgHom), sub_eq_zero] at hz
  exact hz

/-- The part of the original local Kummer image shared by the twist is
exactly the image under Kummer of quadratic norms from the extension field. -/
theorem sharedLocalKummer_iff_norm (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (hns : ¬ ∃ x : F, x^2 = d) (P : W.Point) :
    SharedLocalKummer W hr hs P ↔ P ∈ (localNorm W hs hns).range := by
  let τ := Classical.choose (exists_moves_root hs hns)
  have hτ : τ r ≠ r := Classical.choose_spec (exists_moves_root hs hns)
  rw [sharedLocalKummer_iff_geometricNorm W hr hs τ hτ P]
  constructor
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, Point.map_injective (W' := W) (Algebra.ofId F Ω)
      ((localNorm_embeds W hs hns Q).trans hQ)⟩
  · rintro ⟨Q, rfl⟩
    exact ⟨Q, (localNorm_embeds W hs hns Q).symm⟩

set_option maxHeartbeats 1000000 in
private theorem localNorm_range_of_ringEquiv {K : Type v} [Field K] [CharZero K] [DecidableEq K]
    (e : F ≃+* K) (W : Affine F) {d : F} {r : Ω}
    (hs : r^2 = algebraMap F Ω d) (hns : ¬ ∃ x : F, x^2 = d)
    (D : AddSubgroup (W.map e.toRingHom).Point)
    (hD : ∀ (E : Type u) [Field E] [Algebra K E] [DecidableEq E]
      [Algebra.IsQuadraticExtension K E] [IsGalois K E]
      (t : E) (_ : t^2 = algebraMap K E (e d))
      (σ : E ≃ₐ[K] E) (hσ : σ*σ = 1)
      (hgen : ∀ τ : E ≃ₐ[K] E, τ = 1 ∨ τ = σ) (_ : σ t = -t),
      (BSDQuadraticNorm.pointNorm (W.map e.toRingHom) σ hσ hgen).range = D) :
    letI : Algebra F K := e.toRingHom.toAlgebra
    (localNorm W hs hns).range = D.comap (Point.map (W' := W) (Algebra.ofId F K)) := by
  let E := rootField r
  let : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  let : Algebra.IsQuadraticExtension F E := rootField_quadratic hs hns
  let τ := Classical.choose (exists_moves_root hs hns)
  have hτ : τ r ≠ r := Classical.choose_spec (exists_moves_root hs hns)
  let σ := τ.restrictNormal E
  have hσ : σ ≠ 1 := restrict_ne_one τ hτ
  let : Algebra F K := e.toRingHom.toAlgebra
  let : Algebra K E := ((algebraMap F E).comp e.symm.toRingHom).toAlgebra
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap F E x = algebraMap F E (e.symm (e x))
    rw [e.symm_apply_apply]
  let : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite F K E
  have hdim₁ : Module.finrank F K = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr e.bijective
  have hdim₂ : Module.finrank K E = 2 := by
    have he := Module.finrank_mul_finrank F K E
    rwa [hdim₁, one_mul, Algebra.IsQuadraticExtension.finrank_eq_two F E] at he
  let : Algebra.IsQuadraticExtension K E := ⟨hdim₂⟩
  let σK : E ≃ₐ[K] E :=
    { σ.toRingEquiv with commutes' := fun x => σ.commutes (e.symm x) }
  have hσK : σK ≠ 1 := by
    intro h
    exact hσ (AlgEquiv.ext fun x => congrArg (fun σ' : E ≃ₐ[K] E => σ' x) h)
  let rE : E := ⟨r, IntermediateField.subset_adjoin _ _ (Set.mem_singleton r)⟩
  have hrE : rE^2 = algebraMap K E (e d) := by
    apply Subtype.ext
    change r^2 = algebraMap F Ω (e.symm (e d))
    rw [e.symm_apply_apply, hs]
  have hneg : σK rE = -rE := by
    apply Subtype.ext
    change (σ rE : Ω) = -r
    rw [AlgEquiv.restrictNormal_apply]
    exact (root_action hs τ).resolve_left hτ
  let normK := BSDQuadraticNorm.pointNorm (W⁄K) σK (quadratic_square σK hσK) (quadratic_automorphisms σK hσK)
  have hND : normK.range = D := hD E rE hrE σK _ _ hneg
  let j := Point.map (W' := W) (Algebra.ofId F K)
  let C := BSDSplitCubic.pointModelCongr (BSDSplitCubic.model_baseChange_tower (E := K) (L := E) W)
  have hbase (P : W.Point) :
      C (Point.map (W' := W⁄K) (Algebra.ofId K E) (j P)) =
        Point.map (W' := W) (Algebra.ofId F E) P := by
    cases P with
    | zero =>
      change C 0 = 0
      exact C.map_zero
    | some x y h =>
      let f := Algebra.ofId F K
      let g := Algebra.ofId K E
      let i := Algebra.ofId F E
      have hK : (W⁄K).Nonsingular (f x) (f y) := (W.baseChange_nonsingular f.injective x y).mpr h
      have hKE : ((W⁄K)⁄E).Nonsingular (g (f x)) (g (f y)) :=
        ((W⁄K).baseChange_nonsingular g.injective (f x) (f y)).mpr hK
      have hFE : (W⁄E).Nonsingular (i x) (i y) := (W.baseChange_nonsingular i.injective x y).mpr h
      change C (.some _ _ hKE) = .some _ _ hFE
      refine (BSDSplitCubic.pointModelCongr_some _ hKE).trans ?_
      apply (Point.some.injEq ..).mpr
      exact ⟨(IsScalarTower.algebraMap_apply F K E x).symm, (IsScalarTower.algebraMap_apply F K E y).symm⟩
  have hn (Q : ((W⁄K)⁄E).Point) : normK Q = j (localNorm W hs hns (C Q)) := by
    apply (Point.map_injective (W' := W⁄K) (Algebra.ofId K E))
    apply C.injective
    rw [hbase]
    have hnorm := BSDQuadraticNorm.baseChange_pointNorm (W⁄K) σK
      (quadratic_square σK hσK) (quadratic_automorphisms σK hσK) Q
    have hc : C (Point.map (W' := W⁄K) σK.toAlgHom Q) =
        Point.map (W' := W) σ.toAlgHom (C Q) :=
      BSDSplitCubic.pointModelCongr_baseChange_tower W σK.toAlgHom Q
    calc
      _ = C (Q + Point.map (W' := W⁄K) σK.toAlgHom Q) := congrArg C hnorm
      _ = C Q + Point.map (W' := W) σ.toAlgHom (C Q) := by
        rw [C.map_add, hc]
      _ = _ := by
        symm
        convert localNorm_baseChange W hs hns (C Q) using 1 <;> congr <;> apply Subsingleton.elim
  rw [← hND]
  ext P
  change (∃ X, localNorm W hs hns X = P) ↔ ∃ Q, normK Q = j P
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨Q, rfl⟩ := C.surjective X
    exact ⟨Q, hn Q⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨C Q, Point.map_injective (W' := W) (Algebra.ofId F K) ((hn Q).symm.trans hQ)⟩

/-- Mapping points along a field equivalence is an additive equivalence. -/
noncomputable def pointEquivOfRingEquiv {K : Type v} [Field K] [DecidableEq K]
    (W : Affine F) (e : F ≃+* K) : W.Point ≃+ (W.map e.toRingHom).Point := by
  let : Algebra F K := e.toRingHom.toAlgebra
  let f := Algebra.ofId F K
  refine AddEquiv.ofBijective (Point.map (W' := W) f) ⟨Point.map_injective f, ?_⟩
  rintro (_ | ⟨x,y,h⟩)
  · exact ⟨0, rfl⟩
  · have hx : f (e.symm x) = x := e.apply_symm_apply x
    have hy : f (e.symm y) = y := e.apply_symm_apply y
    have h' := (W.baseChange_nonsingular f.injective (e.symm x) (e.symm y)).mp (hx.symm ▸ hy.symm ▸ h)
    exact ⟨.some _ _ h', (Point.some.injEq ..).mpr ⟨hx,hy⟩⟩

open scoped Padic in
set_option maxHeartbeats 1000000 in
/-- The local point norm is onto in the actual square-root field whenever
the curve has good reduction and the twist parameter is a unit at `p ≥ 64`. -/
theorem localNorm_surjective_of_padic_model {p : ℕ} [Fact p.Prime] (e : F ≃+* ℚ_[p])
    (W : Affine F) (W₀ : Affine ℤ_[p]) (hW : W.map e.toRingHom = W₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W₀.map PadicInt.toZMod).IsElliptic] (hp : 64 ≤ p)
    {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d) (hns : ¬ ∃ x : F, x^2 = d)
    (u : ℤ_[p]) (hu : IsUnit u) (hd : e d = algebraMap ℤ_[p] ℚ_[p] u) :
    Function.Surjective (localNorm W hs hns) := by
  let K := ℚ_[p]
  have hnonsquare (a : ZMod p) : a^2 ≠ PadicInt.toZMod u := by
    intro ha
    have ha₀ : a ≠ 0 := by
      intro hz
      exact (hu.map PadicInt.toZMod).ne_zero (by simpa [hz] using ha.symm)
    obtain ⟨b, hb⟩ := BSDPadicHilbertNorm.exists_square_of_residue_square (by omega : p ≠ 2) u ⟨a, ha₀, ha⟩
    apply hns
    refine ⟨e.symm (algebraMap ℤ_[p] K b), e.injective ?_⟩
    rw [map_pow, e.apply_symm_apply, ← map_pow, hb, hd]
  let : Fact (∀ a : ZMod p, a^2 ≠ PadicInt.toZMod u) := ⟨hnonsquare⟩
  have h := localNorm_range_of_ringEquiv e W hs hns ⊤ (by
    intro E _ _ _ _ _ t ht σ hσ hgen hneg
    apply AddMonoidHom.range_eq_top.mpr
    rw [hW]
    exact BSDUnramifiedPointNorm.pointNorm_surjective_of_squareRoot u W₀ hp t (hd ▸ ht) σ hσ hgen hneg)
  exact AddMonoidHom.range_eq_top.mp (h.trans (AddSubgroup.comap_top _))

/-- Pull back the intersection of the two local Kummer images to the
point group. For a split quadratic character this subgroup is the whole group. -/
noncomputable def localOverlap (W : Affine F) {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d) :
    AddSubgroup W.Point :=
  if h : ∃ a : F, a^2 = d then ⊤ else (localNorm W hs h).range

open scoped Padic in
theorem localOverlap_eq_top_of_padic_model {p : ℕ} [Fact p.Prime] (e : F ≃+* ℚ_[p])
    (W : Affine F) (W₀ : Affine ℤ_[p]) (hW : W.map e.toRingHom = W₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W₀.map PadicInt.toZMod).IsElliptic] (hp : 64 ≤ p)
    {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (u : ℤ_[p]) (hu : IsUnit u) (hd : e d = algebraMap ℤ_[p] ℚ_[p] u) : localOverlap W hs = ⊤ := by
  by_cases he : ∃ x : F, x^2 = d
  · rw [localOverlap, dif_pos he]
  · rw [localOverlap, dif_neg he]
    exact AddMonoidHom.range_eq_top.mpr (localNorm_surjective_of_padic_model e W W₀ hW hp hs he u hu hd)

open scoped Padic in
set_option maxHeartbeats 800000 in
/-- For a good model and a ramified quadratic twist at an odd prime, the
intersection of the local Kummer images pulls back to the doubles. -/
theorem localOverlap_eq_doubles_of_ramified_model {p : ℕ} [Fact p.Prime] (e : F ≃+* ℚ_[p])
    (W : Affine F) (W₀ : Affine ℤ_[p]) (hW : W.map e.toRingHom = W₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W₀.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    {d : F} {r : Ω} (hs : r^2 = algebraMap F Ω d)
    (hd : e d = algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u)) :
    localOverlap W hs = (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).range := by
  have hns : ¬ ∃ x : F, x^2 = d := by
    rintro ⟨x, hx⟩
    exact (BSDRamifiedPadic.extensionNonsplit u).out (e x) (by rw [← map_pow, hx, hd, zero_mul, add_zero])
  rw [localOverlap, dif_neg hns]
  let D := (nsmulAddMonoidHom (2 : ℕ) : (W.map e.toRingHom).Point →+ (W.map e.toRingHom).Point).range
  have h := localNorm_range_of_ringEquiv e W hs hns D (by
    intro E _ _ _ _ _ t ht σ hσ hgen hneg
    let goal (V : Affine ℚ_[p]) := (BSDQuadraticNorm.pointNorm V σ hσ hgen).range =
      (nsmulAddMonoidHom (2 : ℕ) : V.Point →+ V.Point).range
    change goal (W.map e.toRingHom)
    rw [hW]
    exact BSDRamifiedPointNorm.pointNorm_range_eq_doubles_of_squareRoot u W₀ hp t (hd ▸ ht) σ hσ hgen hneg)
  let j := pointEquivOfRingEquiv W e
  change (localNorm W hs hns).range = D.comap j.toAddMonoidHom at h
  rw [h]
  ext P
  change (∃ Q, (2 : ℕ) • Q = j P) ↔ ∃ Q, (2 : ℕ) • Q = P
  constructor
  · rintro ⟨Q,hQ⟩
    obtain ⟨X,rfl⟩ := j.surjective Q
    exact ⟨X, j.injective ((map_nsmul j 2 X).trans hQ)⟩
  · rintro ⟨Q,rfl⟩
    exact ⟨j Q, (map_nsmul j 2 Q).symm⟩

open scoped Padic in
theorem localOverlap_eq_doubles_of_ramified_padic {p : ℕ} [Fact p.Prime]
    (W : Affine ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    {r : AlgebraicClosure ℚ_[p]}
    (hs : r^2 = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
      (algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u))) :
    let V := W.map (algebraMap ℤ_[p] ℚ_[p])
    localOverlap V hs = (nsmulAddMonoidHom (2 : ℕ) : V.Point →+ V.Point).range := by
  let V := W.map (algebraMap ℤ_[p] ℚ_[p])
  exact localOverlap_eq_doubles_of_ramified_model (RingEquiv.refl ℚ_[p]) V W
    (WeierstrassCurve.map_id V) hp u hs rfl

theorem mem_localOverlap (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (P : W.Point) :
    P ∈ localOverlap W hs ↔ SharedLocalKummer W hr hs P := by
  by_cases h : ∃ a : F, a^2 = d
  · rw [localOverlap, dif_pos h]
    exact ⟨fun _ => sharedLocalKummer_of_square W hr hs h P, fun _ => AddSubgroup.mem_top P⟩
  · rw [localOverlap, dif_neg h]
    exact (sharedLocalKummer_iff_norm W hr hs h P).symm

/-- Multiplying the twist parameter by a nonzero square leaves the local
norm subgroup unchanged. -/
theorem localOverlap_eq_of_square_mul (W : Affine F) [W.IsElliptic] {d t : F} {r s : Ω}
    (ht : t ≠ 0) (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d)
    (hs' : s^2 = algebraMap F Ω (t^2*d)) (hscale : s = algebraMap F Ω t*r) :
    localOverlap W hs = localOverlap W hs' := by
  have hne : algebraMap F Ω t ≠ 0 := (map_ne_zero (algebraMap F Ω)).mpr ht
  have hfix (σ : G) : σ r = r ↔ σ s = s := by
    rw [hscale, map_mul, σ.commutes]
    exact (mul_right_injective₀ hne).eq_iff.symm
  by_cases hd : ∃ x : F, x^2 = d
  · obtain ⟨x, hx⟩ := hd
    have hscaled : ∃ y : F, y^2 = t^2*d := ⟨t*x, by rw [mul_pow, hx]⟩
    rw [localOverlap, dif_pos ⟨x, hx⟩, localOverlap, dif_pos hscaled]
  · obtain ⟨σ, hσ⟩ := exists_moves_root hs hd
    have hσ' : σ s ≠ s := fun h => hσ ((hfix σ).mpr h)
    have hfield : rootField r = rootField s := by
      have he : (rootField r).fixingSubgroup = (rootField s).fixingSubgroup := by
        ext g
        exact ((fixes_root_iff r g).trans (hfix g)).trans (fixes_root_iff s g).symm
      calc
        _ = IntermediateField.fixedField (rootField r).fixingSubgroup :=
          (InfiniteGalois.fixedField_fixingSubgroup _).symm
        _ = IntermediateField.fixedField (rootField s).fixingSubgroup := by rw [he]
        _ = _ := InfiniteGalois.fixedField_fixingSubgroup _
    have hr' : s ≠ 0 := hscale ▸ mul_ne_zero hne hr
    ext P
    rw [mem_localOverlap W hr hs, mem_localOverlap W hr' hs',
      sharedLocalKummer_iff_geometricNorm W hr hs σ hσ,
      sharedLocalKummer_iff_geometricNorm W hr' hs' σ hσ']
    let isNorm (E : IntermediateField F Ω) : Prop :=
      ∃ Q : (W⁄E).Point,
        let R := Point.map (W' := W) E.val Q
        R + Point.map (W' := W) σ.toAlgHom R = Point.map (W' := W) (Algebra.ofId F Ω) P
    exact Iff.of_eq (congrArg isNorm hfield)

theorem doubles_mem_localOverlap (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) (P : W.Point) :
    (2 : ℕ) • P ∈ localOverlap W hs := by
  apply (mem_localOverlap W hr hs _).mpr
  let i := Point.map (W' := W) (Algebra.ofId F Ω)
  let Q := i P
  refine ⟨Q, 0, 0, (map_nsmul i 2 P).symm, nsmul_zero _, fun g => ?_, fun g => ?_⟩
  · simp
  · have hQ (g : G) : Point.map (W' := W) g.toAlgHom Q = Q :=
      Point.map_baseChange (W' := W) g.toAlgHom P
    simp only [hQ, map_zero, sub_self]

/-- The point quotient that measures the difference between the two local
Kummer conditions is a vector space over the field with two elements. -/
noncomputable abbrev localOverlapQuotientModule (W : Affine F) [W.IsElliptic] {d : F} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F Ω d) :
    Module (ZMod 2) (W.Point ⧸ localOverlap W hs) :=
  QuotientAddGroup.zmodModule (doubles_mem_localOverlap W hr hs)

end BSDLocalKummerNorm

#print axioms BSDLocalKummerNorm.sharedLocalKummer_iff_geometricNorm
#print axioms BSDLocalKummerNorm.sharedLocalKummer_iff_norm
#print axioms BSDLocalKummerNorm.sharedTwistedKummer_of_norm
#print axioms BSDLocalKummerNorm.localNorm_surjective_of_padic_model
#print axioms BSDLocalKummerNorm.localOverlap_eq_top_of_padic_model
#print axioms BSDLocalKummerNorm.localOverlap_eq_doubles_of_ramified_model
#print axioms BSDLocalKummerNorm.localOverlap_eq_doubles_of_ramified_padic
#print axioms BSDLocalKummerNorm.sharedLocalKummer_of_square
#print axioms BSDLocalKummerNorm.mem_localOverlap
#print axioms BSDLocalKummerNorm.localOverlap_eq_of_square_mul
#print axioms BSDLocalKummerNorm.localOverlapQuotientModule
