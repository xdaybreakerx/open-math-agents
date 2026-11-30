import BSDTwoKummer
import BSDPrimarySelmerExponent

/-! Localization in two-torsion cohomology and its relation to the classical
finite Selmer condition. -/

namespace BSDTwoSelmerLocalization

open WeierstrassCurve CategoryTheory TopRep BSDSplitCubic BSDTwoKummer
open BSDClassicalSelmerComparison
open NumberField IsDedekindDomain BSDDyadicSelmerLimit BSDLocalPointDensity
open scoped Classical

universe u

variable {K M : Type u} [Field K] [NumberField K] [Field M]
variable (f : K →+* M) (W : Affine K)

private noncomputable def localModel :
    letI : Algebra K M := f.toAlgebra
    (W.map f).galoisRepresentation ≃+ geometricLocalRep (M := M) W := by
  letI : Algebra K M := f.toAlgebra
  exact pointModelCongr (model_baseChange_tower (E := M) (L := AlgebraicClosure M) W)

omit [NumberField K] in
private theorem localModel_equivariant :
    letI : Algebra K M := f.toAlgebra
    ∀ (g : Field.absoluteGaloisGroup M) (P : (W.map f).galoisRepresentation),
      localModel f W ((W.map f).galoisRepresentation.ρ g P) =
        (geometricLocalRep (M := M) W).ρ g (localModel f W P) := by
  let : Algebra K M := f.toAlgebra
  exact fun g P => pointModelCongr_baseChange_tower W g.toAlgHom P

/-- Extend a geometric point using the algebraic closure embedding used in
the restriction map on absolute Galois groups. -/
noncomputable def pointLocalization :
    letI : Algebra K M := f.toAlgebra
    W.galoisRepresentation →+ (W.map f).galoisRepresentation := by
  letI : Algebra K M := f.toAlgebra
  exact (localModel f W).symm.toAddMonoidHom.comp (localCoefficientMap f W).hom.toAddMonoidHom

theorem pointLocalization_eval (P : W.galoisRepresentation) :
    letI : Algebra K M := f.toAlgebra
    pointLocalization f W P =
      (pointModelCongr (model_baseChange_tower (E := M) (L := AlgebraicClosure M) W).symm)
        (Affine.Point.map (W' := W) (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) P) :=
  rfl

private theorem pointLocalization_equivariant :
    letI : Algebra K M := f.toAlgebra
    ∀ (g : Field.absoluteGaloisGroup M) (P : W.galoisRepresentation),
      (W.map f).galoisRepresentation.ρ g (pointLocalization f W P) =
        pointLocalization f W (W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f g) P) := by
  let : Algebra K M := f.toAlgebra
  intro g P
  apply (localModel f W).injective
  rw [localModel_equivariant]
  change (geometricLocalRep (M := M) W).ρ g
      (localModel f W ((localModel f W).symm ((localCoefficientMap f W).hom P))) =
    localModel f W ((localModel f W).symm
      ((localCoefficientMap f W).hom (W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f g) P)))
  rw [(localModel f W).apply_symm_apply, (localModel f W).apply_symm_apply]
  exact ((localCoefficientMap f W).hom.isIntertwining g P).symm

/-- Restriction in continuous two-torsion cohomology using the same
algebraic closure embedding as the classical local condition. -/
noncomputable def localization :
    letI : Algebra K M := f.toAlgebra
    H1 W →+ H1 (W.map f) := by
  letI : Algebra K M := f.toAlgebra
  exact mapH1 W (Field.absoluteGaloisGroup.map f) (pointLocalization f W)
    (fun g P _ => pointLocalization_equivariant f W g P)

/-- Restrict a continuous two-torsion cocycle to the extension field. -/
noncomputable def localizedCocycle : cocycles W →+ cocycles (W.map f) :=
  mapCocycles W (Field.absoluteGaloisGroup.map f) (pointLocalization f W)
    (fun g P _ => pointLocalization_equivariant f W g P)

theorem localizedCocycle_eval (c : cocycles W) (g : Field.absoluteGaloisGroup M) :
    (localizedCocycle f W c).val g = pointLocalization f W (c.val (Field.absoluteGaloisGroup.map f g)) :=
  rfl

theorem localization_class_eval (c : cocycles W) :
    localization f W (classOf W c) = classOf (W.map f) (localizedCocycle f W c) := rfl

/-- The Kummer image of the curve over the extension field. -/
noncomputable def localKummerImage [W.IsElliptic] : AddSubgroup (H1 (W.map f)) := by
  letI : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  letI : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  exact (fixedKummer V).range

/-- The fixed-point formulation of the local image uses precisely the
Kummer classes of points over the extension field. -/
theorem mem_localKummerImage_iff [W.IsElliptic] (x : H1 (W.map f)) :
    x ∈ localKummerImage f W ↔
      letI : CharZero M := charZero_of_injective_ringHom f.injective
      letI : (W.map f).IsElliptic := inferInstance
      ∃ P : Affine.Point (W.map f), pointKummer (W.map f) P = x := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  change (∃ P : Fixed V, fixedKummer V P = x) ↔ ∃ P : V.Point, pointKummer V P = x
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Q, rfl⟩ := (pointEquivFixed V).surjective P
    exact ⟨Q, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨pointEquivFixed V P, hP⟩

theorem localization_mem_kummer_iff [W.IsElliptic] (c : cocycles W) :
    localization f W (classOf W c) ∈ localKummerImage f W ↔
      classicalLocalCondition f W c.val := by
  let : Algebra K M := f.toAlgebra
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  let j := localModel f W
  let d := localizedCocycle f W c
  have htransport (g : Field.absoluteGaloisGroup M) :
      j (d.val g) = (localCoefficientMap f W).hom (c.val (Field.absoluteGaloisGroup.map f g)) :=
    j.apply_symm_apply _
  change classOf V d ∈ (fixedKummer V).range ↔
    ∃ b : geometricLocalRep (M := M) W, ∀ g : Field.absoluteGaloisGroup M,
      (localCoefficientMap f W).hom (c.val (Field.absoluteGaloisGroup.map f g)) =
        (geometricLocalRep (M := M) W).ρ g b - b
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨U, hU⟩ := halfDouble_surjective V P
    rw [← hU, fixedKummer_half] at hP
    obtain ⟨T, hT⟩ := (classOf_eq_iff V d (halfCocycle V U)).mp hP.symm
    refine ⟨j (U.val + T.val), fun g => ?_⟩
    have he : d.val g = V.galoisRepresentation.ρ g (U.val + T.val) - (U.val + T.val) := by
      have h := hT g
      rw [halfCocycle_eval] at h
      rw [map_add]
      linear_combination (norm := abel) h
    rw [← htransport, he, map_sub, localModel_equivariant]
  · rintro ⟨b, hb⟩
    let B := j.symm b
    have he (g : Field.absoluteGaloisGroup M) :
        d.val g = V.galoisRepresentation.ρ g B - B := by
      apply j.injective
      rw [htransport, hb, map_sub, localModel_equivariant]
      change _ = (geometricLocalRep (M := M) W).ρ g (j (j.symm b)) - j (j.symm b)
      rw [j.apply_symm_apply]
    have hf : (2 : ℕ) • B ∈ Fixed V := by
      intro g
      have hz := d.property.2.1 g
      rw [he, nsmul_sub, ← map_nsmul, sub_eq_zero] at hz
      exact hz
    let U : HalfPoints V := ⟨B, hf⟩
    refine ⟨halfDouble V U, ?_⟩
    rw [fixedKummer_half]
    congr 1
    exact Subtype.ext (funext fun g => (he g).symm)

section Rational

variable (A : Affine ℚ) [A.IsElliptic]

/-- The subgroup cut out by the Kummer conditions at all completions. -/
noncomputable def selmerSubgroup : AddSubgroup (H1 A) :=
  (⨅ v : InfinitePlace ℚ, (localKummerImage (algebraMap ℚ v.Completion) A).comap
    (localization (algebraMap ℚ v.Completion) A)) ⊓
  (⨅ p : HeightOneSpectrum (𝓞 ℚ), (localKummerImage (algebraMap ℚ (p.adicCompletion ℚ)) A).comap
    (localization (algebraMap ℚ (p.adicCompletion ℚ)) A))

theorem classOf_mem_selmerSubgroup_iff (c : cocycles A) :
    classOf A c ∈ selmerSubgroup A ↔ c.val ∈ primaryCocycles A := by
  rw [rat_mem_primaryCocycles_iff_classical]
  simp only [selmerSubgroup, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap,
    localization_mem_kummer_iff]
  exact ⟨fun h => ⟨c.property.1, fun g => ⟨1, by simpa using c.property.2.1 g⟩,
    c.property.2.2, h⟩, fun h => h.2.2.2⟩

private def levelCocycle : LevelCocycles A 1 →+ cocycles A where
  toFun c := ⟨c.val.val, c.val.property.1, fun g => by
    exact congrArg (fun t : PrimaryCocycle A => t.val g) c.property,
    c.val.property.2.2.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [A.IsElliptic] in
private theorem levelCocycle_injective : Function.Injective (levelCocycle A) := by
  intro c d h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : cocycles A => t.val) h))

omit [A.IsElliptic] in
private theorem levelCoboundary_maps :
    (levelCoboundary A 1).range.map (levelCocycle A) = (coboundaries A).range := by
  ext c
  constructor
  · rintro ⟨_, ⟨T, rfl⟩, rfl⟩
    have hT : (2 : ℕ) • T.val.val = 0 := congrArg Subtype.val T.property
    exact ⟨⟨T.val.val, hT⟩, rfl⟩
  · rintro ⟨T, rfl⟩
    have hT : (2^1 : ℕ) • T.val = 0 := T.property
    let P : primaryPoints A := ⟨T.val, 1, hT⟩
    let Q : LevelPoints A 1 := ⟨P, Subtype.ext hT⟩
    exact ⟨levelCoboundary A 1 Q, ⟨Q, rfl⟩, rfl⟩

private noncomputable def stageToH1 : StageGroup A 1 →+ H1 A :=
  QuotientAddGroup.map (levelCoboundary A 1).range (coboundaries A).range (levelCocycle A)
    (fun x hx => by
      have h : levelCocycle A x ∈ (levelCoboundary A 1).range.map (levelCocycle A) := ⟨x, hx, rfl⟩
      rwa [levelCoboundary_maps] at h)

omit [A.IsElliptic] in
private theorem stageToH1_injective : Function.Injective (stageToH1 A) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (levelCoboundary A 1).range x
  change classOf A (levelCocycle A c) = 0 at hx
  change (↑(levelCocycle A c) : H1 A) = 0 at hx
  rw [QuotientAddGroup.eq_zero_iff, ← levelCoboundary_maps] at hx
  obtain ⟨d, hd, he⟩ := hx
  have hcd := levelCocycle_injective A he
  change (↑c : StageGroup A 1) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr (hcd ▸ hd)

private theorem stageToH1_range : (stageToH1 A).range = selmerSubgroup A := by
  ext x
  obtain ⟨c, rfl⟩ := classOf_surjective A x
  rw [classOf_mem_selmerSubgroup_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective (levelCoboundary A 1).range y
    change classOf A (levelCocycle A d) = classOf A c at hy
    rw [← classOf_mem_selmerSubgroup_iff, ← hy, classOf_mem_selmerSubgroup_iff]
    exact d.val.property
  · intro hc
    let d : LevelCocycles A 1 := ⟨⟨c.val, hc⟩,
      Subtype.ext (funext c.property.2.1)⟩
    exact ⟨QuotientAddGroup.mk' (levelCoboundary A 1).range d, rfl⟩

/-- The registered first finite Selmer stage is the subgroup of global
two-torsion cohomology with the usual point Kummer conditions. -/
noncomputable def stageEquivSelmerSubgroup : StageGroup A 1 ≃+ selmerSubgroup A := by
  let m := (stageToH1 A).codRestrict (selmerSubgroup A) (fun x =>
    stageToH1_range A ▸ (show stageToH1 A x ∈ (stageToH1 A).range from ⟨x, rfl⟩))
  refine AddEquiv.ofBijective m ⟨(stageToH1_injective A).codRestrict _, ?_⟩
  intro x
  have hx : x.val ∈ (stageToH1 A).range := (stageToH1_range A).symm ▸ x.property
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩

noncomputable local instance : Module (ZMod 2) (H1 A) := cohomologyModule A

theorem finrank_selmerSubgroup_eq :
    Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 (selmerSubgroup A)) =
      BSDClassicalFiniteSelmer.classicalTwoDimension A := by
  let S := AddSubgroup.toZModSubmodule 2 (selmerSubgroup A)
  have : Finite (Stage A 1) := BSDContinuousCohomology.finite_registered_dyadic_selmer A 1
  let e : Stage A 1 ≃ S := (stageEquivGroup A 1).trans (stageEquivSelmerSubgroup A).toEquiv
  have : Finite S := Finite.of_equiv _ e
  rw [BSDClassicalFiniteSelmer.classicalTwoDimension_eq_log,
    ← Nat.card_congr (BSDClassicalFiniteSelmer.stageEquiv A 1), Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Nat.log_pow (by decide)]

/-- The remaining finite Selmer sign identity may be stated directly in
terms of the classical subgroup of two-torsion Galois cohomology. -/
theorem parity_input_of_local_kummer_sign
    (hmod : ∀ (E : Affine ℚ) [E.IsElliptic], Nonempty (BSDFrickeMellin.FrickeModel E))
    (hPairing : ∀ (E : Affine ℚ) [E.IsElliptic],
      ∃ (b : BSDAlternatingPrimaryPairing.Pairing (BSDClassicalShaPairing.classicalSha E))
        (D : AddSubgroup (BSDClassicalShaPairing.classicalSha E)),
        BSDAlternatingPrimaryPairing.Alternating b ∧
        IsGreatest {S | BSDAlternatingPrimaryPairing.DivisibleSubgroup S} D ∧
        ∀ x, (∀ y, b x y = 0) ↔ x ∈ D)
    (hSign : ∀ (E : Affine ℚ) [E.IsElliptic] (M : BSDFrickeMellin.FrickeModel E),
      -M.eigenvalue * (-1 : ℂ)^(BSDPrimarySelmerExponent.rationalTwoLog E) =
        (-1 : ℂ)^(Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 (selmerSubgroup E)))) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply BSDPrimarySelmerExponent.parity_input_of_classical_pairing_and_finite_sign hmod hPairing
  intro E _ M
  simpa only [finrank_selmerSubgroup_eq] using hSign E M

end Rational

end BSDTwoSelmerLocalization

#print axioms BSDTwoSelmerLocalization.localization
#print axioms BSDTwoSelmerLocalization.mem_localKummerImage_iff
#print axioms BSDTwoSelmerLocalization.localization_mem_kummer_iff
#print axioms BSDTwoSelmerLocalization.classOf_mem_selmerSubgroup_iff
#print axioms BSDTwoSelmerLocalization.stageEquivSelmerSubgroup
#print axioms BSDTwoSelmerLocalization.finrank_selmerSubgroup_eq
#print axioms BSDTwoSelmerLocalization.parity_input_of_local_kummer_sign
