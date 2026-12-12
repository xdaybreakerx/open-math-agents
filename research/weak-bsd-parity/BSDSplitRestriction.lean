import BSDSplitKummerCoordinate

/-! Restrict the two descent characters and test their conic on the Kummer image. -/
namespace BSDSplitRestriction
open BSDSplitCharacter BSDSplitKummerCoordinate BSDTwoSelmerLocalization
open BSDTwoKummer WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F

variable {a b c : K} (hW : W = model a b c)
include hW in
theorem on_image {C : cocycles W} {u v : Kˣ} (hu : Witness W a C u) (hv : Witness W b C v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : classOf W C ∈ (pointKummer W).range) :
    test a b c u.val v.val := by
  have hW' := hW.trans (model_swap_first_two a b c)
  obtain ⟨P,hP⟩ := he
  cases P with
  | zero =>
    have hz : classOf W C = 0 := hP.symm.trans (map_zero _)
    obtain ⟨r,_,hr⟩ := at_zero W hW hu hz
    obtain ⟨s,hs,he⟩ := at_zero W hW' hv hz
    rw [hr,he]
    exact change_reps (infinity a b c) hs
  | some x y hxy =>
    obtain ⟨r,_,hr⟩ := at_point W hW hu hab hac hbc hxy hP.symm
    obtain ⟨s,hs,he⟩ := at_point W hW' hv hab.symm hbc hac hxy hP.symm
    rw [hr,he]
    exact change_reps (affine hab hbc ((model_equation_iff _ _ _ _ _).mp (hW ▸ hxy.1))) hs

theorem tag_some {L : Type*} [Field L] {E : Affine L} (a : L) {x y : L}
    (h : E.Nonsingular x y) : tag a (.some x y h) ↔ x = a ∧ y = 0 := by
  constructor
  · rintro (hz|⟨h',he⟩)
    · exact (Point.some_ne_zero _ hz).elim
    exact Point.some.inj he
  · rintro ⟨rfl,rfl⟩
    exact Or.inr ⟨_,rfl⟩

section
variable {J : Type} [Field J] [NumberField J] {L : Type} [Field L] [CharZero L] (f : J →+* L) (E : Affine J) [E.IsElliptic]

omit [CharZero L] [E.IsElliptic] in
theorem tag_local (a : J) (P : E.galoisRepresentation) :
    tag (E := (E.map f)⁄(AlgebraicClosure L)) (algebraMap L (AlgebraicClosure L) (f a))
      (pointLocalization f E P) ↔ tag (E := E⁄(AlgebraicClosure J))
        (algebraMap J (AlgebraicClosure J) a) P := by
  let : Algebra J L := f.toAlgebra
  let j : AlgebraicClosure J →ₐ[J] AlgebraicClosure L := IsAlgClosed.lift
  erw [pointLocalization_eval,tag_congr]
  change tag _ (Point.map (W' := E) j P) ↔ _
  change (E⁄(AlgebraicClosure J)).Point at P
  cases P with
  | zero => exact iff_of_true (Or.inl (map_zero _)) (Or.inl rfl)
  | some x y h =>
    rw [Point.map_some,tag_some,tag_some]
    have he : j (algebraMap J (AlgebraicClosure J) a) = algebraMap L (AlgebraicClosure L) (f a) := by
      rw [j.commutes]
      exact IsScalarTower.algebraMap_apply J L _ a
    rw [← he]
    exact and_congr j.injective.eq_iff (map_eq_zero_iff _ j.injective)

omit [CharZero L] [E.IsElliptic] in
theorem restrict {a : J} {C : cocycles E} {u : Jˣ} (hu : Witness E a C u) :
    Witness (E.map f) (f a) (localizedCocycle f E C) (Units.map f.toMonoidHom u) := by
  let : Algebra J L := f.toAlgebra
  let j : AlgebraicClosure J →ₐ[J] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure J) (AlgebraicClosure L) := j.toAlgebra
  let : IsScalarTower J (AlgebraicClosure J) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  obtain ⟨z,hz,hh⟩ := hu
  refine ⟨j z, ?_, ?_⟩
  · rw [← map_pow,hz,j.commutes]
    exact IsScalarTower.algebraMap_apply J L _ u.val
  · intro g
    let τ : AlgebraicClosure J ≃ₐ[J] AlgebraicClosure J := Field.absoluteGaloisGroup.map f g
    have he : j (τ z) = g (j z) :=
      ((g.restrictScalarsHom J).restrictNormal_commutes (AlgebraicClosure J) z)
    rw [← he]
    refine j.injective.eq_iff.trans ((hh τ).trans ?_)
    exact (tag_local f E a (C.val τ)).symm
end
end BSDSplitRestriction
#print axioms BSDSplitRestriction.restrict
#print axioms BSDSplitRestriction.on_image
