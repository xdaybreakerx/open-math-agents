import BSDUnconditionalSelmerCriterionVerification
import Mathlib.Algebra.Module.ZMod

/-! Continuous first cohomology with elliptic two-torsion coefficients and
the Kummer map from the base-field points. -/

namespace BSDTwoKummer

open CategoryTheory TopRep WeierstrassCurve BSDContinuousCohomology
open scoped Classical

variable {K : Type*} [Field K] (W : Affine K)

local notation "G" => Field.absoluteGaloisGroup K

noncomputable abbrev TwoPoints := (nsmulAddMonoidHom (2 : ℕ) :
  W.galoisRepresentation →+ W.galoisRepresentation).ker

noncomputable abbrev Fixed := W.galoisRepresentation.ρ.invariants.toAddSubgroup

noncomputable abbrev HalfPoints := (Fixed W).comap
  (nsmulAddMonoidHom (2 : ℕ) : W.galoisRepresentation →+ W.galoisRepresentation)

/-- The additive group of continuous inhomogeneous two-torsion cocycles. -/
noncomputable def cocycles : AddSubgroup (G → W.galoisRepresentation) where
  carrier := {c | Continuous c ∧ (∀ g, (2 : ℕ) • c g = 0) ∧
    ∀ g h, c (g*h) = c g + W.galoisRepresentation.ρ g (c h)}
  zero_mem' := by
    refine ⟨continuous_const, fun _ => nsmul_zero _, fun g h => ?_⟩
    simp
  add_mem' := by
    rintro a b ⟨ha, ha₂, hca⟩ ⟨hb, hb₂, hcb⟩
    refine ⟨ha.add hb, fun g => ?_, fun g h => ?_⟩
    · simp only [Pi.add_apply, nsmul_add, ha₂, hb₂, add_zero]
    · simp only [Pi.add_apply, hca, hcb, map_add]
      abel
  neg_mem' := by
    rintro a ⟨ha, ha₂, hca⟩
    refine ⟨ha.neg, fun g => ?_, fun g h => ?_⟩
    · simp only [Pi.neg_apply, smul_neg, ha₂, neg_zero]
    · simp only [Pi.neg_apply, hca, map_neg, neg_add_rev]
      abel

private noncomputable def displacement : W.galoisRepresentation →+ (G → W.galoisRepresentation) where
  toFun P g := W.galoisRepresentation.ρ g P - P
  map_zero' := funext (fun g => by simp)
  map_add' P Q := funext (fun g => by
    change W.galoisRepresentation.ρ g (P + Q) - (P+Q) =
      (W.galoisRepresentation.ρ g P - P) + (W.galoisRepresentation.ρ g Q - Q)
    rw [map_add]
    abel)

noncomputable def halfCocycle : HalfPoints W →+ cocycles W :=
  ((displacement W).comp (HalfPoints W).subtype).codRestrict _ (fun P => by
    let X := W.galoisRepresentation
    have hP (g : G) : X.ρ g ((2 : ℕ) • P.val) = (2 : ℕ) • P.val := P.property g
    refine ⟨(elliptic_orbit_continuous W P.val).sub continuous_const, ?_, ?_⟩
    · intro g
      change (2 : ℕ) • (X.ρ g P.val - P.val) = 0
      rw [nsmul_sub, ← map_nsmul, hP g, sub_self]
    · intro g h
      change X.ρ (g*h) P.val - P.val = X.ρ g P.val - P.val + X.ρ g (X.ρ h P.val - P.val)
      rw [map_sub]
      have he := DFunLike.congr_fun (map_mul X.ρ g h) P.val
      change X.ρ (g*h) P.val = X.ρ g (X.ρ h P.val) at he
      rw [he]
      abel)

@[simp] theorem halfCocycle_eval (P : HalfPoints W) (g : G) :
    (halfCocycle W P).val g = W.galoisRepresentation.ρ g P.val - P.val := rfl

private theorem twoPoints_le_halves : TwoPoints W ≤ HalfPoints W := by
  intro P hP
  change (2 : ℕ) • P = 0 at hP
  change (2 : ℕ) • P ∈ Fixed W
  rw [hP]
  exact (Fixed W).zero_mem

noncomputable def coboundaries : TwoPoints W →+ cocycles W :=
  (halfCocycle W).comp (AddSubgroup.inclusion (twoPoints_le_halves W))

/-- The cohomology quotient of continuous cocycles by two-torsion coboundaries. -/
noncomputable abbrev H1 := cocycles W ⧸ (coboundaries W).range

noncomputable def classOf : cocycles W →+ H1 W := QuotientAddGroup.mk' (coboundaries W).range

theorem classOf_surjective : Function.Surjective (classOf W) :=
  QuotientAddGroup.mk'_surjective _

theorem classOf_eq_iff (a b : cocycles W) :
    classOf W a = classOf W b ↔
    ∃ T : TwoPoints W, ∀ g, a.val g - b.val g = W.galoisRepresentation.ρ g T.val - T.val := by
  rw [← sub_eq_zero, ← map_sub]
  change ((a-b : cocycles W) : H1 W) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ T, coboundaries W T = a - b) ↔ _
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, fun g => (congrArg (fun c : cocycles W => c.val g) hT).symm⟩
  · rintro ⟨T, hT⟩
    exact ⟨T, Subtype.ext (funext fun g => (hT g).symm)⟩

noncomputable abbrev cohomologyModule : Module (ZMod 2) (H1 W) :=
  QuotientAddGroup.zmodModule (fun x => ⟨0, by
    rw [map_zero]
    exact (Subtype.ext (funext x.property.2.1)).symm⟩)

noncomputable def halfDouble : HalfPoints W →+ Fixed W :=
  ((nsmulAddMonoidHom (2 : ℕ)).comp (HalfPoints W).subtype).codRestrict _ (fun x => x.property)

/-- Restrict cocycles along a continuous group homomorphism and transport
their two-torsion coefficients along an equivariant map. -/
noncomputable def mapCocycles {L : Type*} [Field L] {V : Affine L}
    (φ : Field.absoluteGaloisGroup L →ₜ* G)
    (f : W.galoisRepresentation →+ V.galoisRepresentation)
    (hf : ∀ (g : Field.absoluteGaloisGroup L) (P : W.galoisRepresentation), (2 : ℕ) • P = 0 →
      V.galoisRepresentation.ρ g (f P) = f (W.galoisRepresentation.ρ (φ g) P)) :
    cocycles W →+ cocycles V where
  toFun c := ⟨fun g => f (c.val (φ g)), by
    have : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
    refine ⟨continuous_of_discreteTopology.comp (c.property.1.comp φ.continuous), ?_, ?_⟩
    · intro g
      rw [← map_nsmul, c.property.2.1 (φ g), map_zero]
    · intro g h
      change f (c.val (φ (g*h))) = f (c.val (φ g)) + V.galoisRepresentation.ρ g (f (c.val (φ h)))
      rw [map_mul, c.property.2.2 (φ g) (φ h), map_add, hf g _ (c.property.2.1 (φ h))]⟩
  map_zero' := Subtype.ext (funext fun _ => f.map_zero)
  map_add' c c' := Subtype.ext (funext fun g => f.map_add (c.val (φ g)) (c'.val (φ g)))

/-- Restriction and an equivariant coefficient map induce a map on cohomology. -/
noncomputable def mapH1 {L : Type*} [Field L] {V : Affine L}
    (φ : Field.absoluteGaloisGroup L →ₜ* G)
    (f : W.galoisRepresentation →+ V.galoisRepresentation)
    (hf : ∀ (g : Field.absoluteGaloisGroup L) (P : W.galoisRepresentation), (2 : ℕ) • P = 0 →
      V.galoisRepresentation.ρ g (f P) = f (W.galoisRepresentation.ρ (φ g) P)) :
    H1 W →+ H1 V :=
  QuotientAddGroup.map (coboundaries W).range (coboundaries V).range
    (mapCocycles W φ f hf) (by
      rintro _ ⟨T, rfl⟩
      have ht : (2 : ℕ) • T.val = 0 := T.property
      have he : (2 : ℕ) • f T.val = 0 := by rw [← map_nsmul, ht, map_zero]
      refine ⟨⟨f T.val, he⟩, Subtype.ext (funext fun g => ?_)⟩
      change V.galoisRepresentation.ρ g (f T.val) - f T.val =
        f (W.galoisRepresentation.ρ (φ g) T.val - T.val)
      rw [hf g _ ht, map_sub])

variable [CharZero K]

theorem halfDouble_surjective [W.IsElliptic] : Function.Surjective (halfDouble W) := by
  intro P
  have : (W⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨u, hu⟩ := power_two_smul_surjective (W⁄(AlgebraicClosure K)) 1 P.val
  change (2 : ℕ) • u = P.val at hu
  have h : (2 : ℕ) • u ∈ Fixed W := hu.symm ▸ P.property
  exact ⟨⟨u, h⟩, Subtype.ext hu⟩

omit [CharZero K] in
private theorem halfDouble_ker_le [W.IsElliptic] :
    (halfDouble W).ker ≤ ((classOf W).comp (halfCocycle W)).ker := by
  intro P hP
  have hz : (2 : ℕ) • P.val = 0 := congrArg Subtype.val hP
  change classOf W (halfCocycle W P) = 0
  change ((halfCocycle W P : cocycles W) : H1 W) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨⟨P.val, hz⟩, rfl⟩

/-- The cohomology class of the displacement of any half of a fixed point. -/
noncomputable def fixedKummer [W.IsElliptic] : Fixed W →+ H1 W :=
  (halfDouble W).liftOfSurjective (halfDouble_surjective W)
    ⟨(classOf W).comp (halfCocycle W), halfDouble_ker_le W⟩

theorem fixedKummer_half [W.IsElliptic] (P : HalfPoints W) :
    fixedKummer W (halfDouble W P) = classOf W (halfCocycle W P) := by
  apply AddMonoidHom.liftOfRightInverse_comp_apply

/-- Base-field points are the fixed geometric points. -/
noncomputable def pointEquivFixed : W.Point ≃+ Fixed W := by
  let i := Algebra.ofId K (AlgebraicClosure K)
  let f := WeierstrassCurve.Affine.Point.map (W' := W) i
  let j : W.Point →+ Fixed W := f.codRestrict (Fixed W) (fun P g => by
    change WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom (f P) = f P
    exact WeierstrassCurve.Affine.Point.map_baseChange (W' := W) g.toAlgHom P)
  refine AddEquiv.ofBijective j ⟨?_, ?_⟩
  · intro P Q h
    exact WeierstrassCurve.Affine.Point.map_injective i (congrArg Subtype.val h)
  · intro Q
    obtain ⟨P, hP⟩ := point_of_local_fixed (M := K) W Q.val Q.property
    exact ⟨P, Subtype.ext hP⟩

theorem pointEquivFixed_eval (P : W.Point) :
    (pointEquivFixed W P).val =
      WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K (AlgebraicClosure K)) P := rfl

noncomputable def pointKummer [W.IsElliptic] : W.Point →+ H1 W :=
  (fixedKummer W).comp (pointEquivFixed W).toAddMonoidHom

theorem pointKummer_half [W.IsElliptic] (P : W.Point) (U : HalfPoints W)
    (hU : (2 : ℕ) • U.val = (pointEquivFixed W P).val) :
    pointKummer W P = classOf W (halfCocycle W U) := by
  have he : halfDouble W U = pointEquivFixed W P := Subtype.ext hU
  change fixedKummer W (pointEquivFixed W P) = _
  rw [← he, fixedKummer_half]

theorem pointKummer_ker [W.IsElliptic] :
    (pointKummer W).ker = (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).range := by
  ext P
  constructor
  · intro hP
    let e := pointEquivFixed W
    obtain ⟨U, hU⟩ := halfDouble_surjective W (e P)
    have hk : classOf W (halfCocycle W U) = classOf W 0 := by
      rw [map_zero, ← pointKummer_half W P U (congrArg Subtype.val hU)]
      exact hP
    obtain ⟨T, hT⟩ := (classOf_eq_iff W _ _).mp hk
    have hf (g : G) : W.galoisRepresentation.ρ g (U.val - T.val) = U.val - T.val := by
      have he := hT g
      simp only [halfCocycle_eval, AddSubgroup.coe_zero, Pi.zero_apply, sub_zero] at he
      rw [map_sub]
      linear_combination (norm := abel) he
    let V : Fixed W := ⟨U.val - T.val, hf⟩
    refine ⟨e.symm V, ?_⟩
    apply e.injective
    change e ((2 : ℕ) • e.symm V) = e P
    rw [map_nsmul, e.apply_symm_apply]
    apply Subtype.ext
    change (2 : ℕ) • (U.val - T.val) = (e P).val
    rw [nsmul_sub, show (2 : ℕ) • T.val = 0 from T.property, sub_zero]
    exact congrArg Subtype.val hU
  · rintro ⟨Q, rfl⟩
    let e := pointEquivFixed W
    have hQ : (2 : ℕ) • (e Q).val ∈ Fixed W := (Fixed W).nsmul_mem (e Q).property 2
    let U : HalfPoints W := ⟨(e Q).val, hQ⟩
    have hU : (2 : ℕ) • U.val = (e ((2 : ℕ) • Q)).val := by rw [map_nsmul]; rfl
    change pointKummer W ((2 : ℕ) • Q) = 0
    rw [pointKummer_half W _ U hU]
    have hz : halfCocycle W U = 0 := by
      apply Subtype.ext
      funext g
      change W.galoisRepresentation.ρ g (e Q).val - (e Q).val = 0
      rw [(e Q).property g, sub_self]
    rw [hz, map_zero]

/-- Kummer identifies points modulo doubles with its cohomology image. -/
noncomputable def pointQuotientEquivKummerImage [W.IsElliptic] :
    (W.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).range) ≃+
      (pointKummer W).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (pointKummer_ker W).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (pointKummer W))

end BSDTwoKummer

#print axioms BSDTwoKummer.pointKummer_ker
#print axioms BSDTwoKummer.pointQuotientEquivKummerImage
