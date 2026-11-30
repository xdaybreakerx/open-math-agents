import BSDLocalSquareClasses

/-! Finiteness of local two-torsion cohomology using the square classes of
the field over which the geometric two-torsion is defined. -/

namespace BSDLocalCohomologyFinite

open CategoryTheory TopRep WeierstrassCurve Affine BSDTwoKummer BSDContinuousCohomology
open scoped Classical Topology

universe u

variable {K : Type u} [Field K] [CharZero K]

local notation "Ω" => AlgebraicClosure K
local notation "G" => (Ω ≃ₐ[K] Ω)

private theorem finite_of_split_torsion (W : Affine K) (E : IntermediateField K Ω)
    [IsGalois K E] [FiniteDimensional K E] [Finite (BSDQuadraticCharacters.SquareClasses E)]
    (hfix : ∀ (g : E.fixingSubgroup) (P : TwoPoints W), W.galoisRepresentation.ρ g.val P.val = P.val) :
    Finite (H1 W) := by
  let M := TwoPoints W
  let H := E.fixingSubgroup
  let j := E.fixingSubgroupEquiv.symm
  let : Finite M := elliptic_two_torsion_finite (W⁄Ω)
  let : Finite (G ⧸ H) := by
    change Finite ((Ω ≃ₐ[K] Ω) ⧸ E.fixingSubgroup)
    rw [← E.restrictNormalHom_ker]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective (AlgEquiv.restrictNormalHom E))
  let act (g : G) (P : M) : M := ⟨W.galoisRepresentation.ρ g P.val, by
    change (2 : ℕ) • W.galoisRepresentation.ρ g P.val = 0
    rw [← map_nsmul, show (2 : ℕ) • P.val = 0 from P.property, map_zero]⟩
  let d (c : cocycles W) (g : G) : M := ⟨c.val g, c.property.2.1 g⟩
  have hd : Function.Injective d := fun c b h =>
    Subtype.ext (funext fun g => congrArg Subtype.val (congrFun h g))
  have hmul (c : cocycles W) (g g' : G) : d c (g*g') = d c g + act g (d c g') :=
    Subtype.ext (c.property.2.2 g g')
  have hzero (c : cocycles W) : d c 1 = 0 := by
    have h := c.property.2.2 1 1
    simp only [one_mul, map_one] at h
    change c.val 1 = c.val 1 + c.val 1 at h
    exact Subtype.ext (add_left_cancel (h.symm.trans (add_zero _).symm))
  have hact (g : H) (P : M) : act g.val P = P := Subtype.ext (hfix g P)
  have htwo (P : M) : (2 : ℕ) • P = 0 := Subtype.ext P.property
  have hrest : Finite (Set.range (fun (c : cocycles W) (g : H) => d c g.val)) := by
    apply BSDFiniteCocycles.finite_range_of_scalar_restrictions htwo
    intro χ
    let φ (c : cocycles W) : BSDQuadraticCharacters.Character E Ω := by
      refine
        { toFun := fun g => Multiplicative.ofAdd (χ (d c (j g).val))
          map_one' := ?_
          map_mul' := ?_ }
      · change Multiplicative.ofAdd (χ (d c (j 1).val)) = 1
        rw [map_one j]
        change Multiplicative.ofAdd (χ (d c 1)) = 1
        rw [hzero, map_zero]
        rfl
      · intro g g'
        rw [map_mul j]
        change Multiplicative.ofAdd (χ (d c ((j g).val * (j g').val))) = _
        rw [hmul, hact, map_add]
        rfl
    let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    let : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    have hφ (c : cocycles W) : Continuous (φ c) := by
      let f (P : M) := Multiplicative.ofAdd (χ P)
      let : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
      have hd' : Continuous (fun g : G => d c g) := c.property.1.subtype_mk (c.property.2.1)
      exact (continuous_of_discreteTopology (f := f)).comp
        (hd'.comp (continuous_subtype_val.comp (BSDQuadraticCharacters.continuous_to_fixing_subgroup E)))
    let T := {ψ : BSDQuadraticCharacters.Character E Ω // Continuous ψ}
    obtain ⟨i⟩ := BSDQuadraticCharacters.continuous_characters_embed_in_square_classes (F := E) (L := Ω)
    let : Finite T := Finite.of_injective i i.injective
    let u : (Set.range (fun c : cocycles W => (⟨φ c, hφ c⟩ : T))) →
        Set.range (fun (c : cocycles W) (g : H) => χ (d c g.val)) := fun ⟨ψ, hψ⟩ =>
      ⟨fun g => Multiplicative.toAdd (ψ.val (j.symm g)), by
        obtain ⟨c, hc⟩ := hψ
        subst ψ
        refine ⟨c, funext fun g => ?_⟩
        change χ (d c g.val) = χ (d c (j (j.symm g)).val)
        rw [j.apply_symm_apply]⟩
    apply Finite.of_surjective u
    rintro ⟨f, c, rfl⟩
    refine ⟨⟨⟨φ c, hφ c⟩, ⟨c, rfl⟩⟩, Subtype.ext (funext fun g => ?_)⟩
    change χ (d c (j (j.symm g)).val) = χ (d c g.val)
    rw [j.apply_symm_apply]
  let : Finite (cocycles W) := BSDFiniteCocycles.finite_of_finite_restrictions H act d hd hmul hrest
  exact Finite.of_surjective (classOf W) (classOf_surjective W)

/-- Square-class finiteness in finite extensions implies finiteness of the
two-torsion cohomology, even with a nontrivial Galois action. -/
theorem finite_cohomology (W : Affine K)
    (h : ∀ (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E],
      Finite (BSDQuadraticCharacters.SquareClasses E)) : Finite (H1 W) := by
  let : Finite (TwoPoints W) := elliptic_two_torsion_finite (W⁄Ω)
  let x (P : (W⁄Ω).Point) := match P with | .zero => 0 | .some x _ _ => x
  let y (P : (W⁄Ω).Point) := match P with | .zero => 0 | .some _ y _ => y
  let S := Set.range (fun P : TwoPoints W => x P.val) ∪ Set.range (fun P : TwoPoints W => y P.val)
  let : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  let E := FiniteGaloisIntermediateField.adjoin K S
  let : Finite (BSDQuadraticCharacters.SquareClasses E) := h E
  apply finite_of_split_torsion W E.toIntermediateField
  rintro g ⟨P, hP⟩
  cases P with
  | zero => exact map_zero _
  | some a b hns =>
    have ha : a ∈ E.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K S
      (Or.inl ⟨⟨.some a b hns, hP⟩, rfl⟩)
    have hb : b ∈ E.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K S
      (Or.inr ⟨⟨.some a b hns, hP⟩, rfl⟩)
    change Point.map (W' := W) g.val.toAlgHom (.some a b hns) = .some a b hns
    rw [Point.map_some, Point.some.injEq]
    exact ⟨(IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField _).mp g.property a ha,
      (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField _).mp g.property b hb⟩

end BSDLocalCohomologyFinite

#print axioms BSDLocalCohomologyFinite.finite_cohomology
