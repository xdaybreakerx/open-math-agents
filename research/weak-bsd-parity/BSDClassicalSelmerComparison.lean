import BSDDyadicSelmerLimit

/-! Compare local restrictions in the registered Selmer group with the
classical restrictions to geometric points over the completed fields. -/

namespace BSDClassicalSelmerComparison

open CategoryTheory TopRep ContinuousCohomology
open WeierstrassCurve BSDContinuousCohomology BSDDyadicSelmerLimit NumberField IsDedekindDomain
open scoped Classical

universe u

variable {K M : Type u} [Field K] [NumberField K] [Field M]

/-- The local Galois action on the geometric points of the base-changed curve. -/
noncomputable def geometricLocalRep [Algebra K M] (W : Affine K) :
    TopRep ℤ (Field.absoluteGaloisGroup M) := by
  letI : TopologicalSpace (Affine.Point (W⁄(AlgebraicClosure M))) := ⊥
  letI : DiscreteTopology (Affine.Point (W⁄(AlgebraicClosure M))) := ⟨rfl⟩
  exact .of <| .ofMonoidHom {
    toFun σ := { __ := (Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K)).toIntLinearMap }
    map_one' := by
      ext P
      change Affine.Point.map (W' := W) (AlgHom.id K (AlgebraicClosure M)) P = P
      simp
    map_mul' σ τ := by
      ext P
      change Affine.Point.map (W' := W) ((σ * τ).toAlgHom.restrictScalars K) P =
        Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K)
          (Affine.Point.map (W' := W) (τ.toAlgHom.restrictScalars K) P)
      rw [Affine.Point.map_map]
      rfl }

/-- The coefficient map induced by the chosen embedding of algebraic closures. -/
noncomputable def localCoefficientMap (f : K →+* M) (W : Affine K) :
    letI : Algebra K M := f.toAlgebra
    res (Field.absoluteGaloisGroup.map f : Field.absoluteGaloisGroup M →*
      Field.absoluteGaloisGroup K) W.galoisRepresentation ⟶ geometricLocalRep (M := M) W := by
  letI : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure M) := e.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) := IsScalarTower.of_algHom e
  let X := res (Field.absoluteGaloisGroup.map f : Field.absoluteGaloisGroup M →*
    Field.absoluteGaloisGroup K) W.galoisRepresentation
  let Y := geometricLocalRep (M := M) W
  letI : DiscreteTopology X := ⟨rfl⟩
  refine ConcreteCategory.ofHom (X := X) (Y := Y)
    ⟨⟨(Affine.Point.map (W' := W) e).toIntLinearMap, continuous_of_discreteTopology⟩, ?_⟩
  intro σ
  ext P
  exact mapOfAlgebra_equivariant_on_points W σ P

/-- The local degree-one comparison map that comes from changing coefficients. -/
noncomputable abbrev localCohomologyComparison (f : K →+* M) (W : Affine K) :=
  letI : Algebra K M := f.toAlgebra
  ContinuousCohomology.map
    (X := res (Field.absoluteGaloisGroup.map f : Field.absoluteGaloisGroup M →*
      Field.absoluteGaloisGroup K) W.galoisRepresentation)
    (Y := geometricLocalRep (M := M) W) (ContinuousMonoidHom.id (Field.absoluteGaloisGroup M))
    (localCoefficientMap f W) 1

/-- Classical localization is registered localization followed by the
change of coefficients on degree-one cohomology. -/
theorem localization_eq_comparison (f : K →+* M) (W : Affine K)
    (η : continuousCohomology 1 W.galoisRepresentation) :
    ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (localCoefficientMap f W) 1 η =
      localCohomologyComparison f W
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (𝟙 _) 1 η) := by
  let φ := Field.absoluteGaloisGroup.map f
  let Xv := res (φ : Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K) W.galoisRepresentation
  exact ConcreteCategory.congr_hom (ContinuousCohomology.map_comp φ
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup M)) (𝟙 Xv) (localCoefficientMap f W) 1) η

theorem classicalLocalization_eq_zero_iff (f : K →+* M) (W : Affine K)
    (hinj : Function.Injective (localCohomologyComparison f W))
    (η : continuousCohomology 1 W.galoisRepresentation) :
    ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (localCoefficientMap f W) 1 η = 0 ↔
      ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (𝟙 _) 1 η = 0 := by
  rw [localization_eq_comparison, ← map_zero (localCohomologyComparison f W).hom]
  exact hinj.eq_iff

/-- Classical local triviality means that the transported cocycle is a
coboundary with a witness over the algebraic closure of the completion. -/
def classicalLocalCondition (f : K →+* M) (W : Affine K)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation) : Prop :=
  letI : Algebra K M := f.toAlgebra
  ∃ b : geometricLocalRep (M := M) W, ∀ g : Field.absoluteGaloisGroup M,
    (localCoefficientMap f W).hom (d (Field.absoluteGaloisGroup.map f g)) =
      (geometricLocalRep (M := M) W).ρ g b - b

/-- A registered local coboundary also satisfies the classical local test. -/
theorem classicalLocalCondition_of_registered (f : K →+* M) (W : Affine K)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation)
    (h : ∃ b : W.galoisRepresentation, ∀ g : Field.absoluteGaloisGroup M,
      d (Field.absoluteGaloisGroup.map f g) =
        W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f g) b - b) :
    classicalLocalCondition f W d := by
  let : Algebra K M := f.toAlgebra
  obtain ⟨b, hb⟩ := h
  refine ⟨(localCoefficientMap f W).hom b, fun g => ?_⟩
  rw [hb g, map_sub]
  exact congrArg (fun t => t - (localCoefficientMap f W).hom b)
    ((localCoefficientMap f W).hom.isIntertwining g b)

/-- Injectivity of the local cohomology comparison suffices for the converse
of the local test. This is where local approximation enters. -/
theorem registered_of_classicalLocalCondition (f : K →+* M) (W : Affine K)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation) (hd : Continuous d)
    (hdc : ∀ g h, d (g*h) = d g + W.galoisRepresentation.ρ g (d h))
    (hinj : Function.Injective (localCohomologyComparison f W))
    (h : classicalLocalCondition f W d) :
    ∃ b : W.galoisRepresentation, ∀ g : Field.absoluteGaloisGroup M,
      d (Field.absoluteGaloisGroup.map f g) =
        W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f g) b - b := by
  let : Algebra K M := f.toAlgebra
  let X := W.galoisRepresentation
  let : DiscreteTopology X := ⟨rfl⟩
  let Y := geometricLocalRep (M := M) W
  let φ := Field.absoluteGaloisGroup.map f
  let Xv := res (φ : Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K) X
  let F : Xv ⟶ Y := localCoefficientMap f W
  let joint : Continuous fun p : Field.absoluteGaloisGroup K × X => X.ρ p.1 p.2 :=
    continuous_prod_of_discrete_right.mpr (elliptic_orbit_continuous W)
  let z := cycleOfCocycle X d hd joint hdc
  have hz := cycleOfCocycle_eval X d hd joint hdc
  let η := (cohomologyOneIso X).inv (cycleClass (cohomologyOneComplex X) z)
  have hη : cycleClass (cohomologyOneComplex X) z = (cohomologyOneIso X).hom η := by
    change cycleClass (cohomologyOneComplex X) z =
      (CategoryStruct.comp (cohomologyOneIso X).inv (cohomologyOneIso X).hom)
        (cycleClass (cohomologyOneComplex X) z)
    simp
  obtain ⟨b, hb⟩ := h
  have hcomp_zero : ContinuousCohomology.map φ F 1 η = 0 := by
    apply zero_class_of_local_coboundary φ F η z hη b
    · let Wm : Affine M := W⁄M
      have he : (fun g : Field.absoluteGaloisGroup M => Y.ρ g b) =
          (fun g : Field.absoluteGaloisGroup M => Wm.galoisRepresentation.ρ g b) := by
        funext g
        cases b <;> rfl
      rw [he]
      exact elliptic_orbit_continuous Wm b
    · intro g
      rw [hz, hb g]
  have hreg_zero : ContinuousCohomology.map φ (𝟙 Xv) 1 η = 0 := by
    exact (classicalLocalization_eq_zero_iff f W hinj η).mp hcomp_zero
  obtain ⟨b', hb'⟩ := local_coboundary_of_zero_class φ (𝟙 Xv) η z hη hreg_zero
  refine ⟨b', fun g => ?_⟩
  have he := hb' g
  change z.val.val 1 (φ g) = X.ρ (φ g) b' - b' at he
  rw [hz] at he
  exact he

/-- The input required from local approximation, at every place of the number field. -/
def localComparisonsInjective (W : Affine K) : Prop :=
  (∀ v : InfinitePlace K,
    Function.Injective (localCohomologyComparison (algebraMap K v.Completion) W)) ∧
  (∀ p : HeightOneSpectrum (𝓞 K),
    Function.Injective (localCohomologyComparison (algebraMap K (p.adicCompletion K)) W))

/-- The classical continuous two-primary cocycle condition at every place. -/
def classicalPrimaryCondition (W : Affine K)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation) : Prop :=
  Continuous d ∧ (∀ g, ∃ n : ℕ, (2^n : ℕ) • d g = 0) ∧
    (∀ g h, d (g*h) = d g + W.galoisRepresentation.ρ g (d h)) ∧
    (∀ v : InfinitePlace K, classicalLocalCondition (algebraMap K v.Completion) W d) ∧
    (∀ p : HeightOneSpectrum (𝓞 K),
      classicalLocalCondition (algebraMap K (p.adicCompletion K)) W d)

/-- The registered primary cocycles are exactly the classical primary cocycles
once local comparison is available. Both use the same global primary coboundaries. -/
theorem mem_primaryCocycles_iff_classical (W : Affine K) (happrox : localComparisonsInjective W)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation) :
    d ∈ primaryCocycles W ↔ classicalPrimaryCondition W d := by
  constructor
  · rintro ⟨hc, ht, hd, hl⟩
    exact ⟨hc, ht, hd,
      fun v => classicalLocalCondition_of_registered _ W d (hl (.inl v)),
      fun p => classicalLocalCondition_of_registered _ W d (hl (.inr p))⟩
  · rintro ⟨hc, ht, hd, hi, hf⟩
    refine ⟨hc, ht, hd, ?_⟩
    rintro (v | p)
    · exact registered_of_classicalLocalCondition _ W d hc hd (happrox.1 v) (hi v)
    · exact registered_of_classicalLocalCondition _ W d hc hd (happrox.2 p) (hf p)

/-- Degree-one classes whose classical localizations vanish at every place. -/
def classicalShaCondition (W : Affine K) (η : continuousCohomology 1 W.galoisRepresentation) : Prop :=
  (∀ v : InfinitePlace K,
    ContinuousCohomology.map (BSDLocalMap (.inl v))
      (localCoefficientMap (algebraMap K v.Completion) W) 1 η = 0) ∧
  (∀ p : HeightOneSpectrum (𝓞 K),
    ContinuousCohomology.map (BSDLocalMap (.inr p))
      (localCoefficientMap (algebraMap K (p.adicCompletion K)) W) 1 η = 0)

/-- Under the same local comparison, the registered Sha classes are exactly
the classes that vanish after classical localization at every place. -/
theorem mem_registeredSha_iff_classical (W : Affine K) (happrox : localComparisonsInjective W)
    (η : continuousCohomology 1 W.galoisRepresentation) :
    η ∈ W.tateShafarevich ↔ classicalShaCondition W η := by
  have hi := ContinuousCohomology.mem_tateShafarevich
    (fun v : InfinitePlace K => v.Completion) W.galoisRepresentation 1 η
  have hf := ContinuousCohomology.mem_tateShafarevich
    (fun p : HeightOneSpectrum (𝓞 K) => p.adicCompletion K) W.galoisRepresentation 1 η
  constructor
  · intro h
    exact ⟨fun v => (classicalLocalization_eq_zero_iff _ W (happrox.1 v) η).mpr (hi.mp h.1 v),
      fun p => (classicalLocalization_eq_zero_iff _ W (happrox.2 p) η).mpr (hf.mp h.2 p)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨hi.mpr fun v => (classicalLocalization_eq_zero_iff _ W (happrox.1 v) η).mp (h₁ v),
      hf.mpr fun p => (classicalLocalization_eq_zero_iff _ W (happrox.2 p) η).mp (h₂ p)⟩

end BSDClassicalSelmerComparison

#print axioms BSDClassicalSelmerComparison.mem_primaryCocycles_iff_classical
#print axioms BSDClassicalSelmerComparison.mem_registeredSha_iff_classical
