import BSDClassicalSelmerComparison

/-! Comparing local dyadic cohomology using approximation of fixed points modulo two. -/

namespace BSDLocalDyadicComparison

open CategoryTheory TopRep ContinuousCohomology BSDContinuousCohomology

universe u

variable {G : Type u} [Group G] {X Y : TopRep.{u} ℤ G} (f : X ⟶ Y)

private def coefficientHom : X →+ Y where
  toFun := f.hom
  map_zero' := map_zero f.hom
  map_add' := map_add f.hom

private theorem coefficientHom_intertwines (g : G) (x : X) :
    coefficientHom f (X.ρ g x) = Y.ρ g (coefficientHom f x) := by
  let : Module ℤ X := X.hV2
  let : Module ℤ Y := Y.hV2
  exact f.hom.isIntertwining g x

/-- Fixed points of a representation, with their additive group law. -/
def fixedPoints (X : TopRep ℤ G) : AddSubgroup X where
  carrier := {x | ∀ g : G, X.ρ g x = x}
  zero_mem' := fun g => map_zero (X.ρ g)
  add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
  neg_mem' := fun ha g => by rw [map_neg, ha g]

def fixedPointMap : fixedPoints X →+ fixedPoints Y :=
  ((coefficientHom f).comp (fixedPoints X).subtype).codRestrict
    (fixedPoints Y) (fun x g => by
      change Y.ρ g (coefficientHom f x.val) = coefficientHom f x.val
      rw [← coefficientHom_intertwines, x.property g])

/-- Every fixed point in the target has a fixed point from the source in its
coset modulo twice the fixed-point group. -/
def fixedPointsCoverModTwo : Prop := ∀ (y : fixedPoints Y),
  ∃ (x : fixedPoints X) (z : fixedPoints Y), fixedPointMap f x + 2 • z = y

/-- A dense subgroup represents every coset of the doubles if the doubles
are open in the local topology on the fixed-point group. -/
theorem fixedPointsCoverModTwo_of_denseRange [TopologicalSpace (fixedPoints Y)]
    [IsTopologicalAddGroup (fixedPoints Y)] (hdense : DenseRange (fixedPointMap f))
    (hopen : IsOpen (Set.range (fun z : fixedPoints Y => (2 : ℕ) • z))) :
    fixedPointsCoverModTwo f := by
  intro y
  let S := (fun x : fixedPoints Y => y - x) ⁻¹' Set.range (fun z : fixedPoints Y => (2 : ℕ) • z)
  have hS : IsOpen S := hopen.preimage (continuous_const.sub continuous_id)
  have hy : y ∈ S := ⟨0, by simp⟩
  obtain ⟨x, hx⟩ := hdense.exists_mem_open hS ⟨y, hy⟩
  obtain ⟨z, hz⟩ := hx
  change (2 : ℕ) • z = y - fixedPointMap f x at hz
  exact ⟨x, z, by rw [hz]; abel⟩

private theorem fixedPointsCoverModPow (hcover : fixedPointsCoverModTwo f) (n : ℕ)
    (y : fixedPoints Y) :
    ∃ (x : fixedPoints X) (z : fixedPoints Y), fixedPointMap f x + (2^n : ℕ) • z = y := by
  induction n generalizing y with
  | zero => exact ⟨0, y, by simp⟩
  | succ n ih =>
    obtain ⟨x, z, hz⟩ := hcover y
    obtain ⟨x', z', hz'⟩ := ih z
    refine ⟨x + (2 : ℕ) • x', z', ?_⟩
    rwa [map_add, map_nsmul, add_assoc, pow_succ', mul_smul, ← nsmul_add, hz']

private theorem lift_pow_two_torsion
    (hdiv : Function.Surjective (fun x : X => (2 : ℕ) • x))
    (htors : ∀ y : Y, (2 : ℕ) • y = 0 → ∃ x : X, coefficientHom f x = y)
    (n : ℕ) (y : Y) (hy : (2^n : ℕ) • y = 0) : ∃ x : X, coefficientHom f x = y := by
  induction n generalizing y with
  | zero => exact ⟨0, by simpa using hy.symm⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih ((2 : ℕ) • y) (by rwa [← mul_smul, ← pow_succ])
    obtain ⟨a, ha⟩ := hdiv x
    change (2 : ℕ) • a = x at ha
    have ht : (2 : ℕ) • (y - coefficientHom f a) = 0 := by
      rw [nsmul_sub, ← map_nsmul, ha, hx, sub_self]
    obtain ⟨b, hb⟩ := htors _ ht
    exact ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

/-- A dyadic torsion class that becomes a coboundary after changing
coefficients is already a coboundary if local fixed points can be matched
modulo two. The input `ha` expresses that the class is killed by `2^n`. -/
theorem coboundary_of_fixedPointsCoverModTwo (hinj : Function.Injective f.hom)
    (hdiv : ∀ n : ℕ, Function.Surjective (fun x : X => (2^n : ℕ) • x))
    (htors : ∀ y : Y, (2 : ℕ) • y = 0 → ∃ x : X, f.hom x = y)
    (hcover : fixedPointsCoverModTwo f)
    (d : G → X) (n : ℕ) (a : X) (ha : ∀ g, (2^n : ℕ) • d g = X.ρ g a - a)
    (b : Y) (hb : ∀ g, f.hom (d g) = Y.ρ g b - b) :
    ∃ x : X, ∀ g, d g = X.ρ g x - x := by
  let y : Y := (2^n : ℕ) • b - f.hom a
  let j := coefficientHom f
  have hy : y ∈ fixedPoints Y := by
    intro g
    change Y.ρ g y = y
    have hb' : j (d g) = Y.ρ g b - b := hb g
    have he : (2^n : ℕ) • (Y.ρ g b - b) = Y.ρ g (j a) - j a := by
      rw [← hb', ← map_nsmul, ha, map_sub, coefficientHom_intertwines]
    dsimp only [y]
    change Y.ρ g ((2^n : ℕ) • b - j a) = (2^n : ℕ) • b - j a
    rw [map_sub, map_nsmul]
    rw [nsmul_sub] at he
    calc
      _ = ((2^n : ℕ) • Y.ρ g b - (2^n : ℕ) • b) - (Y.ρ g (j a) - j a) +
          ((2^n : ℕ) • b - j a) := by abel
      _ = _ := by rw [he, sub_self, zero_add]
  obtain ⟨a', z, hz⟩ := fixedPointsCoverModPow f hcover n ⟨y, hy⟩
  have hz' : j a'.val + (2^n : ℕ) • z.val = y :=
    congrArg (fun y : fixedPoints Y => y.val) hz
  obtain ⟨c, hc⟩ := hdiv n (a + a'.val)
  change (2^n : ℕ) • c = a + a'.val at hc
  have ht : (2^n : ℕ) • (b - z.val - j c) = 0 := by
    simp only [nsmul_sub, ← map_nsmul, hc, map_add]
    calc
      _ = y - (j a'.val + (2^n : ℕ) • z.val) := by
        change _ = ((2^n : ℕ) • b - j a) - _
        abel
      _ = 0 := by rw [hz', sub_self]
  obtain ⟨t, ht'⟩ := lift_pow_two_torsion f (by simpa using hdiv 1) htors n _ ht
  refine ⟨t + c, fun g => hinj ?_⟩
  change j (d g) = j (X.ρ g (t + c) - (t + c))
  rw [show j (d g) = _ from hb g, map_sub, coefficientHom_intertwines, map_add, ht']
  have hfixed : Y.ρ g z.val = z.val := z.property g
  simp only [map_add, map_sub, hfixed]
  abel

/-- Under the fixed-point condition even a local cohomology class represented
by an arbitrary continuous cocycle can be recovered on its dyadic torsion. -/
theorem twoPrimaryClass_eq_zero [TopologicalSpace G] [IsTopologicalGroup G]
    (orbit : ∀ x : X, Continuous fun g : G => X.ρ g x)
    (hinj : Function.Injective f.hom)
    (hdiv : ∀ n : ℕ, Function.Surjective (fun x : X => (2^n : ℕ) • x))
    (htors : ∀ y : Y, (2 : ℕ) • y = 0 → ∃ x : X, f.hom x = y)
    (hcover : fixedPointsCoverModTwo f)
    (η : continuousCohomology 1 X) (n : ℕ) (hη : (2^n : ℕ) • η = 0)
    (hzero : ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := X) f 1 η = 0) : η = 0 := by
  obtain ⟨z, hz, d, a, hd, _, _, ha⟩ := torsion_class_cocycle X (2^n) η hη
  obtain ⟨b, hb⟩ := local_coboundary_of_zero_class (ContinuousMonoidHom.id G) f η z hz hzero
  have hb' (g : G) : f.hom (d g) = Y.ρ g b - b := (congrArg f.hom (hd g)).trans (hb g)
  obtain ⟨c, hc⟩ := coboundary_of_fixedPointsCoverModTwo f hinj hdiv htors hcover d n a ha b hb'
  have hz' := cycleClass_zero_of_coboundary X z c (orbit c) (fun g => (hd g).symm.trans (hc g))
  apply (ConcreteCategory.bijective_of_isIso (cohomologyOneIso X).hom).1
  rw [← hz, hz']
  exact (map_zero (cohomologyOneIso X).hom.hom).symm

end BSDLocalDyadicComparison

namespace BSDLocalDyadicComparison

open CategoryTheory TopRep ContinuousCohomology BSDContinuousCohomology
open WeierstrassCurve NumberField IsDedekindDomain BSDClassicalSelmerComparison BSDDyadicSelmerLimit
open scoped Classical

variable {K M : Type u} [Field K] [NumberField K] [Field M]

/-- The only local arithmetic input required by the dyadic comparison. -/
abbrev localPointsCoverModTwo (f : K →+* M) (W : Affine K) : Prop :=
  fixedPointsCoverModTwo (localCoefficientMap f W)

private theorem localCoefficientMap_injective (f : K →+* M) (W : Affine K) :
    Function.Injective (localCoefficientMap f W).hom := by
  let : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  exact Affine.Point.map_injective e

private theorem localCoefficientMap_lifts_two_torsion (f : K →+* M) (W : Affine K)
    (y : letI : Algebra K M := f.toAlgebra; geometricLocalRep (M := M) W)
    (hy : (2 : ℕ) • y = 0) : ∃ x, (localCoefficientMap f W).hom x = y := by
  let : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  obtain ⟨x, _, hx⟩ := map_surjective_on_two_torsion_of_isAlgClosed W e y hy
  exact ⟨x, hx⟩

private theorem geometric_divisible_twoPower (W : Affine K) [W.IsElliptic] (n : ℕ) :
    Function.Surjective (fun x : W.galoisRepresentation => (2^n : ℕ) • x) := by
  have : (W⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs ((W.map (algebraMap K (AlgebraicClosure K))).IsElliptic)
  exact power_two_smul_surjective (W⁄(AlgebraicClosure K)) n

/-- Fixed points in the completed-field representation are local rational points. -/
noncomputable def localFixedPointsEquiv (f : K →+* M) (W : Affine K) :
    letI : Algebra K M := f.toAlgebra
    Affine.Point (W⁄M) ≃+ fixedPoints (geometricLocalRep (M := M) W) := by
  letI : Algebra K M := f.toAlgebra
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let i := (Algebra.ofId M (AlgebraicClosure M)).restrictScalars K
  let j := Affine.Point.map (W' := W) i
  let j' := j.codRestrict (fixedPoints (geometricLocalRep (M := M) W)) (fun P σ => by
    change Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) (j P) = j P
    change Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K)
      (Affine.Point.map i P) = Affine.Point.map i P
    have hi : (σ.toAlgHom.restrictScalars K).comp i = i := by
      ext x
      exact σ.commutes x
    rw [Affine.Point.map_map, hi])
  refine AddEquiv.ofBijective j' ⟨?_, ?_⟩
  · intro P P' h
    exact Affine.Point.map_injective i (congrArg Subtype.val h)
  · intro Q
    obtain ⟨P, hP⟩ := point_of_local_fixed W Q.val Q.property
    exact ⟨P, Subtype.ext hP⟩

/-- The algebraic-coordinate points are the points over the relative
algebraic closure of the global field inside the local field. -/
def algebraicCoordinates [Algebra K M] (W : Affine K) : Affine.Point (W⁄M) → Prop
  | .zero => True
  | .some x y _ => IsAlgebraic K x ∧ IsAlgebraic K y

omit [NumberField K] in
private theorem exists_preimage_of_isAlgebraic [Algebra K M]
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) (t : AlgebraicClosure M)
    (ht : IsAlgebraic K t) : ∃ r, e r = t := by
  obtain ⟨p, hp, ht⟩ := ht
  let q := p.map (algebraMap K (AlgebraicClosure K))
  have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  have he : e.toRingHom.comp (algebraMap K (AlgebraicClosure K)) =
      algebraMap K (AlgebraicClosure M) := by
    ext x
    exact e.commutes x
  have hroot : (q.map e.toRingHom).IsRoot t := by
    rw [show q = p.map (algebraMap K (AlgebraicClosure K)) from rfl, Polynomial.map_map,
      he, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact ht
  exact (IsAlgClosed.splits q).mem_range_of_isRoot hq hroot

/-- The image of fixed points in the registered coefficients consists of the
local rational points with algebraic coordinates. -/
theorem mem_range_fixedPoints_iff_algebraicCoordinates (f : K →+* M) (W : Affine K)
    (P : letI : Algebra K M := f.toAlgebra; Affine.Point (W⁄M)) :
    letI : Algebra K M := f.toAlgebra
    localFixedPointsEquiv f W P ∈ Set.range (fixedPointMap (localCoefficientMap f W)) ↔
      algebraicCoordinates W P := by
  let : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  let i := (Algebra.ofId M (AlgebraicClosure M)).restrictScalars K
  let j := localCoefficientMap f W
  let k := localFixedPointsEquiv f W
  let Xv := res (Field.absoluteGaloisGroup.map f : Field.absoluteGaloisGroup M →*
    Field.absoluteGaloisGroup K) W.galoisRepresentation
  change k P ∈ Set.range (fixedPointMap j) ↔ algebraicCoordinates W P
  cases P with
  | zero =>
    refine ⟨fun _ => trivial, fun _ => ⟨0, ?_⟩⟩
    change fixedPointMap j 0 = k 0
    rw [map_zero, map_zero]
  | some x y h =>
    constructor
    · rintro ⟨⟨q, _⟩, hq⟩
      have he := congrArg Subtype.val hq
      change Affine.Point.map (W' := W) e q = Affine.Point.map (W' := W) i (.some x y h) at he
      cases q with
      | zero => cases he
      | some a b hab =>
        rw [Affine.Point.map_some, Affine.Point.map_some] at he
        obtain ⟨hx, hy⟩ := Affine.Point.some.inj he
        change IsAlgebraic K x ∧ IsAlgebraic K y
        refine ⟨(isAlgebraic_algHom_iff i i.injective).mp ?_,
          (isAlgebraic_algHom_iff i i.injective).mp ?_⟩
        · rw [← hx]; exact (Algebra.IsAlgebraic.isAlgebraic a).algHom e
        · rw [← hy]; exact (Algebra.IsAlgebraic.isAlgebraic b).algHom e
    · intro hP
      change IsAlgebraic K x ∧ IsAlgebraic K y at hP
      obtain ⟨a, ha⟩ := exists_preimage_of_isAlgebraic e (i x) (hP.1.algHom i)
      obtain ⟨b, hb⟩ := exists_preimage_of_isAlgebraic e (i y) (hP.2.algHom i)
      have hab : Affine.Nonsingular (W⁄(AlgebraicClosure K)) a b := by
        apply (W.baseChange_nonsingular e.injective a b).mp
        rw [ha, hb]
        exact (W.baseChange_nonsingular i.injective x y).mpr h
      let Q := Affine.Point.some a b hab
      have hQ : j.hom Q = (k (.some x y h)).val := by
        change Affine.Point.map (W' := W) e Q = Affine.Point.map (W' := W) i (.some x y h)
        simp only [Q, Affine.Point.map_some, Affine.Point.some.injEq]
        exact ⟨ha, hb⟩
      have hfix : Q ∈ fixedPoints Xv := by
        intro g
        apply localCoefficientMap_injective f W
        exact (coefficientHom_intertwines j g (show Xv from Q)).trans (by
          change (geometricLocalRep (M := M) W).ρ g (j.hom Q) = j.hom Q
          rw [hQ]
          exact (k (.some x y h)).property g)
      exact ⟨⟨Q, hfix⟩, Subtype.ext hQ⟩

/-- The exact point-approximation statement sufficient for the classical
local comparison, stated in terms of points over the local field. -/
theorem localPointsCoverModTwo_iff (f : K →+* M) (W : Affine K) :
    letI : Algebra K M := f.toAlgebra
    localPointsCoverModTwo f W ↔ ∀ P : Affine.Point (W⁄M),
      ∃ A B : Affine.Point (W⁄M), algebraicCoordinates W A ∧ A + 2 • B = P := by
  let : Algebra K M := f.toAlgebra
  let k := localFixedPointsEquiv f W
  let j := fixedPointMap (localCoefficientMap f W)
  constructor
  · intro h P
    obtain ⟨a, b, hab⟩ := h (k P)
    refine ⟨k.symm (j a), k.symm b,
      (mem_range_fixedPoints_iff_algebraicCoordinates f W _).mp ⟨a, (k.apply_symm_apply _).symm⟩,
      ?_⟩
    change j a + 2 • b = k P at hab
    rw [← map_nsmul, ← map_add, hab, k.symm_apply_apply]
  · intro h P
    obtain ⟨A, B, hA, hEq⟩ := h (k.symm P)
    obtain ⟨a, ha⟩ := (mem_range_fixedPoints_iff_algebraicCoordinates f W A).mpr hA
    refine ⟨a, k B, ?_⟩
    change j a = k A at ha
    change j a + 2 • k B = P
    rw [ha, ← map_nsmul, ← map_add, hEq, k.apply_symm_apply]

/-- Classical local triviality of a bounded dyadic cocycle implies the
registered local test using only approximation modulo doubling. -/
theorem registered_of_classicalLocalCondition_modTwo (f : K →+* M) (W : Affine K)
    [W.IsElliptic] (hcover : localPointsCoverModTwo f W)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation) (n : ℕ)
    (hpow : ∀ g, (2^n : ℕ) • d g = 0) (h : classicalLocalCondition f W d) :
    ∃ b : W.galoisRepresentation, ∀ g : Field.absoluteGaloisGroup M,
      d (Field.absoluteGaloisGroup.map f g) =
        W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f g) b - b := by
  obtain ⟨b, hb⟩ := h
  refine coboundary_of_fixedPointsCoverModTwo (localCoefficientMap f W)
    (localCoefficientMap_injective f W) (geometric_divisible_twoPower W)
    (localCoefficientMap_lifts_two_torsion f W) hcover
    (fun g => d (Field.absoluteGaloisGroup.map f g)) n 0 (fun g => ?_) b hb
  rw [hpow, map_zero, sub_zero]

/-- Classes of dyadic order need only local approximation modulo doubling to
compare the two localization maps. -/
theorem classicalLocalization_eq_zero_iff_modTwo (f : K →+* M) (W : Affine K)
    [W.IsElliptic] (hcover : localPointsCoverModTwo f W)
    (η : continuousCohomology 1 W.galoisRepresentation) (n : ℕ) (hη : (2^n : ℕ) • η = 0) :
    ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (localCoefficientMap f W) 1 η = 0 ↔
      ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (𝟙 _) 1 η = 0 := by
  rw [localization_eq_comparison]
  let φ := Field.absoluteGaloisGroup.map f
  let X := W.galoisRepresentation
  let Xv := res (φ : Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup K) X
  let loc := (ContinuousCohomology.map φ (𝟙 Xv) 1).hom
  change localCohomologyComparison f W (loc η) = 0 ↔ loc η = 0
  constructor
  · intro hzero
    have hkill : (2^n : ℕ) • loc η = 0 := by rw [← map_nsmul, hη, map_zero]
    exact twoPrimaryClass_eq_zero (X := Xv) (localCoefficientMap f W)
      (fun x => (elliptic_orbit_continuous W x).comp φ.continuous)
      (localCoefficientMap_injective f W) (geometric_divisible_twoPower W)
      (localCoefficientMap_lifts_two_torsion f W) hcover (loc η) n hkill hzero
  · intro hzero
    rw [hzero, map_zero]

/-- At each place, the local rational points with algebraic coordinates
represent every coset modulo twice the local point group. -/
def pointsCoverModTwo_at_places (W : Affine K) : Prop :=
  (∀ v : InfinitePlace K, localPointsCoverModTwo (algebraMap K v.Completion) W) ∧
  (∀ p : HeightOneSpectrum (𝓞 K), localPointsCoverModTwo (algebraMap K (p.adicCompletion K)) W)

/-- At the level of primary cocycles, the classical Selmer condition is
equivalent to the registered one under point approximation modulo doubling. -/
theorem mem_primaryCocycles_iff_classical_modTwo (W : Affine K) [W.IsElliptic]
    (hcover : pointsCoverModTwo_at_places W)
    (d : Field.absoluteGaloisGroup K → W.galoisRepresentation) :
    d ∈ primaryCocycles W ↔ classicalPrimaryCondition W d := by
  constructor
  · rintro ⟨hc, ht, hd, hl⟩
    exact ⟨hc, ht, hd,
      fun v => classicalLocalCondition_of_registered _ W d (hl (.inl v)),
      fun p => classicalLocalCondition_of_registered _ W d (hl (.inr p))⟩
  · rintro ⟨hc, ht, hd, hi, hf⟩
    obtain ⟨n, hn⟩ := bounded_primary_values W d hc ht
    refine ⟨hc, ht, hd, ?_⟩
    rintro (v | p)
    · exact registered_of_classicalLocalCondition_modTwo _ W (hcover.1 v) d n hn (hi v)
    · exact registered_of_classicalLocalCondition_modTwo _ W (hcover.2 p) d n hn (hf p)

/-- The same point approximation identifies the classical and registered
two-primary Tate–Shafarevich classes, layer by layer. -/
theorem mem_registeredSha_iff_classical_modTwo (W : Affine K) [W.IsElliptic]
    (hcover : pointsCoverModTwo_at_places W)
    (η : continuousCohomology 1 W.galoisRepresentation) (n : ℕ) (hη : (2^n : ℕ) • η = 0) :
    η ∈ W.tateShafarevich ↔ classicalShaCondition W η := by
  have hi := ContinuousCohomology.mem_tateShafarevich
    (fun v : InfinitePlace K => v.Completion) W.galoisRepresentation 1 η
  have hf := ContinuousCohomology.mem_tateShafarevich
    (fun p : HeightOneSpectrum (𝓞 K) => p.adicCompletion K) W.galoisRepresentation 1 η
  constructor
  · intro h
    exact ⟨fun v => (classicalLocalization_eq_zero_iff_modTwo _ W (hcover.1 v) η n hη).mpr (hi.mp h.1 v),
      fun p => (classicalLocalization_eq_zero_iff_modTwo _ W (hcover.2 p) η n hη).mpr (hf.mp h.2 p)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨hi.mpr fun v => (classicalLocalization_eq_zero_iff_modTwo _ W (hcover.1 v) η n hη).mp (h₁ v),
      hf.mpr fun p => (classicalLocalization_eq_zero_iff_modTwo _ W (hcover.2 p) η n hη).mp (h₂ p)⟩

end BSDLocalDyadicComparison

#print axioms BSDLocalDyadicComparison.coboundary_of_fixedPointsCoverModTwo
#print axioms BSDLocalDyadicComparison.classicalLocalization_eq_zero_iff_modTwo
#print axioms BSDLocalDyadicComparison.localPointsCoverModTwo_iff
#print axioms BSDLocalDyadicComparison.mem_primaryCocycles_iff_classical_modTwo
#print axioms BSDLocalDyadicComparison.mem_registeredSha_iff_classical_modTwo
