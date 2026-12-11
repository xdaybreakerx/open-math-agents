import BSDLocalKummerCohomology
import BSDTwoSelmerLocalization

/-! The quadratic-twist identification on two-torsion cohomology commutes
with restriction to a completion. -/

namespace BSDTwistedSelmerLocalization

open WeierstrassCurve CategoryTheory TopRep BSDSplitCubic BSDTwoKummer
open BSDQuadraticTwist BSDLocalKummerCohomology BSDTwoSelmerLocalization
open NumberField IsDedekindDomain
open scoped Classical

universe u

variable {K M : Type u} [Field K] [NumberField K] [Field M]
variable (f : K →+* M) (W : Affine K) [W.IsElliptic]

private noncomputable def mappedRoot (r : AlgebraicClosure K) : AlgebraicClosure M :=
  letI : Algebra K M := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) r

omit [NumberField K] in
private theorem mappedRoot_ne {r : AlgebraicClosure K} (hr : r ≠ 0) :
    mappedRoot f r ≠ 0 := by
  let : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  exact fun h => hr (e.injective (h.trans e.map_zero.symm))

omit [NumberField K] in
private theorem mappedRoot_sq {d : K} {r : AlgebraicClosure K}
    (hs : r^2 = algebraMap K (AlgebraicClosure K) d) :
    (mappedRoot f r)^2 = algebraMap M (AlgebraicClosure M) (f d) := by
  let : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  change (e r)^2 = algebraMap M (AlgebraicClosure M) (algebraMap K M d)
  rw [← map_pow, hs, e.commutes, ← IsScalarTower.algebraMap_apply]

omit [NumberField K] [W.IsElliptic] in
private theorem twistModel (d : K) : twist (W.map f) (f d) = (twist W d).map f := by
  let : Algebra K M := f.toAlgebra
  exact (twist_baseChange (L := M) W d).symm

private noncomputable def modelCohomologyEquiv {V V' : Affine M} (h : V = V') : H1 V ≃+ H1 V' :=
  h ▸ AddEquiv.refl (H1 V)

private theorem modelCohomologyEquiv_class {V V' : Affine M} (h : V = V') (c : cocycles V) :
    modelCohomologyEquiv h (classOf V c) = classOf V' (h ▸ c) := by
  subst V'
  rfl

private theorem modelCocycle_eval {V V' : Affine M} (h : V = V') (c : cocycles V)
    (g : Field.absoluteGaloisGroup M) :
    ((h ▸ c : cocycles V')).val g =
      pointModelCongr (congrArg (fun T : Affine M => T⁄(AlgebraicClosure M)) h) (c.val g) := by
  subst V'
  rfl

variable [CharZero M]
variable {d : K} {r : AlgebraicClosure K} (hr : r ≠ 0)
variable (hs : r^2 = algebraMap K (AlgebraicClosure K) d)

private theorem pointLocalization_twist_symm (P : (twist W d).galoisRepresentation) :
    letI : (W.map f).IsElliptic := inferInstance
    pointLocalization f W ((pointEquivTwist W hr hs).symm P) =
      (pointEquivTwist (W.map f) (mappedRoot_ne f hr) (mappedRoot_sq f hs)).symm
        (pointModelCongr (congrArg (fun T : Affine M => T⁄(AlgebraicClosure M)) (twistModel f W d).symm)
          (pointLocalization f (twist W d) P)) := by
  let : Algebra K M := f.toAlgebra
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  let e₀ := pointEquivTwist W hr hs
  let e₁ := pointEquivTwist V (mappedRoot_ne f hr) (mappedRoot_sq f hs)
  let j := pointModelCongr (congrArg (fun T : Affine M => T⁄(AlgebraicClosure M)) (twistModel f W d))
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  apply e₁.injective
  change e₁ (pointLocalization f W (e₀.symm P)) =
    e₁ (e₁.symm (pointModelCongr _ (pointLocalization f (twist W d) P)))
  rw [e₁.apply_symm_apply]
  apply j.injective
  have h : j (e₁ (pointLocalization f W (e₀.symm P))) =
      pointLocalization f (twist W d) (e₀ (e₀.symm P)) :=
    pointEquivTwist_baseChange W e hr hs (mappedRoot_ne f hr) (mappedRoot_sq f hs) (e₀.symm P)
  have hcancel := congrArg (fun Q : Affine.Point ((twist W d)⁄(AlgebraicClosure K)) =>
    pointLocalization f (twist W d) Q) (e₀.apply_symm_apply P)
  exact h.trans (hcancel.trans (pointModelCongr_symm_apply
    (congrArg (fun T : Affine M => T⁄(AlgebraicClosure M)) (twistModel f W d).symm) _).symm)

/-- Comparing with the original curve before or after local restriction gives
the same two-torsion cohomology class. -/
theorem localization_twistComparison (x : H1 (twist W d)) :
    letI : (W.map f).IsElliptic := inferInstance
    localization f W (twistComparison W hr hs x) =
      twistComparison (W.map f) (mappedRoot_ne f hr) (mappedRoot_sq f hs)
        (modelCohomologyEquiv (twistModel f W d).symm (localization f (twist W d) x)) := by
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  obtain ⟨c, rfl⟩ := classOf_surjective (twist W d) x
  rw [twistComparison_class_eval, localization_class_eval, localization_class_eval,
    modelCohomologyEquiv_class, twistComparison_class_eval]
  apply congrArg (classOf V)
  apply Subtype.ext
  funext g
  rw [localizedCocycle_eval, twistCocycle_eval, twistCocycle_eval, modelCocycle_eval, localizedCocycle_eval]
  exact pointLocalization_twist_symm f W hr hs _

private theorem modelCohomologyEquiv_mem_kummer_iff {V V' : Affine M}
    [V.IsElliptic] [V'.IsElliptic] (h : V = V') (y : H1 V) :
    (∃ P : V'.Point, pointKummer V' P = modelCohomologyEquiv h y) ↔
      ∃ P : V.Point, pointKummer V P = y := by
  subst V'
  rfl

/-- The local Kummer condition for a twist, in the cohomology of the
original curve. -/
noncomputable def twistedLocalImage (hd : d ≠ 0) : AddSubgroup (H1 (W.map f)) := by
  letI : CharZero M := charZero_of_injective_ringHom f.injective
  letI : (W.map f).IsElliptic := inferInstance
  exact twistImage (W.map f) (mappedRoot_ne f hr) (mappedRoot_sq f hs)
    (fun h => hd (f.injective (h.trans f.map_zero.symm)))

omit [CharZero M] in
theorem twistedLocalImage_eq_of_square (hd : d ≠ 0) (hsquare : ∃ a : M, a^2 = f d) :
    twistedLocalImage f W hr hs hd = localKummerImage f W := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  have hd' : f d ≠ 0 := fun h => hd (f.injective (h.trans f.map_zero.symm))
  ext x
  change x ∈ twistImage V (mappedRoot_ne f hr) (mappedRoot_sq f hs) hd' ↔ _
  rw [twistImage_eq_of_square V _ _ hd' hsquare]
  exact (mem_localKummerImage_iff f W x).symm

open scoped Padic in
omit [CharZero M] in
theorem twistedLocalImage_eq_of_padic_models (hd : d ≠ 0) {p : ℕ} [Fact p.Prime] (e : M ≃+* ℚ_[p])
    (V₀ T₀ : Affine ℤ_[p]) (hV : (W.map f).map e.toRingHom = V₀.map (algebraMap ℤ_[p] ℚ_[p]))
    (hT : ((twist W d).map f).map e.toRingHom = T₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(V₀.map PadicInt.toZMod).IsElliptic] [(T₀.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2)
    (u : ℤ_[p]) (hu : IsUnit u) (he : e (f d) = algebraMap ℤ_[p] ℚ_[p] u) :
    twistedLocalImage f W hr hs hd = localKummerImage f W := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  have hd' : f d ≠ 0 := fun h => hd (f.injective (h.trans f.map_zero.symm))
  have hT' : (twist V (f d)).map e.toRingHom = T₀.map (algebraMap ℤ_[p] ℚ_[p]) := by
    rw [twistModel f W d, hT]
  have h := twistImage_eq_of_overlaps_top V (mappedRoot_ne f hr) (mappedRoot_sq f hs) hd'
    (BSDLocalKummerNorm.localOverlap_eq_top_of_padic_model e V V₀ hV hp (mappedRoot_sq f hs) u hu he)
    (BSDLocalKummerNorm.localOverlap_eq_top_of_padic_model e (twist V (f d)) T₀ hT' hp
      (mappedRoot_sq f hs) u hu he)
  ext x
  change x ∈ twistImage V (mappedRoot_ne f hr) (mappedRoot_sq f hs) hd' ↔ _
  rw [h]
  exact (mem_localKummerImage_iff f W x).symm

noncomputable local instance {L : Type*} [Field L] (V : Affine L) : Module (ZMod 2) (H1 V) :=
  cohomologyModule V

/-- The dimension of the local norm quotient for the given twist. -/
noncomputable def localNormIndex : ℕ := by
  letI : CharZero M := charZero_of_injective_ringHom f.injective
  letI : (W.map f).IsElliptic := inferInstance
  exact localDifference (W.map f) (mappedRoot_ne f hr) (mappedRoot_sq f hs)

omit [CharZero M] in
/-- Rescaling a twist by a square preserves its local norm index. -/
theorem localNormIndex_eq_of_square_mul {t : K} (ht : t ≠ 0) {s : AlgebraicClosure K} (hr' : s ≠ 0)
    (hs' : s^2 = algebraMap K (AlgebraicClosure K) (t^2*d))
    (hscale : s = algebraMap K (AlgebraicClosure K) t*r) :
    localNormIndex f W hr hs = localNormIndex f W hr' hs' := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let : Algebra K M := f.toAlgebra
  have hscale' : mappedRoot f s = algebraMap M (AlgebraicClosure M) (f t)*mappedRoot f r := by
    let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
    change e s = _
    rw [hscale, map_mul, e.commutes, IsScalarTower.algebraMap_apply K M (AlgebraicClosure M)]
    rfl
  have hsM : (mappedRoot f s)^2 = algebraMap M (AlgebraicClosure M) ((f t)^2*f d) := by
    rw [← map_pow, ← map_mul]
    exact mappedRoot_sq f hs'
  apply localDifference_eq_of_overlap_eq (W.map f) (mappedRoot_ne f hr) (mappedRoot_sq f hs)
    (mappedRoot_ne f hr') (mappedRoot_sq f hs')
  have he := BSDLocalKummerNorm.localOverlap_eq_of_square_mul (W.map f)
    ((map_ne_zero f).mpr ht) (mappedRoot_ne f hr) (mappedRoot_sq f hs) hsM hscale'
  have hparam {a b : M} (h : a = b) (ha : (mappedRoot f s)^2 = algebraMap M (AlgebraicClosure M) a)
      (hb : (mappedRoot f s)^2 = algebraMap M (AlgebraicClosure M) b) :
      BSDLocalKummerNorm.localOverlap (W.map f) ha = BSDLocalKummerNorm.localOverlap (W.map f) hb := by
    subst b
    rfl
  exact he.trans (hparam (by rw [map_mul, map_pow]) hsM (mappedRoot_sq f hs'))

open scoped Padic in
omit [CharZero M] in
theorem localNormIndex_eq_zero_of_padic_model {p : ℕ} [Fact p.Prime] (e : M ≃+* ℚ_[p])
    (V₀ : Affine ℤ_[p]) (hV : (W.map f).map e.toRingHom = V₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(V₀.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2)
    (u : ℤ_[p]) (hu : IsUnit u) (hd : e (f d) = algebraMap ℤ_[p] ℚ_[p] u) : localNormIndex f W hr hs = 0 := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  exact localDifference_eq_zero_of_overlap_top V (mappedRoot_ne f hr) (mappedRoot_sq f hs)
    (BSDLocalKummerNorm.localOverlap_eq_top_of_padic_model e V V₀ hV hp (mappedRoot_sq f hs) u hu hd)

open scoped Padic in
omit [CharZero M] in
/-- The norm index at a good odd prime of ramification counts two-torsion on the special fibre. -/
theorem localNormIndex_eq_log_card_residueTwoTorsion_of_padic_model {p : ℕ} [Fact p.Prime]
    (e : M ≃+* ℚ_[p]) (V₀ : Affine ℤ_[p])
    (hV : (W.map f).map e.toRingHom = V₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(V₀.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    (hd : e (f d) = algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u)) :
    localNormIndex f W hr hs =
      Nat.log 2 (Nat.card {P : (V₀.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0}) := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  exact localDifference_eq_log_card_residueTwoTorsion_of_model e (W.map f) V₀ hV hp u
    (mappedRoot_ne f hr) (mappedRoot_sq f hs) hd

omit [CharZero M] in
/-- Equality of the original and twisted conditions forces local norm index zero. -/
theorem localNormIndex_eq_zero_of_images_eq (hd : d ≠ 0)
    (h : twistedLocalImage f W hr hs hd = localKummerImage f W) : localNormIndex f W hr hs = 0 := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  have hd' : f d ≠ 0 := fun he => hd (f.injective (he.trans f.map_zero.symm))
  have hK : localKummerImage f W = (pointKummer V).range := by
    ext x
    exact mem_localKummerImage_iff f W x
  exact localDifference_eq_zero_of_images_eq V (mappedRoot_ne f hr) (mappedRoot_sq f hs) hd' (h.trans hK)

omit [CharZero M] in
theorem localNormIndex_eq_codimension (hd : d ≠ 0)
    [FiniteDimensional (ZMod 2) (H1 (W.map f))] :
    letI : CharZero M := charZero_of_injective_ringHom f.injective
    letI : (W.map f).IsElliptic := inferInstance
    localNormIndex f W hr hs = Module.finrank (ZMod 2) (originalSubmodule (W.map f)) -
      Module.finrank (ZMod 2) (originalSubmodule (W.map f) ⊓
        AddSubgroup.toZModSubmodule 2 (twistedLocalImage f W hr hs hd) :
        Submodule (ZMod 2) (H1 (W.map f))) := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let : (W.map f).IsElliptic := inferInstance
  exact localDifference_eq_codimension (W.map f) (mappedRoot_ne f hr) (mappedRoot_sq f hs)
    (fun h => hd (f.injective (h.trans f.map_zero.symm)))

omit [CharZero M] in
theorem localization_twistComparison_mem_iff (hd : d ≠ 0) (x : H1 (twist W d)) :
    letI : (twist W d).IsElliptic := twist_isElliptic W hd
    localization f W (twistComparison W hr hs x) ∈ twistedLocalImage f W hr hs hd ↔
      localization f (twist W d) x ∈ localKummerImage f (twist W d) := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  let : (twist W d).IsElliptic := twist_isElliptic W hd
  let V : Affine M := W.map f
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  have hd' : f d ≠ 0 := fun h => hd (f.injective (h.trans f.map_zero.symm))
  let : (twist V (f d)).IsElliptic := twist_isElliptic V hd'
  let : ((twist W d).map f).IsElliptic := inferInstance
  let ψ := twistComparison V (mappedRoot_ne f hr) (mappedRoot_sq f hs)
  let y := localization f (twist W d) x
  let e := modelCohomologyEquiv (twistModel f W d).symm
  have hloc : localization f W (twistComparison W hr hs x) = ψ (e y) :=
    localization_twistComparison f W hr hs x
  rw [hloc, mem_localKummerImage_iff]
  change (∃ P : Affine.Point (twist V (f d)), ψ (pointKummer (twist V (f d)) P) = ψ (e y)) ↔
    ∃ P : Affine.Point ((twist W d).map f), pointKummer ((twist W d).map f) P = y
  have hinj := (twistComparison_bijective V (mappedRoot_ne f hr) (mappedRoot_sq f hs)).1
  have he := modelCohomologyEquiv_mem_kummer_iff (twistModel f W d).symm y
  constructor
  · rintro ⟨P, hP⟩
    exact he.mp ⟨P, hinj hP⟩
  · intro h
    obtain ⟨P, hP⟩ := he.mpr h
    exact ⟨P, congrArg (fun z => ψ z) hP⟩

section Rational

variable (A : Affine ℚ) [A.IsElliptic] {a : ℚ} {s : AlgebraicClosure ℚ}
variable (hs₀ : s ≠ 0) (hs₂ : s^2 = algebraMap ℚ (AlgebraicClosure ℚ) a) (ha : a ≠ 0)

/-- The Selmer subgroup obtained by imposing all the twisted Kummer
conditions in the original curve's two-torsion cohomology. -/
noncomputable def twistedSelmerSubgroup : AddSubgroup (H1 A) :=
  (⨅ v : InfinitePlace ℚ, (twistedLocalImage (algebraMap ℚ v.Completion) A hs₀ hs₂ ha).comap
    (localization (algebraMap ℚ v.Completion) A)) ⊓
  (⨅ p : HeightOneSpectrum (𝓞 ℚ),
    (twistedLocalImage (algebraMap ℚ (p.adicCompletion ℚ)) A hs₀ hs₂ ha).comap
      (localization (algebraMap ℚ (p.adicCompletion ℚ)) A))

omit [CharZero M] in
theorem twistComparison_mem_twistedSelmerSubgroup_iff (x : H1 (twist A a)) :
    letI : (twist A a).IsElliptic := twist_isElliptic A ha
    twistComparison A hs₀ hs₂ x ∈ twistedSelmerSubgroup A hs₀ hs₂ ha ↔
      x ∈ selmerSubgroup (twist A a) := by
  simp only [twistedSelmerSubgroup, selmerSubgroup, AddSubgroup.mem_inf, AddSubgroup.mem_iInf,
    AddSubgroup.mem_comap]
  exact and_congr
    (forall_congr' fun v : InfinitePlace ℚ =>
      localization_twistComparison_mem_iff (algebraMap ℚ v.Completion) A hs₀ hs₂ ha x)
    (forall_congr' fun p : HeightOneSpectrum (𝓞 ℚ) =>
      localization_twistComparison_mem_iff (algebraMap ℚ (p.adicCompletion ℚ)) A hs₀ hs₂ ha x)

/-- The subgroup defined by the twisted local conditions is the usual
two-Selmer group of the quadratic twist. -/
noncomputable def selmerEquivTwistedSelmerSubgroup :
    letI : (twist A a).IsElliptic := twist_isElliptic A ha
    selmerSubgroup (twist A a) ≃+ twistedSelmerSubgroup A hs₀ hs₂ ha := by
  letI : (twist A a).IsElliptic := twist_isElliptic A ha
  let ψ := twistComparison A hs₀ hs₂
  have hψ := twistComparison_bijective A hs₀ hs₂
  let j := (ψ.comp (selmerSubgroup (twist A a)).subtype).codRestrict
    (twistedSelmerSubgroup A hs₀ hs₂ ha) (fun x =>
      (twistComparison_mem_twistedSelmerSubgroup_iff A hs₀ hs₂ ha x.val).mpr x.property)
  refine AddEquiv.ofBijective j ⟨(hψ.1.comp Subtype.val_injective).codRestrict _, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := hψ.2 x.val
  have h : ψ y ∈ twistedSelmerSubgroup A hs₀ hs₂ ha := hy.symm ▸ x.property
  exact ⟨⟨y, (twistComparison_mem_twistedSelmerSubgroup_iff A hs₀ hs₂ ha y).mp h⟩, Subtype.ext hy⟩

end Rational

end BSDTwistedSelmerLocalization

#print axioms BSDTwistedSelmerLocalization.localization_twistComparison
#print axioms BSDTwistedSelmerLocalization.localization_twistComparison_mem_iff
#print axioms BSDTwistedSelmerLocalization.twistedLocalImage_eq_of_square
#print axioms BSDTwistedSelmerLocalization.twistedLocalImage_eq_of_padic_models
#print axioms BSDTwistedSelmerLocalization.localNormIndex_eq_codimension
#print axioms BSDTwistedSelmerLocalization.localNormIndex_eq_log_card_residueTwoTorsion_of_padic_model
#print axioms BSDTwistedSelmerLocalization.localNormIndex_eq_of_square_mul
#print axioms BSDTwistedSelmerLocalization.selmerEquivTwistedSelmerSubgroup

namespace BSDTwistedSelmerLocalization
open WeierstrassCurve BSDTwoKummer BSDLocalKummerCohomology BSDLocalKummerNorm
open scoped Padic
universe w
variable {K M : Type w} [Field K] [NumberField K] [Field M]
variable (f : K →+* M) (W : Affine K) [W.IsElliptic]
variable {d : K} {r : AlgebraicClosure K} (hr : r ≠ 0)
  (hs : r^2 = algebraMap K (AlgebraicClosure K) d) (hd : d ≠ 0)

/-- The ramified and unramified local conditions intersect trivially at a good odd prime. -/
theorem disjoint_ramified {p : ℕ} [Fact p.Prime]
    (e : M ≃+* ℚ_[p]) (V₀ : Affine ℤ_[p])
    (hV : (W.map f).map e.toRingHom = V₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(V₀.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    (hu : e (f d) = algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u)) :
    letI : CharZero M := charZero_of_injective_ringHom f.injective
    ∀ P : (W.map f).Point, pointKummer (W.map f) P ∈ twistedLocalImage f W hr hs hd →
      pointKummer (W.map f) P = 0 := by
  let : CharZero M := charZero_of_injective_ringHom f.injective
  intro P hP
  have hne : f d ≠ 0 := (map_ne_zero f).mpr hd
  have hm := (pointKummer_mem_twistImage_iff (W.map f) (mappedRoot_ne f hr)
    (mappedRoot_sq f hs) hne P).mp hP
  rw [localOverlap_eq_doubles_of_ramified_model e _ V₀ hV hp u _ hu, ← pointKummer_ker] at hm
  exact hm

end BSDTwistedSelmerLocalization
#print axioms BSDTwistedSelmerLocalization.disjoint_ramified
