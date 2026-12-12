import BSDTwistedSelmerLocalization
import BSDLocalCohomologyFinite

/-! Express the two classical Selmer groups as preimages of local Kummer
conditions at the finitely many places where the conditions can differ. -/

namespace BSDTwistParity

open WeierstrassCurve BSDContinuousCohomology BSDTwoKummer BSDQuadraticTwist
open BSDTwoSelmerLocalization BSDLocalKummerCohomology BSDTwistedSelmerLocalization
open NumberField IsDedekindDomain
open scoped Classical BigOperators Valued Padic

abbrev Place := BSDPlace ℚ

abbrev Completion (v : Place) : Type := match v with
  | .inl i => i.Completion
  | .inr p => p.adicCompletion ℚ

noncomputable instance (v : Place) : Field (Completion v) := by cases v <;> infer_instance

noncomputable def completionMap (v : Place) : ℚ →+* Completion v := by
  cases v with
  | inl i => exact algebraMap ℚ i.Completion
  | inr p => exact algebraMap ℚ (p.adicCompletion ℚ)

local instance (v : Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective

variable (A : Affine ℚ) [A.IsElliptic]

noncomputable abbrev localCurve (v : Place) : Affine (Completion v) := A.map (completionMap v)

/-- This equation over the completion comes from an integral equation whose
reduction is still elliptic. -/
def hasSmoothIntegralModel (p : HeightOneSpectrum (𝓞 ℚ)) (W : Affine (p.adicCompletion ℚ)) : Prop :=
  ∃ W₀ : Affine (p.adicCompletionIntegers ℚ),
    W₀.map (algebraMap (p.adicCompletionIntegers ℚ) (p.adicCompletion ℚ)) = W ∧
      (W₀.map (IsLocalRing.residue (p.adicCompletionIntegers ℚ))).IsElliptic

private theorem hasSmoothIntegralModel_of_valuations (p : HeightOneSpectrum (𝓞 ℚ))
    (W : Affine (p.adicCompletion ℚ))
    (h₁ : Valued.v W.a₁ ≤ 1) (h₂ : Valued.v W.a₂ ≤ 1) (h₃ : Valued.v W.a₃ ≤ 1)
    (h₄ : Valued.v W.a₄ ≤ 1) (h₆ : Valued.v W.a₆ ≤ 1) (hΔ : Valued.v W.Δ = 1) :
    hasSmoothIntegralModel p W := by
  let R := p.adicCompletionIntegers ℚ
  let W₀ : Affine R := ⟨⟨W.a₁, h₁⟩, ⟨W.a₂, h₂⟩, ⟨W.a₃, h₃⟩, ⟨W.a₄, h₄⟩, ⟨W.a₆, h₆⟩⟩
  have heq : WeierstrassCurve.map W₀ (algebraMap R (p.adicCompletion ℚ)) = W := by ext <;> rfl
  have hval : Valued.v (algebraMap R (p.adicCompletion ℚ) W₀.Δ) = 1 := by
    rw [← map_Δ, heq, hΔ]
  refine ⟨W₀, heq, ?_⟩
  rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero, ne_eq, IsLocalRing.residue_eq_zero_iff]
  intro h
  exact (not_lt.mpr hval.ge)
    ((Valuation.mem_maximalIdeal_iff (p.adicCompletion ℚ)
      (Valued.v : Valuation (p.adicCompletion ℚ) (WithZero (Multiplicative ℤ)))).mp h)

private theorem eventually_hasSmoothIntegralModel (W : Affine ℚ) [W.IsElliptic] :
    ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      hasSmoothIntegralModel p (localCurve W (.inr p)) := by
  filter_upwards [eventually_integral_unit_discriminant_and_two W] with p hp
  obtain ⟨h₁, h₂, h₃, h₄, h₆, hΔ, _⟩ := hp
  have hv (x : ℚ) : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) x) = p.valuation ℚ x :=
    p.valuedAdicCompletion_eq_valuation' x
  apply hasSmoothIntegralModel_of_valuations p
  all_goals simp only [localCurve, completionMap, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_Δ, hv]
  all_goals assumption

/-- Away from finitely many finite places, both equations admit smooth
reduction and both `2` and the twist parameter are units. -/
theorem eventually_good_twist_primes {d : ℚ} (hd : d ≠ 0) :
    ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      hasSmoothIntegralModel p (localCurve A (.inr p)) ∧
      hasSmoothIntegralModel p (localCurve (twist A d) (.inr p)) ∧
      p.valuation ℚ (2 : ℚ) = 1 ∧ p.valuation ℚ d = 1 := by
  let := twist_isElliptic A hd
  filter_upwards [eventually_hasSmoothIntegralModel A, eventually_hasSmoothIntegralModel (twist A d),
    eventually_valuation_one (2 : ℚ) two_ne_zero, eventually_valuation_one d hd] with p hA hT h₂ hd'
  exact ⟨hA, hT, h₂, hd'⟩

noncomputable local instance (v : Place) : (localCurve A v).IsElliptic := by
  unfold localCurve
  infer_instance

noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module (ZMod 2) (H1 E) :=
  cohomologyModule E

private theorem finite_cohomology_of_finite_galois {K : Type*} [Field K] [CharZero K]
    [Finite (Field.absoluteGaloisGroup K)] (E : Affine K) : Finite (H1 E) := by
  have : Finite (TwoPoints E) :=
    elliptic_two_torsion_finite (E⁄(AlgebraicClosure K))
  let f (c : cocycles E) (g : Field.absoluteGaloisGroup K) : TwoPoints E :=
    ⟨c.val g, c.property.2.1 g⟩
  have : Finite (cocycles E) := Finite.of_injective f fun c b h =>
    Subtype.ext (funext fun g => congrArg Subtype.val (congrFun h g))
  exact Finite.of_surjective (classOf E) (classOf_surjective E)

omit [A.IsElliptic] in
/-- The two-torsion cohomology at the real completion is finite dimensional. -/
theorem finiteDimensional_cohomology_infinitePlace (i : InfinitePlace ℚ) :
    FiniteDimensional (ZMod 2) (H1 (localCurve A (.inl i))) := by
  let K := i.Completion
  have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
  let : Algebra K ℝ := e.toRingHom.toAlgebra
  let : Algebra K ℂ := (Complex.ofRealHom.comp e.toRingHom).toAlgebra
  let : IsScalarTower K ℝ ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hdim : Module.finrank K ℝ = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr e.bijective
  let : FiniteDimensional K ℝ := Module.finite_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
  let : FiniteDimensional K ℂ := Module.Finite.trans ℝ ℂ
  let : IsAlgClosure K ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite K ℂ⟩
  let j := IsAlgClosure.equiv K (AlgebraicClosure K) ℂ
  let : FiniteDimensional K (AlgebraicClosure K) := Module.Finite.of_injective j.toLinearMap j.injective
  let : Finite (Field.absoluteGaloisGroup K) := inferInstanceAs (Finite (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  let : CharZero K := charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  let : Finite (H1 (localCurve A (.inl i))) := finite_cohomology_of_finite_galois (localCurve A (.inl i))
  exact Module.Finite.of_finite

omit [A.IsElliptic] in
/-- The two-torsion cohomology is finite dimensional at every rational prime. -/
theorem finiteDimensional_cohomology_finitePlace (p : HeightOneSpectrum (𝓞 ℚ)) :
    FiniteDimensional (ZMod 2) (H1 (localCurve A (.inr p))) := by
  let K := Completion (.inr p)
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  let : CharZero K := charZero_of_injective_ringHom (completionMap (.inr p)).injective
  let : Finite (H1 (localCurve A (.inr p))) := by
    apply BSDLocalCohomologyFinite.finite_cohomology
    intro E _ _ _
    let : CharZero E := charZero_of_injective_ringHom (algebraMap K E).injective
    let : Algebra K ℚ_[q.val] := e.toRingHom.toAlgebra
    let : Algebra ℚ_[q.val] E := ((algebraMap K E).comp e.symm.toRingHom).toAlgebra
    let : IsScalarTower K ℚ_[q.val] E := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap K E x = algebraMap K E (e.symm (e x))
      rw [e.symm_apply_apply]
    let : FiniteDimensional ℚ_[q.val] E := Module.Finite.of_restrictScalars_finite K ℚ_[q.val] E
    exact BSDLocalSquareClasses.finite_squareClasses_of_finiteDimensional ℚ_[q.val] E
  exact Module.Finite.of_finite

omit [A.IsElliptic] in
theorem finiteDimensional_cohomology (v : Place) :
    FiniteDimensional (ZMod 2) (H1 (localCurve A v)) := by
  cases v with
  | inl i => exact finiteDimensional_cohomology_infinitePlace A i
  | inr p => exact finiteDimensional_cohomology_finitePlace A p

noncomputable def restriction (v : Place) : H1 A →ₗ[ZMod 2] H1 (localCurve A v) :=
  (localization (completionMap v) A).toZModLinearMap 2

private theorem original_eq_localImage (v : Place) (x : H1 (localCurve A v)) :
    x ∈ originalSubmodule (localCurve A v) ↔ x ∈ localKummerImage (completionMap v) A :=
  (mem_localKummerImage_iff (completionMap v) A x).symm

theorem mem_selmer_iff (x : H1 A) : x ∈ selmerSubgroup A ↔
    ∀ v : Place, restriction A v x ∈ originalSubmodule (localCurve A v) := by
  simp only [selmerSubgroup, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨hi, hp⟩ (v | v)
    · exact (original_eq_localImage A (.inl v) _).mpr (hi v)
    · exact (original_eq_localImage A (.inr v) _).mpr (hp v)
  · intro h
    exact ⟨fun v => (original_eq_localImage A (.inl v) _).mp (h (.inl v)),
      fun v => (original_eq_localImage A (.inr v) _).mp (h (.inr v))⟩

variable {d : ℚ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)

/-- A smooth integral model transports to the usual `p`-adic integers. -/
theorem exists_padic_model (p : HeightOneSpectrum (𝓞 ℚ)) (V : Affine (p.adicCompletion ℚ))
    (hGood : hasSmoothIntegralModel p V) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
    ∃ V₀ : Affine ℤ_[q.val], V.map e.toRingHom = V₀.map (algebraMap ℤ_[q.val] ℚ_[q.val]) ∧
      (V₀.map PadicInt.toZMod).IsElliptic := by
  dsimp only
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let R := p.adicCompletionIntegers ℚ
  let eI := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p
  obtain ⟨V₀, hV₀, he₀⟩ := hGood
  let res := (PadicInt.toZMod : ℤ_[q.val] →+* ZMod q.val).comp eI.toRingHom
  have hsurj : Function.Surjective res := (ZMod.ringHom_surjective PadicInt.toZMod).comp eI.surjective
  refine ⟨V₀.map eI.toRingHom, ?_, ?_⟩
  · rw [← hV₀]
    ext <;> rfl
  · rw [show ((V₀.map eI.toRingHom).map PadicInt.toZMod) = V₀.map res from
      WeierstrassCurve.map_map V₀ eI.toRingHom PadicInt.toZMod]
    rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero, ne_eq, ← RingHom.mem_ker,
      IsLocalRing.ker_eq_maximalIdeal res hsurj, ← IsLocalRing.residue_eq_zero_iff, ← map_Δ]
    let := he₀
    exact (V₀.map (IsLocalRing.residue R)).isUnit_Δ.ne_zero

private theorem exists_padic_unit (p : HeightOneSpectrum (𝓞 ℚ)) (d : ℚ) (hd : p.valuation ℚ d = 1) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv p
    ∃ u : ℤ_[q.val], IsUnit u ∧ e (algebraMap ℚ (p.adicCompletion ℚ) d) = algebraMap ℤ_[q.val] ℚ_[q.val] u := by
  intro q e
  let : Fact q.val.Prime := ⟨q.property⟩
  let eI := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p
  have hval : Valued.v (algebraMap ℚ (p.adicCompletion ℚ) d) = 1 :=
    (p.valuedAdicCompletion_eq_valuation' d).trans hd
  let u₀ : p.adicCompletionIntegers ℚ := ⟨algebraMap ℚ (p.adicCompletion ℚ) d, hval.le⟩
  have hu₀ : IsUnit u₀ := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    exact (not_lt.mpr hval.ge) ((Valuation.mem_maximalIdeal_iff (p.adicCompletion ℚ)
      (Valued.v : Valuation (p.adicCompletion ℚ) (WithZero (Multiplicative ℤ))) (a := u₀)).mp h)
  exact ⟨eI u₀, hu₀.map eI.toRingHom,
    (Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply p u₀).symm⟩

/-- A rational parameter of valuation one is the rational prime times a local unit. -/
theorem exists_padic_uniformizer_unit (p : HeightOneSpectrum (𝓞 ℚ)) (d : ℚ) (hd : d ≠ 0)
    (hv : padicValRat (Rat.HeightOneSpectrum.primesEquiv p).val d = 1) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv p
    ∃ u : ℤ_[q.val]ˣ, e (algebraMap ℚ (p.adicCompletion ℚ) d) =
      algebraMap ℤ_[q.val] ℚ_[q.val] (BSDRamifiedPadic.radicand u) := by
  dsimp only
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let K := ℚ_[q.val]
  let I := ℤ_[q.val]
  let b := BSDPadicHilbertNorm.rationalUnit (p := q.val) (Units.mk0 d hd)
  let u := BSDPadicHilbertNorm.unitPart b
  have hb : (b : K) = (d : K) := rfl
  have hval : (b : K).valuation = 1 := by rw [hb, Padic.valuation_ratCast]; exact hv
  have hu : algebraMap I K u.val = (d : K) * (q.val : K)⁻¹ := by
    change ((u : I) : K) = _
    rw [show u = BSDPadicHilbertNorm.unitPart b from rfl, BSDPadicHilbertNorm.coe_unitPart, hb]
    rw [← hb, hval, hb, zpow_neg_one]
  refine ⟨u, ?_⟩
  calc
    _ = (d : K) := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).commutes d
    _ = _ := by
      change (d : K) = algebraMap I K (BSDRamifiedPadic.radicand u)
      rw [BSDRamifiedPadic.radicand, map_mul, map_natCast, hu]
      have hq : (q.val : K) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
      rw [mul_left_comm, mul_inv_cancel₀ hq, mul_one]

/-- The norm index vanishes at a good odd prime where the twist parameter is a unit. -/
theorem localNormIndex_eq_zero_of_good_prime (p : HeightOneSpectrum (𝓞 ℚ))
    (hq : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p))) (hUnit : p.valuation ℚ d = 1) :
    localNormIndex (completionMap (.inr p)) A hr hs = 0 := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  obtain ⟨V₀, hV₀, hV₀'⟩ := exists_padic_model p (localCurve A (.inr p)) hGood
  obtain ⟨u, hu, hd'⟩ := exists_padic_unit p d hUnit
  let := hV₀'
  exact localNormIndex_eq_zero_of_padic_model (completionMap (.inr p)) A hr hs e V₀ hV₀ hq u hu hd'

private theorem eventually_odd_prime : ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
    (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2 := by
  have hf : {p : HeightOneSpectrum (𝓞 ℚ) | (Rat.HeightOneSpectrum.primesEquiv p).val = 2}.Finite :=
    (Set.finite_singleton (2 : ℕ)).preimage
      (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn
  exact hf.eventually_cofinite_notMem

include hd in
theorem eventually_localNormIndex_eq_zero : ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
    localNormIndex (completionMap (.inr p)) A hr hs = 0 := by
  filter_upwards [eventually_good_twist_primes A hd, eventually_odd_prime] with p h hq
  exact localNormIndex_eq_zero_of_good_prime A hr hs p hq h.1 h.2.2.2

/-- The local twisted condition, viewed as an F₂-subspace of the original
curve's cohomology at the place. -/
noncomputable def twistedCondition (v : Place) : Submodule (ZMod 2) (H1 (localCurve A v)) :=
  AddSubgroup.toZModSubmodule 2 (twistedLocalImage (completionMap v) A hr hs hd)

theorem twistedCondition_eq_of_square (v : Place) (hsquare : ∃ a : Completion v, a^2 = completionMap v d) :
    twistedCondition A hr hs hd v = originalSubmodule (localCurve A v) := by
  ext x
  change x ∈ twistedLocalImage (completionMap v) A hr hs hd ↔ x ∈ originalSubmodule (localCurve A v)
  rw [twistedLocalImage_eq_of_square (completionMap v) A hr hs hd hsquare]
  exact (original_eq_localImage A v x).symm

/-- Outside finitely many rational primes, the two local conditions already agree. -/
theorem eventually_twistedCondition_eq : ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
    letI : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
    twistedCondition A hr hs hd (.inr p) = originalSubmodule (localCurve A (.inr p)) := by
  filter_upwards [eventually_good_twist_primes A hd, eventually_odd_prime] with p h hq
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  obtain ⟨V₀, hV₀, hV₀'⟩ := exists_padic_model p (localCurve A (.inr p)) h.1
  obtain ⟨T₀, hT₀, hT₀'⟩ := exists_padic_model p (localCurve (twist A d) (.inr p)) h.2.1
  obtain ⟨u, hu, hd'⟩ := exists_padic_unit p d h.2.2.2
  let := hV₀'
  let := hT₀'
  let : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
  ext x
  change x ∈ twistedLocalImage (completionMap (.inr p)) A hr hs hd ↔ _
  rw [twistedLocalImage_eq_of_padic_models (completionMap (.inr p)) A hr hs hd e V₀ T₀ hV₀ hT₀ hq u hu hd']
  exact (original_eq_localImage A (.inr p) x).symm

theorem localNormIndex_eq_zero_of_conditions_eq (v : Place)
    (h : twistedCondition A hr hs hd v = originalSubmodule (localCurve A v)) :
    localNormIndex (completionMap v) A hr hs = 0 := by
  apply localNormIndex_eq_zero_of_images_eq (completionMap v) A hr hs hd
  ext x
  change x ∈ twistedCondition A hr hs hd v ↔ _
  rw [h]
  exact original_eq_localImage A v x

set_option maxHeartbeats 800000 in
theorem mem_twistedSelmer_iff (x : H1 A) : x ∈ twistedSelmerSubgroup A hr hs hd ↔
    ∀ v : Place, restriction A v x ∈ twistedCondition A hr hs hd v := by
  simp only [twistedSelmerSubgroup, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  constructor
  · rintro ⟨hi, hp⟩ (v | v)
    · exact hi v
    · exact hp v
  · intro h
    exact ⟨fun v => h (.inl v), fun v => h (.inr v)⟩

variable (S : Finset Place)

/-- The global classes that satisfy the original Kummer conditions away
from the chosen finite set of places. -/
noncomputable def relaxedSelmer : Submodule (ZMod 2) (H1 A) :=
  ⨅ v : {v : Place // v ∉ S}, (originalSubmodule (localCurve A v.val)).comap (restriction A v.val)

theorem mem_relaxedSelmer_iff (x : H1 A) : x ∈ relaxedSelmer A S ↔
    ∀ v : Place, v ∉ S → restriction A v x ∈ originalSubmodule (localCurve A v) := by
  simp only [relaxedSelmer, Submodule.mem_iInf, Submodule.mem_comap, Subtype.forall]

/-- Restrict the relaxed global group to the chosen places. -/
noncomputable def finiteLocalization : relaxedSelmer A S →ₗ[ZMod 2]
    ∀ v : S, H1 (localCurve A v.val) :=
  LinearMap.pi fun v => (restriction A v.val).comp (relaxedSelmer A S).subtype

private theorem finiteLocalization_eval (x : relaxedSelmer A S) (v : S) :
    finiteLocalization A S x v = restriction A v.val x.val := rfl

private theorem selmer_le_relaxed :
    AddSubgroup.toZModSubmodule 2 (selmerSubgroup A) ≤ relaxedSelmer A S := by
  intro x hx
  exact (mem_relaxedSelmer_iff A S x).mpr (fun v _ => (mem_selmer_iff A x).mp hx v)

private theorem twistedSelmer_le_relaxed
    (hout : ∀ v : Place, v ∉ S → twistedCondition A hr hs hd v = originalSubmodule (localCurve A v)) :
    AddSubgroup.toZModSubmodule 2 (twistedSelmerSubgroup A hr hs hd) ≤ relaxedSelmer A S := by
  intro x hx
  refine (mem_relaxedSelmer_iff A S x).mpr (fun v hv => ?_)
  rw [← hout v hv]
  exact (mem_twistedSelmer_iff A hr hs hd x).mp hx v

theorem mem_originalPreimage_iff (x : relaxedSelmer A S) :
    x ∈ (Submodule.pi Set.univ (fun v : S => originalSubmodule (localCurve A v.val))).comap
        (finiteLocalization A S) ↔ x.val ∈ selmerSubgroup A := by
  rw [mem_selmer_iff]
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_const, finiteLocalization_eval]
  constructor
  · intro h v
    by_cases hv : v ∈ S
    · exact h ⟨v, hv⟩
    · exact (mem_relaxedSelmer_iff A S x.val).mp x.property v hv
  · exact fun h v => h v.val

theorem mem_twistedPreimage_iff
    (hout : ∀ v : Place, v ∉ S → twistedCondition A hr hs hd v = originalSubmodule (localCurve A v))
    (x : relaxedSelmer A S) :
    x ∈ (Submodule.pi Set.univ (fun v : S => twistedCondition A hr hs hd v.val)).comap
        (finiteLocalization A S) ↔ x.val ∈ twistedSelmerSubgroup A hr hs hd := by
  rw [mem_twistedSelmer_iff]
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_const, finiteLocalization_eval]
  constructor
  · intro h v
    by_cases hv : v ∈ S
    · exact h ⟨v, hv⟩
    · rw [hout v hv]
      exact (mem_relaxedSelmer_iff A S x.val).mp x.property v hv
  · exact fun h v => h v.val

private theorem finite_relaxedSelmer [∀ v : S, FiniteDimensional (ZMod 2) (H1 (localCurve A v.val))] :
    Finite (relaxedSelmer A S) := by
  let I := selmerSubgroup A
  have : Finite (BSDDyadicSelmerLimit.Stage A 1) := finite_registered_dyadic_selmer A 1
  have : Finite I := Finite.of_equiv _
    ((BSDDyadicSelmerLimit.stageEquivGroup A 1).trans (stageEquivSelmerSubgroup A).toEquiv)
  let (v : S) : Finite (H1 (localCurve A v.val)) := Module.finite_of_finite (ZMod 2)
  let m := (finiteLocalization A S).toAddMonoidHom
  apply (AddMonoidHom.finite_iff_finite_ker_range m).mpr
  refine ⟨?_, inferInstance⟩
  let i : m.ker → I := fun x => ⟨x.val.val, by
    apply (mem_originalPreimage_iff A S x.val).mp
    change m x.val ∈ Submodule.pi Set.univ (fun v : S => originalSubmodule (localCurve A v.val))
    rw [show m x.val = 0 from x.property]
    exact Submodule.zero_mem _⟩
  exact Finite.of_injective i (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : I => z.val) h)))

private theorem finrank_preimage {T : Submodule (ZMod 2) (H1 A)} (hle : T ≤ relaxedSelmer A S)
    (P : Submodule (ZMod 2) (relaxedSelmer A S)) (hP : ∀ x, x ∈ P ↔ x.val ∈ T) :
    Module.finrank (ZMod 2) P = Module.finrank (ZMod 2) T := by
  let m := (((relaxedSelmer A S).subtype).comp P.subtype).codRestrict T
    (fun x => (hP x.val).mp x.property)
  have hinj : Function.Injective m := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) h))
  have hsurj : Function.Surjective m := fun x =>
    ⟨⟨⟨x.val, hle x.property⟩, (hP ⟨x.val, hle x.property⟩).mpr x.property⟩, rfl⟩
  exact (LinearEquiv.ofBijective m ⟨hinj, hsurj⟩).finrank_eq

private theorem finrank_twistedSelmer_eq :
    Module.finrank (ZMod 2) (AddSubgroup.toZModSubmodule 2 (twistedSelmerSubgroup A hr hs hd)) =
      BSDClassicalFiniteSelmer.classicalTwoDimension (twist A d) := by
  let : (twist A d).IsElliptic := twist_isElliptic A hd
  let T := AddSubgroup.toZModSubmodule 2 (selmerSubgroup (twist A d))
  let U := AddSubgroup.toZModSubmodule 2 (twistedSelmerSubgroup A hr hs hd)
  let j : T ≃+ U := selmerEquivTwistedSelmerSubgroup A hr hs hd
  let i := LinearEquiv.ofBijective (j.toAddMonoidHom.toZModLinearMap 2) j.bijective
  exact i.symm.finrank_eq.trans (finrank_selmerSubgroup_eq (twist A d))

theorem relaxed_finite : Finite (relaxedSelmer A S) := by
  let (v : S) : FiniteDimensional (ZMod 2) (H1 (localCurve A v.val)) :=
    finiteDimensional_cohomology A v.val
  exact finite_relaxedSelmer A S

noncomputable abbrev originalPreimage :=
  (Submodule.pi Set.univ (fun v : S => originalSubmodule (localCurve A v.val))).comap
    (finiteLocalization A S)

noncomputable abbrev twistedPreimage :=
  (Submodule.pi Set.univ (fun v : S => twistedCondition A hr hs hd v.val)).comap
    (finiteLocalization A S)

theorem originalPreimage_dimension :
    Module.finrank (ZMod 2) (originalPreimage A S) = BSDClassicalFiniteSelmer.classicalTwoDimension A :=
  (finrank_preimage A S (selmer_le_relaxed A S) _ (mem_originalPreimage_iff A S)).trans
    (finrank_selmerSubgroup_eq A)

theorem twistedPreimage_dimension
    (hout : ∀ v : Place, v ∉ S → twistedCondition A hr hs hd v = originalSubmodule (localCurve A v)) :
    Module.finrank (ZMod 2) (twistedPreimage A hr hs hd S) =
      BSDClassicalFiniteSelmer.classicalTwoDimension (twist A d) :=
  (finrank_preimage A S (twistedSelmer_le_relaxed A hr hs hd S hout) _
    (mem_twistedPreimage_iff A hr hs hd S hout)).trans (finrank_twistedSelmer_eq A hr hs hd)

/-- The global parity comparison for a curve and its twist follows from
the local quadratic spaces and the Lagrangian property of the localization image. -/
theorem parity_difference
    (hout : ∀ v : Place, v ∉ S → twistedCondition A hr hs hd v = originalSubmodule (localCurve A v))
    (q : ∀ v : S, QuadraticForm (ZMod 2) (H1 (localCurve A v.val)))
    (hnd : ∀ v, (BSDMetabolicParity.polarForm (q v)).Nondegenerate)
    (hX : ∀ v : S, BSDMetabolicParity.Lagrangian (q v) (originalSubmodule (localCurve A v.val)))
    (hY : ∀ v : S, BSDMetabolicParity.Lagrangian (q v) (twistedCondition A hr hs hd v.val))
    (hglob : BSDMetabolicParity.Lagrangian (QuadraticMap.pi q) (finiteLocalization A S).range) :
    (BSDClassicalFiniteSelmer.classicalTwoDimension A +
      BSDClassicalFiniteSelmer.classicalTwoDimension (twist A d)) % 2 =
      (∑ v : S, localNormIndex (completionMap v.val) A hr hs) % 2 := by
  let (v : S) : FiniteDimensional (ZMod 2) (H1 (localCurve A v.val)) :=
    finiteDimensional_cohomology A v.val
  let := finite_relaxedSelmer A S
  have h := BSDMetabolicParity.localization_parity q (finiteLocalization A S) hnd
    (fun v : S => originalSubmodule (localCurve A v.val))
    (fun v : S => twistedCondition A hr hs hd v.val) hX hY hglob
  rw [finrank_preimage A S (selmer_le_relaxed A S) _ (mem_originalPreimage_iff A S),
    finrank_preimage A S (twistedSelmer_le_relaxed A hr hs hd S hout) _
      (mem_twistedPreimage_iff A hr hs hd S hout),
    finrank_selmerSubgroup_eq, finrank_twistedSelmer_eq] at h
  refine h.trans (congrArg (fun n : ℕ => n % 2) (Finset.sum_congr rfl (fun v _ => ?_)))
  exact (localNormIndex_eq_codimension (completionMap v.val) A hr hs hd).symm

/-- The finite-level twist comparison gives the same parity change in
the classical two-primary Selmer coranks when the reduced Sha terms are even. -/
theorem corank_parity_difference
    (hout : ∀ v : Place, v ∉ S → twistedCondition A hr hs hd v = originalSubmodule (localCurve A v))
    (q : ∀ v : S, QuadraticForm (ZMod 2) (H1 (localCurve A v.val)))
    (hnd : ∀ v, (BSDMetabolicParity.polarForm (q v)).Nondegenerate)
    (hX : ∀ v : S, BSDMetabolicParity.Lagrangian (q v) (originalSubmodule (localCurve A v.val)))
    (hY : ∀ v : S, BSDMetabolicParity.Lagrangian (q v) (twistedCondition A hr hs hd v.val))
    (hglob : BSDMetabolicParity.Lagrangian (QuadraticMap.pi q) (finiteLocalization A S).range)
    (hSha : Even (BSDPrimarySelmerExponent.reducedShaTwoLog A)) :
    letI : (twist A d).IsElliptic := twist_isElliptic A hd
    Even (BSDPrimarySelmerExponent.reducedShaTwoLog (twist A d)) →
    (BSDPrimarySelmerExponent.classicalSelmerCorank A +
      BSDPrimarySelmerExponent.classicalSelmerCorank (twist A d)) % 2 =
      (∑ v : S, localNormIndex (completionMap v.val) A hr hs) % 2 := by
  let : (twist A d).IsElliptic := twist_isElliptic A hd
  intro hTwistSha
  have h := parity_difference A hr hs hd S hout q hnd hX hY hglob
  have hTorsion : BSDPrimarySelmerExponent.rationalTwoLog A =
      BSDPrimarySelmerExponent.rationalTwoLog (twist A d) := by
    let torsionLog (e : DecidableEq ℚ) (E : Affine ℚ) [E.IsElliptic] : ℕ :=
      letI : DecidableEq ℚ := e
      Nat.log 2 (Nat.card (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).ker)
    have hc : torsionLog (Classical.decEq ℚ) A = torsionLog (Classical.decEq ℚ) (twist A d) :=
      congrArg (Nat.log 2) (Nat.card_congr (rationalTwoTorsionEquiv A hd).toEquiv)
    have he : Classical.decEq ℚ = (inferInstance : DecidableEq ℚ) := Subsingleton.elim _ _
    change torsionLog (inferInstance : DecidableEq ℚ) A = torsionLog inferInstance (twist A d)
    exact Eq.mp (congrArg (fun e => torsionLog e A = torsionLog e (twist A d)) he) hc
  obtain ⟨k, hk⟩ := hSha
  obtain ⟨j, hj⟩ := hTwistSha
  simp only [BSDClassicalFiniteSelmer.classicalTwoDimension_eq_log,
    ← BSDClassicalFiniteSelmer.selmerCard_eq_classical,
    BSDPrimarySelmerExponent.finiteSelmerLog_eq_corank_add_corrections, ← hTorsion, hk, hj] at h
  omega

end BSDTwistParity

#print axioms BSDTwistParity.mem_originalPreimage_iff
#print axioms BSDTwistParity.twistedCondition_eq_of_square
#print axioms BSDTwistParity.mem_twistedPreimage_iff
#print axioms BSDTwistParity.parity_difference
#print axioms BSDTwistParity.corank_parity_difference
#print axioms BSDTwistParity.eventually_good_twist_primes
#print axioms BSDTwistParity.eventually_localNormIndex_eq_zero
#print axioms BSDTwistParity.exists_padic_uniformizer_unit
#print axioms BSDTwistParity.eventually_twistedCondition_eq
#print axioms BSDTwistParity.finiteDimensional_cohomology_infinitePlace
#print axioms BSDTwistParity.finiteDimensional_cohomology
