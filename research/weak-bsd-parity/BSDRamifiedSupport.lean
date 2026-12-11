import BSDSquarefreeComparison

/-! Restrict the local comparison to primes dividing the twist parameter. -/
namespace BSDRamifiedSupport
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison
open scoped Classical Padic

local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module (ZMod 2) (H1 E) :=
  cohomologyModule E

private theorem mapTwist {K M : Type*} [Field K] [Field M] [CharZero K] [CharZero M]
    (f : K →+* M) (W : Affine K) (d : K) : (twist W d).map f = twist (W.map f) (f d) := by
  let : Algebra K M := f.toAlgebra
  exact twist_baseChange (L := M) W d

variable (A : Affine ℚ) [A.IsElliptic] {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)

theorem unit_condition (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p)))
    (hunit : ¬ (Rat.HeightOneSpectrum.primesEquiv p).val ∣ d) :
    letI : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
    twistedCondition A hr hs hd (.inr p) = originalSubmodule (localCurve A (.inr p)) := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let e₀ := Rat.HeightOneSpectrum.adicCompletion.padicEquiv p
  let e := e₀.toAlgEquiv.toRingEquiv
  let f := completionMap (.inr p)
  let : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
  obtain ⟨V, hV, hE⟩ := exists_padic_model p (localCurve A (.inr p)) hGood
  let := hE
  have hu : IsUnit (d : ℤ_[q.val]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    change PadicInt.toZMod (d : ℤ_[q.val]) ≠ 0
    rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hunit
  have he : e (f (d : ℚ)) = algebraMap ℤ_[q.val] ℚ_[q.val] (d : ℤ_[q.val]) := by
    simp only [map_natCast]
  obtain ⟨T, hT, hET⟩ := BSDTwistLocalFactor.smooth_unit_model hp V d hu
  let := hET
  have hT' : ((twist A (d : ℚ)).map f).map e.toRingHom = T.map (algebraMap ℤ_[q.val] ℚ_[q.val]) := by
    rw [mapTwist, mapTwist]
    exact (congrArg₂ twist hV he).trans hT
  ext x
  change x ∈ twistedLocalImage f A hr hs hd ↔ _
  rw [twistedLocalImage_eq_of_padic_models f A hr hs hd e V T hV hT' hp d hu he]
  exact mem_localKummerImage_iff f A x

end BSDRamifiedSupport
#print axioms BSDRamifiedSupport.unit_condition

namespace BSDRamifiedSupport
open WeierstrassCurve NumberField IsDedekindDomain BSDTwistedSelmerLocalization BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDQuadraticTwist
open BSDGoodComparison
open scoped Classical Padic

local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module (ZMod 2) (H1 E) :=
  cohomologyModule E

variable (A : Affine ℚ) [A.IsElliptic] {d : ℕ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0)

noncomputable def support (d : ℕ) : Finset BSDTwistParity.Place :=
  d.primeFactors.attach.image fun n =>
    .inr (Rat.HeightOneSpectrum.primesEquiv.symm ⟨n.val, (Nat.mem_primeFactors.mp n.property).1⟩)

theorem mem_support_iff (p : HeightOneSpectrum (𝓞 ℚ)) (hd₀ : d ≠ 0) :
    Sum.inr p ∈ support d ↔ (Rat.HeightOneSpectrum.primesEquiv p).val ∣ d := by
  rw [support, Finset.mem_image]
  constructor
  · rintro ⟨n, _, hn⟩
    have he := Sum.inr.inj hn
    subst p
    refine (congrArg (fun a : Nat.Primes => a.val ∣ d)
      (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨n.val, (Nat.mem_primeFactors.mp n.property).1⟩)).mpr ?_
    exact (Nat.mem_primeFactors.mp n.property).2.1
  · intro h
    let q := Rat.HeightOneSpectrum.primesEquiv p
    refine ⟨⟨q.val, Nat.mem_primeFactors.mpr ⟨q.property, h, hd₀⟩⟩, Finset.mem_attach _ _, ?_⟩
    exact congrArg Sum.inr (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply p)

theorem outside (h : SplitOutsideGood A d) (v : BSDTwistParity.Place) (hv : v ∉ support d) :
    twistedCondition A hr hs hd v = originalSubmodule (localCurve A v) := by
  rcases h v with hsq | ⟨p, rfl, hp, hg⟩
  · exact twistedCondition_eq_of_square A hr hs hd v hsq
  · exact unit_condition A hr hs hd p hp hg (mt (mem_support_iff p (Nat.cast_ne_zero.mp hd)).mpr hv)

theorem inside (h : SplitOutsideGood A d) (hsf : Squarefree d)
    (v : BSDTwistParity.Place) (hv : v ∈ support d) :
    Disjoint (originalSubmodule (localCurve A v)) (twistedCondition A hr hs hd v) := by
  rcases v with i | p
  · simp [support] at hv
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let : NeZero d := ⟨hsf.ne_zero⟩
  have hv₁ : padicValNat q.val d = 1 :=
    BSDJacobiTwist.prime_val hsf ((mem_support_iff p hsf.ne_zero).mp hv)
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  let f := completionMap (.inr p)
  obtain ⟨hp, hg⟩ : q.val ≠ 2 ∧ hasSmoothIntegralModel p (localCurve A (.inr p)) := by
    rcases h (.inr p) with ⟨x, hx⟩ | ⟨p', he, hp, hg⟩
    · have hx' : e x ^ 2 = (d : ℚ_[q.val]) := by
        rw [← map_pow, hx, map_natCast, map_natCast]
      have hz := congrArg Padic.valuation hx'
      rw [Padic.valuation_pow, Padic.valuation_natCast, hv₁] at hz
      omega
    · cases Sum.inr.inj he
      exact ⟨hp, hg⟩
  obtain ⟨V, hV, hE⟩ := exists_padic_model p (localCurve A (.inr p)) hg
  let := hE
  have hv₂ : padicValRat q.val (d : ℚ) = 1 := by rw [padicValRat.of_nat, hv₁]; rfl
  obtain ⟨u, hu⟩ := exists_padic_uniformizer_unit p d hd hv₂
  let : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom f.injective
  apply disjoint_iff.mpr
  apply bot_unique
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.mp hx
  change x ∈ (pointKummer (localCurve A (.inr p))).range at hx₁
  obtain ⟨P, rfl⟩ := hx₁
  exact (Submodule.mem_bot _).mpr (disjoint_ramified f A hr hs hd e V hV hp u hu P hx₂)

theorem index_inside (h : SplitOutsideGood A d) (hsf : Squarefree d)
    (v : BSDTwistParity.Place) (hv : v ∈ support d) :
    localNormIndex (completionMap v) A hr hs =
      Module.finrank (ZMod 2) (originalSubmodule (localCurve A v)) := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let := finiteDimensional_cohomology A v
  have he := localNormIndex_eq_codimension (completionMap v) A hr hs hd
  change localNormIndex (completionMap v) A hr hs =
    Module.finrank (ZMod 2) (originalSubmodule (localCurve A v)) -
    Module.finrank (ZMod 2) (originalSubmodule (localCurve A v) ⊓ twistedCondition A hr hs hd v :
      Submodule (ZMod 2) (H1 (localCurve A v))) at he
  rw [(inside A hr hs hd h hsf v hv).eq_bot] at he
  simpa using he

theorem even_dimension (h : SplitOutsideGood A d) (hsf : Squarefree d) :
    (∑ v : support d, Module.finrank (ZMod 2) (originalSubmodule (localCurve A v.val))) % 2 = 0 := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ))
    (n := 2) (by decide)
  have hn : r ≠ 0 := by
    intro he
    have hz := (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hd
    exact hz (by rw [← hr, he]; norm_num)
  refine Eq.trans ?_ (even_total_norm A hn hr hd h (support d) (outside A hn hr hd h))
  exact congrArg (fun n : ℕ => n % 2)
    (Finset.sum_congr rfl fun v _ => (index_inside A hn hr h hsf v.val v.property).symm)


end BSDRamifiedSupport
#print axioms BSDRamifiedSupport.index_inside
#print axioms BSDRamifiedSupport.outside

#print axioms BSDRamifiedSupport.even_dimension
