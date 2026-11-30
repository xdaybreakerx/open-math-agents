import BSDTwistParity
import BSDRationalHilbertReciprocity

/-! Combine the local Kramer–Tunnell sign comparisons with the rational
Hilbert product formula and the global sign of the matching Fricke models. -/

namespace BSDTwistRootNumber

open WeierstrassCurve NumberField IsDedekindDomain BSDQuadraticTwist BSDTwistedSelmerLocalization
open BSDTwistParity BSDFrickeMellin BSDPrimarySelmerExponent
open BSDPadicTateModule BSDPrimaryDivisibleDecomposition BSDPersistentTateModule
open BSDTwoKummer BSDLocalKummerCohomology
open scoped BigOperators Classical Padic Valued

local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective

noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module (ZMod 2) (H1 E) :=
  cohomologyModule E

/-- Identify the places used in the Selmer localization with the real place
and the positive rational primes used in Hilbert reciprocity. -/
noncomputable def placeEquiv : BSDTwistParity.Place ≃ BSDRationalHilbertReciprocity.Place where
  toFun
    | .inl _ => none
    | .inr p => some (Rat.HeightOneSpectrum.primesEquiv p)
  invFun
    | none => .inl default
    | some p => .inr (Rat.HeightOneSpectrum.primesEquiv.symm p)
  left_inv := by
    rintro (v | p)
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact congrArg Sum.inr (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply p)
  right_inv := by
    rintro (_ | p)
    · rfl
    · exact congrArg some (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)

/-- The Hilbert symbol indexed by the places in the Selmer localization. -/
noncomputable def hilbertSymbolAt (v : BSDTwistParity.Place) : ℚˣ →* ℚˣ →* ℤ :=
  BSDRationalHilbertReciprocity.hilbertSymbols (placeEquiv v)

theorem hilbertSymbolAt_finprod (a b : ℚˣ) : ∏ᶠ v, hilbertSymbolAt v a b = 1 :=
  (finprod_comp_equiv placeEquiv).trans (BSDRationalHilbertReciprocity.hilbert_reciprocity a b)

theorem hilbertSymbolAt_finiteSupport (a b : ℚˣ) :
    Function.HasFiniteMulSupport (fun v => hilbertSymbolAt v a b) :=
  (BSDRationalHilbertReciprocity.hilbertSymbols_finiteSupport a b).preimage placeEquiv.injective.injOn

private theorem norm_equation_equiv {F L : Type*} [Field F] [Field L] (e : F ≃+* L) (a b : ℚ) :
    (∃ x y : F, x^2 = (a : F) + (b : F)*y^2) ↔ (∃ x y : L, x^2 = (a : L) + (b : L)*y^2) := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨e x, e y, by simpa only [map_pow, map_add, map_mul, map_ratCast] using congrArg e h⟩
  · rintro ⟨x, y, h⟩
    exact ⟨e.symm x, e.symm y, by simpa only [map_pow, map_add, map_mul, map_ratCast] using congrArg e.symm h⟩

/-- The Hilbert symbol is the norm test in the actual completion used in
the local Selmer condition. -/
theorem hilbertSymbolAt_one_iff (v : BSDTwistParity.Place) (a b : ℚˣ) :
    hilbertSymbolAt v a b = 1 ↔ ∃ x y : Completion v,
      x^2 = completionMap v (a : ℚ) + completionMap v (b : ℚ)*y^2 := by
  simp only [eq_ratCast (completionMap v)]
  cases v with
  | inl i =>
    have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
    have he := norm_equation_equiv e (a : ℚ) (b : ℚ)
    change BSDRationalHilbertReciprocity.realSymbol a b = 1 ↔ _
    refine (BSDRationalHilbertReciprocity.realSymbol_eq_one_iff_norm a b).trans ?_
    simp only [sub_eq_iff_eq_add]
    exact he.symm
  | inr v =>
    let q := Rat.HeightOneSpectrum.primesEquiv v
    let : Fact q.val.Prime := ⟨q.property⟩
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
    change BSDRationalHilbertReciprocity.hilbertSymbols (some q) a b = 1 ↔ _
    exact (BSDRationalHilbertReciprocity.hilbertSymbols_prime_one_iff q a b).trans
      (norm_equation_equiv e (a : ℚ) (b : ℚ)).symm

set_option maxHeartbeats 800000 in
/-- Over an odd residue characteristic, two units have trivial Hilbert symbol. -/
theorem hilbertSymbolAt_one_of_valuation_units (p : HeightOneSpectrum (𝓞 ℚ)) (a b : ℚˣ)
    (h₂ : p.valuation ℚ 2 = 1) (ha : p.valuation ℚ (a : ℚ) = 1)
    (hb : p.valuation ℚ (b : ℚ) = 1) : hilbertSymbolAt (.inr p) a b = 1 := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  have hq : q.val ≠ 2 := by
    have hv : Int.padicValuation q.val (2 : ℤ) = 1 :=
      (Rat.HeightOneSpectrum.valuation_equiv_padicValuation p).eq_one_iff_eq_one.mp h₂
    have hn := Int.padicValuation_eq_one_iff.mp hv
    intro he
    exact hn (by rw [he]; simp)
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv p
  let eI := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv p
  have hunit (c : ℚ) (hc : p.valuation ℚ c = 1) : ∃ u : ℤ_[q.val]ˣ, ((u : ℤ_[q.val]) : ℚ_[q.val]) = c := by
    let f := algebraMap ℚ (p.adicCompletion ℚ)
    have hv : Valued.v (f c) = 1 := (p.valuedAdicCompletion_eq_valuation' c).trans hc
    let c₀ : p.adicCompletionIntegers ℚ := ⟨f c, hv.le⟩
    have hnonzero : c₀ ∉ IsLocalRing.maximalIdeal (p.adicCompletionIntegers ℚ) := by
      intro h
      exact (not_lt.mpr hv.ge) ((Valuation.mem_maximalIdeal_iff (p.adicCompletion ℚ)
        (Valued.v : Valuation (p.adicCompletion ℚ) (WithZero (Multiplicative ℤ))) (a := c₀)).mp h)
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hnonzero
    refine ⟨Units.map eI.toRingHom.toMonoidHom u, ?_⟩
    change ((eI (u : p.adicCompletionIntegers ℚ) : ℤ_[q.val]) : ℚ_[q.val]) = c
    rw [hu, Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply]
    exact e.commutes c
  obtain ⟨u, hu⟩ := hunit (a : ℚ) ha
  obtain ⟨w, hw⟩ := hunit (b : ℚ) hb
  obtain ⟨x, y, hxy⟩ := BSDPadicHilbertNorm.exists_unit_norm_equation hq u w
  have hnorm : ∃ x y : ℚ_[q.val], x^2 = ((a : ℚ) : ℚ_[q.val]) + ((b : ℚ) : ℚ_[q.val])*y^2 := by
    refine ⟨x, y, ?_⟩
    have h := congrArg (fun z : ℤ_[q.val] => (z : ℚ_[q.val])) (sub_eq_iff_eq_add.mp hxy)
    simpa only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, hu, hw] using h
  apply (hilbertSymbolAt_one_iff (.inr p) a b).mpr
  simp only [eq_ratCast (completionMap (.inr p))]
  exact (norm_equation_equiv e.toAlgEquiv.toRingEquiv (a : ℚ) (b : ℚ)).mpr hnorm

theorem hilbertSymbolAt_one_of_square (v : BSDTwistParity.Place) (a b : ℚˣ)
    (hsquare : ∃ t : Completion v, t^2 = completionMap v (b : ℚ)) : hilbertSymbolAt v a b = 1 := by
  apply (hilbertSymbolAt_one_iff v a b).mpr
  obtain ⟨t, ht⟩ := hsquare
  have ht₀ : t ≠ 0 := by
    intro h
    apply b.ne_zero
    apply (completionMap v).injective
    rw [← ht, h, map_zero]
    simp
  let u := completionMap v (a : ℚ)
  refine ⟨(u+1)/2, (u-1)/(2*t), ?_⟩
  rw [← ht]
  field_simp
  ring

theorem hilbertSymbolAt_square_left (v : BSDTwistParity.Place) (a b : ℚˣ) :
    hilbertSymbolAt v (a^2) b = 1 := by
  apply (hilbertSymbolAt_one_iff v (a^2) b).mpr
  refine ⟨completionMap v (a : ℚ), 0, ?_⟩
  simp

theorem hilbertSymbolAt_square_right (v : BSDTwistParity.Place) (a b : ℚˣ) :
    hilbertSymbolAt v a (b^2) = 1 :=
  hilbertSymbolAt_one_of_square v a (b^2) ⟨completionMap v (b : ℚ), by simp⟩

variable (A : Affine ℚ) [A.IsElliptic] {d : ℚ} {r : AlgebraicClosure ℚ}
variable (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d) (hd : d ≠ 0)

/-- The discriminant input in the local Kramer–Tunnell formula. -/
def negativeDiscriminant : ℚˣ := Units.mk0 (-A.Δ) (neg_ne_zero.mpr A.isUnit_Δ.ne_zero)

/-- Changing Weierstrass coordinates preserves the discriminant Hilbert
factor, so the registered equation can be used in place of a minimal one. -/
theorem hilbertSymbolAt_negativeDiscriminant_variableChange (v : BSDTwistParity.Place)
    (C : VariableChange ℚ) (b : ℚˣ) :
    hilbertSymbolAt v (negativeDiscriminant (C • A)) b = hilbertSymbolAt v (negativeDiscriminant A) b := by
  have h : negativeDiscriminant (C • A) = (C.u⁻¹^6)^2 * negativeDiscriminant A := by
    apply Units.ext
    simp only [negativeDiscriminant, Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [variableChange_Δ, ← pow_mul, mul_neg]
  rw [h, map_mul]
  change hilbertSymbolAt v ((C.u⁻¹^6)^2) b * hilbertSymbolAt v (negativeDiscriminant A) b = _
  rw [hilbertSymbolAt_square_left, one_mul]

private theorem norm_equation_scale_left {K : Type*} [Field K] (a b s : K) (hs : s ≠ 0) :
    (∃ x y : K, x^2 = a + b*y^2) ↔ (∃ x y : K, x^2 = s^2*a + b*y^2) := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨s*x, s*y, ?_⟩
    linear_combination s^2 * h
  · rintro ⟨x, y, h⟩
    refine ⟨x/s, y/s, ?_⟩
    field_simp [hs]
    linear_combination h

/-- The discriminant Hilbert factor can be evaluated on any isomorphic
Weierstrass model over the completion, including a local minimal model. -/
theorem hilbertSymbolAt_negativeDiscriminant_one_iff_local_model (v : BSDTwistParity.Place)
    (C : VariableChange (Completion v)) (W : Affine (Completion v))
    (hW : C • localCurve A v = W) (b : ℚˣ) :
    hilbertSymbolAt v (negativeDiscriminant A) b = 1 ↔
      ∃ x y : Completion v, x^2 = -W.Δ + completionMap v (b : ℚ)*y^2 := by
  have hmap : completionMap v (negativeDiscriminant A : ℚ) = -(localCurve A v).Δ := by
    simp only [negativeDiscriminant, Units.val_mk0, map_neg, localCurve, map_Δ]
  rw [hilbertSymbolAt_one_iff, hmap, ← hW, variableChange_Δ, ← mul_neg]
  simpa only [← pow_mul] using norm_equation_scale_left (-(localCurve A v).Δ)
    (completionMap v (b : ℚ)) ((C.u⁻¹ : (Completion v)ˣ).val^6) (pow_ne_zero _ C.u⁻¹.ne_zero)

set_option maxHeartbeats 900000 in
/-- The norm sign at a good odd prime where the rational twist parameter
has valuation one, in the completion and Hilbert-symbol indexing of the
global parity argument. -/
theorem localNormSign_eq_ramified_good_prime (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p)))
    (hRam : padicValRat (Rat.HeightOneSpectrum.primesEquiv p).val d = 1) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    (-1 : ℤ)^localNormIndex (completionMap (.inr p)) A hr hs =
      quadraticChar (ZMod q.val) (-1) *
        hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let K := ℚ_[q.val]
  let I := ℤ_[q.val]
  let e₀ := Rat.HeightOneSpectrum.adicCompletion.padicEquiv p
  let e := e₀.toAlgEquiv.toRingEquiv
  obtain ⟨W₀, hW, hE⟩ := exists_padic_model p (localCurve A (.inr p)) hGood
  let := hE
  obtain ⟨u, hu⟩ := exists_padic_uniformizer_unit p d hd hRam
  let a := BSDPadicHilbertNorm.rationalUnit (p := q.val) (negativeDiscriminant A)
  let b := BSDPadicHilbertNorm.rationalUnit (p := q.val) (Units.mk0 d hd)
  have hΔ := congrArg (fun W : Affine K => W.Δ) hW
  simp only [map_Δ] at hΔ
  change e (completionMap (.inr p) A.Δ) = algebraMap I K W₀.Δ at hΔ
  have hΔ' : (A.Δ : K) = algebraMap I K W₀.Δ := (e₀.commutes A.Δ).symm.trans hΔ
  have ha : (a : K) = algebraMap I K (-W₀.Δ) := by
    change ((-A.Δ : ℚ) : K) = _
    rw [Rat.cast_neg, map_neg, hΔ']
  have hb : (b : K) = (q.val : K) * algebraMap I K u.val := by
    change (d : K) = _
    calc
      _ = e (completionMap (.inr p) d) := (e₀.commutes d).symm
      _ = algebraMap I K (BSDRamifiedPadic.radicand u) := hu
      _ = _ := by rw [BSDRamifiedPadic.radicand, map_mul, map_natCast]
  have hcard := localNormIndex_eq_log_card_residueTwoTorsion_of_padic_model
    (completionMap (.inr p)) A hr hs e W₀ hW hp u hu
  have h₂ : (2 : ZMod q.val) ≠ 0 := by
    intro h
    have hv : q.val ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q.val).mp (by simpa only [Nat.cast_ofNat] using h)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hv).resolve_left q.property.ne_one)
  have hH : hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) =
      ((BSDPadicHilbertNorm.oddSymbol a b : ℤˣ) : ℤ) := by
    change BSDRationalHilbertReciprocity.hilbertSymbols (some q) (negativeDiscriminant A) (Units.mk0 d hd) = _
    have hq : q.val ≠ 2 := hp
    simp only [BSDRationalHilbertReciprocity.hilbertSymbols, BSDRationalHilbertReciprocity.rationalSymbols, if_neg hq]
    rfl
  calc
    _ = quadraticChar (ZMod q.val) (PadicInt.toZMod W₀.Δ) := by
      rw [hcard, ← map_Δ]
      exact (BSDResidueDiscriminant.ellipticDiscriminant_character_eq _ h₂).symm
    _ = _ := by
      rw [hH]
      exact (BSDRamifiedPointNorm.ramified_hilbertFactor_eq_discriminantCharacter W₀ hp a b ha u hb).symm

set_option maxHeartbeats 700000 in
/-- The norm sign formula is invariant under the square rescaling that
normalizes any odd valuation to one. -/
theorem localNormSign_eq_ramified_good_prime_of_odd (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p)))
    (hRam : padicValRat (Rat.HeightOneSpectrum.primesEquiv p).val d % 2 = 1) :
    let q := Rat.HeightOneSpectrum.primesEquiv p
    letI : Fact q.val.Prime := ⟨q.property⟩
    (-1 : ℤ)^localNormIndex (completionMap (.inr p)) A hr hs =
      quadraticChar (ZMod q.val) (-1) *
        hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let n := padicValRat q.val d / 2
  let t := (q.val : ℚ)^(-n)
  have ht : t ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.property.ne_zero)
  let d' := t^2*d
  have hd' : d' ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hd
  let j := algebraMap ℚ (AlgebraicClosure ℚ)
  let s := j t*r
  have hr' : s ≠ 0 := mul_ne_zero ((map_ne_zero j).mpr ht) hr
  have hs' : s^2 = j d' := by
    simp only [s, d', mul_pow, hs, map_mul, map_pow]
    rfl
  have htVal : padicValRat q.val t = -n := by
    dsimp only [t]
    rw [padicValRat.zpow, padicValRat.self q.property.one_lt, mul_one]
  have hVal : padicValRat q.val d' = 1 := by
    dsimp only [d']
    rw [padicValRat.mul (pow_ne_zero _ ht) hd, padicValRat.pow, htVal]
    change padicValRat q.val d % 2 = 1 at hRam
    dsimp only [n]
    omega
  have h := localNormSign_eq_ramified_good_prime A hr' hs' hd' p hp hGood hVal
  have hU : Units.mk0 d' hd' = (Units.mk0 t ht)^2 * Units.mk0 d hd := by
    apply Units.ext
    rfl
  have hN := localNormIndex_eq_of_square_mul (completionMap (.inr p)) A hr hs ht hr' hs' rfl
  change (-1 : ℤ)^localNormIndex (completionMap (.inr p)) A hr' hs' = _ at h
  rw [hU, map_mul, hilbertSymbolAt_square_right, one_mul] at h
  exact (congrArg (fun k : ℕ => (-1 : ℤ)^k) hN).trans h

/-- Given the good-reduction and ramified-twist root numbers, the
Kramer–Tunnell comparison holds at the corresponding place. -/
theorem localSign_eq_of_ramified_good_prime (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : (Rat.HeightOneSpectrum.primesEquiv p).val ≠ 2)
    (hGood : hasSmoothIntegralModel p (localCurve A (.inr p)))
    (hRam : padicValRat (Rat.HeightOneSpectrum.primesEquiv p).val d % 2 = 1)
    (w wTwist : ℂ) (hw : w = 1)
    (hwTwist : let q := Rat.HeightOneSpectrum.primesEquiv p
      letI : Fact q.val.Prime := ⟨q.property⟩
      wTwist = (quadraticChar (ZMod q.val) (-1) : ℂ)) :
    (-1 : ℂ)^localNormIndex (completionMap (.inr p)) A hr hs =
      w*wTwist*(hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) : ℂ) := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  have h := localNormSign_eq_ramified_good_prime_of_odd A hr hs hd p hp hGood hRam
  simpa only [hw, hwTwist, one_mul, Int.cast_pow, Int.cast_mul, Int.cast_neg, Int.cast_one] using
    congrArg (fun z : ℤ => (z : ℂ)) h

/-- A finite set containing the real place and all places where the
good-reduction or Hilbert-symbol conditions can fail. -/
theorem exists_exceptional_places : ∃ S : Finset BSDTwistParity.Place,
    (∀ i : InfinitePlace ℚ, Sum.inl i ∈ S) ∧
    (∀ p : HeightOneSpectrum (𝓞 ℚ), Sum.inr p ∉ S →
      letI : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
      hasSmoothIntegralModel p (localCurve A (.inr p)) ∧
      hasSmoothIntegralModel p (localCurve (twist A d) (.inr p)) ∧
      p.valuation ℚ (2 : ℚ) = 1 ∧ p.valuation ℚ d = 1 ∧
      hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) = 1 ∧
      twistedCondition A hr hs hd (.inr p) = BSDLocalKummerCohomology.originalSubmodule (localCurve A (.inr p))) := by
  let good (p : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
    letI : CharZero (Completion (.inr p)) := charZero_of_injective_ringHom (completionMap (.inr p)).injective
    hasSmoothIntegralModel p (localCurve A (.inr p)) ∧
    hasSmoothIntegralModel p (localCurve (twist A d) (.inr p)) ∧
    p.valuation ℚ (2 : ℚ) = 1 ∧ p.valuation ℚ d = 1 ∧
    hilbertSymbolAt (.inr p) (negativeDiscriminant A) (Units.mk0 d hd) = 1 ∧
    twistedCondition A hr hs hd (.inr p) = BSDLocalKummerCohomology.originalSubmodule (localCurve A (.inr p))
  have hg : ∀ᶠ p in Filter.cofinite, good p := by
    filter_upwards [eventually_good_twist_primes A hd, eventually_twistedCondition_eq A hr hs hd,
      BSDContinuousCohomology.eventually_valuation_one A.Δ A.isUnit_Δ.ne_zero] with p hg hK hΔ
    obtain ⟨hA, hT, h₂, hd'⟩ := hg
    refine ⟨hA, hT, h₂, hd', hilbertSymbolAt_one_of_valuation_units p _ _ h₂ ?_ hd', hK⟩
    change p.valuation ℚ (-A.Δ) = 1
    simpa only [Valuation.map_neg] using hΔ
  let T := (Filter.eventually_cofinite.mp hg).toFinset
  refine ⟨insert (Sum.inl Rat.infinitePlace) (T.image Sum.inr), ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i Rat.infinitePlace]
    exact Finset.mem_insert_self _ _
  · intro p hp
    change good p
    by_contra hb
    have hpT : p ∈ T := (Set.Finite.mem_toFinset _).mpr hb
    exact hp (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hpT, rfl⟩))

/-- At a split place the two Kummer conditions agree and the Hilbert factor
is one. Equal local root numbers then give the local sign comparison. -/
theorem localSign_eq_of_square (v : BSDTwistParity.Place)
    (hsquare : ∃ t : Completion v, t^2 = completionMap v d) (w wTwist : ℂ)
    (he : wTwist = w) (hw : w^2 = 1) :
    (-1 : ℂ)^localNormIndex (completionMap v) A hr hs =
      w*wTwist*(hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) : ℂ) := by
  have hzero := localNormIndex_eq_zero_of_conditions_eq A hr hs hd v
    (twistedCondition_eq_of_square A hr hs hd v hsquare)
  have hh := hilbertSymbolAt_one_of_square v (negativeDiscriminant A) (Units.mk0 d hd) hsquare
  rw [hzero, pow_zero, he, hh, Int.cast_one, mul_one, ← pow_two, hw]

omit [A.IsElliptic] in
include hd in
/-- If the twist parameter is a square in the completion, the two local
equations are related by a change of variables over that completion. -/
theorem exists_local_variableChange_of_square (v : BSDTwistParity.Place)
    (hsquare : ∃ t : Completion v, t^2 = completionMap v d) :
    ∃ C : VariableChange (Completion v), C • localCurve A v = localCurve (twist A d) v := by
  let : Algebra ℚ (Completion v) := (completionMap v).toAlgebra
  obtain ⟨t, ht⟩ := hsquare
  have ht₀ : t ≠ 0 := by
    intro h
    exact hd ((completionMap v).injective (by rw [← ht, h, zero_pow (by decide), map_zero]))
  have hmodel : localCurve (twist A d) v = twist (localCurve A v) (completionMap v d) :=
    twist_baseChange (L := Completion v) A d
  rw [hmodel]
  exact exists_variableChange_of_square (localCurve A v) ht₀ ht

/-- A common finite set captures the Hilbert factors, the Kummer changes,
and the root numbers once good reduction is known to have root number one. -/
theorem exists_sign_comparison_places (T : Finset BSDTwistParity.Place)
    (localRoot twistRoot : BSDTwistParity.Place → ℂ)
    (hGood : ∀ p : HeightOneSpectrum (𝓞 ℚ), hasSmoothIntegralModel p (localCurve A (.inr p)) →
      localRoot (.inr p) = 1)
    (hTwistGood : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      hasSmoothIntegralModel p (localCurve (twist A d) (.inr p)) → twistRoot (.inr p) = 1) :
    ∃ S : Finset BSDTwistParity.Place, T ⊆ S ∧ ∀ v ∉ S,
      twistedCondition A hr hs hd v = originalSubmodule (localCurve A v) ∧
      hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) = 1 ∧
      localRoot v = 1 ∧ twistRoot v = 1 := by
  obtain ⟨S, hInfinite, hp⟩ := exists_exceptional_places A hr hs hd
  refine ⟨T ∪ S, Finset.subset_union_left, ?_⟩
  intro v hv
  have hv' : v ∉ S := fun h => hv (Finset.mem_union_right _ h)
  rcases v with i | p
  · exact False.elim (hv' (hInfinite i))
  · obtain ⟨hA, hD, _, _, hHilbert, hKummer⟩ := hp p hv'
    exact ⟨hKummer, hHilbert, hGood p hA, hTwistGood p hD⟩

/-- Multiply the Kramer–Tunnell identities and cancel the Hilbert symbols
using reciprocity. The local root numbers are supplied along with their
product identities for the actual matching Fricke forms. -/
theorem normSign_eq_frickeSign_mul (S : Finset BSDTwistParity.Place)
    (M : FrickeModel A) (MT : FrickeModel (twist A d))
    (localRoot twistRoot : BSDTwistParity.Place → ℂ)
    (hSupport : ∀ v ∉ S, hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) = 1)
    (hLocal : ∀ v ∈ S, (-1 : ℂ) ^ localNormIndex (completionMap v) A hr hs =
      localRoot v * twistRoot v * (hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) : ℂ))
    (hRoot : (∏ v ∈ S, localRoot v) = -M.eigenvalue)
    (hTwistRoot : (∏ v ∈ S, twistRoot v) = -MT.eigenvalue) :
    (-1 : ℂ) ^ (∑ v : S, localNormIndex (completionMap v.val) A hr hs) =
      (-M.eigenvalue) * (-MT.eigenvalue) := by
  let h v := hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd)
  have hprod : (∏ v ∈ S, h v) = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset h (s := S) (fun v hv => by
      by_contra hnot
      exact hv (hSupport v hnot))]
    exact hilbertSymbolAt_finprod (negativeDiscriminant A) (Units.mk0 d hd)
  have hcast : (∏ v ∈ S, (h v : ℂ)) = 1 := by exact_mod_cast hprod
  let δ (v : BSDTwistParity.Place) := localNormIndex (completionMap v) A hr hs
  change (-1 : ℂ) ^ (∑ v : S, δ v.val) = _
  rw [Finset.sum_coe_sort S δ, ← Finset.prod_pow_eq_pow_sum]
  calc
    (∏ v ∈ S, (-1 : ℂ) ^ δ v) =
        ∏ v ∈ S, localRoot v * twistRoot v * (h v : ℂ) := Finset.prod_congr rfl hLocal
    _ = (-M.eigenvalue) * (-MT.eigenvalue) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hRoot, hTwistRoot, hcast, mul_one]

/-- When the root numbers and Kummer conditions are trivial or equal away
from the chosen places, the Hilbert factors are also trivial there. -/
theorem normSign_eq_frickeSign_mul_of_local_conditions (S : Finset BSDTwistParity.Place)
    (M : FrickeModel A) (MT : FrickeModel (twist A d))
    (localRoot twistRoot : BSDTwistParity.Place → ℂ)
    (hAway : ∀ v ∉ S, localRoot v = 1 ∧ twistRoot v = 1 ∧
      twistedCondition A hr hs hd v = BSDLocalKummerCohomology.originalSubmodule (localCurve A v))
    (hLocal : ∀ v, (-1 : ℂ) ^ localNormIndex (completionMap v) A hr hs =
      localRoot v * twistRoot v * (hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) : ℂ))
    (hRoot : (∏ v ∈ S, localRoot v) = -M.eigenvalue)
    (hTwistRoot : (∏ v ∈ S, twistRoot v) = -MT.eigenvalue) :
    (-1 : ℂ) ^ (∑ v : S, localNormIndex (completionMap v.val) A hr hs) =
      (-M.eigenvalue) * (-MT.eigenvalue) := by
  apply normSign_eq_frickeSign_mul A hr hs hd S M MT localRoot twistRoot _ (fun v _ => hLocal v) hRoot hTwistRoot
  intro v hv
  obtain ⟨h₁, h₂, h₃⟩ := hAway v hv
  have hzero := localNormIndex_eq_zero_of_conditions_eq A hr hs hd v h₃
  have h : (hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) : ℂ) = 1 := by
    simpa only [hzero, pow_zero, h₁, h₂, one_mul] using (hLocal v).symm
  exact_mod_cast h

/-- If the twist satisfies parity, the two comparisons transport its parity
to the Fricke sign of the original elliptic curve. -/
theorem frickeSign_of_twist (S : Finset BSDTwistParity.Place)
    [(twist A d).IsElliptic]
    (M : FrickeModel A) (MT : FrickeModel (twist A d))
    (hParity : (classicalSelmerCorank A + classicalSelmerCorank (twist A d)) % 2 =
      (∑ v : S, localNormIndex (completionMap v.val) A hr hs) % 2)
    (hNorm : (-1 : ℂ) ^ (∑ v : S, localNormIndex (completionMap v.val) A hr hs) =
      (-M.eigenvalue) * (-MT.eigenvalue))
    (hTwist : -MT.eigenvalue = (-1 : ℂ) ^ classicalSelmerCorank (twist A d)) :
    -M.eigenvalue = (-1 : ℂ) ^ classicalSelmerCorank A := by
  have hpow : (-1 : ℂ) ^ (classicalSelmerCorank A + classicalSelmerCorank (twist A d)) =
      (-1 : ℂ) ^ (∑ v : S, localNormIndex (completionMap v.val) A hr hs) := by
    rw [neg_one_pow_eq_pow_mod_two (classicalSelmerCorank A + classicalSelmerCorank (twist A d)),
      neg_one_pow_eq_pow_mod_two (∑ v : S, localNormIndex (completionMap v.val) A hr hs), hParity]
  rw [pow_add] at hpow
  rw [hTwist] at hNorm
  exact mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hNorm.symm.trans hpow.symm)

/-- A finite two-primary torsion group contributes no 2-adic Tate rank. -/
theorem padicRank_zero_of_finite_primary {G : Type*} [AddCommGroup G] [Finite (twoPrimary G)] :
    padicRank G = 0 := by
  let i (x : {x : G // (2 : ℕ) • x = 0}) : twoPrimary G := ⟨x.val, 1, x.property⟩
  have hfirst : Finite {x : G // (2 : ℕ) • x = 0} :=
    Finite.of_injective i (fun _ _ h => Subtype.ext (congrArg (fun y : twoPrimary G => y.val) h))
  let e := finiteFreeEquiv G (Set.finite_coe_iff.mpr hfirst)
  let N := Nat.card (twoPrimary G)
  have hn : (N : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ht (t : Tate G) : N • t = 0 := by
    apply Subtype.ext
    funext n
    let y : twoPrimary G := ⟨t.val n, n, (evalLayer G n t).property.1⟩
    exact congrArg (fun x : twoPrimary G => x.val)
      (show N • y = 0 from card_nsmul_eq_zero')
  have hz (t : Tate G) : t = 0 := by
    apply e.symm.injective
    rw [map_zero]
    have he : N • e.symm t = 0 := by rw [← map_nsmul, ht, map_zero]
    funext j
    have h := congrFun he j
    change N • (e.symm t) j = 0 at h
    rw [nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  let : Subsingleton (Tate G) := ⟨fun t u => (hz t).trans (hz u).symm⟩
  let : Module ℤ_[2] (Tate G) := padicModule G
  exact Module.finrank_zero_of_subsingleton

/-- Rank agreement and finiteness of the two-primary Sha provide a curve
whose Fricke sign has the expected Selmer parity. -/
theorem frickeSign_of_rank_agreement (E : Affine ℚ) [E.IsElliptic]
    [Finite (twoPrimary E.tateShafarevich)] (M : FrickeModel E)
    (hOrder : meromorphicOrderAt M.continuation 1 = (Module.finrank ℤ E.Point : ℕ)) :
    -M.eigenvalue = (-1 : ℂ) ^ classicalSelmerCorank E := by
  have hC := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one M.level
  have hCne := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero M.level
  have hL := M.isContinuation BSDEllipticAbsoluteConvergence.solution
  have h := BSDParityFunctionalEquation.sign_eq_neg_one_pow_order (hC.mul (hL.1 1))
    ((meromorphicOrderAt_mul_of_ne_zero hC hCne).trans hOrder) M.reflectsNearOne
  rwa [← primarySelmerCorank_eq_classicalSelmerCorank, primarySelmerCorank_eq_rank_add_shaTateRank,
    padicRank_zero_of_finite_primary, add_zero]

/-- The twist comparison data needed for the registered parity step. -/
def HasParityTwist (M : FrickeModel A) : Prop :=
  ∃ (a : ℚ) (ha : a ≠ 0) (s : AlgebraicClosure ℚ) (hs₀ : s ≠ 0)
    (hs₂ : s^2 = algebraMap ℚ (AlgebraicClosure ℚ) a)
    (S : Finset BSDTwistParity.Place) (MT : FrickeModel (twist A a)),
    letI : (twist A a).IsElliptic := twist_isElliptic A ha
    Finite (twoPrimary (twist A a).tateShafarevich) ∧
    meromorphicOrderAt MT.continuation 1 = (Module.finrank ℤ (Affine.Point (twist A a)) : ℕ) ∧
    (classicalSelmerCorank A + classicalSelmerCorank (twist A a)) % 2 =
      (∑ v : S, localNormIndex (completionMap v.val) A hs₀ hs₂) % 2 ∧
    (-1 : ℂ) ^ (∑ v : S, localNormIndex (completionMap v.val) A hs₀ hs₂) =
      (-M.eigenvalue) * (-MT.eigenvalue)

/-- Assemble the parity comparison from the arithmetic duality and root-number
inputs at the places where they are needed. -/
theorem hasParityTwist_of_local_comparisons (S : Finset BSDTwistParity.Place)
    [(twist A d).IsElliptic] (M : FrickeModel A) (MT : FrickeModel (twist A d))
    [Finite (twoPrimary (twist A d).tateShafarevich)]
    (hOrder : meromorphicOrderAt MT.continuation 1 = (Module.finrank ℤ (twist A d).Point : ℕ))
    (localRoot twistRoot : BSDTwistParity.Place → ℂ)
    (hAway : ∀ v ∉ S, twistedCondition A hr hs hd v = originalSubmodule (localCurve A v) ∧
      hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) = 1 ∧
      localRoot v = 1 ∧ twistRoot v = 1)
    (q : ∀ v : S, QuadraticForm (ZMod 2) (H1 (localCurve A v.val)))
    (hnd : ∀ v, (BSDMetabolicParity.polarForm (q v)).Nondegenerate)
    (hX : ∀ v : S, BSDMetabolicParity.Lagrangian (q v) (originalSubmodule (localCurve A v.val)))
    (hY : ∀ v : S, BSDMetabolicParity.Lagrangian (q v) (twistedCondition A hr hs hd v.val))
    (hglob : BSDMetabolicParity.Lagrangian (QuadraticMap.pi q) (finiteLocalization A S).range)
    (hPairing : ∀ (E : Affine ℚ) [E.IsElliptic],
      ∃ (b : BSDAlternatingPrimaryPairing.Pairing (BSDClassicalShaPairing.classicalSha E))
        (D : AddSubgroup (BSDClassicalShaPairing.classicalSha E)),
        BSDAlternatingPrimaryPairing.Alternating b ∧
        IsGreatest {U | BSDAlternatingPrimaryPairing.DivisibleSubgroup U} D ∧
        ∀ x, (∀ y, b x y = 0) ↔ x ∈ D)
    (hRootSign : ∀ v ∈ S, (localRoot v)^2 = 1)
    (hIsomorphicSign : ∀ v ∈ S, ∀ C : VariableChange (Completion v),
      C • localCurve A v = localCurve (twist A d) v → twistRoot v = localRoot v)
    (hNonsplitSign : ∀ v ∈ S, (¬ ∃ t : Completion v, t^2 = completionMap v d) →
      (-1 : ℂ)^localNormIndex (completionMap v) A hr hs =
      localRoot v * twistRoot v * (hilbertSymbolAt v (negativeDiscriminant A) (Units.mk0 d hd) : ℂ))
    (hRoot : (∏ᶠ v, localRoot v) = -M.eigenvalue)
    (hTwistRoot : (∏ᶠ v, twistRoot v) = -MT.eigenvalue) : HasParityTwist A M := by
  refine ⟨d, hd, r, hr, hs, S, MT, inferInstance, hOrder, ?_, ?_⟩
  · apply corank_parity_difference A hr hs hd S (fun v hv => (hAway v hv).1) q hnd hX hY hglob
    · exact even_reducedShaTwoLog_of_classical_pairing A (hPairing A)
    · exact even_reducedShaTwoLog_of_classical_pairing (twist A d) (hPairing (twist A d))
  · apply normSign_eq_frickeSign_mul A hr hs hd S M MT localRoot twistRoot (fun v hv => (hAway v hv).2.1)
    · intro v hv
      by_cases hsplit : ∃ t : Completion v, t^2 = completionMap v d
      · obtain ⟨C, hC⟩ := exists_local_variableChange_of_square A hd v hsplit
        exact localSign_eq_of_square A hr hs hd v hsplit _ _ (hIsomorphicSign v hv C hC) (hRootSign v hv)
      · exact hNonsplitSign v hv hsplit
    · refine (finprod_eq_prod_of_mulSupport_subset localRoot (s := S) ?_).symm.trans hRoot
      intro v hv
      by_contra h
      exact hv (hAway v h).2.2.1
    · refine (finprod_eq_prod_of_mulSupport_subset twistRoot (s := S) ?_).symm.trans hTwistRoot
      intro v hv
      by_contra h
      exact hv (hAway v h).2.2.2

/-- Modularity and a twist with the requisite comparison identities imply
the parity hypothesis of the registered weak BSD reduction. -/
theorem parity_input_of_twists
    (hmod : ∀ (E : Affine ℚ) [E.IsElliptic], Nonempty (FrickeModel E))
    (hTwist : ∀ (E : Affine ℚ) [E.IsElliptic] (M : FrickeModel E), HasParityTwist E M) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_of_fricke_model hmod
  intro E _ M
  obtain ⟨d, hd, r, hr, hs, S, MT, hSha, hRank, hParity, hNorm⟩ := hTwist E M
  let : (twist E d).IsElliptic := twist_isElliptic E hd
  let := hSha
  exact frickeSign_of_twist E hr hs S M MT hParity hNorm
    (frickeSign_of_rank_agreement (twist E d) MT hRank)

end BSDTwistRootNumber

#print axioms BSDTwistRootNumber.normSign_eq_frickeSign_mul
#print axioms BSDTwistRootNumber.normSign_eq_frickeSign_mul_of_local_conditions
#print axioms BSDTwistRootNumber.hilbertSymbolAt_one_iff
#print axioms BSDTwistRootNumber.hilbertSymbolAt_one_of_valuation_units
#print axioms BSDTwistRootNumber.hilbertSymbolAt_negativeDiscriminant_variableChange
#print axioms BSDTwistRootNumber.hilbertSymbolAt_negativeDiscriminant_one_iff_local_model
#print axioms BSDTwistRootNumber.localNormSign_eq_ramified_good_prime
#print axioms BSDTwistRootNumber.localNormSign_eq_ramified_good_prime_of_odd
#print axioms BSDTwistRootNumber.localSign_eq_of_ramified_good_prime
#print axioms BSDTwistRootNumber.exists_exceptional_places
#print axioms BSDTwistRootNumber.exists_sign_comparison_places
#print axioms BSDTwistRootNumber.localSign_eq_of_square
#print axioms BSDTwistRootNumber.exists_local_variableChange_of_square
#print axioms BSDTwistRootNumber.frickeSign_of_twist
#print axioms BSDTwistRootNumber.frickeSign_of_rank_agreement
#print axioms BSDTwistRootNumber.parity_input_of_twists
#print axioms BSDTwistRootNumber.hasParityTwist_of_local_comparisons
