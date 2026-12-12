import BSDCoordinateValuation

/-! Outside a finite set all supported classes satisfy the local conditions. -/
namespace BSDOutsideSupport
open BSDSupportedUnits BSDCoordinateValuation BSDSplitDimension BSDSplitReduction
open BSDSplitFamily Module
open scoped Valued
open BSDGoodComparison BSDRamifiedSupport BSDLocalDimensions BSDTwistParity
open BSDTwoKummer BSDLocalKummerCohomology BSDTwoSelmerLocalization BSDTwistedSelmerLocalization
open BSDMetabolicParity BSDTwistRootNumber BSDSplitCharacter BSDSplitConic
open WeierstrassCurve NumberField IsDedekindDomain BSDSplitCubic
open scoped Classical Padic

local notation "F" => ZMod 2
local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module F (H1 E) :=
  cohomologyModule E


local notation "P" => BSDTwistParity.Place
local notation "R" => HeightOneSpectrum (𝓞 ℚ)
local notation "V" => (fun p : R =>
  (Valued.v : Valuation (HeightOneSpectrum.adicCompletion ℚ p) (WithZero (Multiplicative ℤ))))

theorem uniformizer (p : R) : ∃ u : (p.adicCompletion ℚ)ˣ, logBit (V p) u = 1 := by
  obtain ⟨x,hx⟩ := p.valuation_exists_uniformizer ℚ
  let f := algebraMap ℚ (p.adicCompletion ℚ)
  have he : V p (f x) = WithZero.exp (-1 : ℤ) := (p.valuedAdicCompletion_eq_valuation' x).trans hx
  have hn : f x ≠ 0 := fun h => by rw [h,map_zero] at he; exact WithZero.exp_ne_zero he.symm
  refine ⟨Units.mk0 _ hn,?_⟩
  rw [logBit,Units.val_mk0,he,WithZero.log_exp]
  exact (by decide : ((-1 : ℤ) : F) = 1)

variable (T : Finset P)

theorem outside (p : R) (hp : Sum.inr p ∉ T) (x : T → Bool) :
    logBit (V p) (embed (.inr p) (product T x)) = 0 := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  have hh : placeEquiv.symm (some q) ∉ T := by
    change placeEquiv.symm (placeEquiv (.inr p)) ∉ T
    rwa [placeEquiv.symm_apply_apply]
  have he := congrArg Multiplicative.toAdd (val_outside T q x hh)
  change (((product T x).val : ℚ_[q.val])).valuation = 0 at he
  rw [Padic.valuation_ratCast] at he
  have hu : Rat.padicValuation q.val (product T x).val = 1 := by
    change (if (product T x).val = 0 then 0 else WithZero.exp (-padicValRat q.val (product T x).val)) = 1
    rw [if_neg (product T x).ne_zero,he,neg_zero,WithZero.exp_zero]
  have h : V p (embed (.inr p) (product T x)).val = 1 :=
    (p.valuedAdicCompletion_eq_valuation' _).trans
      ((Rat.HeightOneSpectrum.valuation_equiv_padicValuation p).eq_one_iff_eq_one.mpr hu)
  rw [logBit,h,WithZero.log_one,Int.cast_zero]

theorem wt (p : R) (hr : two ∈ T) (hp : Sum.inr p ∉ T) : weight (.inr p) = 2 := by
  have h₁ : Sum.inr p ≠ two := fun h => hp (h.symm ▸ hr)
  have h₂ : Sum.inr p ≠ real := fun h => by cases h
  rw [weight,if_neg h₁,if_neg h₂]

variable (E : Affine ℚ) [E.IsElliptic] {a b c : ℚ} (hE : E = model a b c)
  (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

def Clean (a b c : ℚ) (p : R) : Prop :=
  let f := completionMap (.inr p)
  Integral (V p) (f a) (f b) (f c)

include hE hab hac hbc in
theorem good (hr : real ∈ T) (ht : two ∈ T) (hc : ∀ p : R, Sum.inr p ∉ T → Clean a b c p)
    (hl : ∀ v ∉ T, Large E v) : GoodOutside E T a b := by
  rintro (i|p) hp C x y hx hy
  · exact (hp ((show real = Sum.inl i from congrArg Sum.inl (Subsingleton.elim _ _)) ▸ hr)).elim
  let f := completionMap (.inr p)
  let W := localCurve E (.inr p)
  let : CharZero (p.adicCompletion ℚ) := charZero_of_injective_ringHom f.injective
  let := finiteDimensional_cohomology E (.inr p)
  have hd := dimension E hE hab (.inr p)
  have hk := hl (.inr p) hp
  unfold Large at hk
  rw [wt T p ht hp] at hd hk
  have he := kernel (V p) W (BSDSplitGlobal.mapped E hE (.inr p)) (f.injective.ne hab)
    (f.injective.ne hac) (f.injective.ne hbc) (uniformizer p) (hc p hp) hd hk
  rw [he, LinearMap.mem_ker]
  exact (parity_eval (V p) W _ _ (BSDSplitRestriction.restrict f E hx)
    (BSDSplitRestriction.restrict f E hy)).trans
      (Prod.ext (outside T p hp x) (outside T p hp y))


include hE hab hac hbc in
theorem lower (S : Finset P) (hl : ∀ v, Large E v) :
    finrank F (∀ v : S, originalSubmodule (localCurve E v.val)) ≤
      finrank F (finiteLocalization E S).range := by
  have he : ∀ᶠ p : R in Filter.cofinite, Clean a b c p :=
    BSDContinuousCohomology.eventually_split_roots_integral_and_separated hab hac hbc
  let B : Set R := {p | ¬ Clean a b c p}
  have hf : B.Finite := Filter.eventually_cofinite.mp he
  let U : Finset P := insert real (insert two (S ∪ hf.toFinset.image Sum.inr))
  have hr : real ∈ U := by simp [U]
  have ht : two ∈ U := by simp [U]
  have hs : S ⊆ U := fun v hv => by simp [U,hv]
  have hc (p : R) (hp : Sum.inr p ∉ U) : Clean a b c p := by
    by_contra hn
    have hm : p ∈ B := hn
    exact hp (by simp [U,hm])
  exact BSDSplitReduction.lower E hE hab hac hbc S U hs hr ht
    (good U E hE hab hac hbc hr ht hc (fun v _ => hl v)) (fun v _ _ => hl v)

include hE hab hac hbc in
theorem duality {d : ℕ} (hd : (d : ℚ) ≠ 0) (h : SplitOutsideGood E d) (hsf : Squarefree d)
    (hl : ∀ v, Large E v) : BSDPrimeComparison.DualityData E d hd := by
  obtain ⟨r,hr'⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ))
    (n := 2) (by decide)
  have hn : r ≠ 0 := fun h => (map_ne_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mpr hd
    (by rw [← hr',h]; simp)
  exact BSDSplitIsotropic.duality_of_lower E hE hab hac hbc hn hr' hd h hsf
    (lower E hE hab hac hbc (support d) hl)

open BSDClassicalFiniteSelmer BSDQuadraticTwist in
include hE hab hac hbc in
theorem finite_parity {d : ℕ} (hd : (d : ℚ) ≠ 0) (h : SplitOutsideGood E d) (hsf : Squarefree d)
    (hl : ∀ v, Large E v) :
    letI := twist_isElliptic E hd
    classicalTwoDimension E % 2 = classicalTwoDimension (twist E (d : ℚ)) % 2 := by
  let := twist_isElliptic E hd
  obtain ⟨r,hr,hs,S,q,hout,hn,hx,hy,hg⟩ := duality E hE hab hac hbc hd h hsf hl
  have hp := parity_difference E hr hs hd S hout q hn hx hy hg
  rw [even_total_norm E hr hs hd h S hout] at hp
  omega

end BSDOutsideSupport
#print axioms BSDOutsideSupport.good
#print axioms BSDOutsideSupport.finite_parity
