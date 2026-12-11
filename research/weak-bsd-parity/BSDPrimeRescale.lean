import BSDJacobiTwist
import BSDPrimeCompletion

/-! Compute the Euler factors of the split squarefree family in the registered completions. -/
namespace BSDPrimeRescale
open WeierstrassCurve BSDTwistEuler BSDPrimeCompletion BSDQuadraticTwist
open BSDTwistLocalFactor BSDGoodComparison BSDTwistParity BSDTwistRootNumber
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2
open scoped Classical

private theorem rescale_const (x a : ℤ) :
    PowerSeries.rescale x (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  cases n <;> simp

private theorem rescale_quadratic (a q x : ℤ) (hx : x^2 = 1) :
    ((1 - Polynomial.C (x*a)*Polynomial.X + Polynomial.C q*Polynomial.X^2 : Polynomial ℤ) :
      PowerSeries ℤ) =
    PowerSeries.rescale x
      ((1 - Polynomial.C a*Polynomial.X + Polynomial.C q*Polynomial.X^2 : Polynomial ℤ) :
      PowerSeries ℤ) := by
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one, map_add, map_sub, map_mul,
    map_one, map_pow, rescale_const, PowerSeries.rescale_X, mul_pow]
  rw [← map_pow PowerSeries.C x, hx, map_one]
  ring

variable {p : ℕ} [NeZero p] (A : Affine ℚ) [A.IsElliptic] (v : PrimePlace)
local notation "R" => v.adicCompletionIntegers ℚ
local notation "K" => v.adicCompletion ℚ
local notation "κ" => IsLocalRing.ResidueField R
local notation "ρ" => IsLocalRing.residue R
local notation "q" => prime v

private theorem split_factor (hsf : Squarefree p) (h8 : p ≡ 1 [MOD 8])
    (hs : ∃ t : Completion (.inr v), t^2 = completionMap (.inr v) (p : ℚ)) :
    poly (twist A (p : ℚ)) v = PowerSeries.rescale (BSDJacobiTwist.symbol p (size v)) (poly A v) := by
  let : Fact (prime v).Prime := ⟨prime_prime v⟩
  have hs' : ∃ x : K, x^2 = (p : K) := by
    rw [map_natCast] at hs
    exact hs
  have hne : ¬ prime v ∣ p := by
    let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
    intro he
    obtain ⟨x, hx⟩ := hs'
    have hx0 : x ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide : 2 ≠ 0)] at hx
      exact Nat.cast_ne_zero.mpr (NeZero.ne p) hx.symm
    apply no_unit_square_mul_of_one v (BSDJacobiTwist.prime_val hsf he) (Units.mk0 x hx0)⁻¹
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, hx, inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr (NeZero.ne p)), map_one]
  have hχ : BSDJacobiTwist.symbol p (prime v) = 1 := by
    by_cases h2 : prime v = 2
    · rw [h2, Nat.cast_ofNat, BSDJacobiTwist.symbol_two h8]
    rw [BSDJacobiTwist.symbol_prime h8 h2, quadraticChar_one_iff_isSquare
      (mt (ZMod.natCast_eq_zero_iff _ _).mp hne)]
    exact square_residue v hs'
  rw [size_eq, hχ, PowerSeries.rescale_one, RingHom.id_apply]
  obtain ⟨c, hc⟩ := exists_local_variableChange_of_square A
    (Nat.cast_ne_zero.mpr (NeZero.ne p)) (.inr v) hs
  change c • (A.baseChange K) = (twist A (p : ℚ)).baseChange K at hc
  let : (A.baseChange K).IsElliptic := inferInstanceAs (A.map (algebraMap ℚ K)).IsElliptic
  unfold poly
  rw [← hc, localPolynomial_variableChange R]

omit [A.IsElliptic] in
private theorem smooth_factor (hsf : Squarefree p) (h8 : p ≡ 1 [MOD 8]) (hodd : prime v ≠ 2)
    (hg : hasSmoothIntegralModel v (localCurve A (.inr v))) :
    poly (twist A (p : ℚ)) v = PowerSeries.rescale (BSDJacobiTwist.symbol p (size v)) (poly A v) := by
  let : Fact (prime v).Prime := ⟨prime_prime v⟩
  let : Fintype κ := Fintype.ofEquiv (ZMod (prime v)) (residueEquiv v).symm.toEquiv
  obtain ⟨W, hW, hE⟩ := hg
  let := hE
  change W⁄K = A.baseChange K at hW
  unfold poly
  rw [size_eq, twist_baseChange, map_natCast]
  rw [← hW]
  let : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  by_cases hp : prime v ∣ p
  · have hz : BSDJacobiTwist.symbol p (prime v) = 0 := by
      rw [BSDJacobiTwist.symbol_prime h8 hodd, (ZMod.natCast_eq_zero_iff _ _).mpr hp, MulChar.map_zero]
    have hD : ∀ u : Kˣ, IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((u : K)^2*(p : K)) ≠ 1 := by
      exact no_unit_square_mul_of_one v (BSDJacobiTwist.prime_val hsf hp)
    rw [hz, PowerSeries.rescale_zero_apply, factor_odd W _ hD, BSDSmoothFactor.local_good W]
    simp
  have h2 : (2 : κ) ≠ 0 := by
    intro h
    have he := congrArg (residueEquiv v) h
    rw [map_ofNat, map_zero] at he
    exact distinct (p := 2) hodd.symm (by simpa using he)
  have hne : ρ (p : R) ≠ 0 := by
    intro h
    have he := congrArg (residueEquiv v) h
    rw [map_natCast, map_natCast, map_zero] at he
    exact hp ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hχ : quadraticChar κ (ρ (p : R)) = BSDJacobiTwist.symbol p (prime v) := by
    rw [char_transport (residueEquiv v) _ hne, map_natCast, map_natCast, BSDJacobiTwist.symbol_prime h8 hodd]
  rw [← map_natCast (algebraMap R K) p, factor_unit W _ hne h2, hχ, BSDSmoothFactor.local_good W]
  apply rescale_quadratic
  rw [BSDJacobiTwist.symbol_prime h8 hodd]
  exact quadraticChar_sq_one (mt (ZMod.natCast_eq_zero_iff _ _).mp hp)

theorem squarefree_rescales (hsf : Squarefree p) (h8 : p ≡ 1 [MOD 8]) (h : SplitOutsideGood A p) :
    RescalesBy A (twist A (p : ℚ)) (BSDJacobiTwist.symbol p) := by
  intro v
  rcases h (.inr v) with hs | ⟨v', he, ho, hg⟩
  · exact split_factor A v hsf h8 hs
  · cases he
    exact smooth_factor A v hsf h8 ho hg

theorem prime_rescales {r : ℕ} [Fact r.Prime] (h8 : r ≡ 1 [MOD 8]) (h : SplitOutsideGood A r) :
    Rescales A (twist A (r : ℚ)) r := by
  intro v
  have he := squarefree_rescales A (Fact.out : r.Prime).squarefree h8 h v
  rw [BSDJacobiTwist.symbol_cast, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym,
    Int.cast_natCast] at he
  exact he

end BSDPrimeRescale
#print axioms BSDPrimeRescale.squarefree_rescales
#print axioms BSDPrimeRescale.prime_rescales
