import BSDSmoothFactor

/-! Local factors of an odd-characteristic twist of a smooth integral equation. -/
namespace BSDTwistLocalFactor

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open BSDQuadraticTwist BSDSmoothFactor BSDResidueFieldNorm BSDSplitCubic Polynomial
open scoped Classical

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]

local notation "ρ" => IsLocalRing.residue R
local notation "κ" => IsLocalRing.ResidueField R
local notation "v₀" => IsDiscreteValuationRing.maximalIdeal R
local notation "w" => valuation K v₀

theorem twist_model (W : Affine K) (d : K) :
    twist W d = residueTwist W d := by
  ext <;> simp [twist, residueTwist, completeSquareChange, variableChange_def, b₂, b₄, b₆] <;> ring

theorem twist_c4 (W : Affine K) (d : K) : (twist W d).c₄ = d^2*W.c₄ := by
  rw [twist_model]
  simp [residueTwist, c₄, b₂, b₄]
  ring

omit [IsDomain R] [IsDiscreteValuationRing R] in
private def integralTwist (W : WeierstrassCurve R) (d u : R) : WeierstrassCurve R :=
  ⟨0, d*W.b₂*u^2, 0, d^2*W.b₄*u, d^3*W.b₆*u^2⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] [CharZero K] in
private theorem map_integralTwist (W : WeierstrassCurve R) (d u : R) (hu : 2*u = 1)
    (f : R →+* K) : (integralTwist W d u).map f = residueTwist (W.map f) (f d) := by
  have h : (2 : K)*f u = 1 := by simpa only [map_mul, map_one, map_ofNat] using congrArg f hu
  have h₂ : (2 : K) ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have hi : f u = (2 : K)⁻¹ := eq_inv_of_mul_eq_one_right h
  have h4 : (4 : K) = (2 : K)^2 := by norm_num
  ext <;> simp [integralTwist, residueTwist, hi, map_b₂, map_b₄, map_b₆, div_eq_mul_inv, h4, inv_pow]

theorem factor_unit [Fintype κ] [DecidableEq κ] (W : WeierstrassCurve R)
    [(W.map ρ).IsElliptic] (d : R) (hd : ρ d ≠ 0) (h₂ : (2 : κ) ≠ 0) :
    (twist (W⁄K) (algebraMap R K d)).localPolynomial R =
    1 - C (quadraticChar κ (ρ d) * (W.map ρ).toAffine.frobeniusTrace) * X +
      C (Nat.card κ : ℤ) * X^2 := by
  have h : IsUnit (2 : R) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact h₂
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
  let V := integralTwist W d u
  have hv : V.map ρ = residueTwist (W.map ρ) (ρ d) := map_integralTwist W d u hu ρ
  let : (V.map ρ).IsElliptic := hv.symm ▸ residueTwist_elliptic (W.map ρ) hd h₂
  have he : twist (W⁄K) (algebraMap R K d) = V⁄K :=
    (twist_model _ _).trans (map_integralTwist W d u hu (algebraMap R K)).symm
  rw [he, local_good V, hv]
  exact congrArg (fun a : ℤ => 1 - C a * X + C (Nat.card κ : ℤ) * X^2)
    (BSDTwistTrace.trace_twist (W.map ρ) (ρ d) hd h₂)

theorem factor_odd (W : WeierstrassCurve R) [(W.map ρ).IsElliptic] (d : K)
    (hd : ∀ u : Kˣ, w ((u : K)^2*d) ≠ 1) :
    (twist (W⁄K) d).localPolynomial R = 1 := by
  let V := twist (W⁄K) d
  let c := (V.exists_isMinimal R).choose
  let U := V.minimal R
  let a := w (((c.u⁻¹ : Kˣ) : K)^2*d)
  have hΔ : w U.Δ = a^6 := by
    change w (c • twist (W⁄K) d).Δ = _
    rw [variableChange_Δ, twist_discriminant, baseChange, map_Δ, map_mul, map_mul,
      valuation_of_smooth W, mul_one, map_pow, map_pow]
    unfold a
    rw [map_mul, map_pow, mul_pow, ← pow_mul]
  have hle : w U.Δ ≤ 1 := by
    rw [← valuation_Δ_aux_eq_of_isIntegral R]
    exact (valuation_Δ_aux R U).property
  have ha : a < 1 := by
    refine lt_of_le_of_ne ?_ (hd c.u⁻¹)
    by_contra! hh
    exact (not_lt.mpr hle) (hΔ.symm ▸ one_lt_pow₀ hh (by decide : 6 ≠ 0))
  have hc : w U.c₄ = a^2 * w (algebraMap R K W.c₄) := by
    change w (c • twist (W⁄K) d).c₄ = _
    rw [variableChange_c₄, twist_c4, baseChange, map_c₄]
    unfold a
    rw [← map_pow, ← map_mul, mul_pow, ← pow_mul]
    simp only [show 2*2 = 4 by rfl, mul_assoc]
  have hadd : U.HasAdditiveReduction R := by
    refine ⟨?_, ?_⟩
    · rw [hΔ]; exact pow_lt_one₀ zero_le ha (by decide)
    · rw [hc]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valuation_le_one v₀ W.c₄))
        (pow_lt_one₀ zero_le ha (by decide))
  have hg := hadd.not_hasGoodReduction R
  have hm := hadd.not_hasMultiplicativeReduction R
  have hs : ¬ U.HasSplitMultiplicativeReduction R := fun h => hm h.toHasMultiplicativeReduction
  change V.localPolynomial R = _
  simp only [localPolynomial, show V.minimal R = U from rfl, if_neg hg, if_neg hm, if_neg hs]

end BSDTwistLocalFactor
#print axioms BSDTwistLocalFactor.factor_unit
#print axioms BSDTwistLocalFactor.factor_odd

namespace BSDTwistLocalFactor
open WeierstrassCurve BSDQuadraticTwist BSDResidueFieldNorm BSDSplitCubic
open scoped Padic

theorem smooth_unit_model {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W : Affine ℤ_[p])
    [(W.map PadicInt.toZMod).IsElliptic] (u : ℤ_[p]) (hu : IsUnit u) :
    ∃ T : Affine ℤ_[p], twist (W.map (algebraMap ℤ_[p] ℚ_[p])) (algebraMap ℤ_[p] ℚ_[p] u) =
      T.map (algebraMap ℤ_[p] ℚ_[p]) ∧ (T.map PadicInt.toZMod).IsElliptic := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have h := (Fact.out : p.Prime).two_le
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hi : IsUnit (2 : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    change PadicInt.toZMod 2 ≠ 0
    rwa [map_ofNat]
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hi
  refine ⟨integralTwist W u a, (twist_model _ _).trans
    (map_integralTwist W u a ha (algebraMap ℤ_[p] ℚ_[p])).symm, ?_⟩
  change ((integralTwist W u a).map PadicInt.toZMod).IsElliptic
  rw [map_integralTwist W u a ha]
  exact residueTwist_elliptic _ (hu.map PadicInt.toZMod).ne_zero h₂

end BSDTwistLocalFactor
