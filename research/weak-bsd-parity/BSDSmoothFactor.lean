import BSDModelChange
import BSDTwistTrace

/-! Computing the registered local polynomial from any smooth integral equation. -/
namespace BSDSmoothFactor
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2
open Polynomial
open scoped Classical

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ρ" => IsLocalRing.residue R
local notation "κ" => IsLocalRing.ResidueField R
local notation "v₀" => IsDiscreteValuationRing.maximalIdeal R
local notation "w" => valuation K v₀

theorem minimal_of_bound (W : WeierstrassCurve K) [W.IsIntegral R]
    (hb : ∀ u : Kˣ, w (u : K)^12 * w W.Δ ≤ 1 → w (u : K)^12 * w W.Δ ≤ w W.Δ) :
    W.IsMinimal R := by
  constructor
  constructor
  · simpa using (inferInstance : W.IsIntegral R)
  · intro c hc _
    simp only [one_smul]
    apply Subtype.coe_le_coe.mp
    have he : w (c • W).Δ ≤ 1 := by
      rw [← valuation_Δ_aux_eq_of_isIntegral R]
      exact (valuation_Δ_aux R (c • W)).property
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral]
    rw [variableChange_Δ, map_mul, map_pow] at he ⊢
    exact hb c.u⁻¹ he

theorem valuation_of_smooth (W : WeierstrassCurve R) [(W.map ρ).IsElliptic] :
    w (algebraMap R K W.Δ) = 1 := by
  have h := (W.map ρ).isUnit_Δ.ne_zero
  rw [map_Δ, ne_eq, IsLocalRing.residue_eq_zero_iff] at h
  exact le_antisymm (valuation_le_one v₀ W.Δ)
    (le_of_not_gt (fun ht => h ((valuation_lt_one_iff_mem v₀ W.Δ).mp ht)))

theorem minimal_of_smooth (W : WeierstrassCurve R) [(W.map ρ).IsElliptic] :
    (W⁄K).IsMinimal R := by
  let : (W⁄K).IsIntegral R := ⟨⟨W, rfl⟩⟩
  apply minimal_of_bound
  intro u hu
  have h : w (W⁄K).Δ = 1 := by rw [baseChange, map_Δ, valuation_of_smooth]
  exact hu.trans h.ge

theorem reduction_eq (W : WeierstrassCurve R) [(W⁄K).IsMinimal R] :
    (W⁄K).reduction R = W.map ρ := by
  have he : integralModel R (W⁄K) = W :=
    WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      (baseChange_integralModel_eq R (W⁄K))
  rw [reduction, he]

theorem local_good (W : WeierstrassCurve R) [(W.map ρ).IsElliptic] [Finite κ] :
    (W⁄K).localPolynomial R =
      1 - C (W.map ρ).toAffine.frobeniusTrace * X + C (Nat.card κ : ℤ) * X^2 := by
  let E := W⁄K
  let : E.IsMinimal R := minimal_of_smooth W
  have hg : E.HasGoodReduction R :=
    (hasGoodReduction_iff_isElliptic_reduction R).mpr (by change ((W⁄K).reduction R).IsElliptic; rw [reduction_eq W]; infer_instance)
  let : E.IsElliptic := by
    have h : w E.Δ = 1 := by change w (W⁄K).Δ = _; rw [baseChange, map_Δ, valuation_of_smooth]
    exact ⟨isUnit_iff_ne_zero.mpr (fun he => by rw [he, map_zero] at h; exact zero_ne_one h)⟩
  let c := (E.exists_isMinimal R).choose
  let : IsMinimal R (c • E) := (E.exists_isMinimal R).choose_spec
  have hmg : (E.minimal R).HasGoodReduction R := (minimal_branches_invariant R c).1.mpr hg
  obtain ⟨u, hu⟩ := minimal_change_lifts_unit R (E := E) c
  obtain ⟨V, hV⟩ := integral_variableChange_lift W (integralModel R (E.minimal R)) c u hu
    (baseChange_integralModel_eq R (E.minimal R)).symm
  have hcard := card_good_reduction_of_integral_change (V := E.minimal R) V
    (show E.minimal R = V.map (algebraMap R K) • E from by rw [hV]; rfl) hg
  change (W⁄K).localPolynomial R = _
  change Nat.card (E.minimal R |>.reduction R).toAffine.Point = Nat.card ((W⁄K).reduction R).toAffine.Point at hcard
  rw [reduction_eq W] at hcard
  simp only [localPolynomial, show W⁄K = E from rfl, if_pos hmg, hcard, Affine.frobeniusTrace_eq]

end BSDSmoothFactor
#print axioms BSDSmoothFactor.local_good
