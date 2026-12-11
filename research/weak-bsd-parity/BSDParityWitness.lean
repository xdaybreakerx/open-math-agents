import BSDParityTarget
import BSDTwistRootNumber

/-! Characterize the analytic witness in the new rational BSD parity reduction. -/

namespace BSDParityWitness
open Filter HasseWeil WeierstrassCurve BSDFrickeMellin BSDParityFunctionalEquation
open BSDPrimarySelmerExponent BSDRegisteredSelmerGrowth BSDTwistRootNumber BSDQuadraticTwist
open scoped Topology

abbrev Target := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H2_R1.H1

theorem witness_iff (n : WithTop ℤ) (r : ℕ) :
    (∃ G : ℂ → ℂ, AnalyticAt ℂ G 1 ∧ meromorphicOrderAt G 1 = n ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), G (2-z) = (-1 : ℂ)^r * G z) ↔
    0 ≤ n ∧ ∀ a : ℕ, n = a → r % 2 = a % 2 := by
  constructor
  · rintro ⟨G, hg, ho, he⟩
    exact ⟨ho ▸ hg.meromorphicOrderAt_nonneg, fun a ha =>
      order_parity_of_sign hg (ho.trans ha) (he.filter_mono nhdsWithin_le_nhds)⟩
  rintro ⟨hn, hp⟩
  cases n with
  | top =>
    exact ⟨fun _ => 0, analyticAt_const, by simp [meromorphicOrderAt_const], by simp⟩
  | coe k =>
    have hk : 0 ≤ k := by exact_mod_cast hn
    have ha : (k : WithTop ℤ) = (k.toNat : WithTop ℤ) := by
      exact_mod_cast (Int.toNat_of_nonneg hk).symm
    refine ⟨fun z => (z - 1)^k.toNat, (analyticAt_id.sub analyticAt_const).pow _,
      meromorphicOrderAt_pow_id_sub_const.trans ha.symm, Eventually.of_forall fun z => ?_⟩
    dsimp
    rw [show 2 - z - 1 = (-1 : ℂ) * (z - 1) by ring, mul_pow,
      neg_one_pow_eq_pow_mod_two r, hp _ ha, ← neg_one_pow_eq_pow_mod_two]

theorem target_iff : Target ↔
    (∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), HasMeromorphicContinuation E L →
      0 ≤ meromorphicOrderAt L 1) ∧
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  constructor
  · intro h
    exact ⟨fun E _ L hL => ((witness_iff _ (growthExponent E)).mp (h E L hL)).1,
      fun E _ L a hL ha => ((witness_iff _ (growthExponent E)).mp (h E L hL)).2 a ha⟩
  rintro ⟨hn, hp⟩ E _ L hL
  exact (witness_iff _ (growthExponent E)).mpr ⟨hn E L hL, fun a => hp E L a hL⟩

end BSDParityWitness
#print axioms BSDParityWitness.target_iff

namespace BSDParityWitness
open HasseWeil WeierstrassCurve BSDFrickeMellin BSDParityFunctionalEquation
open BSDPrimarySelmerExponent BSDRegisteredSelmerGrowth BSDTwistRootNumber

theorem no_pole_of_model {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E)
    {L : ℂ → ℂ} (hL : HasMeromorphicContinuation E L) : 0 ≤ meromorphicOrderAt L 1 := by
  have hM := M.isContinuation BSDEllipticAbsoluteConvergence.solution
  rw [← meromorphicOrderAt_congr (hM.hasMeromorphicContinuation.unique hL 1)]
  exact (hM.1 1).meromorphicOrderAt_nonneg

/-- With modularity supplied, the witness problem is precisely the classical sign problem. -/
theorem target_iff_selmer_sign
    (hmod : ∀ (E : Affine ℚ) [E.IsElliptic], Nonempty (FrickeModel E)) :
    Target ↔ ∀ (E : Affine ℚ) [E.IsElliptic] (M : FrickeModel E),
      -M.eigenvalue = (-1 : ℂ) ^ classicalSelmerCorank E := by
  constructor
  · intro ht E _ M
    have hM := M.isContinuation BSDEllipticAbsoluteConvergence.solution
    obtain ⟨a, ha⟩ := finite_central_order_of_continuation E hM
    have hp := parity_input_iff_classicalSelmerCorank.mp (target_iff.mp ht).2
      E _ a hM.hasMeromorphicContinuation ha
    rw [M.sign_eq_order_parity hM.hasMeromorphicContinuation ha,
      neg_one_pow_eq_pow_mod_two (classicalSelmerCorank E), hp, ← neg_one_pow_eq_pow_mod_two]
  · intro hs
    exact target_iff.mpr ⟨fun E _ _ hL => no_pole_of_model (hmod E).some hL,
      parity_input_of_fricke_model hmod hs⟩

theorem target_of_twists
    (hmod : ∀ (E : Affine ℚ) [E.IsElliptic], Nonempty (FrickeModel E))
    (ht : ∀ (E : Affine ℚ) [E.IsElliptic] (M : FrickeModel E), HasParityTwist E M) :
    Target :=
  target_iff.mpr ⟨fun E _ _ hL => no_pole_of_model (hmod E).some hL,
    parity_input_of_twists hmod ht⟩

end BSDParityWitness
#print axioms BSDParityWitness.target_iff_selmer_sign
#print axioms BSDParityWitness.target_of_twists
