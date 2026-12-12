import BSDSmallLevel

/-! Combine analytic tests and arithmetic inputs at the actual rational weak BSD goal. -/
namespace BSDMomentReduction
open WeierstrassCurve HasseWeil BSDFrickeMellin BSDPrimarySelmerExponent
open BSDMomentWitness BSDMomentSeries BSDSquarefreeComparison
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3 (H1 H2 H3)

variable {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E)

def LowRank (E : Affine ℚ) [E.IsElliptic] : Prop :=
  ∀ L, HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : ℕ)

theorem small (h : M.level ≤ 26) (hlow : LowRank E) : Affine.NumberField.WeakBSD E := by
  have hL := (M.isContinuation BSDEllipticAbsoluteConvergence.solution).hasMeromorphicContinuation
  exact ⟨_,hL,hlow _ hL (BSDSmallLevel.order M h hL)⟩

def HigherBounds (M : FrickeModel E) : Prop :=
  26 < M.level → ¬ Pass E (-M.eigenvalue) (Real.sqrt (M.level : ℝ))⁻¹ →
    ∀ a : ℕ, meromorphicOrderAt M.continuation 1 = a → 2 ≤ a →
      a ≤ Module.finrank ℤ E.Point ∧ classicalSelmerCorank E ≤ a + 1

theorem rank_le : Module.finrank ℤ E.Point ≤ classicalSelmerCorank E := by
  rw [← primarySelmerCorank_eq_classicalSelmerCorank, primarySelmerCorank_eq_rank_add_shaTateRank]
  omega

theorem reduce (hlow : LowRank E) (hh : HigherBounds M) (hp : H2) :
    Affine.NumberField.WeakBSD E := by
  have hm := M.isContinuation BSDEllipticAbsoluteConvergence.solution
  have hL := hm.hasMeromorphicContinuation
  obtain ⟨a,ha⟩ := finite_central_order_of_continuation E hm
  refine ⟨_,hL,?_⟩
  by_cases h : a ≤ 1
  · apply hlow _ hL
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> simp_all only [Nat.cast_zero, Nat.cast_one, true_or, or_true]
  have hfail : ¬ Pass E (-M.eigenvalue) (Real.sqrt (M.level : ℝ))⁻¹ := by
    intro ht
    have hs := low_of_series M M.level_pos (reflection_of_slashEigenvalue M.level_pos M.slash_eq) ht
    rw [ha] at hs
    rcases hs with hz|hz
    · exact h (by have : a = 0 := by exact_mod_cast hz
                  omega)
    · exact h (by have : a = 1 := by exact_mod_cast hz
                  omega)
  have hbig : 26 < M.level := lt_of_not_ge fun h => hfail (BSDSmallLevel.pass E _ M.level_pos h)
  obtain ⟨hl,hu⟩ := hh hbig hfail a ha (by omega)
  have hpar := parity_input_iff_classicalSelmerCorank.mp hp E _ a hL ha
  have hle := rank_le (E := E)
  exact ha.trans (congrArg (fun n : ℕ => (n : WithTop ℤ))
    (show a = Module.finrank ℤ E.Point by omega))

theorem weakBSD
    (hmod : ∀ (A : Affine ℚ) [A.IsElliptic], Nonempty (FrickeModel A))
    (hmom : MomentInput) (hlow : LowOrderArithmetic) (ha : ArithmeticInput)
    (hh : ∀ (A : Affine ℚ) [A.IsElliptic] (N : FrickeModel A), HigherBounds N) :
    Affine.NumberField.WeakBSD E := by
  obtain ⟨N⟩ := hmod E
  have hp := (BSDParityWitness.target_iff.mp (BSDMomentWitness.witness hmod hmom hlow ha)).2
  exact reduce N (fun L hL h => (hlow E L hL h).2) (hh E N) hp

end BSDMomentReduction
#print axioms BSDMomentReduction.small
#print axioms BSDMomentReduction.weakBSD
