import BSDPrimeRescale
import BSDParityWitness

/-! Simultaneous analytic and local norm comparisons for a progression of prime twists. -/
namespace BSDPrimeComparison
open WeierstrassCurve BSDFrickeMellin BSDQuadraticTwist BSDGoodComparison
open BSDPrimeTwistSign BSDTwistParity BSDTwoKummer BSDLocalKummerCohomology
open BSDPrimarySelmerExponent BSDPrimaryDivisibleDecomposition BSDTwistRootNumber
open scoped Classical

local instance (v : BSDTwistParity.Place) : CharZero (Completion v) :=
  charZero_of_injective_ringHom (completionMap v).injective
noncomputable local instance {K : Type*} [Field K] (E : Affine K) : Module (ZMod 2) (H1 E) :=
  cohomologyModule E

variable {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E)

theorem sign_of_split {p : ℕ} [Fact p.Prime] (h8 : p ≡ 1 [MOD 8])
    (h : SplitOutsideGood E p) (hN : character p (-(M.level : ZMod p)) = 1)
    (MT : FrickeModel (twist E (p : ℚ))) : -M.eigenvalue = -MT.eigenvalue := by
  let := twist_isElliptic E (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hp : p ≠ 2 := by intro he; subst p; exact (by decide : ¬ 2 ≡ 1 [MOD 8]) h8
  exact BSDFrickeFourier.sign_preserved M MT (character p) (quadratic p) (nontrivial hp) hN
    (fun n _ => BSDTwistEuler.coefficients E _ (BSDPrimeRescale.prime_rescales E h8 h) n)

def Matched (M : FrickeModel E) (p : ℕ) : Prop :=
  SplitOutsideGood E p ∧ ∀ MT : FrickeModel (twist E (p : ℚ)), -M.eigenvalue = -MT.eigenvalue

theorem matching_progression :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ≡ 1 [MOD k] → Matched M p := by
  obtain ⟨k, hk, h⟩ := progression M
  refine ⟨k, hk, ?_⟩
  intro p hp he
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h8, hs, hN⟩ := h p he
  exact ⟨hs, sign_of_split M h8 hs hN⟩

theorem arbitrarily_large_matched (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ Matched M p := by
  obtain ⟨k, hk, h⟩ := matching_progression M
  obtain ⟨p, hp, hn, he⟩ := Nat.exists_prime_gt_modEq_one n hk
  exact ⟨p, hp, hn, h p hp he⟩

theorem analytic_parity {p : ℕ} (h : Matched M p)
    (MT : FrickeModel (twist E (p : ℚ))) (hp : p.Prime) :
    ∃ a b : ℕ, meromorphicOrderAt M.continuation 1 = a ∧
      meromorphicOrderAt MT.continuation 1 = b ∧ a % 2 = b % 2 := by
  let := twist_isElliptic E (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hM := M.isContinuation BSDEllipticAbsoluteConvergence.solution
  have hT := MT.isContinuation BSDEllipticAbsoluteConvergence.solution
  obtain ⟨a, ha⟩ := finite_central_order_of_continuation E hM
  obtain ⟨b, hb⟩ := finite_central_order_of_continuation _ hT
  refine ⟨a, b, ha, hb, ?_⟩
  have he := h.2 MT
  rw [M.sign_eq_order_parity hM.hasMeromorphicContinuation ha,
    MT.sign_eq_order_parity hT.hasMeromorphicContinuation hb,
    neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b] at he
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h₁ | h₁ <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with h₂ | h₂ <;>
    rw [h₁, h₂] at he ⊢ <;> norm_num at he

/-- The arithmetic comparison still needs global duality and the reduced Sha parity. -/
def DualityData (E : Affine ℚ) [E.IsElliptic] (d : ℚ) (hd : d ≠ 0) : Prop :=
  ∃ (r : AlgebraicClosure ℚ) (hr : r ≠ 0) (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) d)
    (S : Finset BSDTwistParity.Place)
    (q : ∀ v : S, QuadraticForm (ZMod 2) (H1 (localCurve E v.val))),
    (∀ v ∉ S, twistedCondition E hr hs hd v = originalSubmodule (localCurve E v)) ∧
    (∀ v, (BSDMetabolicParity.polarForm (q v)).Nondegenerate) ∧
    (∀ v : S, BSDMetabolicParity.Lagrangian (q v) (originalSubmodule (localCurve E v.val))) ∧
    (∀ v : S, BSDMetabolicParity.Lagrangian (q v) (twistedCondition E hr hs hd v.val)) ∧
    BSDMetabolicParity.Lagrangian (QuadraticMap.pi q) (finiteLocalization E S).range

theorem selmer_parity {d : ℚ} (hd : d ≠ 0) (h : SplitOutsideGood E d)
    (hdual : DualityData E d hd) (hsha : Even (reducedShaTwoLog E)) :
    letI : (twist E d).IsElliptic := twist_isElliptic E hd
    Even (reducedShaTwoLog (twist E d)) →
    classicalSelmerCorank E % 2 = classicalSelmerCorank (twist E d) % 2 := by
  let := twist_isElliptic E hd
  intro ht
  obtain ⟨r, hr, hs, S, q, hout, hnd, hx, hy, hg⟩ := hdual
  have hp := corank_parity_difference E hr hs hd S hout q hnd hx hy hg hsha ht
  rw [even_total_norm E hr hs hd h S hout] at hp
  omega

end BSDPrimeComparison
#print axioms BSDPrimeComparison.matching_progression
#print axioms BSDPrimeComparison.arbitrarily_large_matched
#print axioms BSDPrimeComparison.analytic_parity
#print axioms BSDPrimeComparison.selmer_parity
