import BSDTwistMoments

/-! A sufficient criterion involving only moments of translates of the original form,
low-order arithmetic, and a finite-place comparison outside the inert family. -/
namespace BSDMomentWitness
open WeierstrassCurve BSDFrickeMellin BSDQuadraticTwist BSDGoodComparison BSDPrimeComparison
open BSDPrimarySelmerExponent BSDTwistRootNumber BSDInertCorank BSDLocalSigns BSDTwistMoments

def MomentInput : Prop :=
  ∀ (A : Affine ℚ) [A.IsElliptic] (M : FrickeModel A) (k : ℕ), k ≠ 0 →
    ∃ (d : ℕ) (_ : NeZero d), Squarefree d ∧ LocalSquares d k ∧ Nonvanishing M d

def ArithmeticInput : Prop :=
  ∀ (A : Affine ℚ) [A.IsElliptic] (d : ℕ), Squarefree d → SplitOutsideGood A d →
    Comparison A d ∧ reducedShaTwoLog A % 2 = reducedShaTwoLog (twist A (d : ℚ)) % 2

variable (hmod : ∀ (A : Affine ℚ) [A.IsElliptic], Nonempty (FrickeModel A))
    (hmom : MomentInput) (hlow : BSDSquarefreeComparison.LowOrderArithmetic) (ha : ArithmeticInput)

include hmod hmom hlow ha in
theorem sign {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E) :
    -M.eigenvalue = (-1 : ℂ) ^ classicalSelmerCorank E := by
  obtain ⟨k,hk,hk'⟩ := matching M
  obtain ⟨d,hd,hsf,hs,hn⟩ := hmom E M k hk
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let T := twist E (d : ℚ)
  let : T.IsElliptic := twist_isElliptic E hd'
  obtain ⟨N⟩ := hmod T
  obtain ⟨hg,hsg⟩ := hk' d hsf hs
  have ho := low_twist M hsf hs.1 hg hn N
  have hN := N.isContinuation BSDEllipticAbsoluteConvergence.solution
  obtain ⟨hf,hr⟩ := hlow T _ hN.hasMeromorphicContinuation ho
  let := hf
  obtain ⟨hc,he⟩ := ha E d hsf hg
  have hp := corank_parity E hg hsf hc he
  rw [hsg N, frickeSign_of_rank_agreement T N hr,
    neg_one_pow_eq_pow_mod_two (classicalSelmerCorank E), hp, ← neg_one_pow_eq_pow_mod_two]

include hmod hmom hlow ha in
theorem witness : BSDParityWitness.Target :=
  (BSDParityWitness.target_iff_selmer_sign hmod).mpr (fun _ _ M => sign hmod hmom hlow ha M)

end BSDMomentWitness
#print axioms BSDMomentWitness.witness
