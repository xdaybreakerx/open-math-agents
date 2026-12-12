import BSDSplitReciprocity
import BSDMomentReduction

/-! Remove the comparison assumption on split cubic models from the original BSD reduction. -/
namespace BSDRemainingInput
open WeierstrassCurve BSDMomentWitness BSDMomentReduction BSDSquarefreeComparison BSDFrickeMellin
open BSDPrimarySelmerExponent BSDQuadraticTwist BSDInertSelmer BSDGoodComparison BSDInertCorank

def Split (E : Affine ℚ) : Prop :=
  ∃ a b c : ℚ, E = BSDSplitCubic.model a b c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def RemainingComparison : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic], ¬ Split E → ∀ d : ℕ, Squarefree d →
    SplitOutsideGood E d → ¬ Inert E d → Comparison E d

def ShaCorrection : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (d : ℕ), Squarefree d → SplitOutsideGood E d →
    reducedShaTwoLog E % 2 = reducedShaTwoLog (twist E (d : ℚ)) % 2

theorem arithmetic (hc : RemainingComparison) (hs : ShaCorrection) : ArithmeticInput := by
  intro E _ d hsf hg
  refine ⟨?_,hs E d hsf hg⟩
  by_cases he : Split E
  · obtain ⟨a,b,c,hE,hab,hac,hbc⟩ := he
    exact BSDSplitReciprocity.comparison E hE hab hac hbc hg hsf
  by_cases hi : Inert E d
  · exact Or.inl hi
  exact hc E he d hsf hg hi

variable (hmod : ∀ (A : Affine ℚ) [A.IsElliptic], Nonempty (FrickeModel A))
    (hmom : MomentInput) (hlow : LowOrderArithmetic) (hc : RemainingComparison) (hs : ShaCorrection)

include hmod hmom hlow hc hs in
theorem parity : BSDParityWitness.Target :=
  BSDMomentWitness.witness hmod hmom hlow (arithmetic hc hs)

include hmod hmom hlow hc hs in
theorem weakBSD {E : Affine ℚ} [E.IsElliptic]
    (hh : ∀ (A : Affine ℚ) [A.IsElliptic] (N : FrickeModel A), HigherBounds N) :
    Affine.NumberField.WeakBSD E :=
  BSDMomentReduction.weakBSD hmod hmom hlow (arithmetic hc hs) hh

end BSDRemainingInput
#print axioms BSDRemainingInput.parity
#print axioms BSDRemainingInput.weakBSD
