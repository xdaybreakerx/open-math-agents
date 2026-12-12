import BSDInertSelmer

/-! The remaining arithmetic obstruction to comparing coranks on the inert family. -/
namespace BSDInertCorank
open WeierstrassCurve BSDPrimarySelmerExponent BSDInertSelmer BSDGoodComparison
open BSDClassicalFiniteSelmer BSDQuadraticTwist BSDCrossPairing
open scoped Classical

variable (A : Affine ℚ) [A.IsElliptic]

theorem torsion {d : ℚ} (hd : d ≠ 0) : rationalTwoLog A = rationalTwoLog (twist A d) := by
  let := twist_isElliptic A hd
  let torsionLog (e : DecidableEq ℚ) (E : Affine ℚ) [E.IsElliptic] : ℕ :=
    letI : DecidableEq ℚ := e
    Nat.log 2 (Nat.card (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).ker)
  have hc : torsionLog (Classical.decEq ℚ) A = torsionLog (Classical.decEq ℚ) (twist A d) :=
    congrArg (Nat.log 2) (Nat.card_congr (rationalTwoTorsionEquiv A hd).toEquiv)
  have he : Classical.decEq ℚ = (inferInstance : DecidableEq ℚ) := Subsingleton.elim _ _
  change torsionLog (inferInstance : DecidableEq ℚ) A = torsionLog inferInstance (twist A d)
  exact Eq.mp (congrArg (fun e => torsionLog e A = torsionLog e (twist A d)) he) hc

theorem dimension_eq : classicalTwoDimension A =
    classicalSelmerCorank A + rationalTwoLog A + reducedShaTwoLog A := by
  rw [classicalTwoDimension_eq_log, ← selmerCard_eq_classical, finiteSelmerLog_eq_corank_add_corrections]

variable {d : ℕ} (h : SplitOutsideGood A d) (hsf : Squarefree d) (hn : Inert A d)

include h hsf hn in
theorem corrected :
    letI : (twist A (d : ℚ)).IsElliptic := twist_isElliptic A (Nat.cast_ne_zero.mpr hsf.ne_zero)
    classicalSelmerCorank A + reducedShaTwoLog A =
    classicalSelmerCorank (twist A (d : ℚ)) + reducedShaTwoLog (twist A (d : ℚ)) := by
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let := twist_isElliptic A hd
  have he := dimension A h hsf hn
  rw [dimension_eq, dimension_eq, ← torsion A hd] at he
  omega

include h hsf hn in
theorem parity_iff :
    letI : (twist A (d : ℚ)).IsElliptic := twist_isElliptic A (Nat.cast_ne_zero.mpr hsf.ne_zero)
    classicalSelmerCorank A % 2 = classicalSelmerCorank (twist A (d : ℚ)) % 2 ↔
    reducedShaTwoLog A % 2 = reducedShaTwoLog (twist A (d : ℚ)) % 2 := by
  let := twist_isElliptic A (Nat.cast_ne_zero.mpr hsf.ne_zero)
  have := corrected A h hsf hn
  omega

def Comparison (A : Affine ℚ) [A.IsElliptic] (d : ℕ) : Prop :=
  Inert A d ∨ ∃ (r : AlgebraicClosure ℚ) (hr : r ≠ 0)
    (hs : r^2 = algebraMap ℚ (AlgebraicClosure ℚ) (d : ℚ)) (hd : (d : ℚ) ≠ 0),
    Reciprocity A hr hs hd

include h hsf in
theorem corank_parity (hc : Comparison A d)
    (ha : reducedShaTwoLog A % 2 = reducedShaTwoLog (twist A (d : ℚ)) % 2) :
    letI : (twist A (d : ℚ)).IsElliptic := twist_isElliptic A (Nat.cast_ne_zero.mpr hsf.ne_zero)
    classicalSelmerCorank A % 2 = classicalSelmerCorank (twist A (d : ℚ)) % 2 := by
  let := twist_isElliptic A (Nat.cast_ne_zero.mpr hsf.ne_zero)
  rcases hc with hi | ⟨r, hr, hs, hd, hrec⟩
  · exact (parity_iff A h hsf hi).mpr ha
  let := twist_isElliptic A hd
  have hp := finite_parity A hr hs hd h hsf hrec
  rw [dimension_eq, dimension_eq, ← torsion A hd] at hp
  omega

end BSDInertCorank
#print axioms BSDInertCorank.corrected
#print axioms BSDInertCorank.parity_iff
#print axioms BSDInertCorank.corank_parity
