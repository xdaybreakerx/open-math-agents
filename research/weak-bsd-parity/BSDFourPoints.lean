import BSDResidueDiscriminant
import BSDTwoKummer

/-! The three nonzero geometric points killed by two. -/
namespace BSDFourPoints
open BSDTwoKummer WeierstrassCurve Affine
open scoped Classical

theorem count {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (W : Affine L) [W.IsElliptic] :
    Nat.card {P : W.Point // (2 : ℕ) • P = 0} = 4 := by
  let P := W.twoTorsionPolynomial
  let j := RingHom.id L
  have ha : P.a ≠ 0 := by change (4 : L) ≠ 0; norm_num
  have hd := W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr two_ne_zero)
  have ht : (P.toPoly.map j).Splits := IsAlgClosed.splits _
  obtain ⟨x,y,z,hxyz⟩ := (Cubic.splits_iff_roots_eq_three (φ := j) ha).mp ht
  obtain ⟨hxy,hxz,hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne (φ := j) ha hxyz).mp hd
  have hn : P.toPoly ≠ 0 := by
    have hc : P.toPoly.coeff 3 = 4 := by
      norm_num [P, Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    intro h
    rw [h, Polynomial.coeff_zero] at hc
    norm_num at hc
  have he : {x : L | P.toPoly.IsRoot x} = (↑({x,y,z} : Finset L) : Set L) := by
    ext t
    have ht := congrArg (fun s : Multiset L => t ∈ s) hxyz
    simpa [Cubic.map_roots, j, Polynomial.mem_roots hn] using ht
  have hroot : Nat.card {x : L // P.toPoly.IsRoot x} = 3 := by
    change Nat.card ↥{x : L | P.toPoly.IsRoot x} = 3
    rw [he]
    simp [hxy,hxz,hyz]
  rw [Nat.card_congr (BSDResidueDiscriminant.twoTorsionEquivRoots W two_ne_zero)]
  let := Nat.finite_of_card_ne_zero (hroot ▸ (by decide : 3 ≠ 0))
  rw [Finite.card_option, hroot]

theorem card {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic] :
    Nat.card (TwoPoints W) = 4 := count (W.map (algebraMap K (AlgebraicClosure K)))

end BSDFourPoints
#print axioms BSDFourPoints.card
