import Mathlib

/-! The square class of a cubic discriminant over an odd prime field,
expressed in terms of the number of rational roots. -/

namespace BSDResidueDiscriminant

open Polynomial

private theorem sign_fin_three (σ : Equiv.Perm (Fin 3)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ Nat.log 2 (1 + Fintype.card {i : Fin 3 // σ i = i}) := by
  revert σ
  decide

private theorem det_three_roots {L : Type*} [Field L] (x y z : L) :
    (Matrix.vandermonde ![x,y,z]).det = -((x-y)*(x-z)*(y-z)) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.vandermonde_apply]
  ring

section PrimeField

variable {p : ℕ} [Fact p.Prime]

local notation "K" => ZMod p
local notation "L" => AlgebraicClosure K
local notation "j" => algebraMap K L

noncomputable local instance : Fintype K := ZMod.fintype p

private noncomputable def frob : L ≃ₐ[K] L := FiniteField.frobeniusAlgEquivOfAlgebraic K L

private theorem frob_fixed_iff (u : L) : frob (p := p) u = u ↔ ∃ a : K, j a = u := by
  rw [show frob (p := p) u = u^p from by
    rw [frob, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]]
  rw [← Subfield.mem_bot_iff_pow_eq_self L p, Subfield.bot_eq_of_zMod_algebra p]
  rfl

private theorem sign_fixed_iff_square {t : K} {δ : L} (hδ : δ^2 = j t) :
    frob (p := p) δ = δ ↔ IsSquare t := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (frob_fixed_iff δ).mp h
    exact ⟨a, (algebraMap K L).injective (by rw [map_mul, ← pow_two, ha, hδ])⟩
  · rintro ⟨a, ha⟩
    have he : δ^2 = (j a)^2 := by rw [hδ, ha, map_mul, pow_two]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h, AlgEquiv.commutes]
    · rw [h, map_neg, AlgEquiv.commutes]

private theorem frob_sign_iff_fixed {δ : L} (hδ : δ ≠ 0) (h₂ : (2 : L) ≠ 0)
    (σ : Equiv.Perm (Fin 3)) (h : frob (p := p) δ = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * δ) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = 1 ↔ frob (p := p) δ = δ := by
  constructor
  · intro he
    rw [h, he, Int.cast_one, one_mul]
  · intro he
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hp | hm
    · simp [hp]
    · rw [hm] at h
      have hn : δ = -δ := by simpa only [he, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] using h
      have hz : (2 : L)*δ = 0 := by linear_combination hn
      exact False.elim (hδ ((mul_eq_zero.mp hz).resolve_left h₂))

/-- For a squarefree cubic over an odd prime field, the discriminant is a
square exactly when the base-field root count is zero or three. -/
theorem isSquare_discr_iff (P : Cubic K) (h₂ : (2 : K) ≠ 0) (ha : P.a ≠ 0) (hd : P.discr ≠ 0) :
    IsSquare P.discr ↔ (-1 : ℤ) ^ Nat.log 2 (1 + Nat.card {u : K // P.toPoly.IsRoot u}) = 1 := by
  classical
  let R := (Cubic.map j P).roots.toFinset
  have hsplit : (P.toPoly.map j).Splits := IsAlgClosed.splits _
  obtain ⟨x,y,z,hxyz⟩ := (Cubic.splits_iff_roots_eq_three (φ := j) ha).mp hsplit
  obtain ⟨hxy,hxz,hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne (φ := j) ha hxyz).mp hd
  let v : Fin 3 → L := ![x,y,z]
  have hv (i : Fin 3) : v i ∈ R := by fin_cases i <;> simp [R,hxyz,v]
  let e : Fin 3 ≃ R := Equiv.ofBijective (fun i => ⟨v i, hv i⟩) ⟨by
    intro i i' he
    have h := congrArg Subtype.val he
    fin_cases i <;> fin_cases i' <;> simp_all [v, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz], by
    rintro ⟨u,hu⟩
    simp [R,hxyz] at hu
    rcases hu with h | h | h
    · exact ⟨0, Subtype.ext h.symm⟩
    · exact ⟨1, Subtype.ext h.symm⟩
    · exact ⟨2, Subtype.ext h.symm⟩⟩
  have hP : P.toPoly ≠ 0 := Cubic.ne_zero_of_a_ne_zero ha
  have hroot (u : L) : u ∈ R ↔ aeval u P.toPoly = 0 := by
    simp [R, Cubic.map_roots, Polynomial.map_ne_zero hP,
      Polynomial.IsRoot, eval_map, aeval_def]
  have hpres (u : R) : frob u.val ∈ R := by
    rw [hroot, aeval_algHom_apply, (hroot _).mp u.property, map_zero]
  let fR : R → R := fun u => ⟨frob u.val, hpres u⟩
  have hinj : Function.Injective fR := fun u t h => Subtype.ext (frob.injective (congrArg Subtype.val h))
  let σ : Equiv.Perm (Fin 3) := (e.trans (Equiv.ofBijective fR ⟨hinj, Finite.surjective_of_injective hinj⟩)).trans e.symm
  have hσ (i : Fin 3) : v (σ i) = frob (v i) := by
    change (e (e.symm (fR (e i)))).val = _
    rw [e.apply_symm_apply]
    rfl
  let δ := j P.a * j P.a * (x-y)*(x-z)*(y-z)
  have hδ : δ^2 = j P.discr := (Cubic.discr_eq_prod_three_roots (φ := j) ha hxyz).symm
  have hδ₀ : δ ≠ 0 := fun he => hd ((algebraMap K L).injective (by rw [← hδ, he, zero_pow (by decide), map_zero]))
  let M := Matrix.vandermonde v
  have hM : M.det = -((x-y)*(x-z)*(y-z)) := det_three_roots x y z
  have hmap : M.map frob.toRingHom = M.submatrix σ id := by
    ext i k
    simp [M, Matrix.vandermonde_apply, hσ]
  have hdet : frob M.det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * M.det := by
    calc
      frob M.det = (M.map frob.toRingHom).det := frob.toRingHom.map_det M
      _ = _ := by rw [hmap, Matrix.det_permute]
  have hsign : frob δ = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * δ := by
    have he : δ = -(j P.a*j P.a)*M.det := by rw [hM]; dsimp [δ]; ring
    rw [he, map_mul, map_neg, map_mul, frob.commutes, hdet]
    ring
  have hfixed (i : Fin 3) : σ i = i ↔ ∃ a : K, j a = v i := by
    rw [← frob_fixed_iff, ← hσ]
    constructor
    · exact congrArg v
    · intro h
      exact e.injective (Subtype.ext h)
  let g (u : {u : K // P.toPoly.IsRoot u}) : {i : Fin 3 // σ i = i} := by
    have hu : j u.val ∈ R := by
      apply (hroot _).mpr
      rw [aeval_algebraMap_apply]
      exact (congrArg j (show aeval u.val P.toPoly = 0 from by
        simpa [aeval_def, Polynomial.IsRoot] using u.property)).trans (map_zero j)
    let i := e.symm ⟨j u.val, hu⟩
    have hi : v i = j u.val := congrArg Subtype.val (e.apply_symm_apply _)
    exact ⟨i, (hfixed i).mpr ⟨u.val, hi.symm⟩⟩
  have hg (u : {u : K // P.toPoly.IsRoot u}) : v (g u).val = j u.val :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have hi : Function.Injective g := by
    intro u w h
    apply Subtype.ext ((algebraMap K L).injective ?_)
    exact (hg u).symm.trans ((congrArg (fun i : {i // σ i = i} => v i.val) h).trans (hg w))
  have hsu : Function.Surjective g := by
    intro i
    obtain ⟨u, hu⟩ := (hfixed i.val).mp i.property
    have hr : P.toPoly.IsRoot u := by
      have h := (hroot _).mp (hv i.val)
      rw [← hu, aeval_algebraMap_apply] at h
      exact (algebraMap K L).injective (h.trans (map_zero j).symm)
    refine ⟨⟨u,hr⟩, Subtype.ext (e.injective (Subtype.ext ?_))⟩
    exact (hg ⟨u,hr⟩).trans hu
  have hcard : Nat.card {u : K // P.toPoly.IsRoot u} = Fintype.card {i : Fin 3 // σ i = i} :=
    (Nat.card_congr (Equiv.ofBijective g ⟨hi,hsu⟩)).trans (Nat.card_eq_fintype_card)
  rw [hcard, ← sign_fin_three]
  have h₂L : (2 : L) ≠ 0 := by simpa only [map_ofNat, map_zero] using (algebraMap K L).injective.ne h₂
  exact (sign_fixed_iff_square hδ).symm.trans (frob_sign_iff_fixed hδ₀ h₂L σ hsign).symm

end PrimeField

section TorsionPoints

open WeierstrassCurve Affine

variable {F : Type*} [Field F] [DecidableEq F] (W : Affine F)

omit [DecidableEq F] in
private theorem twoTorsion_eval_equation (h₂ : (2 : F) ≠ 0) (x y : F) :
    W.Equation x y ↔ (2*y + W.a₁*x + W.a₃)^2 = W.twoTorsionPolynomial.toPoly.eval x := by
  rw [equation_iff']
  have he : (2*y + W.a₁*x + W.a₃)^2 - W.twoTorsionPolynomial.toPoly.eval x =
      4 * (y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) := by
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, b₂, b₄, b₆]
    ring
  constructor
  · intro h
    exact sub_eq_zero.mp (he.trans (by rw [h,mul_zero]))
  · intro h
    have h₄ : (4 : F) ≠ 0 := by rw [show (4 : F) = 2^2 by norm_num]; exact pow_ne_zero _ h₂
    exact (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h))).resolve_left h₄

private theorem torsion_y_line {x y : F} (h : W.Nonsingular x y)
    (hz : (2 : ℕ) • (Point.some x y h : W.Point) = 0) : 2*y + W.a₁*x + W.a₃ = 0 := by
  have hy : y = W.negY x y := by
    by_contra he
    rw [two_nsmul, Point.add_self_of_Y_ne he] at hz
    exact Point.some_ne_zero _ hz
  unfold negY at hy
  linear_combination hy

private def torsionRoot (h₂ : (2 : F) ≠ 0) :
    {P : W.Point // (2 : ℕ) • P = 0} → Option {x : F // W.twoTorsionPolynomial.toPoly.IsRoot x}
  | ⟨.zero, _⟩ => none
  | ⟨.some x y h, hz⟩ => some ⟨x, by
      have hq := (twoTorsion_eval_equation W h₂ x y).mp h.1
      rw [torsion_y_line W h hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hq
      exact hq.symm⟩

/-- In odd characteristic the affine points of order two are classified
by their abscissae, which are precisely the roots of the two-torsion cubic. -/
noncomputable def twoTorsionEquivRoots [W.IsElliptic] (h₂ : (2 : F) ≠ 0) :
    {P : W.Point // (2 : ℕ) • P = 0} ≃ Option {x : F // W.twoTorsionPolynomial.toPoly.IsRoot x} := by
  apply Equiv.ofBijective (torsionRoot W h₂)
  constructor
  · rintro ⟨P,hP⟩ ⟨Q,hQ⟩ h
    apply Subtype.ext
    cases P with
    | zero => cases Q <;> first | rfl | cases h
    | some x y hp =>
      cases Q with
      | zero => cases h
      | some x' y' hq =>
        have hx : x = x' := congrArg Subtype.val (Option.some.inj h)
        subst x'
        have hy : y = y' := by
          apply mul_left_cancel₀ h₂
          linear_combination torsion_y_line W hp hP - torsion_y_line W hq hQ
        subst y'
        rfl
  · rintro (_ | ⟨x,hx⟩)
    · exact ⟨⟨0, by simp⟩, rfl⟩
    · let y := -(W.a₁*x + W.a₃)/2
      have hy : 2*y + W.a₁*x + W.a₃ = 0 := by dsimp [y]; field_simp; ring
      have hE : W.Equation x y := (twoTorsion_eval_equation W h₂ x y).mpr (by
        rw [hy,zero_pow (by decide : (2 : ℕ) ≠ 0), show W.twoTorsionPolynomial.toPoly.eval x = 0 from hx])
      have hns := W.equation_iff_nonsingular.mp hE
      have hp : y = W.negY x y := by unfold negY; linear_combination hy
      exact ⟨⟨.some x y hns, (two_nsmul _).trans (Point.add_self_of_Y_eq hp)⟩, rfl⟩

end TorsionPoints

open WeierstrassCurve in
/-- For the reduction of an elliptic curve at an odd rational prime,
the discriminant's square class is the sign of the log-size of its two-torsion. -/
theorem isSquare_ellipticDiscriminant_iff {p : ℕ} [Fact p.Prime] (W : Affine (ZMod p)) [W.IsElliptic]
    (h₂ : (2 : ZMod p) ≠ 0) :
    IsSquare W.Δ ↔ (-1 : ℤ) ^ Nat.log 2 (Nat.card {P : W.Point // (2 : ℕ) • P = 0}) = 1 := by
  have h₄ : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2^2 by norm_num]; exact pow_ne_zero _ h₂
  have hmul : IsSquare W.twoTorsionPolynomial.discr ↔ IsSquare W.Δ := by
    rw [W.twoTorsionPolynomial_discr]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨a/4, ?_⟩
      field_simp
      linear_combination ha
    · rintro ⟨a,ha⟩
      refine ⟨4*a, ?_⟩
      rw [ha]
      ring
  have hcard := Nat.card_congr (twoTorsionEquivRoots W h₂)
  rw [Finite.card_option, add_comm _ 1] at hcard
  rw [← hmul, hcard]
  exact isSquare_discr_iff W.twoTorsionPolynomial h₂ h₄
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr h₂))

open WeierstrassCurve in
/-- The quadratic character of the discriminant is the sign determined
by the dimension of the residue two-torsion. -/
theorem ellipticDiscriminant_character_eq {p : ℕ} [Fact p.Prime] (W : Affine (ZMod p)) [W.IsElliptic]
    (h₂ : (2 : ZMod p) ≠ 0) :
    quadraticChar (ZMod p) W.Δ = (-1 : ℤ) ^ Nat.log 2 (Nat.card {P : W.Point // (2 : ℕ) • P = 0}) := by
  have hΔ := W.isUnit_Δ.ne_zero
  have h := (quadraticChar_one_iff_isSquare hΔ).trans (isSquare_ellipticDiscriminant_iff W h₂)
  rcases Nat.even_or_odd (Nat.log 2 (Nat.card {P : W.Point // (2 : ℕ) • P = 0})) with he | ho
  · exact (h.mpr he.neg_one_pow).trans he.neg_one_pow.symm
  · have hn : quadraticChar (ZMod p) W.Δ ≠ 1 := fun he => by have hh := h.mp he; rw [ho.neg_one_pow] at hh; omega
    exact ((quadraticChar_eq_neg_one_iff_not_one hΔ).mpr hn).trans ho.neg_one_pow.symm

end BSDResidueDiscriminant

#print axioms BSDResidueDiscriminant.isSquare_discr_iff
#print axioms BSDResidueDiscriminant.isSquare_ellipticDiscriminant_iff
#print axioms BSDResidueDiscriminant.ellipticDiscriminant_character_eq
