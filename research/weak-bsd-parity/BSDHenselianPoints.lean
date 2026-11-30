import Mathlib

/-! Lifting nonsingular affine points over Henselian local rings. -/

namespace BSDHenselianPoints

open IsLocalRing Polynomial WeierstrassCurve Affine

variable {R k : Type*} [CommRing R] [HenselianLocalRing R] [Field k]

theorem exists_root_of_simple_reduced_root (residue : R →+* k) (hsurj : Function.Surjective residue)
    (F : R[X]) (hF : F.Monic) (x : k) (h₀ : (F.map residue).eval x = 0)
    (h₁ : (F.map residue).derivative.eval x ≠ 0) : ∃ a : R, residue a = x ∧ F.eval a = 0 := by
  obtain ⟨b, hb⟩ := hsurj x
  have hker := IsLocalRing.ker_eq_maximalIdeal residue hsurj
  have he : F.eval b ∈ maximalIdeal R := by
    rwa [← hker, RingHom.mem_ker, ← eval_map_apply, hb]
  have hd : IsUnit (F.derivative.eval b) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rwa [← hker, RingHom.mem_ker, ← eval_map_apply, ← derivative_map, hb]
  obtain ⟨a, ha, hab⟩ := HenselianLocalRing.is_henselian F hF b he hd
  rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero, hb] at hab
  exact ⟨a, hab, ha⟩

/-- Every nonsingular affine point lifts through a surjective residue map. -/
theorem exists_affine_lift (residue : R →+* k) (hsurj : Function.Surjective residue)
    (W : Affine R) {x y : k} (h : (W.map residue).Nonsingular x y) :
    ∃ a b : R, residue a = x ∧ residue b = y ∧ W.Equation a b := by
  obtain ⟨he, hd⟩ := (nonsingular_iff' x y).mp h
  have heq := (equation_iff' x y).mp he
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq hd
  rcases hd with hx | hy
  · obtain ⟨b, hb⟩ := hsurj y
    let F := Cubic.toPoly ⟨1, W.a₂, W.a₄-W.a₁*b, W.a₆-b^2-W.a₃*b⟩
    have hF : F.Monic := Cubic.monic_of_a_eq_one'
    have h₀ : (F.map residue).eval x = 0 := by
      simp [F, Cubic.toPoly, hb]
      linear_combination -heq
    have h₁ : (F.map residue).derivative.eval x ≠ 0 := by
      convert neg_ne_zero.mpr hx using 1
      simp [F, Cubic.toPoly, hb, derivative_pow, derivative_mul, derivative_add]
      ring
    obtain ⟨a, ha, hab⟩ := exists_root_of_simple_reduced_root residue hsurj F hF x h₀ h₁
    refine ⟨a, b, ha, hb, (equation_iff' a b).mpr ?_⟩
    simp [F, Cubic.toPoly] at hab
    linear_combination -hab
  · obtain ⟨a, ha⟩ := hsurj x
    let F := Cubic.toPoly ⟨0, 1, W.a₁*a+W.a₃, -(a^3+W.a₂*a^2+W.a₄*a+W.a₆)⟩
    have hF : F.Monic := Cubic.monic_of_b_eq_one'
    have h₀ : (F.map residue).eval y = 0 := by
      simp [F, Cubic.toPoly, ha]
      linear_combination heq
    have h₁ : (F.map residue).derivative.eval y ≠ 0 := by
      convert hy using 1
      simp [F, Cubic.toPoly, ha, derivative_pow, derivative_mul, derivative_add]
      ring
    obtain ⟨b, hb, hab⟩ := exists_root_of_simple_reduced_root residue hsurj F hF y h₀ h₁
    refine ⟨a, b, ha, hb, (equation_iff' a b).mpr ?_⟩
    simp [F, Cubic.toPoly] at hab
    linear_combination hab

end BSDHenselianPoints

#print axioms BSDHenselianPoints.exists_affine_lift
