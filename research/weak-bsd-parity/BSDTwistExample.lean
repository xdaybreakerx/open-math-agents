import BSDInertSelmer

/-! A concrete squarefree twist with equal finite two-Selmer groups. -/
namespace BSDTwistExample
open WeierstrassCurve BSDTwistParity BSDGoodComparison BSDPrimeCompletion BSDSplitTwists
open NumberField IsDedekindDomain BSDInertSelmer BSDQuadraticTwist
open scoped Padic Classical

def curve (R : Type*) [CommRing R] : Affine R := ⟨0,0,0,0,2⟩

theorem map_curve {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) :
    (curve R).map f = curve K := by
  ext <;> simp [curve, map_ofNat]

theorem discriminant (R : Type*) [CommRing R] : (curve R).Δ = -(2^6*3^3 : R) := by
  simp [curve, Δ, b₂, b₄, b₆, b₈]
  ring

instance : (curve ℚ).IsElliptic := by
  rw [isElliptic_iff, discriminant, isUnit_iff_ne_zero]; norm_num

theorem smooth {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hp' : p ≠ 3) (e : K ≃+* ZMod p) : (curve K).IsElliptic := by
  have hn (n : ℕ) (h : n.Prime) (hne : p ≠ n) : (n : K) ≠ 0 := by
    intro hz
    have hv := congrArg e hz
    rw [map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at hv
    exact hne (((Nat.dvd_prime h).mp hv).resolve_left (Fact.out : p.Prime).ne_one)
  have h2 : (2 : K) ≠ 0 := by simpa using hn 2 Nat.prime_two hp
  have h3 : (3 : K) ≠ 0 := by simpa using hn 3 Nat.prime_three hp'
  rw [isElliptic_iff, discriminant, isUnit_iff_ne_zero]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))

theorem split : SplitOutsideGood (curve ℚ) 73 := by
  rintro (i|v)
  · left; simpa using square_at_infinite i 73
  let q := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact q.val.Prime := ⟨q.property⟩
  by_cases he : q.val = 2 ∨ q.val = 3
  · left
    have hq : 73 ≡ 1 [MOD q.val] := by rcases he with h|h <;> rw [h] <;> decide
    simpa using square_at_finite v 73 (by decide) hq
  rw [not_or] at he
  right
  refine ⟨v,rfl,he.1,curve (v.adicCompletionIntegers ℚ), ?_, ?_⟩
  · exact (map_curve _).trans (map_curve (completionMap (.inr v))).symm
  · rw [map_curve]
    exact smooth he.1 he.2 (residueEquiv v)

private theorem noRoot73 (q : ℕ) [Fact q.Prime] (h : q = 73) :
    BSDTwistHalving.NoRoot (curve ℤ_[q]) := by
  have test : ∀ a : ZMod 73, 4*a^3 + 8 ≠ 0 := by
    decide +kernel
  subst q
  intro a
  convert test a using 1
  norm_num [curve, b₂, b₄, b₆, map_ofNat]

theorem inert : Inert (curve ℚ) 73 := by
  intro p
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  dsimp only
  intro hd
  have hq : q.val = 73 := ((Nat.dvd_prime (by decide : Nat.Prime 73)).mp hd).resolve_left q.property.ne_one
  refine ⟨curve ℤ_[q.val], ?_, ?_, noRoot73 _ hq⟩
  · unfold localCurve
    rw [map_curve, map_curve, map_curve]
  · rw [map_curve]
    exact smooth (by omega : q.val ≠ 2) (by omega : q.val ≠ 3) (RingEquiv.refl _)

theorem example_dimension :
    BSDClassicalFiniteSelmer.classicalTwoDimension (curve ℚ) =
    BSDClassicalFiniteSelmer.classicalTwoDimension (twist (curve ℚ) 73) := by
  simpa using dimension (curve ℚ) (d := 73) (by simpa using split)
    (by exact (by decide : Nat.Prime 73).squarefree) inert

end BSDTwistExample
#print axioms BSDTwistExample.example_dimension
