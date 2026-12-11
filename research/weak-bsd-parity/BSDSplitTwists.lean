import BSDGoodComparison
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Positive prime twist parameters splitting at any prescribed finite set. -/
namespace BSDSplitTwists
open NumberField IsDedekindDomain WeierstrassCurve BSDTwistParity BSDGoodComparison
open scoped Padic Classical

private theorem square_at_prime {q : ℕ} [Fact q.Prime] (n : ℕ)
    (h8 : n ≡ 1 [MOD 8]) (hq : n ≡ 1 [MOD q]) :
    ∃ x : ℤ_[q], x^2 = (n : ℤ_[q]) := by
  by_cases h : q = 2
  · subst q
    apply BSDDyadicHilbertNorm.exists_square_of_modEight _ 1
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h8
    simp only [Nat.cast_one] at h'
    simp [h']
  · apply BSDPadicHilbertNorm.exists_square_of_residue_square h
    refine ⟨1, one_ne_zero, ?_⟩
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hq
    simp only [Nat.cast_one] at h'
    simp [h']

theorem square_at_finite (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)
    (h8 : n ≡ 1 [MOD 8]) (hq : n ≡ 1 [MOD (Rat.HeightOneSpectrum.primesEquiv p).val]) :
    ∃ t : Completion (.inr p), t^2 = completionMap (.inr p) (n : ℚ) := by
  let q := Rat.HeightOneSpectrum.primesEquiv p
  let : Fact q.val.Prime := ⟨q.property⟩
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv p).toAlgEquiv.toRingEquiv
  obtain ⟨x, hx⟩ := square_at_prime (q := q.val) n h8 hq
  refine ⟨e.symm (x : ℚ_[q.val]), ?_⟩
  rw [map_natCast]
  change (e.symm (x : ℚ_[q.val]))^2 = (n : p.adicCompletion ℚ)
  rw [← map_pow, ← PadicInt.coe_pow, hx, PadicInt.coe_natCast, map_natCast]

theorem square_at_infinite (i : InfinitePlace ℚ) (n : ℕ) :
    ∃ t : Completion (.inl i), t^2 = completionMap (.inl i) (n : ℚ) := by
  have hi : i.IsReal := Subsingleton.elim Rat.infinitePlace i ▸ Rat.isReal_infinitePlace
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hi
  refine ⟨e.symm (Real.sqrt n), ?_⟩
  rw [map_natCast]
  change (e.symm (Real.sqrt n))^2 = (n : i.Completion)
  rw [← map_pow, Real.sq_sqrt (Nat.cast_nonneg _), map_natCast]

theorem exists_modulus (A : Affine ℚ) [A.IsElliptic] :
    ∃ k : ℕ, k ≠ 0 ∧ 8 ∣ k ∧ ∀ n : ℕ, n ≡ 1 [MOD k] → SplitOutsideGood A n := by
  let q := fun p : HeightOneSpectrum (𝓞 ℚ) => (Rat.HeightOneSpectrum.primesEquiv p).val
  have hg : ∀ᶠ p : HeightOneSpectrum (𝓞 ℚ) in Filter.cofinite,
      q p ≠ 2 ∧ hasSmoothIntegralModel p (localCurve A (.inr p)) := by
    have hf : {p | q p = 2}.Finite := (Set.finite_singleton (2 : ℕ)).preimage
      (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn
    filter_upwards [hf.eventually_cofinite_notMem, eventually_good_twist_primes A (one_ne_zero : (1 : ℚ) ≠ 0)]
      with p hp he using ⟨hp, he.1⟩
  let S := (Filter.eventually_cofinite.mp hg).toFinset
  let k := 8 * ∏ p ∈ S, q p
  have hk : k ≠ 0 := mul_ne_zero (by decide : (8 : ℕ) ≠ 0)
    (Finset.prod_ne_zero_iff.mpr fun p _ => (Rat.HeightOneSpectrum.primesEquiv p).property.ne_zero)
  have h8 : 8 ∣ k := dvd_mul_right _ _
  refine ⟨k, hk, h8, ?_⟩
  rintro n hn (i | p)
  · exact Or.inl (square_at_infinite i n)
  by_cases h : p ∈ S
  · have hd : q p ∣ k := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem q h) _
    exact Or.inl (square_at_finite p n (hn.of_dvd h8) (hn.of_dvd hd))
  · right
    refine ⟨p, rfl, ?_⟩
    by_contra hb
    exact h ((Set.Finite.mem_toFinset _).mpr hb)

theorem arbitrarily_large_split_primes (A : Affine ℚ) [A.IsElliptic] (bound : ℕ) :
    ∃ n : ℕ, n.Prime ∧ bound < n ∧ SplitOutsideGood A n := by
  obtain ⟨k, hk, _, h⟩ := exists_modulus A
  obtain ⟨n, hn, hb, he⟩ := Nat.exists_prime_gt_modEq_one bound hk
  exact ⟨n, hn, hb, h n he⟩

end BSDSplitTwists
#print axioms BSDSplitTwists.arbitrarily_large_split_primes
