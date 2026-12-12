import BSDInertCorank

/-! Local square conditions suffice for the analytic and arithmetic comparison. -/
namespace BSDLocalSigns
open WeierstrassCurve BSDFrickeMellin BSDQuadraticTwist BSDGoodComparison
open NumberField IsDedekindDomain BSDTwistParity BSDSplitTwists BSDPrimeComparison
open scoped Classical Padic

def LocalSquares (d k : ℕ) : Prop :=
  d ≡ 1 [MOD 8] ∧ ∀ q : ℕ, q.Prime → q ∣ k → ∃ a : ZMod q, a ≠ 0 ∧ a^2 = (d : ZMod q)

variable {d k : ℕ}
theorem LocalSquares.of_dvd (h : LocalSquares d k) {n : ℕ} (hn : n ∣ k) :
    LocalSquares d n := ⟨h.1, fun q hq hqn => h.2 q hq (hqn.trans hn)⟩

theorem at_finite (h : LocalSquares d k) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (Rat.HeightOneSpectrum.primesEquiv v).val ∣ k) :
    ∃ t : Completion (.inr v), t^2 = completionMap (.inr v) (d : ℚ) := by
  let q := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact q.val.Prime := ⟨q.property⟩
  by_cases hq : q.val = 2
  · exact square_at_finite v d h.1 (h.1.of_dvd (show q.val ∣ 8 by rw [hq]; decide))
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv
  obtain ⟨x,hx⟩ := BSDPadicHilbertNorm.exists_square_of_residue_square hq (d : ℤ_[q.val])
    (by rw [map_natCast]; exact h.2 q.val q.property hv)
  refine ⟨e.symm (x : ℚ_[q.val]), ?_⟩
  rw [map_natCast]
  change (e.symm (x : ℚ_[q.val]))^2 = (d : v.adicCompletion ℚ)
  rw [← map_pow, ← PadicInt.coe_pow, hx, PadicInt.coe_natCast, map_natCast]

theorem level [NeZero d] (h : LocalSquares d k) (hk : k ≠ 0) :
    BSDJacobiTwist.character d (-(k : ZMod d)) = 1 := by
  have hneg : BSDJacobiTwist.character d (-1) = 1 := by
    simpa using BSDJacobiTwist.negative_level h.1 1 (by decide) (h.1.of_dvd (by decide))
  have hs : ∀ n : ℕ, n ∣ k → BSDJacobiTwist.symbol d n = 1 := by
    apply induction_on_primes
    · intro hn; exact (hk (zero_dvd_iff.mp hn)).elim
    · intro _; rw [Nat.cast_one, map_one]
    intro q n hq ih hqn
    let : Fact q.Prime := ⟨hq⟩
    rw [Nat.cast_mul, map_mul, ih (dvd_of_mul_left_dvd hqn), mul_one]
    by_cases h2 : q = 2
    · rw [h2, Nat.cast_ofNat, BSDJacobiTwist.symbol_two h.1]
    obtain ⟨a,ha,he⟩ := h.2 q hq (dvd_of_mul_right_dvd hqn)
    rw [BSDJacobiTwist.symbol_prime h.1 h2, ← he, map_pow, quadraticChar_sq_one ha]
  rw [← neg_one_mul, map_mul, hneg, one_mul]
  change (BSDJacobiTwist.symbol d k : ℂ) = 1
  rw [hs k dvd_rfl, Int.cast_one]

theorem split_modulus (A : Affine ℚ) [A.IsElliptic] :
    ∃ k : ℕ, k ≠ 0 ∧ 8 ∣ k ∧ ∀ n : ℕ, LocalSquares n k → SplitOutsideGood A n := by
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
    exact Or.inl (at_finite hn p hd)
  · right
    refine ⟨p, rfl, ?_⟩
    by_contra hb
    exact h ((Set.Finite.mem_toFinset _).mpr hb)


theorem matching {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ n : ℕ, Squarefree n → LocalSquares n k → Matched M n := by
  obtain ⟨m,hm,_,hu⟩ := split_modulus E
  refine ⟨m*M.level, mul_ne_zero hm M.level_pos.ne', ?_⟩
  intro n hsf hn
  let : NeZero n := ⟨hsf.ne_zero⟩
  have hs := hu n (hn.of_dvd (dvd_mul_right _ _))
  refine ⟨hs, ?_⟩
  intro MT
  let := twist_isElliptic E (Nat.cast_ne_zero.mpr hsf.ne_zero)
  have hodd := BSDJacobiTwist.odd hn.1
  exact BSDFrickeFourier.sign_preserved_general M MT (BSDJacobiTwist.character n)
    (BSDJacobiTwist.quadratic n) (BSDJacobiTwist.shift hsf hodd)
    (BSDJacobiTwist.gauss_ne_zero hsf hodd)
    (level (hn.of_dvd (dvd_mul_left _ _)) M.level_pos.ne')
    (fun j _ => BSDSquarefreeComparison.coefficients n hsf hn.1 hs j)

end BSDLocalSigns
#print axioms BSDLocalSigns.matching
#print axioms BSDLocalSigns.level
