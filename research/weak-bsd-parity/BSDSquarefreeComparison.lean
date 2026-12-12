import BSDPrimeComparison

/-! Squarefree arithmetic progressions preserving the analytic sign and the total norm parity. -/
namespace BSDSquarefreeComparison
open WeierstrassCurve BSDFrickeMellin BSDQuadraticTwist BSDGoodComparison
open BSDPrimeComparison BSDPrimarySelmerExponent BSDPrimaryDivisibleDecomposition BSDTwistRootNumber

variable {E : Affine ℚ} [E.IsElliptic] (M : FrickeModel E)

theorem coefficients (d : ℕ) [NeZero d] (hsf : Squarefree d) (h8 : d ≡ 1 [MOD 8])
    (h : SplitOutsideGood E d) (n : ℕ) :
    ((twist E (d : ℚ)).LFunction n : ℂ) = BSDJacobiTwist.character d n * (E.LFunction n : ℂ) := by
  have he := BSDTwistEuler.integer_coefficients E _
    (BSDPrimeRescale.squarefree_rescales E hsf h8 h) n
  rw [he, Int.cast_mul, BSDJacobiTwist.symbol_cast, BSDJacobiTwist.character_cast]

theorem matching_progression :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ d : ℕ, Squarefree d → d ≡ 1 [MOD k] → Matched M d := by
  obtain ⟨m, hm, h8, h⟩ := BSDSplitTwists.exists_modulus E
  refine ⟨m*(4*M.level), mul_ne_zero hm (mul_ne_zero (by decide) M.level_pos.ne'), ?_⟩
  intro d hsf he
  let : NeZero d := ⟨hsf.ne_zero⟩
  have hm' := he.of_dvd (dvd_mul_right m (4*M.level))
  have h8' := hm'.of_dvd h8
  have hs := h d hm'
  refine ⟨hs, ?_⟩
  intro MT
  let := twist_isElliptic E (Nat.cast_ne_zero.mpr hsf.ne_zero)
  have hodd := BSDJacobiTwist.odd h8'
  exact BSDFrickeFourier.sign_preserved_general M MT (BSDJacobiTwist.character d)
    (BSDJacobiTwist.quadratic d) (BSDJacobiTwist.shift hsf hodd)
    (BSDJacobiTwist.gauss_ne_zero hsf hodd)
    (BSDJacobiTwist.negative_level h8' _ M.level_pos (he.of_dvd (dvd_mul_left (4*M.level) m)))
    (fun n _ => coefficients d hsf h8' hs n)

/-- The remaining analytic input asks for a twist with a simple or nonvanishing central value. -/
def LowOrderTwists : Prop :=
  ∀ (A : Affine ℚ) [A.IsElliptic] (k : ℕ), k ≠ 0 →
    ∃ d : ℕ, Squarefree d ∧ d ≡ 1 [MOD k] ∧
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (twist A (d : ℚ)) L ∧
        (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)

/-- The low-order arithmetic input is confined to curves of analytic rank zero or one. -/
def LowOrderArithmetic : Prop :=
  ∀ (A : Affine ℚ) [A.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation A L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    Finite (twoPrimary A.tateShafarevich) ∧
    meromorphicOrderAt L 1 = (Module.finrank ℤ A.Point : ℕ)

def Duality : Prop :=
  ∀ (A : Affine ℚ) [A.IsElliptic] (d : ℕ) (hs : Squarefree d), SplitOutsideGood A d →
    DualityData A d (Nat.cast_ne_zero.mpr hs.ne_zero)

def EvenSha : Prop :=
  ∀ (A : Affine ℚ) [A.IsElliptic], Even (reducedShaTwoLog A)

theorem matching_sign
    (hmod : ∀ (A : Affine ℚ) [A.IsElliptic], Nonempty (FrickeModel A))
    (hlow : LowOrderTwists) (harith : LowOrderArithmetic) (hdual : Duality) (hsha : EvenSha) :
    -M.eigenvalue = (-1 : ℂ) ^ classicalSelmerCorank E := by
  obtain ⟨k, hk, h⟩ := matching_progression M
  obtain ⟨d, hsf, he, L, hL, h01⟩ := hlow E k hk
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsf.ne_zero
  let T := twist E (d : ℚ)
  let : T.IsElliptic := twist_isElliptic E hd
  obtain ⟨MT⟩ := hmod T
  obtain ⟨hs, hsign⟩ := h d hsf he
  obtain ⟨hfinite, hrank⟩ := harith T L hL h01
  let := hfinite
  have hT := MT.isContinuation BSDEllipticAbsoluteConvergence.solution
  have ho : meromorphicOrderAt MT.continuation 1 = (Module.finrank ℤ T.Point : ℕ) :=
    (meromorphicOrderAt_congr (hT.hasMeromorphicContinuation.unique hL 1)).trans hrank
  have hp := selmer_parity hd hs (hdual E d hsf hs) (hsha E) (hsha T)
  rw [hsign MT, frickeSign_of_rank_agreement T MT ho,
    neg_one_pow_eq_pow_mod_two (classicalSelmerCorank E), hp, ← neg_one_pow_eq_pow_mod_two]

theorem witness
    (hmod : ∀ (A : Affine ℚ) [A.IsElliptic], Nonempty (FrickeModel A))
    (hlow : LowOrderTwists) (harith : LowOrderArithmetic) (hdual : Duality) (hsha : EvenSha) :
    BSDParityWitness.Target :=
  (BSDParityWitness.target_iff_selmer_sign hmod).mpr
    (fun _ _ M => matching_sign M hmod hlow harith hdual hsha)

end BSDSquarefreeComparison
#print axioms BSDSquarefreeComparison.coefficients
#print axioms BSDSquarefreeComparison.matching_progression
#print axioms BSDSquarefreeComparison.witness
