import BSDPrimeCompletion

/-! Local divisibility for a ramified twist when the special fibre has no nonzero two-torsion. -/
namespace BSDTwistHalving
open WeierstrassCurve Affine BSDQuadraticTwist BSDResidueFieldNorm BSDGoodReductionPoints
open scoped Padic Classical
variable {p : ℕ} [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "res" => (PadicInt.toZMod : I →+* ZMod p)
local notation "f" => (algebraMap I K)

def NoRoot (W : Affine I) : Prop :=
  ∀ a : ZMod p, 4*a^3 + res W.b₂*a^2 + 2*res W.b₄*a + res W.b₆ ≠ 0

variable (W : Affine ℤ_[p]) {d x y : ℚ_[p]}

theorem large (hn : NoRoot (p := p) W) (hd : d ≠ 0) (hv : d.valuation = 1)
    (he : ((2 : K)*y)^2 = 4*x^3 + d*f W.b₂*x^2 + 2*d^2*f W.b₄*x + d^3*f W.b₆) :
    1 < ‖x/d‖ := by
  by_contra! h
  let a : I := ⟨x/d,h⟩
  let b : I := 4*a^3 + W.b₂*a^2 + 2*W.b₄*a + W.b₆
  have hb : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    change res b ≠ 0
    simpa only [b, map_add, map_mul, map_pow, map_ofNat] using hn (res a)
  have he' : (2*y)^2 = d^3 * f b := by
    rw [he]
    simp only [b, map_add, map_mul, map_pow, map_ofNat, show f a = x/d from rfl]
    field_simp
  have hz := congrArg Padic.valuation he'
  have hne := (hb.map f).ne_zero
  have hval : (f b).valuation = 0 := BSDPrimeCompletion.padic_unit_zero b hb
  rw [Padic.valuation_pow, Padic.valuation_mul (pow_ne_zero _ hd) hne,
    Padic.valuation_pow, hv, hval] at hz
  omega

theorem scaled_nonzero (hp : p ≠ 2) (hx : x ≠ 0) (t : I) (ht : res t = 0)
    (htK : f t = d*x⁻¹) :
    4*x^3 + d*f W.b₂*x^2 + 2*d^2*f W.b₄*x + d^3*f W.b₆ ≠ 0 := by
  let b : I := 4 + W.b₂*t + 2*W.b₄*t^2 + W.b₆*t^3
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)
  have hb : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    change res b ≠ 0
    simpa [b, ht, map_ofNat, show (4 : ZMod p) = 2^2 by norm_num] using pow_ne_zero 2 h₂
  convert mul_ne_zero (pow_ne_zero 3 hx) (hb.map f).ne_zero using 1
  simp only [b, map_add, map_mul, map_pow, map_ofNat, htK]
  field_simp

theorem half_large (hp : p ≠ 2) (hd : d ≠ 0) [(W.map res).IsElliptic]
    (hxy : (twist (W.map f) d).Nonsingular x y) (hl : 1 < ‖x/d‖) :
    ∃ Q : (twist (W.map f) d).Point, (2 : ℕ) • Q = Point.some x y hxy := by
    let := genericFibre_isElliptic W
    let := twist_isElliptic (W.map f) hd
    let V := twist (W.map f) d
    have he : (2*y)^2 = 4*x^3 + d*f W.b₂*x^2 + 2*d^2*f W.b₄*x + d^3*f W.b₆ := by
      have eq := (equation_iff _ _).mp hxy.1
      simp only [BSDTwistLocalFactor.twist_model, residueTwist, map_b₂, map_b₄, map_b₆] at eq
      linear_combination 4*eq
    have hx : x ≠ 0 := by intro hz; rw [hz, zero_div, norm_zero] at hl; linarith
    have hlt : ‖d*x⁻¹‖ < 1 := by
      rw [← div_eq_mul_inv, ← inv_div, norm_inv, inv_lt_one₀ (by linarith : 0 < ‖x/d‖)]
      exact hl
    let t : I := ⟨d*x⁻¹, hlt.le⟩
    have ht : res t = 0 := by
      change t ∈ RingHom.ker res
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hlt
    have hne : y - V.negY x y ≠ 0 := by
      have hy := scaled_nonzero W hp hx t ht (d := d) rfl
      rw [← he] at hy
      have hh : y - V.negY x y = 2*y := by
        simp only [V, BSDTwistLocalFactor.twist_model, residueTwist, negY]
        ring
      rw [hh]
      exact fun hz => hy (by rw [hz]; norm_num)
    have h2 : V.b₂ = f W.b₂*d := by
      simp only [V, BSDTwistLocalFactor.twist_model, residueTwist, map_mul, map_add,
        map_pow, map_ofNat, map_a₁, map_a₂, b₂]; ring
    have h4 : V.b₄ = f W.b₄*d^2 := by
      simp only [V, BSDTwistLocalFactor.twist_model, residueTwist, map_mul, map_add,
        map_ofNat, map_a₁, map_a₃, map_a₄, b₄]; ring
    have h6 : V.b₆ = f W.b₆*d^3 := by
      simp only [V, BSDTwistLocalFactor.twist_model, residueTwist, map_mul, map_add,
        map_pow, map_ofNat, map_a₃, map_a₆, b₆]; ring
    have h8 : V.b₈ = f W.b₈*d^4 := by
      simp only [V, BSDTwistLocalFactor.twist_model, residueTwist, map_mul, map_add,
        map_pow, map_ofNat, map_sub, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, b₈, b₂, b₄, b₆]; ring
    obtain ⟨a,b,hQ,_,hh⟩ := half_scaled W V V.isUnit_Δ.ne_zero hp hxy hx hne t ht d rfl h2 h4 h6 h8
    rcases hh with hh | hh
    · exact ⟨_, hh⟩
    · refine ⟨-Point.some a b hQ, ?_⟩
      rw [two_nsmul, ← neg_add, ← two_nsmul, hh, neg_neg]


theorem half (hn : NoRoot W) (hp : p ≠ 2) (hd : d ≠ 0) (hv : d.valuation = 1)
    [(W.map res).IsElliptic] (P : (twist (W.map f) d).Point) :
    ∃ Q : (twist (W.map f) d).Point, (2 : ℕ) • Q = P := by
  let := genericFibre_isElliptic W
  let := twist_isElliptic (W.map f) hd
  cases P with
  | zero => exact ⟨0, nsmul_zero _⟩
  | some x y hxy =>
    have he : (2*y)^2 = 4*x^3 + d*f W.b₂*x^2 + 2*d^2*f W.b₄*x + d^3*f W.b₆ := by
      have eq := (equation_iff _ _).mp hxy.1
      simp only [BSDTwistLocalFactor.twist_model, residueTwist, map_b₂, map_b₄, map_b₆] at eq
      linear_combination 4*eq
    exact half_large W hp hd hxy (large W hn hd hv he)

theorem original_half (hn : NoRoot W) (hp : p ≠ 2) [(W.map res).IsElliptic]
    (P : (W.map f).Point) : ∃ Q : (W.map f).Point, (2 : ℕ) • Q = P := by
  let E := W.map res
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left (Fact.out : p.Prime).ne_one)
  have he : IsEmpty {x : ZMod p // E.twoTorsionPolynomial.toPoly.IsRoot x} := by
    constructor
    rintro ⟨a, ha⟩
    apply hn a
    simpa [E, Polynomial.IsRoot, twoTorsionPolynomial, Cubic.toPoly, map_b₂, map_b₄, map_b₆]
      using ha
  have ht : Subsingleton {Q : E.Point // (2 : ℕ) • Q = 0} :=
    (BSDResidueDiscriminant.twoTorsionEquivRoots E h₂).injective.subsingleton
  have hi : Function.Injective (fun Q : E.Point => (2 : ℕ) • Q) := by
    intro X Y h
    apply sub_eq_zero.mp
    exact congrArg Subtype.val (ht.elim ⟨X - Y, by change (2 : ℕ) • X = (2 : ℕ) • Y at h; rw [two_nsmul, sub_add_sub_comm, ← two_nsmul, ← two_nsmul]; exact sub_eq_zero.mpr h⟩
      ⟨0,nsmul_zero _⟩)
  let g := reductionHom W
  obtain ⟨R,hR⟩ := Finite.surjective_of_injective hi (g P)
  obtain ⟨Q,hQ⟩ := reductionHom_surjective W R
  have hk : P - (2 : ℕ) • Q ∈ g.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, show g Q = R from hQ]
    exact sub_eq_zero.mpr hR.symm
  obtain ⟨T,hT⟩ := (two_nsmul_bijective_on_reduction_kernel W hp).surjective ⟨_,hk⟩
  have hT' : (2 : ℕ) • T.val = P - (2 : ℕ) • Q := congrArg Subtype.val hT
  exact ⟨T.val + Q, by rw [two_nsmul, add_add_add_comm, ← two_nsmul, ← two_nsmul, hT', sub_add_cancel]⟩

end BSDTwistHalving
#print axioms BSDTwistHalving.original_half
#print axioms BSDTwistHalving.half
