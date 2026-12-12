import BSDTwistHalving

/-! Reduction of twisted points at a ramified good odd prime. -/
namespace BSDRamifiedTwist
open WeierstrassCurve Affine BSDQuadraticTwist BSDRamifiedPointNorm BSDRamifiedPadic
open BSDQuadraticNorm BSDGoodReductionPoints BSDUnramifiedPadic
open scoped Padic Classical

theorem ordinate {F : Type*} [Field F] (R : ValuationSubring F) (W : Affine F)
    (h₁ : W.a₁ ∈ R) (h₂ : W.a₂ ∈ R) (h₃ : W.a₃ ∈ R) (h₄ : W.a₄ ∈ R) (h₆ : W.a₆ ∈ R)
    {x y : F} (h : W.Equation x y) (hx : x ∈ R) : y ∈ R := by
  by_contra hy
  have hi := (R.mem_or_inv_mem y).resolve_left hy
  have hn : y ≠ 0 := by rintro rfl; exact hy (zero_mem _)
  have he : y = (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)*y⁻¹ - W.a₁*x - W.a₃ := by
    rw [← (equation_iff x y).mp h]
    field_simp
    ring
  apply hy
  rw [he]
  exact sub_mem (sub_mem (mul_mem (add_mem (add_mem (add_mem (pow_mem hx 3)
    (mul_mem h₂ (pow_mem hx 2))) (mul_mem h₄ hx)) h₆) hi) (mul_mem h₁ hx)) h₃

variable {p : ℕ} [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "res" => (PadicInt.toZMod : I →+* ZMod p)
local notation "i" => (algebraMap I K)
noncomputable local instance (priority := 2000) ramifiedDecidableEq (u : ℤ_[p]ˣ) :
    DecidableEq (Extension (radicand u)) := fun a b => Classical.propDecidable (a = b)

variable (u : ℤ_[p]ˣ)
local notation "D" => (algebraMap ℤ_[p] ℚ_[p] (radicand u))
local notation "L" => (Extension (radicand u))
local notation "R" => (valuationRing u)

theorem dne : D ≠ 0 := by
  intro h
  have hv := radicand_valuation u
  rw [h] at hv
  simp at hv

noncomputable def root : L := ⟨0,1⟩

theorem root_sq : root u ^ 2 = algebraMap K L D := by
  rw [pow_two]
  exact QuadraticAlgebra.omega_mul_omega_eq_mk

theorem root_ne : root u ≠ 0 := by
  intro h
  exact one_ne_zero (α := K) (congrArg QuadraticAlgebra.im h)

theorem root_neg : conjugation D (root u) ≠ root u := by
  intro h
  have he : -(1 : K) = 1 := congrArg QuadraticAlgebra.im h
  exact two_ne_zero (α := K) (by linear_combination -he)

variable (W : Affine ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic]
local notation "V" => (W.map i)
local notation "T" => (twist V D)

noncomputable def embed : (T).Point →+ (V⁄L).Point := by
  let := genericFibre_isElliptic W
  let := twist_isElliptic V (dne u)
  exact (pointEquivTwist V (root_ne u) (root_sq u)).symm.toAddMonoidHom.comp
    (Point.map (W' := T) (Algebra.ofId K L))

noncomputable def reduce : (T).Point →+ (W.map res).Point :=
  (ramifiedReductionHom u W).comp (embed u W)

local instance : (V).IsElliptic := genericFibre_isElliptic W
local instance : (T).IsElliptic := twist_isElliptic V (dne u)

theorem embed_image (P : (T).Point) :
    pointEquivTwist V (root_ne u) (root_sq u) (embed u W P) =
      Point.map (W' := T) (Algebra.ofId K L) P := by
  exact AddEquiv.apply_symm_apply _ _

theorem embed_anti (P : (T).Point) :
    Point.map (W' := V) (conjugation D).toAlgHom (embed u W P) = -embed u W P := by
  have h := pointEquivTwist_action V (root_ne u) (root_sq u) (conjugation D) (embed u W P)
  rw [if_neg (root_neg u), embed_image] at h
  have hf : Point.map (W' := T) (conjugation D).toAlgHom
      (Point.map (W' := T) (Algebra.ofId K L) P) =
      Point.map (W' := T) (Algebra.ofId K L) P :=
    Point.map_baseChange (W' := T) (conjugation D).toAlgHom P
  rw [hf] at h
  apply (pointEquivTwist V (root_ne u) (root_sq u)).injective
  rw [map_neg, embed_image, h, neg_neg]

theorem reduce_two (P : (T).Point) : (2 : ℕ) • reduce u W P = 0 := by
  have h := reduceRamifiedPoint_conjugation u W (embed u W P)
  rw [embed_anti] at h
  change ramifiedReductionHom u W (-embed u W P) = reduce u W P at h
  rw [map_neg] at h
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero]
  exact h

theorem nonzero_of_integral {X Y : L} (h : (V⁄L).Nonsingular X Y) (hx : X ∈ R) :
    reduceRamifiedPoint u W (.some X Y h) ≠ 0 := by
  have hi (a : I) : algebraMap K L (i a) ∈ R :=
    (algebraMap_mem_valuationRing_iff u _).mpr a.property
  have hy := ordinate R (V⁄L) (hi _) (hi _) (hi _) (hi _) (hi _) h.1 hx
  simp only [reduceRamifiedPoint, dif_pos (And.intro hx hy), Point.mk, Point.some_ne_zero,
    ne_eq, not_false_eq_true]

theorem kernel_half (hp : p ≠ 2) (P : (T).Point) (hz : reduce u W P = 0) :
    ∃ Q : (T).Point, (2 : ℕ) • Q = P := by
  cases P with
  | zero => exact ⟨0, by rw [two_nsmul, zero_add]; rfl⟩
  | some x y h =>
    apply BSDTwistHalving.half_large W hp (dne u) h
    by_contra! hl
    have he := embed_image u W (.some x y h)
    change reduceRamifiedPoint u W (embed u W (.some x y h)) = 0 at hz
    erw [Point.map_some (W' := T) (Algebra.ofId K L)] at he
    cases hh : embed u W (.some x y h) with
    | zero =>
      rw [hh, show (Point.zero : (V⁄L).Point) = 0 from rfl, map_zero] at he
      exact Point.some_ne_zero _ he.symm
    | some X Y hXY =>
      rw [hh, (pointEquivTwist_some V (root_ne u) (root_sq u) hXY).choose_spec,
        Point.some.injEq] at he
      have hX : X = algebraMap K L (x/D) := by
        rw [map_div₀, eq_div_iff ((map_ne_zero (algebraMap K L)).mpr (dne u)), mul_comm, ← root_sq]
        exact he.1
      rw [hh] at hz
      exact nonzero_of_integral u W hXY (hX ▸ (algebraMap_mem_valuationRing_iff u _).mpr hl) hz

theorem lift_two (hp : p ≠ 2) (A : (W.map res).Point) (ha : (2 : ℕ) • A = 0) :
    ∃ Q : (V).Point, (2 : ℕ) • Q = 0 ∧ reductionHom W Q = A := by
  obtain ⟨P, hP⟩ := reductionHom_surjective W A
  have hk : (2 : ℕ) • P ∈ (reductionHom W).ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul, hP, ha]
  obtain ⟨B, hB⟩ := (two_nsmul_bijective_on_reduction_kernel W hp).surjective ⟨_, hk⟩
  have he : (2 : ℕ) • B.val = (2 : ℕ) • P := congrArg Subtype.val hB
  exact ⟨P - B.val, by rw [two_nsmul, sub_add_sub_comm, ← two_nsmul, ← two_nsmul, he, sub_self],
    by rw [map_sub, hP, show reductionHom W B.val = 0 from B.property, sub_zero]⟩

theorem lift (hp : p ≠ 2) (A : (W.map res).Point) (ha : (2 : ℕ) • A = 0) :
    ∃ P : (T).Point, reduce u W P = A := by
  obtain ⟨Q,hQ,hA⟩ := lift_two W hp A ha
  let f := Point.map (W' := V) (Algebra.ofId K L)
  let e := pointEquivTwist V (root_ne u) (root_sq u)
  let σ := conjugation D
  have ht : (2 : ℕ) • f Q = 0 := by erw [← map_nsmul, hQ, map_zero]
  have hi : Point.map (W' := V) σ.toAlgHom (f Q) = f Q :=
    Point.map_baseChange (W' := V) σ.toAlgHom Q
  have hf : Point.map (W' := T) σ.toAlgHom (e (f Q)) = e (f Q) :=
    (pointEquivTwist_two_torsion_action V (root_ne u) (root_sq u) σ (f Q) ht).trans
      (congrArg e hi)
  obtain ⟨P,hP⟩ := (basePointsEquivFixed T σ (conjugation_generates D two_ne_zero)).surjective
    ⟨_, (mem_fixed _ _).mpr hf⟩
  have he : embed u W P = f Q := e.injective ((embed_image u W P).trans (congrArg Subtype.val hP))
  exact ⟨P, by change reduceRamifiedPoint u W (embed u W P) = A
               rw [he]
               exact (reduceRamifiedPoint_baseChange u W Q).trans hA⟩

theorem kernel_eq (hp : p ≠ 2) :
    (reduce u W).ker = (nsmulAddMonoidHom (2 : ℕ) : (T).Point →+ (T).Point).range := by
  ext P
  constructor
  · exact kernel_half u W hp P
  · rintro ⟨Q,rfl⟩
    change reduce u W ((2 : ℕ) • Q) = 0
    rw [map_nsmul, reduce_two]

noncomputable def quotientEquiv (hp : p ≠ 2) :
    ((T).Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : (T).Point →+ (T).Point).range) ≃
      {A : (W.map res).Point // (2 : ℕ) • A = 0} := by
  refine ((QuotientAddGroup.quotientAddEquivOfEq (kernel_eq u W hp).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (reduce u W))).toEquiv.trans ?_
  apply Equiv.subtypeEquivRight
  intro A
  constructor
  · rintro ⟨P,rfl⟩
    exact reduce_two u W P
  · exact lift u W hp A

end BSDRamifiedTwist
#print axioms BSDRamifiedTwist.quotientEquiv
