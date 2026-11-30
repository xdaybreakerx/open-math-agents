import BSDQuadraticTwist
import Mathlib.Algebra.Module.ZMod

/-! Norms on elliptic curve points over quadratic extensions. -/

namespace BSDQuadraticNorm

variable {A : Type*} [AddCommGroup A]

/-- The fixed subgroup of an additive involution. -/
def fixed (s : A →+ A) : AddSubgroup A := (s - AddMonoidHom.id A).ker

theorem mem_fixed (s : A →+ A) (P : A) : P ∈ fixed s ↔ s P = P := by
  change s P - P = 0 ↔ s P = P
  exact sub_eq_zero

/-- The norm is the sum of a point and its conjugate, valued in the fixed group. -/
def norm (s : A →+ A) (hs : Function.Involutive s) : A →+ fixed s :=
  (AddMonoidHom.id A + s).codRestrict _ (fun P => by
    apply (mem_fixed s _).mpr
    change s (P + s P) = P + s P
    rw [map_add, hs P, add_comm])

/-- The fixed subgroup modulo norms. -/
abbrev NormQuotient (s : A →+ A) (hs : Function.Involutive s) :=
  fixed s ⧸ (norm s hs).range

theorem norm_on_fixed (s : A →+ A) (hs : Function.Involutive s) (P : fixed s) :
    norm s hs P.val = (2 : ℕ) • P := by
  apply Subtype.ext
  change P.val + s P.val = (2 : ℕ) • P.val
  rw [(mem_fixed s _).mp P.property, two_nsmul]

/-- A proper norm image has index at least two in the fixed subgroup. -/
theorem norm_surjective_of_card_bound [Finite A] (s : A →+ A) (hs : Function.Involutive s)
    (h : Nat.card (fixed s) * Nat.card (norm s hs).ker < 2 * Nat.card A) :
    Function.Surjective (norm s hs) := by
  let n := norm s hs
  by_contra hn
  have hr : n.range ≠ ⊤ := fun he => hn (AddMonoidHom.range_eq_top.mp he)
  have hi : 2 ≤ n.range.index := AddSubgroup.one_lt_index_of_ne_top hr
  have hcard : Nat.card A = Nat.card n.ker * Nat.card n.range := by
    rw [← AddSubgroup.index_ker n, AddSubgroup.card_mul_index]
  apply h.not_ge
  calc
    2 * Nat.card A = 2 * (Nat.card n.ker * Nat.card n.range) := by rw [hcard]
    _ ≤ n.range.index * (Nat.card n.ker * Nat.card n.range) := Nat.mul_le_mul_right _ hi
    _ = Nat.card (fixed s) * Nat.card n.ker := by
      rw [← n.range.index_mul_card]
      ring

/-- Hasse bounds on the fixed points, the kernel of the norm, and the
quadratic-extension points force the norm to be onto for `q ≥ 64`. -/
theorem norm_surjective_of_hasse_bounds [Finite A] (s : A →+ A) (hs : Function.Involutive s)
    (q : ℤ) (hq : 64 ≤ q)
    (hfix : (q + 1 - (Nat.card (fixed s) : ℤ))^2 ≤ 4*q)
    (hker : (q + 1 - (Nat.card (norm s hs).ker : ℤ))^2 ≤ 4*q)
    (hA : (q^2 + 1 - (Nat.card A : ℤ))^2 ≤ 4*q^2) : Function.Surjective (norm s hs) := by
  apply norm_surjective_of_card_bound s hs
  have hupper (n : ℤ) (hn : (q+1-n)^2 ≤ 4*q) : 3*n ≤ 4*q := by
    by_contra! hbad
    have hlt : q < 4*(n-(q+1)) := by linarith
    have hsq := pow_lt_pow_left₀ hlt (by linarith : (0 : ℤ) ≤ q) (show (2 : ℕ) ≠ 0 by decide)
    nlinarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ q-64 by linarith)]
  have hlower : q^2 + 1 - 2*q ≤ (Nat.card A : ℤ) := by
    by_contra! hbad
    have hlt : 2*q < q^2+1-(Nat.card A : ℤ) := by linarith
    have hsq := pow_lt_pow_left₀ hlt (by linarith : (0 : ℤ) ≤ 2*q) (show (2 : ℕ) ≠ 0 by decide)
    nlinarith
  have hmul := mul_le_mul (hupper _ hfix) (hupper _ hker) (by positivity) (by linarith : 0 ≤ 4*q)
  have hgap : (Nat.card (fixed s) : ℤ) * (Nat.card (norm s hs).ker : ℤ) < 2 * (Nat.card A : ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ q-18 by linarith)]
  exact_mod_cast hgap

/-- It suffices to lift norms modulo reduction in the fixed group.
The discrepancy can be corrected by halving it in the fixed kernel. -/
theorem norm_surjective_of_fixed_reduction {B : Type*} [AddCommGroup B]
    (s : A →+ A) (hs : Function.Involutive s) (reduce : fixed s →+ B)
    (hlift : ∀ P : fixed s, ∃ x : A, reduce (norm s hs x) = reduce P)
    (hhalf : Function.Surjective (fun P : reduce.ker => (2 : ℕ) • P)) :
    Function.Surjective (norm s hs) := by
  intro P
  obtain ⟨x, hx⟩ := hlift P
  let e : reduce.ker := ⟨P - norm s hs x, by rw [AddMonoidHom.mem_ker, map_sub, hx, sub_self]⟩
  obtain ⟨y, hy⟩ := hhalf e
  have hy' : (2 : ℕ) • y.val = P - norm s hs x := congrArg Subtype.val hy
  refine ⟨x + y.val.val, ?_⟩
  rw [map_add, norm_on_fixed s hs y.val, hy']
  abel

/-- Halving in the kernel makes reduction identify the two quotients by doubles. -/
noncomputable def quotientDoublesEquivOfReduction {B : Type*} [AddCommGroup B]
    (r : A →+ B) (hsurj : Function.Surjective r)
    (hhalf : Function.Surjective (fun x : r.ker => (2 : ℕ) • x)) :
    (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range) ≃+
      (B ⧸ (nsmulAddMonoidHom (2 : ℕ) : B →+ B).range) := by
  let D := (nsmulAddMonoidHom (2 : ℕ) : B →+ B).range
  let q := QuotientAddGroup.mk' D
  let f := q.comp r
  have hf : Function.Surjective f := (QuotientAddGroup.mk'_surjective D).comp hsurj
  have hker : f.ker = (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range := by
    ext x
    change q (r x) = 0 ↔ ∃ y, (2 : ℕ) • y = x
    rw [show q (r x) = (↑(r x) : B ⧸ D) from rfl, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := hsurj b
      have hxa : r x = (2 : ℕ) • r a := by rw [ha]; exact hb.symm
      let z : r.ker := ⟨x - (2 : ℕ) • a, by
        rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hxa, sub_self]⟩
      obtain ⟨w, hw⟩ := hhalf z
      have hw' : (2 : ℕ) • w.val = x - (2 : ℕ) • a := congrArg Subtype.val hw
      refine ⟨a + w.val, ?_⟩
      rw [nsmul_add, hw']
      abel
    · rintro ⟨y, rfl⟩
      exact ⟨r y, (map_nsmul r 2 y).symm⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

/-- In a finite group the quotient by doubles has the size of the two-torsion subgroup. -/
theorem card_quotientDoubles_eq_card_twoTorsion [Finite A] :
    Nat.card (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range) =
      Nat.card {x : A // (2 : ℕ) • x = 0} :=
  AddSubgroup.index_range (f := (nsmulAddMonoidHom (2 : ℕ) : A →+ A))

/-- With the same residue group on both sides, and conjugation acting
trivially on it, the norm image is exactly the subgroup of doubles. -/
theorem norm_range_eq_doubles_of_trivial_residue_action {B : Type*} [AddCommGroup B]
    (s : A →+ A) (hs : Function.Involutive s) (reduce : A →+ B)
    (hcomm : ∀ x, reduce (s x) = reduce x)
    (hsurj : Function.Surjective (reduce.comp (fixed s).subtype))
    (hhalf : Function.Surjective (fun P : (reduce.comp (fixed s).subtype).ker => (2 : ℕ) • P)) :
    (norm s hs).range = (nsmulAddMonoidHom (2 : ℕ) : fixed s →+ fixed s).range := by
  let r := reduce.comp (fixed s).subtype
  ext P
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hsurj (reduce x)
    have hy' : r y = reduce x := hy
    have hred : r (norm s hs x) = (2 : ℕ) • r y := by
      change reduce (x + s x) = (2 : ℕ) • r y
      rw [map_add, hcomm, hy', two_nsmul]
    let z : r.ker := ⟨norm s hs x - (2 : ℕ) • y, by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hred, sub_self]⟩
    obtain ⟨w, hw⟩ := hhalf z
    have hw' : (2 : ℕ) • w.val = norm s hs x - (2 : ℕ) • y := congrArg Subtype.val hw
    refine ⟨y + w.val, ?_⟩
    change (2 : ℕ) • (y + w.val) = norm s hs x
    rw [nsmul_add, hw']
    abel
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, norm_on_fixed s hs y⟩

/-- A surjective norm on reduction lifts to a surjective norm on points
when doubling is bijective on the kernel of reduction. -/
theorem norm_surjective_of_reduction {B : Type*} [AddCommGroup B]
    (s : A →+ A) (hs : Function.Involutive s) (t : B →+ B) (ht : Function.Involutive t)
    (reduce : A →+ B) (hcomm : ∀ x, reduce (s x) = t (reduce x))
    (hred : Function.Surjective reduce) (hnorm : Function.Surjective (norm t ht))
    (hdouble : Function.Bijective (fun x : reduce.ker => (2 : ℕ) • x)) :
    Function.Surjective (norm s hs) := by
  intro P
  let Q : fixed t := ⟨reduce P.val, (mem_fixed _ _).mpr <| by
    rw [← hcomm, (mem_fixed _ _).mp P.property]⟩
  obtain ⟨y, hy⟩ := hnorm Q
  obtain ⟨x, rfl⟩ := hred y
  let error := P - norm s hs x
  have herror : reduce error.val = 0 := by
    have h := congrArg Subtype.val hy
    change reduce x + t (reduce x) = reduce P.val at h
    change reduce (P.val - (x + s x)) = 0
    rw [map_sub, map_add, hcomm, h, sub_self]
  obtain ⟨z, hz⟩ := hdouble.2 ⟨error.val, herror⟩
  have hzval : (2 : ℕ) • z.val = error.val := congrArg Subtype.val hz
  let sz : reduce.ker := ⟨s z.val, by rw [AddMonoidHom.mem_ker, hcomm, z.property, map_zero]⟩
  have hfix : s z.val = z.val := by
    change sz.val = z.val
    apply congrArg Subtype.val (hdouble.1 ?_)
    apply Subtype.ext
    change (2 : ℕ) • s z.val = (2 : ℕ) • z.val
    rw [← map_nsmul, hzval, (mem_fixed _ _).mp error.property]
  let fixedHalf : fixed s := ⟨z.val, (mem_fixed _ _).mpr hfix⟩
  have hhalf : (2 : ℕ) • fixedHalf = error := Subtype.ext hzval
  refine ⟨x + z.val, ?_⟩
  rw [map_add, norm_on_fixed s hs fixedHalf, hhalf]
  change norm s hs x + (P - norm s hs x) = P
  abel

/-- A preimage under `1 + Frobenius` of a Frobenius-fixed point is
fixed by the square of Frobenius. -/
theorem exists_norm_preimage_fixed_sq (f : A →+ A)
    (h : Function.Surjective (AddMonoidHom.id A + f)) (P : fixed f) :
    ∃ x : A, f (f x) = x ∧ x + f x = P.val := by
  obtain ⟨x, hx⟩ := h P.val
  change x + f x = P.val at hx
  have hfx := congrArg f hx
  rw [map_add, (mem_fixed _ _).mp P.property, ← hx] at hfx
  rw [add_comm x (f x)] at hfx
  exact ⟨x, add_left_cancel hfx, hx⟩

/-- The norm quotient is a vector space over the field of two elements. -/
abbrev normQuotientModule (s : A →+ A) (hs : Function.Involutive s) :
    Module (ZMod 2) (NormQuotient s hs) :=
  QuotientAddGroup.zmodModule (fun P => ⟨P.val, norm_on_fixed s hs P⟩)

/-- The local norm index is finite if the fixed group modulo doubles is finite. -/
theorem finite_normQuotient (s : A →+ A) (hs : Function.Involutive s)
    [Finite (fixed s ⧸ (nsmulAddMonoidHom (2 : ℕ) : fixed s →+ fixed s).range)] :
    Finite (NormQuotient s hs) := by
  let D := (nsmulAddMonoidHom (2 : ℕ) : fixed s →+ fixed s).range
  let N := (norm s hs).range
  have hDN : D ≤ N := by
    rintro _ ⟨P, rfl⟩
    exact ⟨P.val, norm_on_fixed s hs P⟩
  let q := QuotientAddGroup.map D N (AddMonoidHom.id (fixed s)) hDN
  apply Finite.of_surjective q
  intro y
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective N y
  exact ⟨QuotientAddGroup.mk' D P, rfl⟩

section Points

open WeierstrassCurve Affine BSDQuadraticTwist
open scoped Classical

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

section DecidablePoints

variable [DecidableEq F] [DecidableEq L]

omit [DecidableEq F] in
theorem conjugation_involutive (W : Affine F) (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) :
    Function.Involutive (Point.map (W' := W) σ.toAlgHom) := by
  intro P
  rw [Point.map_map]
  have h : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id F L := by
    ext x
    exact congrArg (fun e : L ≃ₐ[F] L => e x) hσ
  rw [h]
  exact WeierstrassCurve.Affine.Point.map_id' P

/-- If the Galois group is generated by conjugation, its fixed points
are exactly the base-field points. -/
noncomputable def basePointsEquivFixed [IsGalois F L] (W : Affine F)
    (σ : L ≃ₐ[F] L) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ) :
    W.Point ≃+ fixed (Point.map (W' := W) σ.toAlgHom) := by
  let i := Algebra.ofId F L
  let f := Point.map (W' := W) i
  let j := f.codRestrict _ (fun P => (mem_fixed _ _).mpr (Point.map_baseChange (W' := W) σ.toAlgHom P))
  refine AddEquiv.ofBijective j ⟨?_, ?_⟩
  · intro P Q h
    exact Point.map_injective i (congrArg Subtype.val h)
  · rintro ⟨P, hP⟩
    have hfix := (mem_fixed _ _).mp hP
    cases P with
    | zero => exact ⟨0, by apply Subtype.ext; rfl⟩
    | some x y h =>
      rw [Point.map_some, Point.some.injEq] at hfix
      have hx : x ∈ Set.range (algebraMap F L) :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun τ => by
          rcases hgen τ with rfl | rfl
          · rfl
          · exact hfix.1)
      have hy : y ∈ Set.range (algebraMap F L) :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun τ => by
          rcases hgen τ with rfl | rfl
          · rfl
          · exact hfix.2)
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have h' : W.Nonsingular a b := (W.baseChange_nonsingular i.injective a b).mp h
      exact ⟨.some a b h', by apply Subtype.ext; rfl⟩

/-- The quadratic norm as a point of the curve over the base field. -/
noncomputable def pointNorm [IsGalois F L] (W : Affine F)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ) :
    (W⁄L).Point →+ W.Point :=
  (basePointsEquivFixed W σ hgen).symm.toAddMonoidHom.comp
    (norm (Point.map (W' := W) σ.toAlgHom) (conjugation_involutive W σ hσ))

theorem baseChange_pointNorm [IsGalois F L] (W : Affine F)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ)
    (P : (W⁄L).Point) :
    Point.map (W' := W) (Algebra.ofId F L) (pointNorm W σ hσ hgen P) =
      P + Point.map (W' := W) σ.toAlgHom P :=
  congrArg Subtype.val ((basePointsEquivFixed W σ hgen).apply_symm_apply
    (norm _ (conjugation_involutive W σ hσ) P))

/-- An equivalence of quadratic extensions that intertwines their
conjugations identifies the images of their point norms. -/
theorem pointNorm_range_eq_of_algEquiv {M : Type*} [Field M] [Algebra F M] [DecidableEq M]
    [IsGalois F L] [IsGalois F M] (W : Affine F) (e : L ≃ₐ[F] M)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hgen : ∀ ψ : L ≃ₐ[F] L, ψ = 1 ∨ ψ = σ)
    (τ : M ≃ₐ[F] M) (hτ : τ * τ = 1) (hgen' : ∀ ψ : M ≃ₐ[F] M, ψ = 1 ∨ ψ = τ)
    (he : ∀ x, e (σ x) = τ (e x)) :
    (pointNorm W σ hσ hgen).range = (pointNorm W τ hτ hgen').range := by
  let f := Point.map (W' := W) e.toAlgHom
  have hcomp : e.toAlgHom.comp σ.toAlgHom = τ.toAlgHom.comp e.toAlgHom := AlgHom.ext he
  have hf : Function.Surjective f := by
    intro Q
    refine ⟨Point.map (W' := W) e.symm.toAlgHom Q, ?_⟩
    change Point.map (W' := W) e.toAlgHom (Point.map (W' := W) e.symm.toAlgHom Q) = Q
    rw [Point.map_map, AlgEquiv.comp_symm, Point.map_id']
  have hn (P : (W⁄L).Point) : pointNorm W σ hσ hgen P = pointNorm W τ hτ hgen' (f P) := by
    apply Point.map_injective (W' := W) (Algebra.ofId F M)
    rw [baseChange_pointNorm]
    rw [← Point.map_baseChange (W' := W) e.toAlgHom (pointNorm W σ hσ hgen P),
      baseChange_pointNorm, map_add]
    change f P + Point.map (W' := W) e.toAlgHom (Point.map (W' := W) σ.toAlgHom P) =
      f P + Point.map (W' := W) τ.toAlgHom (Point.map (W' := W) e.toAlgHom P)
    rw [Point.map_map, Point.map_map, hcomp]
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨f Q, (hn Q).symm⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨R, rfl⟩ := hf Q
    exact ⟨R, hn R⟩

/-- Surjectivity modulo reduction and halving in the base-field kernel
are sufficient for surjectivity of the quadratic point norm. -/
theorem pointNorm_surjective_of_base_reduction [IsGalois F L] (W : Affine F)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ)
    {B : Type*} [AddCommGroup B] (reduce : W.Point →+ B)
    (hlift : ∀ P : W.Point, ∃ Q : (W⁄L).Point, reduce (pointNorm W σ hσ hgen Q) = reduce P)
    (hhalf : Function.Surjective (fun P : reduce.ker => (2 : ℕ) • P)) :
    Function.Surjective (pointNorm W σ hσ hgen) := by
  let e := basePointsEquivFixed W σ hgen
  let s := Point.map (W' := W) σ.toAlgHom
  let hs := conjugation_involutive W σ hσ
  let r := reduce.comp e.symm.toAddMonoidHom
  have hh : Function.Surjective (fun P : r.ker => (2 : ℕ) • P) := by
    intro P
    obtain ⟨Q, hQ⟩ := hhalf ⟨e.symm P.val, P.property⟩
    refine ⟨⟨e Q.val, ?_⟩, Subtype.ext ?_⟩
    · change reduce (e.symm (e Q.val)) = 0
      rw [e.symm_apply_apply]
      exact Q.property
    · have h := congrArg Subtype.val hQ
      change (2 : ℕ) • Q.val = e.symm P.val at h
      change (2 : ℕ) • e Q.val = P.val
      rw [← map_nsmul, h, e.apply_symm_apply]
  have hn := norm_surjective_of_fixed_reduction s hs r (fun P => hlift (e.symm P)) hh
  exact e.symm.surjective.comp hn

/-- A common residue group on which conjugation is trivial makes the
quadratic point norm have image exactly the doubles on the base curve. -/
theorem pointNorm_range_eq_doubles_of_trivial_residue_action [IsGalois F L] (W : Affine F)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ)
    {B : Type*} [AddCommGroup B] (reduceBase : W.Point →+ B) (reduce : (W⁄L).Point →+ B)
    (hbase : ∀ P, reduce (Point.map (W' := W) (Algebra.ofId F L) P) = reduceBase P)
    (hσred : ∀ P, reduce (Point.map (W' := W) σ.toAlgHom P) = reduce P)
    (hsurj : Function.Surjective reduceBase)
    (hhalf : Function.Surjective (fun P : reduceBase.ker => (2 : ℕ) • P)) :
    (pointNorm W σ hσ hgen).range = (nsmulAddMonoidHom (2 : ℕ) : W.Point →+ W.Point).range := by
  let e := basePointsEquivFixed W σ hgen
  let s := Point.map (W' := W) σ.toAlgHom
  let hs := conjugation_involutive W σ hσ
  let r := reduce.comp (fixed s).subtype
  have hr (P : W.Point) : r (e P) = reduceBase P := hbase P
  have hr' (P : fixed s) : r P = reduceBase (e.symm P) := by
    simpa only [e.apply_symm_apply] using hr (e.symm P)
  have hrsurj : Function.Surjective r := by
    intro b
    obtain ⟨P, hP⟩ := hsurj b
    exact ⟨e P, (hr P).trans hP⟩
  have hrhalf : Function.Surjective (fun P : r.ker => (2 : ℕ) • P) := by
    intro P
    obtain ⟨Q, hQ⟩ := hhalf ⟨e.symm P.val, (hr' P.val).symm.trans P.property⟩
    refine ⟨⟨e Q.val, (hr Q.val).trans Q.property⟩, Subtype.ext ?_⟩
    have h := congrArg Subtype.val hQ
    change (2 : ℕ) • Q.val = e.symm P.val at h
    change (2 : ℕ) • e Q.val = P.val
    rw [← map_nsmul, h, e.apply_symm_apply]
  have hN := norm_range_eq_doubles_of_trivial_residue_action s hs reduce hσred hrsurj hrhalf
  ext P
  change (∃ Q, e.symm (norm s hs Q) = P) ↔ ∃ Q : W.Point, (2 : ℕ) • Q = P
  constructor
  · rintro ⟨Q, hQ⟩
    have hmem : e P ∈ (norm s hs).range := ⟨Q, by rw [← hQ, e.apply_symm_apply]⟩
    rw [hN] at hmem
    obtain ⟨R, hR⟩ := hmem
    exact ⟨e.symm R, by rw [← map_nsmul, show (2 : ℕ) • R = e P from hR, e.symm_apply_apply]⟩
  · rintro ⟨Q, rfl⟩
    refine ⟨(e Q).val, ?_⟩
    rw [norm_on_fixed s hs (e Q), map_nsmul, e.symm_apply_apply]

end DecidablePoints

variable [CharZero F] [CharZero L]

/-- Under the twisting isomorphism, the norm on the twist is the difference
of a point and its conjugate on the original curve. -/
theorem norm_on_twist (W : Affine F) [W.IsElliptic] {d : F} {r : L}
    (hr : r ≠ 0) (hs : r^2 = algebraMap F L d)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hneg : σ r = -r) (P : (W⁄L).Point) :
    (norm (Point.map (W' := twist W d) σ.toAlgHom)
      (conjugation_involutive (twist W d) σ hσ) (pointEquivTwist W hr hs P)).val =
      pointEquivTwist W hr hs (P - Point.map (W' := W) σ.toAlgHom P) := by
  have hne : σ r ≠ r := by
    intro he
    have h := he.symm.trans hneg
    have hz : (2 : L)*r = 0 := by linear_combination h
    exact hr ((mul_eq_zero.mp hz).resolve_left two_ne_zero)
  change pointEquivTwist W hr hs P +
    Point.map (W' := twist W d) σ.toAlgHom (pointEquivTwist W hr hs P) = _
  rw [pointEquivTwist_action, if_neg hne, map_sub, sub_eq_add_neg]

end Points

end BSDQuadraticNorm

#print axioms BSDQuadraticNorm.finite_normQuotient
#print axioms BSDQuadraticNorm.norm_surjective_of_hasse_bounds
#print axioms BSDQuadraticNorm.norm_surjective_of_fixed_reduction
#print axioms BSDQuadraticNorm.norm_range_eq_doubles_of_trivial_residue_action
#print axioms BSDQuadraticNorm.quotientDoublesEquivOfReduction
#print axioms BSDQuadraticNorm.card_quotientDoubles_eq_card_twoTorsion
#print axioms BSDQuadraticNorm.norm_surjective_of_reduction
#print axioms BSDQuadraticNorm.exists_norm_preimage_fixed_sq
#print axioms BSDQuadraticNorm.norm_on_twist
#print axioms BSDQuadraticNorm.baseChange_pointNorm
#print axioms BSDQuadraticNorm.pointNorm_range_eq_of_algEquiv
#print axioms BSDQuadraticNorm.pointNorm_surjective_of_base_reduction
#print axioms BSDQuadraticNorm.pointNorm_range_eq_doubles_of_trivial_residue_action
