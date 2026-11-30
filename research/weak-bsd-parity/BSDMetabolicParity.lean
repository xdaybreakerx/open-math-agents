import BSDAlternatingPrimaryPairing
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! Parity of intersections of Lagrangian subspaces in a quadratic space
over the field with two elements. -/

namespace BSDMetabolicParity

open LinearMap Module Submodule
open BSDAlternatingPrimaryPairing (RationalModIntegers)

local notation "𝔽₂" => ZMod 2

private noncomputable def halfCircle : RationalModIntegers := (↑((1 : ℚ) / 2) : RationalModIntegers)

private theorem order_halfCircle : addOrderOf halfCircle = 2 :=
  AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (by decide)

private noncomputable def twoToCircle : 𝔽₂ →+ RationalModIntegers :=
  ZMod.lift 2 ⟨
    { toFun := fun n : ℤ => n • halfCircle
      map_zero' := zero_zsmul _
      map_add' := fun m n => add_zsmul _ m n },
    by change (2 : ℤ) • halfCircle = 0
       exact addOrderOf_dvd_iff_zsmul_eq_zero.mp (by rw [order_halfCircle]; exact dvd_rfl)⟩

private theorem twoToCircle_injective : Function.Injective twoToCircle := by
  unfold twoToCircle
  apply (ZMod.lift_injective (n := 2)).mpr
  intro m hm
  change m • halfCircle = 0 at hm
  have he := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm
  rw [order_halfCircle] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mpr he

variable {V : Type*} [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V]

private theorem even_finrank_of_alternating (C : LinearMap.BilinForm 𝔽₂ V) (ha : C.IsAlt)
    (hnd : ∀ x, (∀ y, C x y = 0) → x = 0) : Even (finrank 𝔽₂ V) := by
  have hcard : Nat.card V = 2 ^ finrank 𝔽₂ V := by
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod]
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  let b : BSDAlternatingPrimaryPairing.Pairing V :=
    { toFun := fun x => twoToCircle.comp (C x).toAddMonoidHom
      map_zero' := by ext y; simp
      map_add' := by intro x y; ext z; simp }
  have hp : IsPGroup 2 (Multiplicative V) := by
    intro x
    exact ⟨1, ZModModule.char_nsmul_eq_zero 2 (Multiplicative.toAdd x)⟩
  have hb : BSDAlternatingPrimaryPairing.Alternating b := fun x => by
    change twoToCircle (C x x) = 0
    rw [ha x, map_zero]
  have hnb : BSDAlternatingPrimaryPairing.Nondegenerate b := by
    intro x hx
    apply hnd x
    intro y
    apply twoToCircle_injective
    rw [map_zero]
    exact hx y
  obtain ⟨k, hk⟩ := BSDAlternatingPrimaryPairing.card_eq_even_two_pow hp b hb hnb
  rw [hcard] at hk
  exact ⟨k, (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hk).trans (two_mul k)⟩

private theorem even_rank_alternating (C : LinearMap.BilinForm 𝔽₂ V) (ha : C.IsAlt) :
    Even (finrank 𝔽₂ V - finrank 𝔽₂ C.ker) := by
  obtain ⟨U, hU⟩ := C.ker.exists_isCompl
  have he := Submodule.finrank_add_eq_of_isCompl hU
  have hnd (x : U) (hx : ∀ y : U, C.restrict U x y = 0) : x = 0 := by
    have hrad : x.val ∈ C.ker := by
      apply LinearMap.mem_ker.mpr
      ext z
      have hz : z ∈ C.ker ⊔ U := hU.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨a, ha', b, hb, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add, show C x.val b = 0 from hx ⟨b, hb⟩, add_zero]
      apply ha.isRefl
      have ha0 : C a = 0 := LinearMap.mem_ker.mp ha'
      simp [ha0]
    apply Subtype.ext
    exact (Submodule.mem_bot 𝔽₂).mp (hU.disjoint.eq_bot ▸
      (show x.val ∈ C.ker ⊓ U from ⟨hrad, x.property⟩))
  have h := even_finrank_of_alternating (C.restrict U) (fun x => ha x.val) hnd
  rwa [← he, Nat.add_sub_cancel_left]

/-- The bilinear form associated with a quadratic form by polarization. -/
abbrev polarForm (q : QuadraticForm 𝔽₂ V) : LinearMap.BilinForm 𝔽₂ V := q.polarBilin

/-- A Lagrangian is totally isotropic and equals its own orthogonal complement. -/
def Lagrangian (q : QuadraticForm 𝔽₂ V) (X : Submodule 𝔽₂ V) : Prop :=
  (∀ x ∈ X, q x = 0) ∧ (polarForm q).orthogonal X = X

variable (q : QuadraticForm 𝔽₂ V)

omit [FiniteDimensional 𝔽₂ V] in
private theorem polar_refl : (polarForm q).IsRefl := by
  intro x y h
  change QuadraticMap.polar q y x = 0
  rw [QuadraticMap.polar_comm]
  exact h

omit [FiniteDimensional 𝔽₂ V] in
private theorem orth_sup (S T : Submodule 𝔽₂ V) :
    (polarForm q).orthogonal (S ⊔ T) =
      (polarForm q).orthogonal S ⊓ (polarForm q).orthogonal T := by
  ext x
  simp only [BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  refine ⟨fun h => ⟨fun s hs => h s ((show S ≤ S ⊔ T from le_sup_left) hs), fun t ht => h t ((show T ≤ S ⊔ T from le_sup_right) ht)⟩, ?_⟩
  rintro ⟨hs, ht⟩ u hu
  obtain ⟨s, hS, t, hT, rfl⟩ := Submodule.mem_sup.mp hu
  simp only [map_add, LinearMap.add_apply, hs s hS, ht t hT, add_zero]

private theorem orth_inf (hnd : (polarForm q).Nondegenerate) (S T : Submodule 𝔽₂ V) :
    (polarForm q).orthogonal (S ⊓ T) =
      (polarForm q).orthogonal S ⊔ (polarForm q).orthogonal T := by
  have h := orth_sup q ((polarForm q).orthogonal S) ((polarForm q).orthogonal T)
  rw [BilinForm.orthogonal_orthogonal hnd (polar_refl q),
    BilinForm.orthogonal_orthogonal hnd (polar_refl q)] at h
  rw [← h, BilinForm.orthogonal_orthogonal hnd (polar_refl q)]

private theorem lagrangian_finrank (hnd : (polarForm q).Nondegenerate)
    {S : Submodule 𝔽₂ V} (h : (polarForm q).orthogonal S = S) :
    finrank 𝔽₂ S + finrank 𝔽₂ S = finrank 𝔽₂ V := by
  have he := (polarForm q).finrank_add_finrank_orthogonal' S
  rwa [hnd.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero, h] at he

/-- A totally isotropic subspace is Lagrangian when it has half the
dimension of the ambient nondegenerate quadratic space. -/
theorem lagrangian_of_half_dimension (hnd : (polarForm q).Nondegenerate)
    (S : Submodule 𝔽₂ V) (hq : ∀ x ∈ S, q x = 0)
    (hS : finrank 𝔽₂ V = finrank 𝔽₂ S + finrank 𝔽₂ S) : Lagrangian q S := by
  refine ⟨hq, ?_⟩
  have hle : S ≤ (polarForm q).orthogonal S := by
    intro x hx y hy
    change QuadraticMap.polar q y x = 0
    rw [QuadraticMap.polar, hq _ (S.add_mem hy hx), hq _ hy, hq _ hx, sub_zero, sub_zero]
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [BilinForm.finrank_orthogonal hnd, hS, Nat.add_sub_cancel_left]

private theorem orth_overlap_sum (hnd : (polarForm q).Nondegenerate)
    {X Y Z : Submodule 𝔽₂ V} (hX : Lagrangian q X) (hY : Lagrangian q Y)
    (hZ : Lagrangian q Z) :
    (polarForm q).orthogonal (((X ⊔ Y) ⊓ Z) ⊔ (X ⊓ Y)) =
      ((X ⊔ Y) ⊓ Z) ⊔ (X ⊓ Y) := by
  have hXY := orth_sup q X Y
  have hYX := orth_inf q hnd X Y
  rw [hX.2, hY.2] at hXY hYX
  rw [orth_sup q, orth_inf q hnd, hXY, hZ.2, hYX]
  rw [sup_inf_assoc_of_le _ (inf_le_left.trans le_sup_left), inf_comm Z, sup_comm]

private theorem subspace_pairing_parity (hnd : (polarForm q).Nondegenerate)
    {X Y Z : Submodule 𝔽₂ V} (hX : Lagrangian q X) (hY : Lagrangian q Y)
    (hZ : Lagrangian q Z) :
    finrank 𝔽₂ ((X ⊔ Y) ⊓ Z : Submodule 𝔽₂ V) % 2 =
      finrank 𝔽₂ ((X ⊓ Z) ⊔ (Y ⊓ Z) : Submodule 𝔽₂ V) % 2 := by
  let S := (X ⊔ Y) ⊓ Z
  let D := (X ⊓ Z) ⊔ (Y ⊓ Z)
  let B := polarForm q
  let f : X × Y →ₗ[𝔽₂] ↥(X ⊔ Y) :=
    (X.subtype.coprod Y.subtype).codRestrict _ (fun p =>
      Submodule.mem_sup.mpr ⟨p.1.val, p.1.property, p.2.val, p.2.property, rfl⟩)
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (by
    intro z
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp z.property
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext he⟩)
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective hf
  let p := s.comp (Submodule.inclusion (show S ≤ X ⊔ Y from inf_le_left))
  let x := X.subtype.comp ((LinearMap.fst 𝔽₂ X Y).comp p)
  let y := Y.subtype.comp ((LinearMap.snd 𝔽₂ X Y).comp p)
  have hx (z : S) : x z ∈ X := (p z).1.property
  have hy (z : S) : y z ∈ Y := (p z).2.property
  have hsum (z : S) : x z + y z = z.val := by
    have hz := LinearMap.congr_fun hs (⟨z.val, z.property.1⟩ : ↥(X ⊔ Y))
    exact congrArg Subtype.val hz
  have hxzero {u v : V} (hu : u ∈ X) (hv : v ∈ X) : B u v = 0 := by
    have hv' : v ∈ B.orthogonal X := hX.2.symm ▸ hv
    exact hv' u hu
  have hzzero {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) : B u v = 0 := by
    have hv' : v ∈ B.orthogonal Z := hZ.2.symm ▸ hv
    exact hv' u hu
  have hXY : B.orthogonal (X ⊓ Y) = X ⊔ Y := by
    rw [orth_inf q hnd, hX.2, hY.2]
  let C : LinearMap.BilinForm 𝔽₂ S := (B.compl₂ y).comp x
  have pairing_eval (z z' : S) {a b : V} (ha : a ∈ X) (hb : b ∈ Y)
      (hab : a + b = z.val) : C z z' = B a z'.val := by
    have hdiff : x z - a ∈ X ⊓ Y := by
      refine ⟨X.sub_mem (hx z) ha, ?_⟩
      have hh : x z - a = b - y z := by
        have hz := (hsum z).trans hab.symm
        linear_combination (norm := abel) hz
      rw [hh]
      exact Y.sub_mem hb (hy z)
    have hz' : z'.val ∈ B.orthogonal (X ⊓ Y) := hXY.symm ▸ z'.property.1
    have hz0 := hz' _ hdiff
    rw [BilinForm.sub_left] at hz0
    change B (x z) (y z') = B a z'.val
    calc
      _ = B (x z) z'.val := by
        rw [← hsum z', map_add, hxzero (hx z) (hx z'), zero_add]
      _ = _ := sub_eq_zero.mp hz0
  have hAlt : C.IsAlt := by
    intro z
    change QuadraticMap.polar q (x z) (y z) = 0
    rw [QuadraticMap.polar, hsum z, hZ.1 _ z.property.2, hX.1 _ (hx z), hY.1 _ (hy z),
      sub_zero, sub_zero]
  have hRad : C.ker.map S.subtype = D := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v.val ∈ D
      have hxperp : x v ∈ B.orthogonal (S ⊔ (X ⊓ Y)) := by
        rw [orth_sup q]
        refine ⟨?_, ?_⟩
        · intro w hw
          apply polar_refl q
          rw [← pairing_eval v ⟨w, hw⟩ (hx v) (hy v) (hsum v)]
          exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) _
        · intro w hw
          exact hxzero hw.1 (hx v)
      rw [orth_overlap_sum q hnd hX hY hZ] at hxperp
      obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hxperp
      have haz : a ∈ X := by
        have h : a = x v - b := eq_sub_of_add_eq he
        exact h ▸ X.sub_mem (hx v) hb.1
      have huv : a + (y v + b) = v.val := by
        calc
          _ = (a+b) + y v := by abel
          _ = _ := by rw [he, hsum]
      have hyz : y v + b ∈ Z := by
        have h : y v + b = v.val - a :=
          eq_sub_iff_add_eq.mpr ((add_comm _ _).trans huv)
        rw [h]
        exact Z.sub_mem v.property.2 ha.2
      exact Submodule.mem_sup.mpr ⟨a, ⟨haz, ha.2⟩, y v + b, ⟨Y.add_mem (hy v) hb.2, hyz⟩, huv⟩
    · intro hz
      obtain ⟨a, ha : a ∈ X ⊓ Z, b, hb : b ∈ Y ⊓ Z, hab⟩ := Submodule.mem_sup.mp hz
      have hS : z ∈ S := ⟨Submodule.mem_sup.mpr ⟨a, ha.1, b, hb.1, hab⟩,
        hab ▸ Z.add_mem ha.2 hb.2⟩
      refine ⟨⟨z, hS⟩, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      ext w
      rw [pairing_eval _ w ha.1 hb.1 hab, hzzero ha.2 w.property.2]
      rfl
  have he := even_rank_alternating C hAlt
  have hdim : finrank 𝔽₂ C.ker = finrank 𝔽₂ D := by
    rw [← hRad, Submodule.finrank_map_subtype_eq]
  rw [hdim] at he
  have hle : finrank 𝔽₂ D ≤ finrank 𝔽₂ S := by
    rw [← hdim]
    exact Submodule.finrank_le C.ker
  obtain ⟨k, hk⟩ := he
  change finrank 𝔽₂ S % 2 = finrank 𝔽₂ D % 2
  omega

/-- The parity identity for three Lagrangians in a metabolic quadratic space. -/
theorem intersection_parity (hnd : (polarForm q).Nondegenerate)
    {X Y Z : Submodule 𝔽₂ V} (hX : Lagrangian q X) (hY : Lagrangian q Y)
    (hZ : Lagrangian q Z) :
    (finrank 𝔽₂ (X ⊓ Y : Submodule 𝔽₂ V) + finrank 𝔽₂ (Y ⊓ Z : Submodule 𝔽₂ V) +
      finrank 𝔽₂ (X ⊓ Z : Submodule 𝔽₂ V)) % 2 = finrank 𝔽₂ X % 2 := by
  have h := subspace_pairing_parity q hnd hX hY hZ
  have hxy := lagrangian_finrank q hnd hX.2
  have ht := lagrangian_finrank q hnd (orth_overlap_sum q hnd hX hY hZ)
  have hA := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ Z) (Y ⊓ Z)
  have hB := Submodule.finrank_sup_add_finrank_inf_eq ((X ⊔ Y) ⊓ Z) (X ⊓ Y)
  have hi : (X ⊓ Z) ⊓ (Y ⊓ Z) = (X ⊓ Y) ⊓ Z := by ac_rfl
  have hj : ((X ⊔ Y) ⊓ Z) ⊓ (X ⊓ Y) = (X ⊓ Y) ⊓ Z := by
    have hle : X ⊓ Y ≤ X ⊔ Y := inf_le_left.trans le_sup_left
    calc
      _ = ((X ⊓ Y) ⊓ (X ⊔ Y)) ⊓ Z := by ac_rfl
      _ = _ := by rw [inf_eq_left.mpr hle]
  rw [hi] at hA
  rw [hj] at hB
  omega

private theorem finrank_comap_eq
    {U : Type*} [AddCommGroup U] [Module 𝔽₂ U] [FiniteDimensional 𝔽₂ U]
    (f : U →ₗ[𝔽₂] V) (X : Submodule 𝔽₂ V) :
    finrank 𝔽₂ (X.comap f) = finrank 𝔽₂ f.ker + finrank 𝔽₂ (X ⊓ f.range : Submodule 𝔽₂ V) := by
  let C := X.comap f
  let g := f.domRestrict C
  have hr : g.range = X ⊓ f.range := by
    ext x
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      exact ⟨hu, ⟨u, rfl⟩⟩
    · rintro ⟨hx, ⟨u, rfl⟩⟩
      exact ⟨⟨u, hx⟩, rfl⟩
  have hk : g.ker.map C.subtype = f.ker := by
    ext u
    constructor
    · rintro ⟨⟨_, _⟩, hu, rfl⟩
      exact hu
    · intro hu
      have h : f u = 0 := hu
      refine ⟨⟨u, ?_⟩, hu, rfl⟩
      change f u ∈ X
      rw [h]
      exact X.zero_mem
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hr, ← Submodule.finrank_map_subtype_eq C g.ker, hk] at h
  simpa only [C, add_comm] using h.symm

/-- The linear algebra of the Selmer parity comparison. The localization
image and both choices of local conditions must be Lagrangian. -/
theorem preimage_parity
    {U : Type*} [AddCommGroup U] [Module 𝔽₂ U] [FiniteDimensional 𝔽₂ U]
    (f : U →ₗ[𝔽₂] V) (hnd : (polarForm q).Nondegenerate)
    {X Y : Submodule 𝔽₂ V} (hX : Lagrangian q X) (hY : Lagrangian q Y)
    (hf : Lagrangian q f.range) :
    (finrank 𝔽₂ (X.comap f) + finrank 𝔽₂ (Y.comap f)) % 2 =
      ((finrank 𝔽₂ X) - finrank 𝔽₂ (X ⊓ Y : Submodule 𝔽₂ V)) % 2 := by
  have h := intersection_parity q hnd hX hY hf
  have hi : finrank 𝔽₂ (X ⊓ Y : Submodule 𝔽₂ V) ≤ finrank 𝔽₂ X :=
    Submodule.finrank_mono inf_le_left
  rw [finrank_comap_eq f X, finrank_comap_eq f Y]
  omega

section LocalProduct

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module 𝔽₂ (M i)]

private theorem polar_pi_single (q : ∀ i, QuadraticForm 𝔽₂ (M i)) (x : ∀ i, M i)
    [DecidableEq ι] (i : ι) (y : M i) :
    polarForm (QuadraticMap.pi q) (Pi.single i y) x = polarForm (q i) y (x i) := by
  change QuadraticMap.polar (QuadraticMap.pi q) (Pi.single i y) x = _
  have hsum := Fintype.sum_eq_single i
    (fun j hj => show QuadraticMap.polar (q j) (Pi.single i y j) (x j) = 0 by
      rw [Pi.single_eq_of_ne hj, QuadraticMap.polar_zero_left])
  rw [QuadraticMap.Ring.polar_pi, hsum, Pi.single_eq_same]
  rfl

private theorem polar_pi_nondegenerate (q : ∀ i, QuadraticForm 𝔽₂ (M i))
    (hnd : ∀ i, (polarForm (q i)).Nondegenerate) : (polarForm (QuadraticMap.pi q)).Nondegenerate := by
  classical
  have hr (x : ∀ i, M i) (hx : ∀ y, polarForm (QuadraticMap.pi q) y x = 0) : x = 0 := by
    funext i
    apply (hnd i).2
    intro y
    rw [← polar_pi_single q x i y]
    exact hx _
  exact ⟨fun x hx => hr x (fun y => polar_refl (QuadraticMap.pi q) x y (hx y)), hr⟩

private theorem lagrangian_pi (q : ∀ i, QuadraticForm 𝔽₂ (M i))
    (X : ∀ i, Submodule 𝔽₂ (M i)) (hX : ∀ i, Lagrangian (q i) (X i)) :
    Lagrangian (QuadraticMap.pi q) (Submodule.pi Set.univ X) := by
  constructor
  · intro x hx
    rw [QuadraticMap.pi_apply]
    exact Finset.sum_eq_zero (fun i _ => (hX i).1 _ (hx i (Set.mem_univ i)))
  · classical
    ext x
    constructor
    · intro hx i _
      change x i ∈ X i
      rw [← (hX i).2]
      intro y hy
      rw [← polar_pi_single q x i y]
      exact hx _ (Submodule.le_comap_single_pi (I := Set.univ) X hy)
    · intro hx y hy
      change QuadraticMap.polar (QuadraticMap.pi q) y x = 0
      rw [QuadraticMap.Ring.polar_pi]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hxi : x i ∈ (polarForm (q i)).orthogonal (X i) :=
        (hX i).2.symm ▸ hx i (Set.mem_univ i)
      exact hxi _ (hy i (Set.mem_univ i))

variable [∀ i, FiniteDimensional 𝔽₂ (M i)]

private theorem finrank_pi_submodule (X : ∀ i, Submodule 𝔽₂ (M i)) :
    finrank 𝔽₂ (Submodule.pi Set.univ X) = ∑ i, finrank 𝔽₂ (X i) := by
  let e : Submodule.pi Set.univ X ≃ₗ[𝔽₂] (∀ i, X i) :=
    { toFun := fun x i => ⟨x.val i, x.property i (Set.mem_univ i)⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i _ => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans (Module.finrank_pi_fintype 𝔽₂)

open scoped BigOperators

/-- The parity difference is the sum of the local codimensions when the
localization image in the product quadratic space is Lagrangian. -/
theorem localization_parity {U : Type*} [AddCommGroup U] [Module 𝔽₂ U] [FiniteDimensional 𝔽₂ U]
    (q : ∀ i, QuadraticForm 𝔽₂ (M i)) (f : U →ₗ[𝔽₂] ∀ i, M i)
    (hnd : ∀ i, (polarForm (q i)).Nondegenerate)
    (X Y : ∀ i, Submodule 𝔽₂ (M i)) (hX : ∀ i, Lagrangian (q i) (X i))
    (hY : ∀ i, Lagrangian (q i) (Y i)) (hf : Lagrangian (QuadraticMap.pi q) f.range) :
    (finrank 𝔽₂ ((Submodule.pi Set.univ X).comap f) +
      finrank 𝔽₂ ((Submodule.pi Set.univ Y).comap f)) % 2 =
      (∑ i, (finrank 𝔽₂ (X i) - finrank 𝔽₂ (X i ⊓ Y i : Submodule 𝔽₂ (M i)))) % 2 := by
  have h := preimage_parity (QuadraticMap.pi q) f (polar_pi_nondegenerate q hnd)
    (lagrangian_pi q X hX) (lagrangian_pi q Y hY) hf
  have hi : Submodule.pi Set.univ X ⊓ Submodule.pi Set.univ Y =
      Submodule.pi Set.univ (fun i => X i ⊓ Y i) := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const, forall_and]
  rw [hi, finrank_pi_submodule, finrank_pi_submodule, ← Finset.sum_tsub_distrib] at h
  · exact h
  · intro i _
    exact Submodule.finrank_mono inf_le_left

end LocalProduct

end BSDMetabolicParity
#print axioms BSDMetabolicParity.intersection_parity
#print axioms BSDMetabolicParity.preimage_parity
#print axioms BSDMetabolicParity.localization_parity
