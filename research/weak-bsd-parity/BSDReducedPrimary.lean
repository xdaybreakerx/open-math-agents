import BSDPrimaryDivisibleDecomposition

/-! The finite quotient by the divisible primary subgroup of an abelian group. -/

namespace BSDReducedPrimary

open BSDPersistentTateModule BSDPrimaryDivisibleDecomposition
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1 (layer_finite)

universe u

variable (A : Type u) [AddCommGroup A]

abbrev divisibleInside : AddSubgroup (twoPrimary A) :=
  (DivisiblePrimary A).comap (twoPrimary A).subtype

/-- The two-primary group modulo its maximal divisible subgroup. -/
abbrev Reduced := twoPrimary A ⧸ divisibleInside A

private def quotientMap : twoPrimary A →+ Reduced A := QuotientAddGroup.mk' (divisibleInside A)

private theorem quotientMap_surjective : Function.Surjective (quotientMap A) :=
  QuotientAddGroup.mk'_surjective (divisibleInside A)

private theorem quotientMap_eq_zero_iff {x : twoPrimary A} :
    quotientMap A x = 0 ↔ x ∈ divisibleInside A :=
  QuotientAddGroup.eq_zero_iff _

private theorem divide_inside (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite)
    (n : ℕ) (x : twoPrimary A) (hx : x ∈ divisibleInside A) :
    ∃ y : twoPrimary A, y ∈ divisibleInside A ∧ (2^n : ℕ) • y = x := by
  obtain ⟨b, hb⟩ := divisiblePrimary_surjective_zsmul A hfinite
    (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) (⟨x.val,hx⟩ : DivisiblePrimary A)
  let y : twoPrimary A := ⟨b.val, b.property.2⟩
  refine ⟨y, b.property, Subtype.ext ?_⟩
  have he := congrArg (fun v : DivisiblePrimary A => v.val) hb
  change ((2 : ℤ)^n) • b.val = x.val at he
  change (2^n : ℕ) • b.val = x.val
  exact_mod_cast he

private def layerToReduced (n : ℕ) : layer (twoPrimary A) n →+ layer (Reduced A) n :=
  ((quotientMap A).comp (layer (twoPrimary A) n).subtype).codRestrict (layer (Reduced A) n)
    (fun x => by
      change (2^n : ℕ) • quotientMap A x.val = 0
      rw [← map_nsmul, show (2^n : ℕ) • x.val = 0 from x.property, map_zero])

/-- Every torsion class of the reduced quotient has a lift of the same order. -/
private theorem layerToReduced_surjective (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) (n : ℕ) :
    Function.Surjective (layerToReduced A n) := by
  intro z
  obtain ⟨x, hx⟩ := quotientMap_surjective A z.val
  have hkill : (2^n : ℕ) • x ∈ divisibleInside A := by
    apply quotientMap_eq_zero_iff A |>.mp
    rw [map_nsmul, hx]
    exact z.property
  obtain ⟨u, hu, he⟩ := divide_inside A hfinite n _ hkill
  refine ⟨⟨x-u, by change (2^n : ℕ) • (x-u) = 0; rw [nsmul_sub, he, sub_self]⟩, Subtype.ext ?_⟩
  change quotientMap A (x-u) = z.val
  rw [map_sub, hx, (quotientMap_eq_zero_iff A).mpr hu, sub_zero]

private theorem infinitelyDivisible_reduced_eq_zero (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite)
    (z : Reduced A) (hz : z ∈ infinitelyDivisible (Reduced A)) : z = 0 := by
  obtain ⟨x, hx⟩ := quotientMap_surjective A z
  have hxdiv : x.val ∈ infinitelyDivisible A := by
    apply (mem_infinitelyDivisible A x.val).mpr
    intro n
    obtain ⟨w, hw⟩ := (mem_infinitelyDivisible (Reduced A) z).mp hz n
    obtain ⟨y, hy⟩ := quotientMap_surjective A w
    have hmem : (2^n : ℕ) • y - x ∈ divisibleInside A := by
      apply (quotientMap_eq_zero_iff A).mp
      rw [map_sub, map_nsmul, hy, hx, hw, sub_self]
    obtain ⟨u, _, hu⟩ := divide_inside A hfinite n _ hmem
    refine ⟨y.val-u.val, ?_⟩
    have he : (2^n : ℕ) • u.val = (2^n : ℕ) • y.val - x.val :=
      congrArg (fun v : twoPrimary A => v.val) hu
    rw [nsmul_sub, he, sub_sub_cancel]
  exact hx ▸ (quotientMap_eq_zero_iff A).mpr ⟨hxdiv, x.property⟩

private theorem reduced_is_primary (z : Reduced A) : ∃ n : ℕ, (2^n : ℕ) • z = 0 := by
  obtain ⟨x, rfl⟩ := quotientMap_surjective A z
  obtain ⟨n, hn⟩ := x.property
  have he : (2^n : ℕ) • x = 0 := Subtype.ext hn
  exact ⟨n, by rw [← map_nsmul, he, map_zero]⟩

/-- A power-of-two torsion layer is already contained in the primary subgroup. -/
def layerPrimaryEquiv (n : ℕ) : layer (twoPrimary A) n ≃ layer A n where
  toFun x := ⟨x.val.val, congrArg (fun v : twoPrimary A => v.val) x.property⟩
  invFun x := ⟨⟨x.val, n, x.property⟩, Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem primary_layer_finite (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) (n : ℕ) :
    Finite (layer (twoPrimary A) n) := by
  have : Finite (layer A n) := Set.finite_coe_iff.mpr (layer_finite hfinite n)
  exact Finite.of_equiv _ (layerPrimaryEquiv A n).symm

/-- The reduced primary quotient is finite when the first torsion layer is finite. -/
theorem finite_reduced (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) : Finite (Reduced A) := by
  have hfirst : {z : Reduced A | (2 : ℕ) • z = 0}.Finite := by
    apply Set.finite_coe_iff.mpr
    have : Finite (layer (twoPrimary A) 1) := primary_layer_finite A hfinite 1
    exact Finite.of_surjective (layerToReduced A 1) (layerToReduced_surjective A hfinite 1)
  obtain ⟨N, hN⟩ := eventually_orderTwoImage_eq_persistent (Reduced A) hfirst
  have hzero (z : Reduced A) (hz : z ∈ orderTwoImage (Reduced A) N) : z = 0 := by
    rw [hN N le_rfl] at hz
    exact infinitelyDivisible_reduced_eq_zero A hfinite z ((mem_infinitelyDivisible _ _).mpr hz.2)
  have bounded (n : ℕ) (z : Reduced A) (hz : (2^n : ℕ) • z = 0) : (2^N : ℕ) • z = 0 := by
    induction n generalizing z with
    | zero => simpa using congrArg ((2^N : ℕ) • ·) (by simpa using hz : z = 0)
    | succ n ih =>
      have h := ih ((2 : ℕ) • z) (by rwa [← mul_smul, ← pow_succ])
      apply hzero
      refine ⟨?_, z, rfl⟩
      change (2 : ℕ) • ((2^N : ℕ) • z) = 0
      rw [← mul_smul, Nat.mul_comm, mul_smul]
      exact h
  have hb (z : Reduced A) : z ∈ layer (Reduced A) N := by
    obtain ⟨n, hn⟩ := reduced_is_primary A z
    exact bounded n z hn
  let j (z : Reduced A) : layer (Reduced A) N := ⟨z, hb z⟩
  have : Finite (layer (twoPrimary A) N) := primary_layer_finite A hfinite N
  have : Finite (layer (Reduced A) N) :=
    Finite.of_surjective (layerToReduced A N) (layerToReduced_surjective A hfinite N)
  exact Finite.of_injective j (fun _ _ h => congrArg (fun v : layer (Reduced A) N => v.val) h)

private def layerOneKernelEquiv : (layerToReduced A 1).ker ≃ persistentTwo A where
  toFun x := by
    have he : (2 : ℕ) • x.val.val.val = 0 := by
      simpa using congrArg (fun t : twoPrimary A => t.val) x.val.property
    have hz : quotientMap A x.val.val = 0 :=
      congrArg (fun t : layer (Reduced A) 1 => t.val) x.property
    have hd : x.val.val.val ∈ infinitelyDivisible A := ((quotientMap_eq_zero_iff A).mp hz).1
    exact ⟨x.val.val.val, he, (mem_infinitelyDivisible A _).mp hd⟩
  invFun x := by
    let y : twoPrimary A := ⟨x.val, 1, by simpa using x.property.1⟩
    let y₁ : layer (twoPrimary A) 1 := ⟨y, Subtype.ext (by simpa using x.property.1)⟩
    refine ⟨y₁, Subtype.ext ?_⟩
    change quotientMap A y = 0
    apply (quotientMap_eq_zero_iff A).mpr
    exact ⟨(mem_infinitelyDivisible A _).mpr x.property.2, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first torsion layer splits in cardinality into the persistent part
and the first layer of the finite reduced quotient. -/
theorem card_firstLayer_eq_persistent_mul_reduced (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) :
    Nat.card (layer A 1) = Nat.card (persistentTwo A) * Nat.card (layer (Reduced A) 1) := by
  let f := layerToReduced A 1
  rw [← Nat.card_congr (layerPrimaryEquiv A 1), f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
      (layerToReduced_surjective A hfinite 1)).toEquiv, Nat.card_congr (layerOneKernelEquiv A),
    Nat.mul_comm]

theorem card_firstLayer_eq_pow_log (B : Type*) [AddCommGroup B] [Finite (layer B 1)] :
    Nat.card (layer B 1) = 2 ^ Nat.log 2 (Nat.card (layer B 1)) := by
  have hp : IsPGroup 2 (Multiplicative (layer B 1)) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 : ℕ) • Multiplicative.toAdd x = 0
    exact Subtype.ext (Multiplicative.toAdd x).property
  obtain ⟨m, hm⟩ := hp.exists_card_dvd_pow
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  change Nat.card (layer B 1) = 2^e at he
  rw [he, Nat.log_pow (by decide)]

/-- The logarithm of the two-torsion cardinality is the Tate-module rank
plus the logarithmic dimension coming from the finite quotient. -/
theorem log_firstLayer_eq_rank_add_reduced (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) :
    Nat.log 2 (Nat.card (layer A 1)) =
      BSDPadicTateModule.padicRank A + Nat.log 2 (Nat.card (layer (Reduced A) 1)) := by
  have : Finite (Reduced A) := finite_reduced A hfinite
  rw [card_firstLayer_eq_persistent_mul_reduced A hfinite,
    card_persistentTwo_eq_pow_log A hfinite, card_firstLayer_eq_pow_log (Reduced A),
    ← pow_add, Nat.log_pow (by decide),
    BSDPadicTateModule.padicRank_eq_log_persistentTwo A hfinite, Nat.log_pow (by decide)]

section FinitelyGenerated

variable (B : Type*) [AddCommGroup B] [Module.Finite ℤ B]

omit [Module.Finite ℤ B] in
private theorem firstLayer_mem_torsion (x : layer B 1) : x.val ∈ Submodule.torsion ℤ B := by
  apply (Submodule.mem_torsion_iff x.val).mpr
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide : (2 : ℤ) ≠ 0)⟩, ?_⟩
  change (2 : ℤ) • x.val = 0
  have hx : (2 : ℕ) • x.val = 0 := x.property
  exact (natCast_zsmul x.val 2).trans hx

theorem finite_firstLayer_of_finitelyGenerated : Finite (layer B 1) := by
  have : Finite (Submodule.torsion ℤ B) := Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  let j (x : layer B 1) : Submodule.torsion ℤ B := ⟨x.val, firstLayer_mem_torsion B x⟩
  exact Finite.of_injective j (fun _ _ h => Subtype.ext (congrArg (fun x : Submodule.torsion ℤ B => x.val) h))

/-- A finitely generated abelian group modulo doubles has `2^rank` times
as many classes as there are rational points killed by two. -/
theorem card_quotient_two_eq_rank_mul_firstLayer :
    Nat.card (B ⧸ (nsmulAddMonoidHom (2 : ℕ) : B →+ B).range) =
      2 ^ Module.finrank ℤ B * Nat.card (layer B 1) := by
  let Tmod := Submodule.torsion ℤ B
  let T := Tmod.toAddSubgroup
  let H := (nsmulAddMonoidHom (2 : ℕ) : B →+ B).range
  let f : T →+ T := nsmulAddMonoidHom 2
  have hfin : Finite T := Module.finite_of_fg_torsion Tmod (Submodule.torsion_isTorsion)
  have hsub : H.comap T.subtype = f.range := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hy' : (2 : ℕ) • y = x.val := hy
      have hz : (2 : ℕ) • Tmod.mkQ y = 0 := by
        rw [← map_nsmul, hy', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact x.property
      have hzInt : (2 : ℤ) • Tmod.mkQ y = 0 := (natCast_zsmul _ 2).trans hz
      have : Module.IsTorsionFree ℤ (B ⧸ Tmod) :=
        inferInstanceAs (Module.IsTorsionFree ℤ (B ⧸ Submodule.torsion ℤ B))
      have hz' : Tmod.mkQ y = 0 := (smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp hzInt
      have hyt : y ∈ T := (Submodule.Quotient.mk_eq_zero Tmod).mp hz'
      exact ⟨⟨y, hyt⟩, Subtype.ext hy'⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
  have hindex : f.range.index = Nat.card f.ker := by
    have hr := f.range.card_mul_index
    have hk := f.ker.card_mul_index
    rw [AddSubgroup.index_ker] at hk
    have hpos : 0 < Nat.card f.range := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (hr.trans ((mul_comm _ _).trans hk).symm)
  have hk : f.ker ≃ layer B 1 := by
    refine ⟨fun x => ⟨x.val.val, congrArg (fun y : T => y.val) x.property⟩, ?_, ?_, ?_⟩
    · intro x
      exact ⟨⟨x.val, firstLayer_mem_torsion B x⟩, Subtype.ext x.property⟩
    · intro x; rfl
    · intro x; rfl
  have he := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.index_range_nsmul_eq (A := B) 2
  change H.index = (2 ^ Module.finrank ℤ B) * Nat.card (layer B 1)
  rw [he, show H.relIndex T = (H.comap T.subtype).index by rfl, hsub, hindex, Nat.card_congr hk,
    Nat.mul_comm]

end FinitelyGenerated

end BSDReducedPrimary

#print axioms BSDReducedPrimary.finite_reduced
#print axioms BSDReducedPrimary.log_firstLayer_eq_rank_add_reduced
#print axioms BSDReducedPrimary.card_quotient_two_eq_rank_mul_firstLayer
