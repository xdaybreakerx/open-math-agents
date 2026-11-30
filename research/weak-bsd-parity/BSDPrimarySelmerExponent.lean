import BSDDyadicSelmerLimit
import BSDRegisteredSelmerGrowth
import BSDPrimaryDivisibleDecomposition
import BSDParityFunctionalEquation
import BSDLocalPointDensity
import BSDFrickeMellin
import BSDEllipticAbsoluteConvergence
import BSDClassicalShaPairing
import BSDClassicalFiniteSelmer

/-! The growth exponent of the finite Selmer counts also measures the primary
Selmer group built from the geometric primary torsion coefficients. -/

namespace BSDPrimarySelmerExponent

open WeierstrassCurve HasseWeil BSDContinuousCohomology BSDDyadicSelmerLimit BSDRegisteredSelmerGrowth
open BSDPrimaryDivisibleDecomposition
open BSDLocalPointDensity

/-- Mordell–Weil finite generation bounds the rational primary torsion. -/
theorem finite_fixedPrimary (E : Affine ℚ) [E.IsElliptic] : Finite (fixedPrimary E) := by
  let d₀ : DecidableEq ℚ := inferInstance
  have h₀ : Module.Finite ℤ E.Point := OMA.solution E
  letI : DecidableEq ℚ := Classical.decEq ℚ
  have hEq : d₀ = Classical.decEq ℚ := Subsingleton.elim _ _
  have : Module.Finite ℤ E.Point :=
    Eq.mp (congrArg (fun d : DecidableEq ℚ => letI := d
      Module.Finite ℤ E.Point) hEq) h₀
  let e := rationalPointsEquivFixed E
  have : Module.Finite ℤ (GlobalFixedPoints E) :=
    Module.Finite.of_surjective e.toAddMonoidHom.toIntLinearMap e.surjective
  have : Finite (Submodule.torsion ℤ (GlobalFixedPoints E)) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  let f (t : fixedPrimary E) : GlobalFixedPoints E := ⟨t.val.val, t.property⟩
  have ht (t : fixedPrimary E) : f t ∈ Submodule.torsion ℤ (GlobalFixedPoints E) := by
    obtain ⟨n, hn⟩ := t.val.property
    have hkill : (2^n : ℕ) • f t = 0 := Subtype.ext hn
    refine (Submodule.mem_torsion_iff (f t)).mpr ⟨⟨((2^n : ℕ) : ℤ),
      mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr (by positivity))⟩, ?_⟩
    exact (natCast_zsmul _ _).trans hkill
  apply Finite.of_injective (fun t : fixedPrimary E =>
    (⟨f t, ht t⟩ : Submodule.torsion ℤ (GlobalFixedPoints E)))
  intro s t h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : Submodule.torsion ℤ (GlobalFixedPoints E) =>
    z.val.val) h))

/-- The primary layer and the finite-level Selmer count differ by at most the
order of the rational primary torsion, uniformly in the level. -/
theorem primaryLayer_card_bounds (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card (PrimaryLayer E n) ≤ selmerCard E n ∧
      selmerCard E n ≤ Nat.card (PrimaryLayer E n) * Nat.card (fixedPrimary E) := by
  have : Finite (fixedPrimary E) := finite_fixedPrimary E
  have : Finite (Stage E n) := finite_registered_dyadic_selmer E n
  have : Finite (StageGroup E n) := Finite.of_equiv _ (stageEquivGroup E n)
  have hpos : 1 ≤ Nat.card (stageGroupToPrimary E n).ker := Nat.card_pos
  have hcount : selmerCard E n =
      Nat.card (PrimaryLayer E n) * Nat.card (stageGroupToPrimary E n).ker :=
    card_stage_eq_card_layer_mul_kernel E n
  rw [hcount]
  exact ⟨(Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hpos),
    Nat.mul_le_mul_left _ (card_stageKernel_le_fixedPrimary E n)⟩

/-- The registered finite Selmer counts have the same growth exponent as the
power-of-two layers of the primary Selmer group. -/
theorem growthExponent_eq_primary_persistent (E : Affine ℚ) [E.IsElliptic] :
    growthExponent E =
      Nat.log 2 (Nat.card (BSDPersistentTateModule.persistentTwo (PrimaryGroup E))) := by
  let r := growthExponent E
  let d := Nat.log 2 (Nat.card (BSDPersistentTateModule.persistentTwo (PrimaryGroup E)))
  let T := Nat.card (fixedPrimary E)
  have hfirst : {x : PrimaryGroup E | (2 : ℕ) • x = 0}.Finite :=
    Set.finite_coe_iff.mpr (finite_primaryLayer E 1)
  have hcriterion (a : ℕ) : d ≤ a ↔ ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      Nat.card (PrimaryLayer E n) ≤ C * 2^(a*n) :=
    BSDPersistentTateModule.log_persistentTwo_le_iff_card_layer_growth (PrimaryGroup E) hfirst a
  change r = d
  apply le_antisymm
  · obtain ⟨C, hC⟩ := (hcriterion d).mp le_rfl
    by_contra! hlt
    obtain ⟨n, hn, hP⟩ := hC (C*T)
    have hr : d+1 ≤ r := hlt
    have hb := calc
      (2 : ℕ)^n * 2^(d*n) = 2^((d+1)*n) := by rw [Nat.add_mul, one_mul, pow_add, Nat.mul_comm]
      _ ≤ 2^(r*n) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hr)
      _ ≤ selmerCard E n := growthExponent_lower_bound_at_each_level E n
      _ ≤ Nat.card (PrimaryLayer E n) * T := (primaryLayer_card_bounds E n).2
      _ ≤ (C * 2^(d*n))*T := Nat.mul_le_mul_right _ hP
      _ = (C*T)*2^(d*n) := by ring
    have hb' : (2 : ℕ)^n ≤ C*T := Nat.le_of_mul_le_mul_right hb (by positivity)
    exact n.lt_two_pow_self.not_ge (hb'.trans hn)
  · obtain ⟨N, hN⟩ := eventually_selmerCard_succ E
    have hpow (m : ℕ) : selmerCard E (N+m) = 2^(r*m)*selmerCard E N := by
      induction m with
      | zero => simp
      | succ m ih =>
        change selmerCard E ((N+m)+1) = _
        rw [hN _ (Nat.le_add_right N m), ih, Nat.mul_succ, pow_add]
        change 2^r * (2^(r*m)*selmerCard E N) = _
        ring
    apply (hcriterion r).mpr
    refine ⟨selmerCard E N, fun B => ⟨N+B, Nat.le_add_left B N, ?_⟩⟩
    calc
      Nat.card (PrimaryLayer E (N+B)) ≤ selmerCard E (N+B) := (primaryLayer_card_bounds E _).1
      _ = 2^(r*B)*selmerCard E N := hpow B
      _ ≤ selmerCard E N * 2^(r*(N+B)) := by
        rw [Nat.mul_comm (2^(r*B))]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left r (Nat.le_add_left B N)))

/-- The proposed reduction's parity input is exactly a parity statement
for the primary Selmer group, with the finite-stage exponent removed. -/
theorem parity_input_iff_primarySelmer_parity :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 ↔
      ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
        HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
        Nat.log 2 (Nat.card (BSDPersistentTateModule.persistentTwo (PrimaryGroup E))) % 2 = a % 2 := by
  constructor
  · intro h E hE L a hL ha
    rw [← growthExponent_eq_primary_persistent E]
    exact h E L a hL ha
  · intro h E hE L a hL ha
    change growthExponent E % 2 = a % 2
    rw [growthExponent_eq_primary_persistent E]
    exact h E L a hL ha

noncomputable abbrev PrimaryTateModTwo (E : Affine ℚ) :=
  let T := BSDPersistentTateModule.towers (PrimaryGroup E)
  T ⧸ (nsmulAddMonoidHom (2 : ℕ) : T →+ T).range

noncomputable def primaryTateModTwoModule (E : Affine ℚ) :
    Module (ZMod 2) (PrimaryTateModTwo E) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

noncomputable def primaryTateTwoDimension (E : Affine ℚ) : ℕ :=
  letI := primaryTateModTwoModule E
  Module.finrank (ZMod 2) (PrimaryTateModTwo E)

/-- The finite Selmer growth exponent is the dimension of the primary Selmer
Tate module reduced modulo two. -/
theorem growthExponent_eq_primaryTateTwoDimension (E : Affine ℚ) [E.IsElliptic] :
    growthExponent E = primaryTateTwoDimension E := by
  have hfinite : {x : PrimaryGroup E | (2 : ℕ) • x = 0}.Finite :=
    Set.finite_coe_iff.mpr (finite_primaryLayer E 1)
  have : Finite (PrimaryLayer E 1) := finite_primaryLayer E 1
  have : Finite (BSDPersistentTateModule.persistentTwo (PrimaryGroup E)) := Finite.of_injective
    (fun x : BSDPersistentTateModule.persistentTwo (PrimaryGroup E) =>
      (⟨x.val, x.property.1⟩ : PrimaryLayer E 1))
    (fun _ _ h => Subtype.ext (congrArg (fun y : PrimaryLayer E 1 => y.val) h))
  let e := BSDPersistentTateModule.towerModTwoEquivPersistent (PrimaryGroup E) hfinite
  have : Finite (PrimaryTateModTwo E) := Finite.of_equiv _ e.symm.toEquiv
  letI := primaryTateModTwoModule E
  have he : Nat.card (PrimaryTateModTwo E) =
      2 ^ Module.finrank (ZMod 2) (PrimaryTateModTwo E) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [growthExponent_eq_primary_persistent, ← Nat.card_congr e.toEquiv]
  change Nat.log 2 (Nat.card (PrimaryTateModTwo E)) = primaryTateTwoDimension E
  rw [he, Nat.log_pow (by decide)]
  rfl

/-- The proposed parity input asks for equality of the parity of the analytic
order and the dimension of the primary Selmer Tate module modulo two. -/
theorem parity_input_iff_primaryTateTwoDimension :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 ↔
      ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
        HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
        primaryTateTwoDimension E % 2 = a % 2 := by
  constructor
  · intro h E hE L a hL ha
    rw [← growthExponent_eq_primaryTateTwoDimension E]
    exact h E L a hL ha
  · intro h E hE L a hL ha
    change growthExponent E % 2 = a % 2
    rw [growthExponent_eq_primaryTateTwoDimension E]
    exact h E L a hL ha

/-- The primary Selmer corank read from its 2-adic Tate module. -/
noncomputable def primarySelmerCorank (E : Affine ℚ) : ℕ :=
  BSDPadicTateModule.padicRank (PrimaryGroup E)

/-- The conventional Tate-module expression for corank agrees with the
exponent measured by the finite stages. -/
theorem growthExponent_eq_primarySelmerCorank (E : Affine ℚ) [E.IsElliptic] :
    growthExponent E = primarySelmerCorank E := by
  have hF : {x : PrimaryGroup E | (2 : ℕ) • x = 0}.Finite :=
    Set.finite_coe_iff.mpr (finite_primaryLayer E 1)
  rw [primarySelmerCorank, BSDPadicTateModule.padicRank_eq_log_persistentTwo _ hF]
  exact growthExponent_eq_primary_persistent E

/-- The corank of the Selmer group with the classical local conditions. -/
noncomputable def classicalSelmerCorank (E : Affine ℚ) [E.IsElliptic] : ℕ :=
  BSDPadicTateModule.padicRank (ClassicalPrimaryGroup E)

/-- Transport the finite-growth exponent to the classical Selmer group. -/
theorem primarySelmerCorank_eq_classicalSelmerCorank (E : Affine ℚ) [E.IsElliptic] :
    primarySelmerCorank E = classicalSelmerCorank E := by
  let e := primarySelmerEquivClassical E
  have htwo (x : PrimaryGroup E) : (2 : ℕ) • x = 0 ↔ (2 : ℕ) • e x = 0 := by
    rw [← map_nsmul, ← map_zero e]
    exact e.injective.eq_iff.symm
  let eTwo : {x : PrimaryGroup E // (2 : ℕ) • x = 0} ≃
      {x : ClassicalPrimaryGroup E // (2 : ℕ) • x = 0} :=
    e.toEquiv.subtypeEquiv (fun x => htwo x)
  let ePersistent : BSDPersistentTateModule.persistentTwo (PrimaryGroup E) ≃
      BSDPersistentTateModule.persistentTwo (ClassicalPrimaryGroup E) :=
    e.toEquiv.subtypeEquiv fun x => by
      change ((2 : ℕ) • x = 0 ∧ ∀ n : ℕ, ∃ y : PrimaryGroup E, (2^n : ℕ) • y = x) ↔
        ((2 : ℕ) • e x = 0 ∧ ∀ n : ℕ, ∃ y : ClassicalPrimaryGroup E, (2^n : ℕ) • y = e x)
      refine and_congr (htwo x) ?_
      constructor
      · intro h n
        obtain ⟨y, hy⟩ := h n
        exact ⟨e y, by rw [← map_nsmul, hy]⟩
      · intro h n
        obtain ⟨y, hy⟩ := h n
        obtain ⟨z, rfl⟩ := e.surjective y
        exact ⟨z, e.injective (by rw [map_nsmul, hy])⟩
  have hFin : Finite {x : PrimaryGroup E // (2 : ℕ) • x = 0} := finite_primaryLayer E 1
  have hFin' : Finite {x : ClassicalPrimaryGroup E // (2 : ℕ) • x = 0} := Finite.of_equiv _ eTwo
  rw [primarySelmerCorank, classicalSelmerCorank,
    BSDPadicTateModule.padicRank_eq_log_persistentTwo _ (Set.finite_coe_iff.mpr hFin),
    BSDPadicTateModule.padicRank_eq_log_persistentTwo _ (Set.finite_coe_iff.mpr hFin'),
    Nat.card_congr ePersistent]

private theorem finite_shaTwo (E : Affine ℚ) [E.IsElliptic] :
    {x : E.tateShafarevich | (2 : ℕ) • x = 0}.Finite := by
  have : Finite (Quotient (dyadicSelmerSetoid E 1)) := finite_registered_two_selmer E
  obtain ⟨i⟩ := sha_layer_embeds_in_selmer E 1
  exact Set.finite_coe_iff.mpr (Finite.of_injective i i.injective)

/-- The exponent counted by finite Selmer layers is the number of copies of
`ℚ_[2]/ℤ_[2]` in the maximal divisible subgroup of the primary Selmer group. -/
noncomputable def selmerDivisiblePrimaryEquiv (E : Affine ℚ) [E.IsElliptic] :
    (Fin (growthExponent E) → PadicQuotient) ≃+ DivisiblePrimary (PrimaryGroup E) := by
  rw [growthExponent_eq_primarySelmerCorank E]
  exact divisiblePrimaryPower _ (Set.finite_coe_iff.mpr (finite_primaryLayer E 1))

/-- This is the number of copies of `ℚ_[2]/ℤ_[2]` in the divisible part of
Tate–Shafarevich used in the Dokchitsers' definition of `r₂`. -/
noncomputable def shaDivisiblePrimaryEquiv (E : Affine ℚ) [E.IsElliptic] :
    (Fin (BSDPadicTateModule.padicRank E.tateShafarevich) → PadicQuotient) ≃+
      DivisiblePrimary E.tateShafarevich :=
  divisiblePrimaryPower _ (finite_shaTwo E)

/-- The arithmetic corank splits into the Mordell–Weil rank and the rank of
the Tate module of the registered Tate–Shafarevich group. -/
theorem primarySelmerCorank_eq_rank_add_shaTateRank (E : Affine ℚ) [E.IsElliptic] :
    primarySelmerCorank E =
      Module.finrank ℤ E.Point + BSDPadicTateModule.padicRank E.tateShafarevich := by
  rw [← growthExponent_eq_primarySelmerCorank E,
    BSDPadicTateModule.padicRank_eq_log_persistentTwo _ (finite_shaTwo E)]
  rfl

/-- The proposed reduction uses precisely parity of the 2-adic Selmer rank. -/
theorem parity_input_iff_primarySelmerCorank :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 ↔
      ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
        HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
        primarySelmerCorank E % 2 = a % 2 := by
  constructor
  · intro h E hE L a hL ha
    rw [← growthExponent_eq_primarySelmerCorank E]
    exact h E L a hL ha
  · intro h E hE L a hL ha
    change growthExponent E % 2 = a % 2
    rw [growthExponent_eq_primarySelmerCorank E]
    exact h E L a hL ha

/-- The reduction uses the parity of the classical `2^∞` Selmer corank. -/
theorem parity_input_iff_classicalSelmerCorank :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 ↔
      ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
        HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
        classicalSelmerCorank E % 2 = a % 2 := by
  simp_rw [← primarySelmerCorank_eq_classicalSelmerCorank]
  exact parity_input_iff_primarySelmerCorank

/-- If the registered Selmer-parity statement holds and the algebraic and
analytic ranks differ in parity, classical Sha contains a copy of `ℚ_[2]/ℤ_[2]`. -/
theorem classicalSha_contains_padicQuotient_of_rank_parity_ne (E : Affine ℚ) [E.IsElliptic]
    (hParity : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2)
    (L : ℂ → ℂ) (a : ℕ) (hL : HasMeromorphicContinuation E L)
    (ha : meromorphicOrderAt L 1 = a) (hne : Module.finrank ℤ E.Point % 2 ≠ a % 2) :
    ∃ j : PadicQuotient →+ BSDClassicalShaPairing.classicalSha E, Function.Injective j := by
  have h := parity_input_iff_primarySelmerCorank.mp hParity E L a hL ha
  rw [primarySelmerCorank_eq_rank_add_shaTateRank] at h
  have hpos : 0 < BSDPadicTateModule.padicRank E.tateShafarevich := by omega
  let i : Fin (BSDPadicTateModule.padicRank E.tateShafarevich) := ⟨0, hpos⟩
  let j : PadicQuotient →+ (Fin (BSDPadicTateModule.padicRank E.tateShafarevich) → PadicQuotient) :=
    { toFun := fun x _ => x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hj : Function.Injective j := fun _ _ he => congrFun he i
  let lift : DivisiblePrimary E.tateShafarevich →+ twoPrimary E.tateShafarevich :=
    AddSubgroup.inclusion inf_le_right
  let e := BSDClassicalShaPairing.primaryShaEquiv E
  let f := (e.toAddMonoidHom.comp lift).comp ((shaDivisiblePrimaryEquiv E).toAddMonoidHom.comp j)
  let g := (twoPrimary (BSDClassicalShaPairing.classicalSha E)).subtype
  exact ⟨g.comp f, Subtype.val_injective.comp (e.injective.comp
    ((AddSubgroup.inclusion_injective _).comp ((shaDivisiblePrimaryEquiv E).injective.comp hj)))⟩

/-- The dimension of the rational two-torsion. -/
noncomputable abbrev rationalTwoLog (E : Affine ℚ) : ℕ :=
  Nat.log 2 (Nat.card (BSDPersistentTateModule.layer E.Point 1))

/-- The dimension of the two-torsion in the finite reduced Sha quotient. -/
noncomputable abbrev reducedShaTwoLog (E : Affine ℚ) : ℕ :=
  Nat.log 2 (Nat.card (BSDPersistentTateModule.layer (BSDReducedPrimary.Reduced E.tateShafarevich) 1))

/-- The finite two-Selmer dimension differs from the classical corank by the
dimensions of rational two-torsion and the two-torsion of reduced Sha. -/
theorem finiteSelmerLog_eq_corank_add_corrections (E : Affine ℚ) [E.IsElliptic] :
    Nat.log 2 (selmerCard E 1) = classicalSelmerCorank E + rationalTwoLog E + reducedShaTwoLog E := by
  have : Module.Finite ℤ E.Point := OMA.solution E
  have : Finite (BSDPersistentTateModule.layer E.Point 1) :=
    BSDReducedPrimary.finite_firstLayer_of_finitelyGenerated E.Point
  have hf := finite_shaTwo E
  have : Finite (BSDReducedPrimary.Reduced E.tateShafarevich) :=
    BSDReducedPrimary.finite_reduced _ hf
  rw [← descentCard_eq_selmerCard E 1]
  change Nat.log 2 (Nat.card (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) *
    Nat.card (BSDPersistentTateModule.layer E.tateShafarevich 1)) = _
  rw [BSDReducedPrimary.card_quotient_two_eq_rank_mul_firstLayer,
    BSDReducedPrimary.card_firstLayer_eq_persistent_mul_reduced _ hf,
    BSDReducedPrimary.card_firstLayer_eq_pow_log E.Point,
    BSDPersistentTateModule.card_persistentTwo_eq_pow_log _ hf,
    BSDReducedPrimary.card_firstLayer_eq_pow_log (BSDReducedPrimary.Reduced E.tateShafarevich)]
  simp only [rationalTwoLog, reducedShaTwoLog, ← pow_add, Nat.log_pow (show 1 < (2 : ℕ) by decide)]
  rw [← primarySelmerCorank_eq_classicalSelmerCorank, primarySelmerCorank_eq_rank_add_shaTateRank,
    BSDPadicTateModule.padicRank_eq_log_persistentTwo _ hf]
  omega

/-- The finite-level form of the sign theorem suffices when the reduced
Sha contribution is even, as supplied by the Cassels–Tate pairing. -/
theorem parity_input_of_finite_selmer_parity
    (hEven : ∀ (E : Affine ℚ) [E.IsElliptic], Even (reducedShaTwoLog E))
    (hFinite : ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
      HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
      (Nat.log 2 (selmerCard E 1)) % 2 = (a + rationalTwoLog E) % 2) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_iff_classicalSelmerCorank.mpr
  intro E hE L a hL ha
  have hp := hFinite E L a hL ha
  obtain ⟨k, hk⟩ := hEven E
  rw [finiteSelmerLog_eq_corank_add_corrections, hk] at hp
  omega

/-- The finite Selmer sign formula and a Cassels–Tate pairing with divisible
radical give the parity hypothesis in the BSD reduction. -/
theorem parity_input_of_pairing_and_finite_selmer_parity
    (hPairing : ∀ (E : Affine ℚ) [E.IsElliptic],
      ∃ b : BSDAlternatingPrimaryPairing.Pairing (twoPrimary E.tateShafarevich),
        BSDAlternatingPrimaryPairing.Alternating b ∧
          ∀ x, (∀ y, b x y = 0) ↔ x ∈ BSDReducedPrimary.divisibleInside E.tateShafarevich)
    (hFinite : ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
      HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
      (Nat.log 2 (selmerCard E 1)) % 2 = (a + rationalTwoLog E) % 2) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_of_finite_selmer_parity _ hFinite
  intro E _
  obtain ⟨b, ha, hr⟩ := hPairing E
  exact BSDAlternatingPrimaryPairing.even_log_card_reduced_two_torsion (finite_shaTwo E) b ha hr

/-- A finite order computed using one continuation is also the order of
any other continuation used in the registered statement. -/
theorem analyticOrder_eq_of_continuations {E : Affine ℚ} {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') :
    meromorphicOrderAt L 1 = meromorphicOrderAt L' 1 :=
  meromorphicOrderAt_congr (hL.unique hL' 1)

/-- It suffices to establish Selmer parity for a single continuation per curve. -/
theorem parity_input_of_continuation
    (h : ∀ (E : Affine ℚ) [E.IsElliptic],
      ∃ (L : ℂ → ℂ) (a : ℕ), HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 = a ∧ primarySelmerCorank E % 2 = a % 2) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_iff_primarySelmerCorank.mpr
  intro E hE L a hL ha
  obtain ⟨L', a', hL', ha', hp⟩ := h E
  have horder := analyticOrder_eq_of_continuations hL hL'
  rw [ha, ha'] at horder
  have horders : a = a' := by exact_mod_cast horder
  simpa only [← horders] using hp

/-- The exact reduction follows once the completed Hasse–Weil continuation
has a functional equation and its root number agrees with the Selmer sign. -/
theorem parity_input_of_functional_equation
    (h : ∀ (E : Affine ℚ) [E.IsElliptic],
      ∃ (N : ℕ) (L : ℂ → ℂ) (ε : ℂ),
        0 < N ∧ HasAnalyticContinuation E L ∧
        BSDParityFunctionalEquation.reflectsNearOne (BSDParityFunctionalEquation.completionFactor N * L) ε ∧
        ε = (-1 : ℂ)^(primarySelmerCorank E)) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_iff_primarySelmerCorank.mpr
  intro E hE L a hL ha
  obtain ⟨N, L', ε, _, hL', hFE, hε⟩ := h E
  have ha' := (analyticOrder_eq_of_continuations hL'.hasMeromorphicContinuation hL).trans ha
  have hC := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_analyticAt_one N
  exact BSDParityFunctionalEquation.order_parity_of_completed_sign hC
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.ellipticCompletionFactor_one_ne_zero N)
    (hC.mul (hL'.1 1)) ha'
    (hFE.mono (fun s hs => hs.trans (congrArg (· * _) hε)))

/-- The remaining inputs for parity are a coefficient-matching Fricke
eigenform and the arithmetic identity for its sign. -/
theorem parity_input_of_fricke_model
    (hmod : ∀ (E : Affine ℚ) [E.IsElliptic], Nonempty (BSDFrickeMellin.FrickeModel E))
    (hSign : ∀ (E : Affine ℚ) [E.IsElliptic] (M : BSDFrickeMellin.FrickeModel E),
      -M.eigenvalue = (-1 : ℂ)^(classicalSelmerCorank E)) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_of_functional_equation
  intro E hE
  obtain ⟨M⟩ := hmod E
  exact ⟨M.level, M.continuation, -M.eigenvalue, M.level_pos,
    M.isContinuation BSDEllipticAbsoluteConvergence.solution, M.reflectsNearOne,
    (hSign E M).trans (congrArg (fun d : ℕ => (-1 : ℂ)^d)
      (primarySelmerCorank_eq_classicalSelmerCorank E).symm)⟩

/-- An alternating Cassels–Tate pairing with divisible radical makes the
reduced Sha correction to the finite Selmer dimension even. -/
theorem even_reducedShaTwoLog_of_classical_pairing (E : Affine ℚ) [E.IsElliptic]
    (hPairing : ∃ (b : BSDAlternatingPrimaryPairing.Pairing (BSDClassicalShaPairing.classicalSha E))
        (D : AddSubgroup (BSDClassicalShaPairing.classicalSha E)),
        BSDAlternatingPrimaryPairing.Alternating b ∧
        IsGreatest {S | BSDAlternatingPrimaryPairing.DivisibleSubgroup S} D ∧
        ∀ x, (∀ y, b x y = 0) ↔ x ∈ D) : Even (reducedShaTwoLog E) := by
  obtain ⟨b, D, ha, hD, hr⟩ := hPairing
  obtain ⟨c, hc, hcr⟩ := BSDClassicalShaPairing.exists_registered_pairing_of_classical E
    (finite_shaTwo E) b ha D hD hr
  exact BSDAlternatingPrimaryPairing.even_log_card_reduced_two_torsion (finite_shaTwo E) c hc hcr

/-- The classical Cassels–Tate theorem and a finite Selmer sign identity
for the matching Fricke form imply the parity step of the BSD reduction. -/
theorem parity_input_of_classical_pairing_and_finite_sign
    (hmod : ∀ (E : Affine ℚ) [E.IsElliptic], Nonempty (BSDFrickeMellin.FrickeModel E))
    (hPairing : ∀ (E : Affine ℚ) [E.IsElliptic],
      ∃ (b : BSDAlternatingPrimaryPairing.Pairing (BSDClassicalShaPairing.classicalSha E))
        (D : AddSubgroup (BSDClassicalShaPairing.classicalSha E)),
        BSDAlternatingPrimaryPairing.Alternating b ∧
        IsGreatest {S | BSDAlternatingPrimaryPairing.DivisibleSubgroup S} D ∧
        ∀ x, (∀ y, b x y = 0) ↔ x ∈ D)
    (hSign : ∀ (E : Affine ℚ) [E.IsElliptic] (M : BSDFrickeMellin.FrickeModel E),
      -M.eigenvalue * (-1 : ℂ)^(rationalTwoLog E) =
        (-1 : ℂ)^(BSDClassicalFiniteSelmer.classicalTwoDimension E)) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  apply parity_input_of_fricke_model hmod
  intro E _ M
  obtain ⟨k, hk⟩ := even_reducedShaTwoLog_of_classical_pairing E (hPairing E)
  have hz := hSign E M
  rw [BSDClassicalFiniteSelmer.classicalTwoDimension_eq_log,
    ← BSDClassicalFiniteSelmer.selmerCard_eq_classical E 1,
    finiteSelmerLog_eq_corank_add_corrections, hk] at hz
  have he : (-1 : ℂ)^(k+k) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [pow_add, he, mul_one, pow_add] at hz
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hz

end BSDPrimarySelmerExponent

#print axioms BSDPrimarySelmerExponent.growthExponent_eq_primary_persistent

#print axioms BSDPrimarySelmerExponent.parity_input_iff_primarySelmer_parity

#print axioms BSDPrimarySelmerExponent.parity_input_iff_primaryTateTwoDimension

#print axioms BSDPrimarySelmerExponent.primarySelmerCorank_eq_rank_add_shaTateRank
#print axioms BSDPrimarySelmerExponent.parity_input_iff_primarySelmerCorank
#print axioms BSDPrimarySelmerExponent.selmerDivisiblePrimaryEquiv
#print axioms BSDPrimarySelmerExponent.shaDivisiblePrimaryEquiv
#print axioms BSDPrimarySelmerExponent.parity_input_of_continuation
#print axioms BSDPrimarySelmerExponent.parity_input_of_functional_equation
#print axioms BSDPrimarySelmerExponent.parity_input_of_fricke_model
#print axioms BSDPrimarySelmerExponent.parity_input_iff_classicalSelmerCorank
#print axioms BSDPrimarySelmerExponent.classicalSha_contains_padicQuotient_of_rank_parity_ne
#print axioms BSDPrimarySelmerExponent.finiteSelmerLog_eq_corank_add_corrections
#print axioms BSDPrimarySelmerExponent.parity_input_of_finite_selmer_parity
#print axioms BSDPrimarySelmerExponent.parity_input_of_pairing_and_finite_selmer_parity
#print axioms BSDPrimarySelmerExponent.parity_input_of_classical_pairing_and_finite_sign
#print axioms BSDPrimarySelmerExponent.even_reducedShaTwoLog_of_classical_pairing
