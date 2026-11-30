import BSDUnconditionalSelmerCriterionVerification
import BSDPersistentTateModule
import MordellWeilFromOMA
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3

/-! The eventual growth of the registered Selmer counts over the rationals.
The Mordell–Weil input is the merged proof of `weakBSD.R1.H1` by @nijv. -/

namespace BSDRegisteredSelmerGrowth

open WeierstrassCurve HasseWeil BSDContinuousCohomology

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
  (card_quotient_range_nsmul_pow_succ index_range_nsmul_eq relIndex_torsion_bound)

open BSDPersistentTateModule (persistentTwo)

noncomputable def selmerCard (E : Affine ℚ) (n : ℕ) : ℕ :=
  Nat.card (Quotient (dyadicSelmerSetoid E n))

noncomputable def growthExponent (E : Affine ℚ) : ℕ :=
  Module.finrank ℤ E.Point + Nat.log 2 (Nat.card (persistentTwo E.tateShafarevich))

theorem selmerCard_pos (E : Affine ℚ) [E.IsElliptic] (n : ℕ) : 0 < selmerCard E n := by
  have : Finite (Quotient (dyadicSelmerSetoid E n)) := finite_registered_dyadic_selmer E n
  have : Nonempty (Quotient (dyadicSelmerSetoid E n)) :=
    ⟨shaTimesFixedQuotientEquivSelmer E n (⟨0, nsmul_zero _⟩, 0)⟩
  exact Nat.card_pos

private theorem rationalQuotientCard_eq (E : Affine ℚ) (n : ℕ) :
    Nat.card (DyadicRationalPointQuotient E n) =
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) := by
  unfold DyadicRationalPointQuotient
  have h : Classical.decEq ℚ = (inferInstance : DecidableEq ℚ) := Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq ℚ => letI := d
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range)) h

/-- The finite descent cardinality is the product of the rational quotient
and the corresponding Sha layer. -/
theorem descentCard_eq_selmerCard (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} = selmerCard E n := by
  rw [← rationalQuotientCard_eq, Nat.mul_comm]
  exact sha_card_mul_rational_quotient_card_eq_selmer_card E n

private theorem finite_first_sha (E : Affine ℚ) [E.IsElliptic] :
    {x : E.tateShafarevich | (2 : ℕ) • x = 0}.Finite := by
  have : Finite (Quotient (dyadicSelmerSetoid E 1)) := finite_registered_two_selmer E
  obtain ⟨i⟩ := sha_layer_embeds_in_selmer E 1
  exact Set.finite_coe_iff.mpr (Finite.of_injective i i.injective)

/-- The registered finite-level Selmer counts eventually have constant ratio,
with exponent the sum of the rational-point rank and the persistent Sha exponent. -/
theorem eventually_selmerCard_succ (E : Affine ℚ) [E.IsElliptic] :
    ∃ N : ℕ, ∀ n ≥ N, selmerCard E (n+1) = 2 ^ growthExponent E * selmerCard E n := by
  have : Module.Finite ℤ E.Point := OMA.solution E
  have hfinite := finite_first_sha E
  obtain ⟨N₁, h₁⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N₂, h₂⟩ := BSDPersistentTateModule.eventually_orderTwoImage_eq_persistent
    E.tateShafarevich hfinite
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hsha : Nat.card {x : E.tateShafarevich // (2 ^ (n+1) : ℕ) • x = 0} =
      Nat.card (persistentTwo E.tateShafarevich) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} := by
    have h := BSDPersistentTateModule.card_layer_succ E.tateShafarevich n
    rw [h₂ n ((le_max_right _ _).trans hn)] at h
    exact h
  unfold growthExponent
  rw [← descentCard_eq_selmerCard E (n+1), ← descentCard_eq_selmerCard E n,
    hsha, h₁ n ((le_max_left _ _).trans hn),
    BSDPersistentTateModule.card_persistentTwo_eq_pow_log E.tateShafarevich hfinite, pow_add, Nat.log_pow (by decide)]
  ring

/-- The eventual Selmer exponent is uniquely determined by the finite counts. -/
theorem growthExponent_eq_of_eventual_ratio (E : Affine ℚ) [E.IsElliptic] (d N : ℕ)
    (h : ∀ n ≥ N, selmerCard E (n+1) = 2^d * selmerCard E n) : growthExponent E = d := by
  obtain ⟨M, hM⟩ := eventually_selmerCard_succ E
  let n := max M N
  have he : 2^growthExponent E * selmerCard E n = 2^d * selmerCard E n :=
    (hM n (le_max_left _ _)).symm.trans (h n (le_max_right _ _))
  exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right (selmerCard_pos E n) he)

/-- The upper bound in the parity reduction can be read from comparisons of
successive Selmer counts at arbitrarily large finite levels. -/
theorem growthExponent_le_iff_frequent_ratio_bound (E : Affine ℚ) [E.IsElliptic] (d : ℕ) :
    growthExponent E ≤ d ↔
      ∀ B : ℕ, ∃ n ≥ B, selmerCard E (n+1) ≤ 2^d * selmerCard E n := by
  obtain ⟨N, hN⟩ := eventually_selmerCard_succ E
  constructor
  · intro h B
    refine ⟨max N B, le_max_right _ _, ?_⟩
    rw [hN _ (le_max_left _ _)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  · intro h
    obtain ⟨n, hn, h⟩ := h N
    rw [hN n hn] at h
    exact (Nat.pow_le_pow_iff_right (by decide)).mp
      (Nat.le_of_mul_le_mul_right h (selmerCard_pos E n))

/-- The exact open upper-bound input of the parity reduction, expressed as a
bound on consecutive Selmer counts. -/
theorem parityReduction_upper_iff_frequent_ratio_bound :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H1 ↔
      ∀ (E : Affine ℚ) [E.IsElliptic],
        (¬ ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
          (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
        ∃ (L : ℂ → ℂ) (a : ℕ), HasMeromorphicContinuation E L ∧
          meromorphicOrderAt L 1 = a ∧
          ∀ B : ℕ, ∃ n ≥ B, selmerCard E (n+1) ≤ 2^(a+1) * selmerCard E n := by
  constructor
  · intro h E hE hhigh
    obtain ⟨L, a, hL, ha, hupper⟩ := h E hhigh
    exact ⟨L, a, hL, ha, (growthExponent_le_iff_frequent_ratio_bound E (a+1)).mp hupper⟩
  · intro h E hE hhigh
    obtain ⟨L, a, hL, ha, hupper⟩ := h E hhigh
    exact ⟨L, a, hL, ha, (growthExponent_le_iff_frequent_ratio_bound E (a+1)).mpr hupper⟩

/-- The open analytic comparison in the root reduction is precisely equality
of the analytic order with the exponent determined by the Selmer counts. -/
theorem root_analytic_iff_selmer_growthExponent :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 ↔
      ∀ (E : Affine ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ,
        HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = growthExponent E := by
  constructor
  · intro h E hE
    obtain ⟨L, a, hL, ha, N, hN⟩ := h E
    have hratio (n : ℕ) (hn : N ≤ n) : selmerCard E (n+1) = 2^a * selmerCard E n := by
      rw [← descentCard_eq_selmerCard E (n+1), ← descentCard_eq_selmerCard E n]
      exact (hN n hn).2
    refine ⟨L, hL, ?_⟩
    rw [growthExponent_eq_of_eventual_ratio E a N hratio]
    exact ha
  · intro h E hE
    obtain ⟨L, hL, ha⟩ := h E
    obtain ⟨N, hN⟩ := eventually_selmerCard_succ E
    refine ⟨L, growthExponent E, hL, ha, N, fun n hn => ?_⟩
    beta_reduce
    rw [descentCard_eq_selmerCard E (n+1), descentCard_eq_selmerCard E n]
    exact ⟨(selmerCard_pos E n).ne', hN n hn⟩

private theorem sha_once_pow_le_card (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    (Nat.card (persistentTwo E.tateShafarevich))^n ≤
      Nat.card (BSDPersistentTateModule.layer E.tateShafarevich n) := by
  let A := E.tateShafarevich
  have hfinite := finite_first_sha E
  induction n with
  | zero =>
    have : Finite (BSDPersistentTateModule.layer A 0) := Set.finite_coe_iff.mpr
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite hfinite 0)
    rw [pow_zero]
    exact Nat.succ_le_of_lt (Nat.card_pos (α := BSDPersistentTateModule.layer A 0))
  | succ n ih =>
    let V := BSDPersistentTateModule.orderTwoImage A n
    have : Finite {x : A // (2 : ℕ) • x = 0} := Set.finite_coe_iff.mpr hfinite
    have : Finite V := Finite.of_injective
      (fun x : V => (⟨x.val, x.property.1⟩ : {x : A // (2 : ℕ) • x = 0}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {x : A // (2 : ℕ) • x = 0} => z.val) h))
    have hle : persistentTwo A ≤ V := fun _ h => ⟨h.1, h.2 n⟩
    have hd := Nat.card_le_card_of_injective (AddSubgroup.inclusion hle)
      (AddSubgroup.inclusion_injective hle)
    rw [pow_succ, BSDPersistentTateModule.card_layer_succ]
    exact (Nat.mul_le_mul ih hd).trans_eq (Nat.mul_comm _ _)

private theorem rank_pow_le_quotientCard (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    2 ^ (Module.finrank ℤ E.Point * n) ≤
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) := by
  have : Module.Finite ℤ E.Point := OMA.solution E
  let H := (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range
  have hpos : 1 ≤ H.relIndex (Submodule.torsion ℤ E.Point).toAddSubgroup :=
    Nat.pos_of_ne_zero (relIndex_torsion_bound H).1
  change _ ≤ H.index
  rw [index_range_nsmul_eq (A := E.Point) (2^n), Nat.mul_comm (Module.finrank ℤ E.Point) n, pow_mul]
  exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hpos)

/-- The eventual Selmer exponent gives a lower bound on the count at every level. -/
theorem growthExponent_lower_bound_at_each_level (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    2 ^ (growthExponent E * n) ≤ selmerCard E n := by
  have hsha := sha_once_pow_le_card E n
  rw [BSDPersistentTateModule.card_persistentTwo_eq_pow_log E.tateShafarevich (finite_first_sha E),
    ← pow_mul] at hsha
  rw [← descentCard_eq_selmerCard E n, growthExponent, Nat.add_mul, pow_add]
  exact Nat.mul_le_mul (rank_pow_le_quotientCard E n) hsha

/-- A sufficiently small count at a single positive level certifies an upper
bound on the eventual Selmer exponent. -/
theorem growthExponent_le_of_one_level_bound (E : Affine ℚ) [E.IsElliptic]
    (d n : ℕ) (hn : 0 < n) (h : selmerCard E n ≤ 2 ^ (d*n)) : growthExponent E ≤ d := by
  have h' := (growthExponent_lower_bound_at_each_level E n).trans h
  exact Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right (by decide)).mp h') hn

/-- A finite Selmer count certifies the original cardinal obstruction when the
analytic order is a lower bound on rank and has the Selmer exponent's parity. -/
theorem sha_card_obstruction_of_one_level (E : Affine ℚ) [E.IsElliptic] (a n : ℕ)
    (hn : 0 < n) (hlower : a ≤ Module.finrank ℤ E.Point)
    (hparity : growthExponent E % 2 = a % 2)
    (hcount : selmerCard E n ≤ 2^((a+1)*n)) :
    ∃ k : ℕ, ¬ 2^k ∣ Nat.card {x : E.tateShafarevich // (2^k : ℕ) • x = 0} := by
  have hu := growthExponent_le_of_one_level_bound E (a+1) n hn hcount
  unfold growthExponent at hu hparity
  have hzero : Nat.log 2 (Nat.card (persistentTwo E.tateShafarevich)) = 0 := by omega
  have hf := finite_first_sha E
  obtain ⟨N, hN⟩ := BSDPersistentTateModule.exists_eventual_card_layer_with_log_persistentTwo
    E.tateShafarevich hf
  let C := Nat.card (BSDPersistentTateModule.layer E.tateShafarevich N)
  have : Finite (BSDPersistentTateModule.layer E.tateShafarevich N) :=
    Set.finite_coe_iff.mpr (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite hf N)
  have hC : 0 < C := Nat.card_pos
  refine ⟨N+C, ?_⟩
  change ¬ 2^(N+C) ∣ Nat.card (BSDPersistentTateModule.layer E.tateShafarevich (N+C))
  rw [hN C, hzero, zero_mul, pow_zero, one_mul]
  intro hd
  have hlt : C < 2^(N+C) := C.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left C N))
  exact hlt.not_ge (Nat.le_of_dvd hC hd)

private theorem eventually_selmerCard_pow (E : Affine ℚ) [E.IsElliptic] :
    ∃ N : ℕ, ∀ m : ℕ, selmerCard E (N+m) =
      2 ^ (growthExponent E * m) * selmerCard E N := by
  obtain ⟨N, hN⟩ := eventually_selmerCard_succ E
  refine ⟨N, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    change selmerCard E ((N+m)+1) = 2 ^ (growthExponent E * (m+1)) * selmerCard E N
    rw [hN (N+m) (Nat.le_add_right N m), ih, Nat.mul_succ, pow_add]
    ring

/-- With the parity input, the upper bound is equivalent to a single finite
comparison, using one extra power of two per level in the finite test. -/
theorem growthExponent_upper_iff_single_level_of_parity (E : Affine ℚ) [E.IsElliptic]
    (a : ℕ) (hp : growthExponent E % 2 = a % 2) :
    growthExponent E ≤ a+1 ↔ ∃ n : ℕ, 0 < n ∧ selmerCard E n ≤ 2^((a+1)*n) := by
  constructor
  · intro h
    have hr : growthExponent E ≤ a := by omega
    obtain ⟨N, hN⟩ := eventually_selmerCard_pow E
    let m := selmerCard E N
    have hm : 0 < m := selmerCard_pos E N
    refine ⟨N+m, by omega, ?_⟩
    rw [hN m]
    change 2^(growthExponent E * m) * m ≤ 2^((a+1)*(N+m))
    calc
      2^(growthExponent E * m) * m ≤ 2^(growthExponent E * m) * 2^m :=
        Nat.mul_le_mul_left _ m.lt_two_pow_self.le
      _ = 2^((growthExponent E+1)*m) := by rw [Nat.add_mul, one_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (Nat.le_add_left _ _))
  · rintro ⟨n, hn, h⟩
    exact growthExponent_le_of_one_level_bound E (a+1) n hn h

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3 (H1 H2 H3 main)

/-- Under the parity input of the proposed reduction, the exact upper-bound
hypothesis is equivalent to one successful finite comparison per curve. -/
theorem parityReduction_upper_iff_one_level (hp : H2) : H1 ↔
    ∀ (E : Affine ℚ) [E.IsElliptic],
      (¬ ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
        (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
      ∃ (L : ℂ → ℂ) (a n : ℕ), HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 = a ∧ 0 < n ∧ selmerCard E n ≤ 2^((a+1)*n) := by
  constructor
  · intro h E hE hhigh
    obtain ⟨L, a, hL, ha, hbound⟩ := h E hhigh
    obtain ⟨n, hn, hcount⟩ := (growthExponent_upper_iff_single_level_of_parity E a
      (hp E L a hL ha)).mp hbound
    exact ⟨L, a, n, hL, ha, hn, hcount⟩
  · intro h E hE hhigh
    obtain ⟨L, a, n, hL, ha, hn, hcount⟩ := h E hhigh
    exact ⟨L, a, hL, ha, growthExponent_le_of_one_level_bound E (a+1) n hn hcount⟩

/-- A one-level descent bound for each curve, together with the parity and
rank inputs, implies the original registered high-order BSD hypothesis. -/
theorem registered_sha_obstruction_of_one_level (hp : H2) (hrank : H3)
    (hcount : ∀ (E : Affine ℚ) [E.IsElliptic],
      (¬ ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
        (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
      ∃ (L : ℂ → ℂ) (a n : ℕ), HasMeromorphicContinuation E L ∧
        meromorphicOrderAt L 1 = a ∧ 0 < n ∧ selmerCard E n ≤ 2^((a+1)*n)) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H2 :=
  main ((parityReduction_upper_iff_one_level hp).mpr hcount) hp hrank
    (fun E [_] => Set.finite_coe_iff.mpr (finite_first_sha E))

end BSDRegisteredSelmerGrowth

#print axioms BSDRegisteredSelmerGrowth.eventually_selmerCard_succ
#print axioms BSDRegisteredSelmerGrowth.parityReduction_upper_iff_frequent_ratio_bound
#print axioms BSDRegisteredSelmerGrowth.root_analytic_iff_selmer_growthExponent

#print axioms BSDRegisteredSelmerGrowth.growthExponent_le_of_one_level_bound

#print axioms BSDRegisteredSelmerGrowth.sha_card_obstruction_of_one_level

#print axioms BSDRegisteredSelmerGrowth.parityReduction_upper_iff_one_level

#print axioms BSDRegisteredSelmerGrowth.registered_sha_obstruction_of_one_level
