import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1
import Mathlib

/-! Identify the persistent order-two classes in the BSD parity reduction with
reduction modulo two of the group of compatible dyadic division sequences. -/

namespace BSDPersistentTateModule

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1 (exists_divisible_half)

variable (A : Type*) [AddCommGroup A]

/-- Compatible sequences starting at zero, with the transition map doubling. -/
def towers : AddSubgroup (ℕ → A) where
  carrier := {t | t 0 = 0 ∧ ∀ n, (2 : ℕ) • t (n + 1) = t n}
  zero_mem' := ⟨rfl, fun _ => nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨hx₀, hx⟩ ⟨hy₀, hy⟩
    refine ⟨by rw [Pi.add_apply, hx₀, hy₀, add_zero], ?_⟩
    intro n
    rw [Pi.add_apply, nsmul_add, hx n, hy n, Pi.add_apply]
  neg_mem' := by
    rintro x ⟨hx₀, hx⟩
    refine ⟨by rw [Pi.neg_apply, hx₀, neg_zero], ?_⟩
    intro n
    rw [Pi.neg_apply, smul_neg, hx n, Pi.neg_apply]

/-- The subgroup of order at most two that remains divisible by all powers of two. -/
def persistentTwo : AddSubgroup A where
  carrier := {x | (2 : ℕ) • x = 0 ∧ ∀ n : ℕ, ∃ y : A, (2^n : ℕ) • y = x}
  zero_mem' := ⟨nsmul_zero _, fun _ => ⟨0, nsmul_zero _⟩⟩
  add_mem' := by
    rintro x y ⟨hx₀, hx⟩ ⟨hy₀, hy⟩
    refine ⟨by rw [nsmul_add, hx₀, hy₀, add_zero], fun n => ?_⟩
    obtain ⟨s, hs⟩ := hx n
    obtain ⟨t, ht⟩ := hy n
    exact ⟨s + t, by rw [nsmul_add, hs, ht]⟩
  neg_mem' := by
    rintro x ⟨hx₀, hx⟩
    refine ⟨by rw [smul_neg, hx₀, neg_zero], fun n => ?_⟩
    obtain ⟨s, hs⟩ := hx n
    exact ⟨-s, by rw [smul_neg, hs]⟩

private theorem eval_add (t : towers A) (i n : ℕ) :
    (2^n : ℕ) • t.val (i + n) = t.val i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_comm, mul_nsmul]
    change (2^n : ℕ) • ((2 : ℕ) • t.val ((i + n) + 1)) = t.val i
    exact (congrArg ((2^n : ℕ) • ·) (t.property.2 (i + n))).trans ih

/-- Evaluation at the order-two term takes values in the persistent classes. -/
def evalTwo : towers A →+ persistentTwo A where
  toFun t := ⟨t.val 1, (t.property.2 0).trans t.property.1,
    fun n => ⟨t.val (1 + n), eval_add A t 1 n⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalTwo_surjective (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    Function.Surjective (evalTwo A) := by
  classical
  intro x
  let D := {z : A // ∀ n : ℕ, ∃ y : A, (2^n : ℕ) • y = z}
  choose half hhalf using fun z : D => exists_divisible_half hfinite z.property
  let u : ℕ → D := fun n => Nat.rec ⟨x.val, x.property.2⟩
    (fun _ z => ⟨half z, (hhalf z).1⟩) n
  let t : ℕ → A := fun n => Nat.casesOn n 0 (fun j => (u j).val)
  have ht₀ : t 0 = 0 := rfl
  have ht (n : ℕ) : (2 : ℕ) • t (n + 1) = t n := by
    cases n with
    | zero => exact x.property.1
    | succ n => exact (hhalf (u n)).2
  exact ⟨⟨t, ht₀, ht⟩, Subtype.ext rfl⟩

theorem evalTwo_ker_eq_double_range :
    (evalTwo A).ker = (nsmulAddMonoidHom (2 : ℕ) : towers A →+ towers A).range := by
  ext t
  change evalTwo A t = 0 ↔ ∃ s : towers A, (2 : ℕ) • s = t
  constructor
  · intro h
    have ht : t.val 1 = 0 := congrArg Subtype.val h
    let s : towers A := ⟨fun n => t.val (n + 1), ht, fun n => t.property.2 (n + 1)⟩
    exact ⟨s, Subtype.ext (funext fun n => t.property.2 n)⟩
  · rintro ⟨s, rfl⟩
    rw [map_nsmul]
    exact Subtype.ext (evalTwo A s).property.1

/-- Reduction of compatible division sequences modulo doubling. -/
noncomputable def towerModTwoEquivPersistent
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    (towers A ⧸ (nsmulAddMonoidHom (2 : ℕ) : towers A →+ towers A).range) ≃+ persistentTwo A := by
  rw [← evalTwo_ker_eq_double_range]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (evalTwo A) (evalTwo_surjective A hfinite)

theorem card_persistentTwo_eq_card_tower_mod_two
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    Nat.card (persistentTwo A) =
      Nat.card (towers A ⧸ (nsmulAddMonoidHom (2 : ℕ) : towers A →+ towers A).range) :=
  Nat.card_congr (towerModTwoEquivPersistent A hfinite).symm.toEquiv

/-- The two-torsion classes admitting at least `n` successive divisions. -/
def orderTwoImage (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (2 : ℕ) : A →+ A).ker ⊓
    (nsmulAddMonoidHom (2^n : ℕ) : A →+ A).range

/-- The subgroup annihilated by `2^n`. -/
def layer (n : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (2^n : ℕ) : A →+ A).ker

private theorem succ_pow_smul (n : ℕ) (a : A) : (2^(n + 1) : ℕ) • a =
    (2 : ℕ) • ((2^n : ℕ) • a) := by rw [pow_succ, mul_nsmul]

private def orderTwoProjection (n : ℕ) : layer A (n+1) →+ orderTwoImage A n where
  toFun t := ⟨(2^n : ℕ) • t.val, (succ_pow_smul A n t.val).symm.trans t.property, t.val, rfl⟩
  map_zero' := Subtype.ext (nsmul_zero _)
  map_add' t s := Subtype.ext (nsmul_add t.val s.val (2^n : ℕ))

private theorem orderTwoProjection_surjective (n : ℕ) : Function.Surjective (orderTwoProjection A n) := by
  rintro ⟨x, hx, y, hy⟩
  have he : (2^n : ℕ) • y = x := hy
  have hz : (2^(n + 1) : ℕ) • y = 0 := by rw [succ_pow_smul, he]; exact hx
  exact ⟨⟨y, hz⟩, Subtype.ext he⟩

private def layerEquivProjectionKernel (n : ℕ) : layer A n ≃+ (orderTwoProjection A n).ker where
  toFun t := ⟨⟨t.val, by
    change (2^(n+1) : ℕ) • t.val = 0
    rw [succ_pow_smul, show (2^n : ℕ) • t.val = 0 from t.property, nsmul_zero]⟩,
    Subtype.ext t.property⟩
  invFun t := ⟨t.val.val, congrArg Subtype.val t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem card_layer_succ (n : ℕ) : Nat.card (layer A (n+1)) =
    Nat.card (orderTwoImage A n) * Nat.card (layer A n) := by
  let f := orderTwoProjection A n
  rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f
      (orderTwoProjection_surjective A n)).toEquiv,
    Nat.card_congr (layerEquivProjectionKernel A n).symm.toEquiv]

/-- Since the first layer is finite, the images in it stabilize at the persistent classes. -/
theorem eventually_orderTwoImage_eq_persistent
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, orderTwoImage A n = persistentTwo A := by
  have hincl (n : ℕ) : persistentTwo A ≤ orderTwoImage A n := fun _ h => ⟨h.1, h.2 n⟩
  by_contra h
  let F : Set A := {a : A | (2 : ℕ) • a = 0} \ (persistentTwo A : Set A)
  have hex (n : ℕ) : ∃ a ∈ F, ∃ y : A, (2^n : ℕ) • y = a := by
    by_contra hd
    apply h
    refine ⟨n, fun m hm => le_antisymm ?_ (hincl m)⟩
    intro a ha
    by_contra hna
    obtain ⟨y, hy⟩ := ha.2
    refine hd ⟨a, ⟨ha.1, hna⟩, (2^(m-n) : ℕ) • y, ?_⟩
    exact (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.pow_smul_of_le hm y).trans hy
  obtain ⟨a, ha, hall⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.exists_mem_divisible
      (hfinite.subset (show F ⊆ _ from Set.sdiff_subset)) hex
  exact ha.2 ⟨ha.1, hall⟩

/-- The exact eventual growth factor of the layers is the cardinality of the persistent classes. -/
theorem exists_eventual_card_layer_mul_card_persistentTwo
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    ∃ N : ℕ, ∀ n : ℕ, Nat.card (layer A (N+n)) =
      Nat.card (persistentTwo A)^n * Nat.card (layer A N) := by
  obtain ⟨N, hN⟩ := eventually_orderTwoImage_eq_persistent A hfinite
  refine ⟨N, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    change Nat.card (layer A ((N+n)+1)) = _
    rw [card_layer_succ, hN _ (Nat.le_add_right N n), ih, pow_succ, Nat.mul_comm,
      Nat.mul_assoc]
    ring

/-- The eventual cardinal multiplier is a power of two. -/
theorem card_persistentTwo_eq_pow_log
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    Nat.card (persistentTwo A) = 2 ^ Nat.log 2 (Nat.card (persistentTwo A)) := by
  have : Finite {a : A // (2 : ℕ) • a = 0} := Set.finite_coe_iff.mpr hfinite
  have : Finite (persistentTwo A) := Finite.of_injective
    (fun x : persistentTwo A => (⟨x.val, x.property.1⟩ : {a : A // (2 : ℕ) • a = 0}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {a : A // (2 : ℕ) • a = 0} => z.val) h))
  have hp : IsPGroup 2 (Multiplicative (persistentTwo A)) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 : ℕ) • Multiplicative.toAdd x = 0
    exact Subtype.ext (Multiplicative.toAdd x).property.1
  obtain ⟨m, hm⟩ := hp.exists_card_dvd_pow
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  change Nat.card (persistentTwo A) = 2^e at he
  rw [he, Nat.log_pow (by decide)]

/-- The exponent read from persistent classes is exactly the eventual base-two growth rate. -/
theorem exists_eventual_card_layer_with_log_persistentTwo
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) :
    ∃ N : ℕ, ∀ n : ℕ, Nat.card (layer A (N+n)) =
      2 ^ (Nat.log 2 (Nat.card (persistentTwo A)) * n) * Nat.card (layer A N) := by
  obtain ⟨N, hN⟩ := exists_eventual_card_layer_mul_card_persistentTwo A hfinite
  refine ⟨N, fun n => ?_⟩
  rw [hN, pow_mul]
  exact congrArg (fun c : ℕ => c^n * Nat.card (layer A N)) (card_persistentTwo_eq_pow_log A hfinite)

/-- An upper bound along arbitrarily large levels bounds the exponent of the
persistent classes, and that exponent also bounds the layer sizes. -/
theorem log_persistentTwo_le_iff_card_layer_growth
    (hfinite : {a : A | (2 : ℕ) • a = 0}.Finite) (d : ℕ) :
    Nat.log 2 (Nat.card (persistentTwo A)) ≤ d ↔
      ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B, Nat.card (layer A n) ≤ C * 2^(d*n) := by
  let r := Nat.log 2 (Nat.card (persistentTwo A))
  obtain ⟨N, hN⟩ := exists_eventual_card_layer_with_log_persistentTwo A hfinite
  have : Finite (layer A N) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite hfinite N)
  have hC : 1 ≤ Nat.card (layer A N) := Nat.card_pos
  change r ≤ d ↔ _
  constructor
  · intro hr
    refine ⟨Nat.card (layer A N), fun B => ⟨N+B, Nat.le_add_left B N, ?_⟩⟩
    rw [hN B, Nat.mul_comm (2 ^ (r*B))]
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_right B hr).trans (Nat.mul_le_mul_left d (Nat.le_add_left B N)))
  · rintro ⟨C, hbound⟩
    by_contra! hr
    obtain ⟨n, hlarge, hcard⟩ := hbound (N+(C*2^(d*N)+1))
    have hn : N ≤ n := (Nat.le_add_right _ _).trans hlarge
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hm : C*2^(d*N) ≤ m := by omega
    have hd : r*m = (r-d)*m + d*m := by rw [← Nat.add_mul, Nat.sub_add_cancel hr.le]
    have hbad : (2 : ℕ)^(r*m) ≤ C*2^(d*(N+m)) := by
      calc
        (2 : ℕ)^(r*m) = 2^(r*m)*1 := (Nat.mul_one _).symm
        _ ≤ 2^(r*m)*Nat.card (layer A N) := Nat.mul_le_mul_left _ hC
        _ = Nat.card (layer A (N+m)) := (hN m).symm
        _ ≤ _ := hcard
    rw [hd, pow_add, Nat.mul_add, pow_add, ← Nat.mul_assoc] at hbad
    have hsmall : (2 : ℕ)^((r-d)*m) ≤ C*2^(d*N) :=
      Nat.le_of_mul_le_mul_right hbad (by positivity)
    have hmono : m ≤ (r-d)*m := by
      calc
        m = 1*m := (Nat.one_mul m).symm
        _ ≤ (r-d)*m := Nat.mul_le_mul_right m (Nat.sub_pos_of_lt hr)
    exact (hm.trans_lt (m.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hmono))).not_ge hsmall

/-- The subgroup divisible by all powers of two. -/
def infinitelyDivisible : AddSubgroup A := ⨅ n : ℕ,
  (nsmulAddMonoidHom (2^n : ℕ) : A →+ A).range

@[simp] theorem mem_infinitelyDivisible (x : A) :
    x ∈ infinitelyDivisible A ↔ ∀ n : ℕ, ∃ y : A, (2^n : ℕ) • y = x := by
  simp only [infinitelyDivisible, AddSubgroup.mem_iInf]
  rfl

/-- The persistent classes at any finite torsion level. -/
def persistentLayer (n : ℕ) : AddSubgroup A := layer A n ⊓ infinitelyDivisible A

/-- Evaluate a compatible tower at its order-`2^n` term. -/
def evalLayer (n : ℕ) : towers A →+ persistentLayer A n where
  toFun t := ⟨t.val n, by
    change (2^n : ℕ) • t.val n = 0
    simpa only [Nat.zero_add] using (eval_add A t 0 n).trans t.property.1,
    (mem_infinitelyDivisible A _).mpr fun m => ⟨t.val (n+m), eval_add A t n m⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- When the first layer is finite, every persistent finite-order class
extends to a compatible tower. -/
theorem evalLayer_surjective (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) (n : ℕ) :
    Function.Surjective (evalLayer A n) := by
  classical
  intro x
  let D := infinitelyDivisible A
  choose half hhalf using fun z : D => exists_divisible_half hfinite
    ((mem_infinitelyDivisible A z.val).mp z.property)
  let u : ℕ → D := fun j => Nat.rec ⟨x.val, x.property.2⟩
    (fun _ z => ⟨half z, (mem_infinitelyDivisible A _).mpr (hhalf z).1⟩) j
  let t (j : ℕ) : A := if j ≤ n then (2^(n-j) : ℕ) • x.val else (u (j-n)).val
  have hzero : t 0 = 0 := by
    simp only [t, Nat.zero_le, if_pos, Nat.sub_zero]
    exact x.property.1
  have hstep (j : ℕ) : (2 : ℕ) • t (j+1) = t j := by
    by_cases hsmall : j+1 ≤ n
    · simp only [t, if_pos hsmall, if_pos (Nat.le_of_succ_le hsmall)]
      have hsub : n-j = (n-(j+1))+1 := by omega
      rw [← mul_smul, hsub, pow_succ']
    · by_cases heq : j = n
      · subst j
        simp only [t, if_neg hsmall, le_rfl, if_pos, Nat.sub_self, pow_zero, one_nsmul]
        rw [show n+1-n = 1 by omega]
        exact (hhalf (u 0)).2
      · have hj : ¬ j ≤ n := by omega
        simp only [t, if_neg hsmall, if_neg hj]
        rw [show j+1-n = (j-n)+1 by omega]
        exact (hhalf (u (j-n))).2
  refine ⟨⟨t, hzero, hstep⟩, Subtype.ext ?_⟩
  change t n = x.val
  simp [t]

theorem evalLayer_ker_eq_pow_range (n : ℕ) :
    (evalLayer A n).ker = (nsmulAddMonoidHom (2^n : ℕ) : towers A →+ towers A).range := by
  ext t
  change evalLayer A n t = 0 ↔ ∃ s : towers A, (2^n : ℕ) • s = t
  constructor
  · intro h
    have ht : t.val n = 0 := congrArg Subtype.val h
    let s : towers A := ⟨fun j => t.val (j+n), by simpa only [Nat.zero_add] using ht,
      fun j => by
        change (2 : ℕ) • t.val (j+1+n) = t.val (j+n)
        rw [show j+1+n = (j+n)+1 by omega]
        exact t.property.2 (j+n)⟩
    exact ⟨s, Subtype.ext (funext fun j => eval_add A t j n)⟩
  · rintro ⟨s, rfl⟩
    rw [map_nsmul]
    exact Subtype.ext (evalLayer A n s).property.1

/-- The Tate module modulo `2^n` maps isomorphically to the persistent classes
at level `n`. -/
noncomputable def towerModPowEquivPersistentLayer
    (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite) (n : ℕ) :
    (towers A ⧸ (nsmulAddMonoidHom (2^n : ℕ) : towers A →+ towers A).range) ≃+
      persistentLayer A n := by
  rw [← evalLayer_ker_eq_pow_range]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (evalLayer A n) (evalLayer_surjective A hfinite n)

end BSDPersistentTateModule

#print axioms BSDPersistentTateModule.card_persistentTwo_eq_card_tower_mod_two

#print axioms BSDPersistentTateModule.exists_eventual_card_layer_mul_card_persistentTwo

#print axioms BSDPersistentTateModule.exists_eventual_card_layer_with_log_persistentTwo

#print axioms BSDPersistentTateModule.log_persistentTwo_le_iff_card_layer_growth

#print axioms BSDPersistentTateModule.towerModPowEquivPersistentLayer
