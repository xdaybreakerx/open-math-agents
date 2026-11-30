import BSDReducedPrimary
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Topology.Instances.AddCircle.Defs

/-! The two-torsion of a finite abelian two-group with a perfect alternating
pairing into the rationals modulo the integers has even dimension. -/

namespace BSDAlternatingPrimaryPairing

open BSDPersistentTateModule BSDPrimaryDivisibleDecomposition

universe u

abbrev RationalModIntegers := AddCircle (1 : ℚ)

variable {A : Type u} [AddCommGroup A]

abbrev Pairing (A : Type u) [AddCommGroup A] := A →+ (A →+ RationalModIntegers)

def Alternating (b : Pairing A) : Prop := ∀ x, b x x = 0

def Nondegenerate (b : Pairing A) : Prop := ∀ x, (∀ y, b x y = 0) → x = 0

private theorem skew (b : Pairing A) (h : Alternating b) (x y : A) : b x y = -b y x := by
  have he := h (x + y)
  simp only [map_add, AddMonoidHom.add_apply, h x, h y, zero_add, add_zero] at he
  rw [add_comm] at he
  exact eq_neg_of_add_eq_zero_left he

private theorem mem_zmultiples_of_killed {n : ℕ} (hn : 0 < n)
    {c v : RationalModIntegers} (hc : addOrderOf c = n) (hv : n • v = 0) :
    v ∈ AddSubgroup.zmultiples c := by
  let d : RationalModIntegers := (↑((1 : ℚ) / n) : RationalModIntegers)
  have hd : addOrderOf d = n := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) hn
  have hkill (z : RationalModIntegers) (hz : n • z = 0) : z ∈ AddSubgroup.zmultiples d := by
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hz
    have he : (m : ℕ) • d = z := by
      rw [← hm]
      change m • ((↑((1 : ℚ) / n)) : AddCircle (1 : ℚ)) = _
      rw [← AddCircle.coe_nsmul]
      congr 1
      rw [nsmul_eq_mul, mul_one_div, mul_one]
    exact he ▸ (AddSubgroup.zmultiples d).nsmul_mem (AddSubgroup.mem_zmultiples d) m
  have hle : AddSubgroup.zmultiples c ≤ AddSubgroup.zmultiples d :=
    AddSubgroup.zmultiples_le.mpr (hkill c (hc ▸ addOrderOf_nsmul_eq_zero c))
  have : Finite (AddSubgroup.zmultiples d) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zmultiples, hd]; exact hn.ne')
  have heq : AddSubgroup.zmultiples c = AddSubgroup.zmultiples d := by
    apply AddSubgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zmultiples, Nat.card_zmultiples, hc, hd]
  exact heq ▸ hkill v hv

private def pairOnSubgroup (b : Pairing A) (K : AddSubgroup A) : Pairing K :=
  { toFun := fun x => (b x.val).comp K.subtype
    map_zero' := by
      ext y
      change b 0 y.val = 0
      rw [map_zero, AddMonoidHom.zero_apply]
    map_add' := by
      intro x y
      ext z
      change b (x.val + y.val) z.val = b x.val z.val + b y.val z.val
      rw [map_add, AddMonoidHom.add_apply] }

private def evalPlane (b : Pairing A) (x y : A) {n : ℕ}
    (hn : 0 < n) (hc : addOrderOf (b x y) = n) (hkill : ∀ t : A, n • t = 0) :
    A →+ AddSubgroup.zmultiples (b x y) × AddSubgroup.zmultiples (b x y) :=
  let C := AddSubgroup.zmultiples (b x y)
  ((b x).codRestrict C (fun t =>
    mem_zmultiples_of_killed hn hc (by rw [← map_nsmul, hkill, map_zero]))).prod
  ((b y).codRestrict C (fun t =>
    mem_zmultiples_of_killed hn hc (by rw [← map_nsmul, hkill, map_zero])))

private theorem evalPlane_image (b : Pairing A) (ha : Alternating b) (x y : A) {n : ℕ}
    (hn : 0 < n) (hc : addOrderOf (b x y) = n) (hkill : ∀ t : A, n • t = 0)
    (v : AddSubgroup.zmultiples (b x y) × AddSubgroup.zmultiples (b x y)) :
    ∃ m k : ℤ, evalPlane b x y hn hc hkill (m • y - k • x) = v := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp v.1.property
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp v.2.property
  refine ⟨m, k, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change b x (m • y - k • x) = v.1.val
    rw [map_sub, map_zsmul, map_zsmul, ha x, zsmul_zero, sub_zero]
    exact hm
  · change b y (m • y - k • x) = v.2.val
    rw [map_sub, map_zsmul, map_zsmul, ha y, zsmul_zero, zero_sub, skew b ha y x,
      zsmul_neg, neg_neg]
    exact hk

private theorem complement_nondegenerate (b : Pairing A) (ha : Alternating b)
    (hb : Nondegenerate b) (x y : A) {n : ℕ} (hn : 0 < n)
    (hc : addOrderOf (b x y) = n) (hkill : ∀ t : A, n • t = 0) :
    Nondegenerate (pairOnSubgroup b (evalPlane b x y hn hc hkill).ker) := by
  let f := evalPlane b x y hn hc hkill
  intro z hz
  apply Subtype.ext
  change z.val = 0
  apply hb
  intro t
  obtain ⟨m, k, hmk⟩ := evalPlane_image b ha x y hn hc hkill (f t)
  let w : f.ker := ⟨t - (m • y - k • x), by
    change f (t - (m • y - k • x)) = 0
    rw [map_sub, hmk, sub_self]⟩
  have hw : b z.val w.val = 0 := hz w
  have hzx : b z.val x = 0 := by
    rw [skew b ha z.val x]
    have he : b x z.val = 0 := congrArg (fun v => v.1.val) z.property
    rw [he, neg_zero]
  have hzy : b z.val y = 0 := by
    rw [skew b ha z.val y]
    have he : b y z.val = 0 := congrArg (fun v => v.2.val) z.property
    rw [he, neg_zero]
  change b z.val (t - (m • y - k • x)) = 0 at hw
  rwa [map_sub, map_sub, map_zsmul, map_zsmul, hzx, hzy, zsmul_zero, zsmul_zero,
    sub_zero, sub_zero] at hw

/-- A bilinear pairing descends if it vanishes on the subgroup in both arguments. -/
private def quotientPairing (b : Pairing A) (T : AddSubgroup A)
    (hleft : ∀ x ∈ T, ∀ y, b x y = 0) (hright : ∀ y ∈ T, ∀ x, b x y = 0) :
    Pairing (A ⧸ T) := by
  let g : A →+ (A ⧸ T →+ RationalModIntegers) :=
    { toFun := fun x => QuotientAddGroup.lift T (b x) (fun y hy => hright y hy x)
      map_zero' := by
        apply AddMonoidHom.ext
        intro z
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective T z
        change b 0 y = 0
        rw [map_zero, AddMonoidHom.zero_apply]
      map_add' := by
        intro x y
        apply AddMonoidHom.ext
        intro z
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective T z
        change b (x + y) z = b x z + b y z
        rw [map_add, AddMonoidHom.add_apply] }
  exact QuotientAddGroup.lift T g (by
    intro x hx
    apply AddMonoidHom.ext
    intro z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective T z
    exact hleft x hx y)

private theorem quotientPairing_apply (b : Pairing A) (T : AddSubgroup A)
    (hl : ∀ x ∈ T, ∀ y, b x y = 0) (hr : ∀ y ∈ T, ∀ x, b x y = 0) (x y : A) :
    quotientPairing b T hl hr (QuotientAddGroup.mk' T x) (QuotientAddGroup.mk' T y) = b x y := rfl

/-- Multiplying one argument by two gives a pairing on the quotient by the two-torsion. -/
def doublePairing (b : Pairing A) : Pairing (A ⧸ layer A 1) :=
  quotientPairing (b.comp (nsmulAddMonoidHom 2)) (layer A 1)
    (fun x hx y => by
      change (2 : ℕ) • x = 0 at hx
      change b ((2 : ℕ) • x) y = 0
      rw [hx, map_zero, AddMonoidHom.zero_apply])
    (fun y hy x => by
      change (2 : ℕ) • y = 0 at hy
      change b ((2 : ℕ) • x) y = 0
      rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, hy, map_zero])

private theorem doublePairing_apply (b : Pairing A) (x y : A) :
    doublePairing b (QuotientAddGroup.mk' (layer A 1) x)
      (QuotientAddGroup.mk' (layer A 1) y) = b ((2 : ℕ) • x) y := rfl

theorem doublePairing_alternating (b : Pairing A) (h : Alternating b) :
    Alternating (doublePairing b) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (layer A 1) q
  rw [doublePairing_apply, map_nsmul, AddMonoidHom.nsmul_apply, h, nsmul_zero]

theorem doublePairing_nondegenerate (b : Pairing A)
    (hnd : Nondegenerate b) : Nondegenerate (doublePairing b) := by
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (layer A 1) q
  apply (QuotientAddGroup.eq_zero_iff x).mpr
  change (2 : ℕ) • x = 0
  apply hnd
  intro y
  simpa only [doublePairing_apply] using hq (QuotientAddGroup.mk' (layer A 1) y)

private theorem exists_plane [Finite A] [Nontrivial A]
    (hp : IsPGroup 2 (Multiplicative A)) (b : Pairing A) (hb : Nondegenerate b) :
    ∃ (k : ℕ) (x y : A), addOrderOf (b x y) = 2^(k+1) ∧
      ∀ t : A, (2^(k+1) : ℕ) • t = 0 := by
  obtain ⟨x, hx⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := A))
  obtain ⟨j, hj⟩ := hp (Multiplicative.ofAdd x)
  change (2^j : ℕ) • x = 0 at hj
  obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hj)
  cases l with
  | zero =>
    have h := AddMonoid.one_lt_exponent (G := A)
    rw [← hx, hl, pow_zero] at h
    exact False.elim ((lt_irrefl 1) h)
  | succ k =>
    have hkill (t : A) : (2^(k+1) : ℕ) • t = 0 := by
      rw [← hl, hx]
      exact (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp dvd_rfl) t
    have hxne : (2^k : ℕ) • x ≠ 0 := by
      intro h
      have hdiv := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [hl] at hdiv
      have hle := Nat.le_of_dvd (by positivity : 0 < (2 : ℕ)^k) hdiv
      rw [pow_succ] at hle
      have hpos : 0 < (2 : ℕ)^k := by positivity
      omega
    obtain ⟨y, hy⟩ : ∃ y, b ((2^k : ℕ) • x) y ≠ 0 := by
      by_contra! h
      exact hxne (hb _ h)
    refine ⟨k, x, y, ?_, hkill⟩
    have hc : (2^(k+1) : ℕ) • b x y = 0 := by
      rw [← map_nsmul, hkill, map_zero]
    obtain ⟨d, hd, he⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hc)
    suffices hd' : d = k+1 by rwa [hd'] at he
    by_contra h
    have hle : d ≤ k := by omega
    have hz : (2^k : ℕ) • b x y = 0 :=
      (addOrderOf_dvd_iff_nsmul_eq_zero).mp (he ▸ pow_dvd_pow 2 hle)
    exact hy (by rwa [map_nsmul, AddMonoidHom.nsmul_apply])

private theorem card_eq_even_two_pow_aux (n : ℕ) :
    ∀ (B : Type u) [AddCommGroup B] [Finite B], Nat.card B = n →
      IsPGroup 2 (Multiplicative B) → ∀ b : Pairing B,
      Alternating b → Nondegenerate b → ∃ k : ℕ, Nat.card B = 2^(2*k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hn hp b ha hb
    rcases subsingleton_or_nontrivial B with hs | ht
    · exact ⟨0, by simp⟩
    · obtain ⟨k, x, y, hc, hkill⟩ := exists_plane hp b hb
      let hpos : 0 < (2 : ℕ)^(k+1) := by positivity
      let f := evalPlane b x y hpos hc hkill
      have hs : Function.Surjective f := by
        intro v
        obtain ⟨m, j, h⟩ := evalPlane_image b ha x y hpos hc hkill v
        exact ⟨_, h⟩
      have hcard : Nat.card B = (2 ^ (k+1) * 2 ^ (k+1)) * Nat.card f.ker := by
        rw [f.ker.card_eq_card_quotient_mul_card_addSubgroup,
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv,
          Nat.card_prod, Nat.card_zmultiples, hc]
      have hlt : Nat.card f.ker < n := by
        rw [← hn, hcard]
        have hposK : 0 < Nat.card f.ker := Nat.card_pos
        have hgt : 1 < (2 : ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
        have hg : 1 < (2 : ℕ)^(k+1) * 2^(k+1) :=
          lt_of_lt_of_le hgt (Nat.le_mul_of_pos_right _ hpos)
        simpa using Nat.mul_lt_mul_of_pos_right hg hposK
      have hpK : IsPGroup 2 (Multiplicative f.ker) :=
        hp.of_injective f.ker.subtype.toMultiplicative Subtype.coe_injective
      obtain ⟨l, hl⟩ := ih _ hlt f.ker rfl hpK (pairOnSubgroup b f.ker) (fun z => ha z.val)
        (complement_nondegenerate b ha hb x y hpos hc hkill)
      refine ⟨k+1+l, ?_⟩
      rw [hcard, hl, ← pow_add, ← pow_add]
      congr 1
      omega

theorem card_eq_even_two_pow [Finite A] (hp : IsPGroup 2 (Multiplicative A))
    (b : Pairing A) (ha : Alternating b) (hb : Nondegenerate b) :
    ∃ k : ℕ, Nat.card A = 2^(2*k) :=
  card_eq_even_two_pow_aux (Nat.card A) A rfl hp b ha hb

/-- The first torsion layer has even logarithmic dimension. -/
theorem even_log_card_two_torsion [Finite A] (hp : IsPGroup 2 (Multiplicative A))
    (b : Pairing A) (ha : Alternating b) (hb : Nondegenerate b) :
    Even (Nat.log 2 (Nat.card (layer A 1))) := by
  obtain ⟨k, hk⟩ := card_eq_even_two_pow hp b ha hb
  have hpQ : IsPGroup 2 (Multiplicative (A ⧸ layer A 1)) :=
    hp.of_surjective (QuotientAddGroup.mk' (layer A 1)).toMultiplicative
      (QuotientAddGroup.mk'_surjective (layer A 1))
  obtain ⟨l, hl⟩ := card_eq_even_two_pow hpQ (doublePairing b)
    (doublePairing_alternating b ha) (doublePairing_nondegenerate b hb)
  have hc := (layer A 1).card_eq_card_quotient_mul_card_addSubgroup
  rw [hk, hl, BSDReducedPrimary.card_firstLayer_eq_pow_log A, ← pow_add] at hc
  have he := congrArg (Nat.log 2) hc
  simp only [Nat.log_pow (show 1 < (2 : ℕ) by decide)] at he
  exact ⟨k-l, by omega⟩

/-- The Cassels–Tate conclusion needed for Selmer parity, assuming the
pairing on the primary group is alternating and has divisible radical. -/
theorem even_log_card_reduced_two_torsion
    (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite)
    (b : Pairing (twoPrimary A)) (ha : Alternating b)
    (hrad : ∀ x, (∀ y, b x y = 0) ↔ x ∈ BSDReducedPrimary.divisibleInside A) :
    Even (Nat.log 2 (Nat.card (layer (BSDReducedPrimary.Reduced A) 1))) := by
  let T := BSDReducedPrimary.divisibleInside A
  have hleft (x : twoPrimary A) (hx : x ∈ T) (y : twoPrimary A) : b x y = 0 :=
    (hrad x).mpr hx y
  have hright (y : twoPrimary A) (hy : y ∈ T) (x : twoPrimary A) : b x y = 0 := by
    rw [skew b ha x y, hleft y hy x, neg_zero]
  have : Finite (BSDReducedPrimary.Reduced A) := BSDReducedPrimary.finite_reduced A hfinite
  have hp : IsPGroup 2 (Multiplicative (twoPrimary A)) := by
    intro x
    obtain ⟨n, hn⟩ := (Multiplicative.toAdd x).property
    exact ⟨n, Subtype.ext hn⟩
  have hpQ := hp.of_surjective (QuotientAddGroup.mk' T).toMultiplicative
    (QuotientAddGroup.mk'_surjective T)
  let q := quotientPairing b T hleft hright
  have hqa : Alternating q := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective T z
    exact ha x
  have hqn : Nondegenerate q := by
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective T z
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    apply (hrad x).mp
    intro y
    simpa only [q, quotientPairing_apply] using hz (QuotientAddGroup.mk' T y)
  exact even_log_card_two_torsion hpQ q hqa hqn

/-- Divisibility as an abelian group. -/
def DivisibleSubgroup (D : AddSubgroup A) : Prop :=
  ∀ m : ℤ, m ≠ 0 → Function.Surjective (fun x : D => m • x)

private theorem primary_annihilates_all_of_annihilates_primary
    (hTorsion : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (b : Pairing A) (x : twoPrimary A)
    (hx : ∀ y : twoPrimary A, b x.val y.val = 0) (y : A) : b x.val y = 0 := by
  obtain ⟨m, hm, hmy⟩ := hTorsion y
  obtain ⟨j, hj⟩ := x.property
  let q := Nat.divMaxPow m 2
  have hpy : (2 ^ padicValNat 2 m : ℕ) • (q • y) = 0 := by
    rwa [← mul_smul, Nat.pow_padicValNat_mul_divMaxPow]
  have hq : q • b x.val y = 0 := by
    rw [← map_nsmul]
    exact hx ⟨q • y, padicValNat 2 m, hpy⟩
  have h2 : (2^j : ℕ) • b x.val y = 0 := by
    rw [← AddMonoidHom.nsmul_apply, ← map_nsmul, hj, map_zero, AddMonoidHom.zero_apply]
  have hcoprime : (2^j).Coprime q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow (by decide) hm.ne')).pow_left j
  have hdiv : addOrderOf (b x.val y) ∣ 1 := by
    rw [← hcoprime.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2) (addOrderOf_dvd_of_nsmul_eq_zero hq)
  simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv)

/-- On a torsion group, an alternating pairing whose radical is the greatest
divisible subgroup restricts to the required pairing on the two-primary subgroup. -/
theorem exists_primary_pairing_of_full_pairing
    (hTorsion : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hfinite : {x : A | (2 : ℕ) • x = 0}.Finite)
    (b : Pairing A) (ha : Alternating b) (D : AddSubgroup A)
    (hD : IsGreatest {S : AddSubgroup A | DivisibleSubgroup S} D)
    (hrad : ∀ x, (∀ y, b x y = 0) ↔ x ∈ D) :
    ∃ c : Pairing (twoPrimary A), Alternating c ∧
      ∀ x, (∀ y, c x y = 0) ↔ x ∈ BSDReducedPrimary.divisibleInside A := by
  have hle : DivisiblePrimary A ≤ D :=
    hD.2 (fun _ h => divisiblePrimary_surjective_zsmul A hfinite h)
  refine ⟨pairOnSubgroup b (twoPrimary A), (fun x => ha x.val), fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hxD : x.val ∈ D :=
      (hrad x.val).mp (primary_annihilates_all_of_annihilates_primary hTorsion b x hx)
    change x.val ∈ DivisiblePrimary A
    refine ⟨(mem_infinitelyDivisible A x.val).mpr ?_, x.property⟩
    intro n
    have hDdiv : DivisibleSubgroup D := hD.1
    obtain ⟨z, hz⟩ := hDdiv ((2 : ℤ)^n) (pow_ne_zero _ (by decide)) ⟨x.val, hxD⟩
    have he := congrArg (fun v : D => v.val) hz
    change ((2 : ℤ)^n) • z.val = x.val at he
    exact ⟨z.val, by exact_mod_cast he⟩
  · intro hx y
    exact (hrad x.val).mpr (hle hx) y.val

end BSDAlternatingPrimaryPairing

#print axioms BSDAlternatingPrimaryPairing.even_log_card_two_torsion
#print axioms BSDAlternatingPrimaryPairing.even_log_card_reduced_two_torsion
#print axioms BSDAlternatingPrimaryPairing.exists_primary_pairing_of_full_pairing
