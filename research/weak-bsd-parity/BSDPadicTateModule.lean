import BSDPersistentTateModule
import Mathlib.NumberTheory.Padics.RingHoms

/-! The canonical 2-adic action on the Tate module of a commutative group. -/

namespace BSDPadicTateModule

open BSDPersistentTateModule

universe u

variable (A : Type u) [AddCommGroup A]

abbrev Tate := towers A

private theorem killed_at_level (t : Tate A) (n : ℕ) : (2^n : ℕ) • t.val n = 0 :=
  (evalLayer A n t).property.1

private theorem nsmul_mod_eq {m : ℕ} {x : A} (h : m • x = 0) (a : ℕ) :
    (a % m) • x = a • x := by
  conv_rhs => rw [← Nat.mod_add_div' a m]
  rw [add_nsmul, mul_smul, h, nsmul_zero, add_zero]

/-- A 2-adic integer acts on each term through its residue modulo the order
of that term. -/
noncomputable def padicSmul (r : ℤ_[2]) (t : Tate A) : Tate A := by
  let s (n : ℕ) := (PadicInt.toZModPow (p := 2) n r).val • t.val n
  refine ⟨s, ?_, ?_⟩
  · simp [s, t.property.1]
  · intro n
    have hcast : (ZMod.cast (PadicInt.toZModPow (p := 2) (n+1) r) : ZMod (2^n)) =
        PadicInt.toZModPow (p := 2) n r := PadicInt.cast_toZModPow n (n+1) (Nat.le_succ _) r
    have hval := congrArg ZMod.val hcast
    rw [ZMod.cast_eq_val, ZMod.val_natCast] at hval
    change (2 : ℕ) • ((PadicInt.toZModPow (p := 2) (n+1) r).val • t.val (n+1)) = _
    rw [smul_comm (2 : ℕ), t.property.2 n]
    change _ = (PadicInt.toZModPow (p := 2) n r).val • t.val n
    rw [← hval, nsmul_mod_eq A (killed_at_level A t n)]

@[simp] theorem padicSmul_apply (r : ℤ_[2]) (t : Tate A) (n : ℕ) :
    (padicSmul A r t).val n = (PadicInt.toZModPow (p := 2) n r).val • t.val n := rfl

/-- The coordinatewise action makes the Tate module a module over `ℤ_[2]`. -/
noncomputable def padicModule : Module ℤ_[2] (Tate A) where
  smul := padicSmul A
  one_smul t := by
    apply Subtype.ext
    funext n
    change (padicSmul A 1 t).val n = t.val n
    rw [padicSmul_apply, map_one, ZMod.val_one_eq_one_mod,
      nsmul_mod_eq A (killed_at_level A t n), one_nsmul]
  mul_smul r s t := by
    apply Subtype.ext
    funext n
    change (padicSmul A (r * s) t).val n = (padicSmul A r (padicSmul A s t)).val n
    simp only [padicSmul_apply, map_mul, ZMod.val_mul]
    rw [nsmul_mod_eq A (killed_at_level A t n), mul_smul]
  smul_zero r := by
    apply Subtype.ext
    funext n
    change (padicSmul A r 0).val n = 0
    simp only [padicSmul_apply, ZeroMemClass.coe_zero, Pi.zero_apply, nsmul_zero]
  smul_add r s t := by
    apply Subtype.ext
    funext n
    change (padicSmul A r (s + t)).val n =
      (padicSmul A r s).val n + (padicSmul A r t).val n
    simp only [padicSmul_apply, AddSubgroup.coe_add, Pi.add_apply, nsmul_add]
  add_smul r s t := by
    apply Subtype.ext
    funext n
    change (padicSmul A (r + s) t).val n =
      (padicSmul A r t).val n + (padicSmul A s t).val n
    simp only [padicSmul_apply, map_add, ZMod.val_add, AddSubgroup.coe_add, Pi.add_apply]
    rw [nsmul_mod_eq A (killed_at_level A t n), add_nsmul]
  zero_smul t := by
    apply Subtype.ext
    funext n
    change (padicSmul A 0 t).val n = 0
    simp only [padicSmul_apply, map_zero, ZMod.val_zero, zero_nsmul, ZeroMemClass.coe_zero,
      Pi.zero_apply]

/-- Multiplication by a natural number in the 2-adic module is ordinary
multiplication on the underlying additive group. -/
theorem padicSmul_natCast (m : ℕ) (t : Tate A) : padicSmul A (m : ℤ_[2]) t = m • t := by
  apply Subtype.ext
  funext n
  change (padicSmul A (m : ℤ_[2]) t).val n = m • t.val n
  rw [padicSmul_apply, map_natCast, ZMod.val_natCast, nsmul_mod_eq A (killed_at_level A t n)]

/-- The Tate module has no nonzero element killed by two. -/
theorem two_nsmul_injective : Function.Injective (fun t : Tate A => (2 : ℕ) • t) := by
  intro t s h
  apply Subtype.ext
  funext n
  have e : (2 : ℕ) • t.val (n+1) = (2 : ℕ) • s.val (n+1) :=
    congrArg (fun v : Tate A => v.val (n+1)) h
  exact (t.property.2 n).symm.trans (e.trans (s.property.2 n))

section BasisLift

noncomputable local instance : Module ℤ_[2] (Tate A) := padicModule A

local instance : Module (ZMod 2) (persistentTwo A) :=
  AddCommGroup.zmodModule fun x => Subtype.ext x.property.1

private noncomputable def modTwo : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow (p := 2) 1

private theorem evalTwo_padic_smul (r : ℤ_[2]) (x : Tate A) :
    evalTwo A (r • x) = modTwo r • evalTwo A x := by
  apply Subtype.ext
  rfl

private theorem padic_two_smul (x : Tate A) : (2 : ℤ_[2]) • x = (2 : ℕ) • x :=
  padicSmul_natCast A 2 x

variable {ι : Type*} [Fintype ι]

private noncomputable def combination (v : ι → Tate A) : (ι → ℤ_[2]) →ₗ[ℤ_[2]] Tate A where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private theorem combination_apply (v : ι → Tate A) (c : ι → ℤ_[2]) :
    combination A v c = ∑ i, c i • v i := rfl

private theorem evalTwo_combination (b : Module.Basis ι (ZMod 2) (persistentTwo A))
    (v : ι → Tate A) (hv : ∀ i, evalTwo A (v i) = b i) (c : ι → ℤ_[2]) :
    evalTwo A (combination A v c) = ∑ i, modTwo (c i) • b i := by
  simp only [combination_apply, map_sum, evalTwo_padic_smul, hv]

private theorem exists_digit_and_remainder (b : Module.Basis ι (ZMod 2) (persistentTwo A))
    (v : ι → Tate A) (hv : ∀ i, evalTwo A (v i) = b i) (t : Tate A) :
    ∃ (d : ι → ℕ) (s : Tate A), combination A v (fun i => d i) + (2 : ℤ_[2]) • s = t := by
  let d (i : ι) := (b.repr (evalTwo A t) i).val
  have hmod (i : ι) : modTwo (d i : ℤ_[2]) = b.repr (evalTwo A t) i := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val (b.repr (evalTwo A t) i)
  have hsum : evalTwo A (combination A v (fun i => d i)) = evalTwo A t := by
    rw [evalTwo_combination A b v hv]
    simp only [hmod]
    exact b.sum_repr _
  have hker : t - combination A v (fun i => d i) ∈ (evalTwo A).ker := by
    change evalTwo A (t - combination A v (fun i => d i)) = 0
    rw [map_sub, hsum, sub_self]
  rw [evalTwo_ker_eq_double_range] at hker
  obtain ⟨s, hs⟩ := hker
  have hs' : (2 : ℕ) • s = t - combination A v (fun i => d i) := hs
  exact ⟨d, s, by rw [padic_two_smul, hs']; abel⟩

private theorem combination_injective (b : Module.Basis ι (ZMod 2) (persistentTwo A))
    (v : ι → Tate A) (hv : ∀ i, evalTwo A (v i) = b i) :
    Function.Injective (combination A v) := by
  classical
  have hreduce (c : ι → ℤ_[2]) (hc : combination A v c = 0) :
      ∃ e : ι → ℤ_[2], combination A v e = 0 ∧ c = (2 : ℤ_[2]) • e := by
    have hs : ∑ i, modTwo (c i) • b i = 0 := by
      rw [← evalTwo_combination A b v hv, hc, map_zero]
    have hz : (fun i => modTwo (c i)) = (0 : ι → ZMod 2) := by
      calc
        (fun i => modTwo (c i)) = b.repr (∑ i, modTwo (c i) • b i) := (b.repr_sum_self _).symm
        _ = 0 := by rw [hs, map_zero]; rfl
    have hd (i : ι) : ∃ e : ℤ_[2], c i = 2 * e := by
      have hm : c i ∈ RingHom.ker (PadicInt.toZModPow (p := 2) 1) := congrFun hz i
      rw [PadicInt.ker_toZModPow, pow_one] at hm
      exact Ideal.mem_span_singleton.mp hm
    choose e he using hd
    have he' : c = (2 : ℤ_[2]) • e := funext he
    refine ⟨e, ?_, he'⟩
    apply two_nsmul_injective A
    change (2 : ℕ) • combination A v e = (2 : ℕ) • (0 : Tate A)
    rw [← padic_two_smul, ← map_smul, ← he', hc, nsmul_zero]
  intro x y hxy
  let c := x-y
  have hc : combination A v c = 0 := by rw [show c = x-y from rfl, map_sub, hxy, sub_self]
  have hall (n : ℕ) : ∃ e : ι → ℤ_[2], combination A v e = 0 ∧ c = (2 : ℤ_[2])^n • e := by
    induction n with
    | zero => exact ⟨c, hc, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, hcd⟩ := ih
      obtain ⟨e, he, hde⟩ := hreduce d hd
      exact ⟨e, he, by rw [hcd, hde, pow_succ, mul_smul]⟩
  have hcz : c = 0 := by
    funext i
    change c i = 0
    apply (PadicInt.ext_of_toZModPow).mp
    intro n
    obtain ⟨e, _, he⟩ := hall n
    have hi : c i = (2 : ℤ_[2])^n * e i := congrFun he i
    have hm : c i ∈ Ideal.span {((2 : ℕ) : ℤ_[2])^n} := Ideal.mem_span_singleton.mpr ⟨e i, hi⟩
    have hk : c i ∈ RingHom.ker (PadicInt.toZModPow (p := 2) n) :=
      (PadicInt.ker_toZModPow (p := 2) n).symm ▸ hm
    exact (RingHom.mem_ker.mp hk).trans (map_zero _).symm
  exact sub_eq_zero.mp hcz

private def evalAt (n : ℕ) : Tate A →+ A where
  toFun t := t.val n
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem combination_surjective (b : Module.Basis ι (ZMod 2) (persistentTwo A))
    (v : ι → Tate A) (hv : ∀ i, evalTwo A (v i) = b i) :
    Function.Surjective (combination A v) := by
  classical
  intro t
  choose digit next hstep using exists_digit_and_remainder A b v hv
  let state : ℕ → (ι → ℤ) × Tate A := fun n => Nat.rec (0, t)
    (fun j z => (fun i => z.1 i + (2 : ℤ)^j * digit z.2 i, next z.2)) n
  let c (n : ℕ) (i : ι) : ℤ_[2] := (state n).1 i
  have happrox (n : ℕ) : combination A v (c n) + (2 : ℤ_[2])^n • (state n).2 = t := by
    induction n with
    | zero =>
      have hc : c 0 = 0 := rfl
      rw [hc, map_zero, pow_zero, one_smul, zero_add]
      rfl
    | succ n ih =>
      have hc : c (n+1) = c n + (2 : ℤ_[2])^n • (fun i => digit (state n).2 i : ι → ℤ_[2]) := by
        funext i
        change (((state n).1 i + (2 : ℤ)^n * digit (state n).2 i : ℤ) : ℤ_[2]) = _
        push_cast
        rfl
      rw [hc, map_add, map_smul, pow_succ, mul_smul]
      change (_ + _) + (2 : ℤ_[2])^n • ((2 : ℤ_[2]) • next (state n).2) = t
      rw [add_assoc, ← smul_add, hstep (state n).2]
      exact ih
  have hdvd (i : ι) (n : ℕ) : (2 : ℤ)^n ∣ (state (n+1)).1 i - (state n).1 i := by
    refine ⟨(digit (state n).2 i : ℤ), ?_⟩
    change ((state n).1 i + (2 : ℤ)^n * digit (state n).2 i) - (state n).1 i = _
    ring
  let a (i : ι) : ℤ_[2] := PadicInt.ofIntSeq (fun j => (state j).1 i)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 2 (hdvd i))
  have ha (n : ℕ) (i : ι) : PadicInt.toZModPow (p := 2) n (a i) =
      PadicInt.toZModPow (p := 2) n (c n i) := by
    rw [show c n i = ((state n).1 i : ℤ_[2]) from rfl, map_intCast]
    exact PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ 2 (hdvd i) n
  refine ⟨a, Subtype.ext (funext fun n => ?_)⟩
  let e := evalAt A n
  change e (combination A v a) = e t
  have he : e (combination A v a) = e (combination A v (c n)) := by
    rw [combination_apply, combination_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (padicSmul A (a i) (v i)).val n = (padicSmul A (c n i) (v i)).val n
    rw [padicSmul_apply, padicSmul_apply, ha]
  have hz : e ((2 : ℤ_[2])^n • (state n).2) = 0 := by
    change (padicSmul A ((2 : ℤ_[2])^n) (state n).2).val n = 0
    rw [← show ((2^n : ℕ) : ℤ_[2]) = (2 : ℤ_[2])^n by simp, padicSmul_natCast]
    exact killed_at_level A (state n).2 n
  have hh := congrArg e (happrox n)
  rw [map_add, hz, add_zero] at hh
  exact he.trans hh

/-- A basis of the persistent order-two classes lifts to a 2-adic basis of
compatible division sequences. -/
noncomputable def linearEquivOfLiftedBasis (b : Module.Basis ι (ZMod 2) (persistentTwo A))
    (v : ι → Tate A) (hv : ∀ i, evalTwo A (v i) = b i) :
    (ι → ℤ_[2]) ≃ₗ[ℤ_[2]] Tate A :=
  LinearEquiv.ofBijective (combination A v)
    ⟨combination_injective A b v hv, combination_surjective A b v hv⟩

/-- If the first torsion layer is finite, the Tate module is free and its 2-adic
rank is the base-two logarithm of the number of persistent order-two classes. -/
noncomputable def finiteFreeEquiv
    (h : {x : A | (2 : ℕ) • x = 0}.Finite) :
    (Fin (Nat.log 2 (Nat.card (persistentTwo A))) → ℤ_[2]) ≃ₗ[ℤ_[2]] Tate A := by
  haveI : Finite {x : A // (2 : ℕ) • x = 0} := Set.finite_coe_iff.mpr h
  haveI : Finite (persistentTwo A) := Finite.of_injective
    (fun x : persistentTwo A => (⟨x.val, x.property.1⟩ : {x : A // (2 : ℕ) • x = 0}))
    (fun _ _ e => Subtype.ext (congrArg (fun y : {x : A // (2 : ℕ) • x = 0} => y.val) e))
  have hcard : Nat.card (persistentTwo A) = 2^Module.finrank (ZMod 2) (persistentTwo A) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hd : Module.finrank (ZMod 2) (persistentTwo A) = Nat.log 2 (Nat.card (persistentTwo A)) := by
    rw [hcard, Nat.log_pow (by decide)]
  let b := Module.finBasisOfFinrankEq (ZMod 2) (persistentTwo A) hd
  choose v hv using fun i => evalTwo_surjective A h (b i)
  exact linearEquivOfLiftedBasis A b v hv

noncomputable def padicRank : ℕ := Module.finrank ℤ_[2] (Tate A)

theorem padicRank_eq_log_persistentTwo (h : {x : A | (2 : ℕ) • x = 0}.Finite) :
    padicRank A = Nat.log 2 (Nat.card (persistentTwo A)) := by
  exact (finiteFreeEquiv A h).finrank_eq.symm.trans (Module.finrank_fin_fun ℤ_[2])

end BasisLift

end BSDPadicTateModule

#print axioms BSDPadicTateModule.padicModule
#print axioms BSDPadicTateModule.two_nsmul_injective

#print axioms BSDPadicTateModule.linearEquivOfLiftedBasis

#print axioms BSDPadicTateModule.padicRank_eq_log_persistentTwo
