import BSDPadicTateModule

/-! Recover the divisible primary group from its free 2-adic Tate module. -/

namespace BSDPrimaryDivisibleDecomposition

open BSDPersistentTateModule BSDPadicTateModule

universe u v

variable (A : Type u) [AddCommGroup A]

/-- Points killed by some power of two. -/
def twoPrimary : AddSubgroup A where
  carrier := {x | ∃ n : ℕ, (2^n : ℕ) • x = 0}
  zero_mem' := ⟨0, nsmul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    have h := @OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.pow_smul_eq_zero_of_le A _
    exact ⟨max m n, by rw [nsmul_add, h (le_max_left m n) hm, h (le_max_right m n) hn, add_zero]⟩
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩

/-- The two-primary part of the subgroup divisible by all powers of two. -/
abbrev DivisiblePrimary := infinitelyDivisible A ⊓ twoPrimary A

noncomputable abbrev PadicQuotient := ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup

noncomputable local instance : Module ℤ_[2] (Tate A) := padicModule A

private theorem tower_shift (t : Tate A) (n m : ℕ) :
    (2^m : ℕ) • t.val (n+m) = t.val n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_smul]
    change (2^m : ℕ) • ((2 : ℕ) • t.val (n+m+1)) = t.val n
    rw [t.property.2, ih]

private theorem two_mem_integers : (2 : ℚ_[2]) ∈ PadicInt.subring 2 := by
  rw [PadicInt.mem_subring_iff]
  exact (show ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ from Padic.norm_p).le.trans (by norm_num)

private theorem exists_integral_scale (x : ℚ_[2]) :
    ∃ n : ℕ, (2 : ℚ_[2])^n * x ∈ PadicInt.subring 2 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 (inv_pos.mpr hpos)
    refine ⟨n, ?_⟩
    change ‖(2 : ℚ_[2])^n * x‖ ≤ 1
    rw [norm_mul, norm_pow, show ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ from Padic.norm_p,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    have hmul := mul_lt_mul_of_pos_right hn hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    exact hmul.le

variable {ι : Type v} [Finite ι]

private def IntegralAt (x : ι → ℚ_[2]) (n : ℕ) : Prop :=
  ∀ i, (2 : ℚ_[2])^n * x i ∈ PadicInt.subring 2

omit [Finite ι] in
private theorem IntegralAt.mono {x : ι → ℚ_[2]} {n m : ℕ} (h : IntegralAt x n) (hn : n ≤ m) :
    IntegralAt x m := by
  intro i
  rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc]
  exact (PadicInt.subring 2).mul_mem ((PadicInt.subring 2).pow_mem two_mem_integers _) (h i)

private theorem exists_integralAt (x : ι → ℚ_[2]) : ∃ n, IntegralAt x n := by
  choose n hn using fun i : ι => exists_integral_scale (x i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun i => ?_⟩
  have hle : n i ≤ N := hN ⟨i, rfl⟩
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact (PadicInt.subring 2).mul_mem ((PadicInt.subring 2).pow_mem two_mem_integers _) (hn i)

private noncomputable def numeratorAt (x : ι → ℚ_[2]) (n : ℕ) (h : IntegralAt x n) : ι → ℤ_[2] :=
  fun i => ⟨(2 : ℚ_[2])^n * x i, h i⟩

omit [Finite ι] in
private theorem numeratorAt_mono (x : ι → ℚ_[2]) {n m : ℕ} (hn : IntegralAt x n)
    (hm : IntegralAt x m) (h : n ≤ m) :
    numeratorAt x m hm = (2 : ℤ_[2])^(m-n) • numeratorAt x n hn := by
  funext i
  apply PadicInt.ext
  change (2 : ℚ_[2])^m * x i = ↑((2 : ℤ_[2])^(m-n) * numeratorAt x n hn i)
  push_cast
  change (2 : ℚ_[2])^m * x i = (2 : ℚ_[2])^(m-n) * ((2 : ℚ_[2])^n * x i)
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

variable (e : (ι → ℤ_[2]) ≃ₗ[ℤ_[2]] Tate A)

private noncomputable def evaluateScaled (x : ι → ℚ_[2]) (n : ℕ) (h : IntegralAt x n) :
    DivisiblePrimary A :=
  ⟨(e (numeratorAt x n h)).val n, (evalLayer A n (e (numeratorAt x n h))).property.2,
    n, (evalLayer A n (e (numeratorAt x n h))).property.1⟩

omit [Finite ι] in
private theorem evaluateScaled_mono (x : ι → ℚ_[2]) {n m : ℕ} (hn : IntegralAt x n)
    (hm : IntegralAt x m) (h : n ≤ m) : evaluateScaled A e x m hm = evaluateScaled A e x n hn := by
  apply Subtype.ext
  change (e (numeratorAt x m hm)).val m = (e (numeratorAt x n hn)).val n
  rw [numeratorAt_mono x hn hm h, map_smul]
  have hc : ((2 : ℤ_[2])^(m-n) • e (numeratorAt x n hn)) =
      (2^(m-n) : ℕ) • e (numeratorAt x n hn) := by
    change padicSmul A ((2 : ℤ_[2])^(m-n)) _ = _
    rw [← show ((2^(m-n) : ℕ) : ℤ_[2]) = (2 : ℤ_[2])^(m-n) by simp, padicSmul_natCast]
  rw [hc]
  change (2^(m-n) : ℕ) • (e (numeratorAt x n hn)).val m = _
  conv_lhs => arg 2; arg 2; rw [← Nat.add_sub_of_le h]
  exact tower_shift A _ _ _

private noncomputable def fromPadic (x : ι → ℚ_[2]) : DivisiblePrimary A :=
  evaluateScaled A e x (exists_integralAt x).choose (exists_integralAt x).choose_spec

private theorem fromPadic_eq (x : ι → ℚ_[2]) (n : ℕ) (hn : IntegralAt x n) :
    fromPadic A e x = evaluateScaled A e x n hn := by
  let m := (exists_integralAt x).choose
  have hm : IntegralAt x m := (exists_integralAt x).choose_spec
  have hm' : IntegralAt x (max m n) := hm.mono (le_max_left _ _)
  exact (evaluateScaled_mono A e x hm hm' (le_max_left _ _)).symm.trans
    (evaluateScaled_mono A e x hn hm' (le_max_right _ _))

omit [Finite ι] in
private theorem integralAt_zero (x : ι → ℚ_[2]) (h : ∀ i, x i ∈ PadicInt.subring 2) :
    IntegralAt x 0 := by
  intro i
  simpa using h i

private theorem fromPadic_zero_of_integral (x : ι → ℚ_[2]) (h : ∀ i, x i ∈ PadicInt.subring 2) :
    fromPadic A e x = 0 := by
  rw [fromPadic_eq A e x 0 (integralAt_zero x h)]
  exact Subtype.ext (e (numeratorAt x 0 _)).property.1

private noncomputable def fromPadicHom : (ι → ℚ_[2]) →+ DivisiblePrimary A where
  toFun := fromPadic A e
  map_zero' := fromPadic_zero_of_integral A e 0 fun _ => (PadicInt.subring 2).zero_mem
  map_add' x y := by
    obtain ⟨n₁, h₁⟩ := exists_integralAt x
    obtain ⟨n₂, h₂⟩ := exists_integralAt y
    let n := max n₁ n₂
    have hx : IntegralAt x n := h₁.mono (le_max_left _ _)
    have hy : IntegralAt y n := h₂.mono (le_max_right _ _)
    have hxy : IntegralAt (x+y) n := fun i => by
      rw [Pi.add_apply, mul_add]
      exact (PadicInt.subring 2).add_mem (hx i) (hy i)
    have hn : numeratorAt (x+y) n hxy = numeratorAt x n hx + numeratorAt y n hy := by
      funext i
      apply PadicInt.ext
      change (2 : ℚ_[2])^n * (x i + y i) =
        ↑(numeratorAt x n hx i + numeratorAt y n hy i)
      rw [PadicInt.coe_add]
      exact mul_add _ _ _
    rw [fromPadic_eq A e (x+y) n hxy, fromPadic_eq A e x n hx, fromPadic_eq A e y n hy]
    apply Subtype.ext
    change (e (numeratorAt (x+y) n hxy)).val n =
      (e (numeratorAt x n hx)).val n + (e (numeratorAt y n hy)).val n
    rw [hn, map_add]
    rfl

private theorem fromPadicHom_surjective (hf : {x : A | (2 : ℕ) • x = 0}.Finite) :
    Function.Surjective (fromPadicHom A e) := by
  intro x
  obtain ⟨n, hn⟩ := x.property.2
  let z : persistentLayer A n := ⟨x.val, hn, x.property.1⟩
  obtain ⟨t, ht⟩ := evalLayer_surjective A hf n z
  let a := e.symm t
  let y (i : ι) : ℚ_[2] := (a i : ℚ_[2]) / (2 : ℚ_[2])^n
  have hy (i : ι) : (2 : ℚ_[2])^n * y i = (a i : ℚ_[2]) := by
    dsimp only [y]
    field_simp [show (2 : ℚ_[2]) ≠ 0 by norm_num]
  have hI : IntegralAt y n := fun i => (hy i).symm ▸ (a i).property
  have ha : numeratorAt y n hI = a := by
    funext i
    exact PadicInt.ext (hy i)
  refine ⟨y, ?_⟩
  change fromPadic A e y = x
  rw [fromPadic_eq A e y n hI]
  apply Subtype.ext
  change (e (numeratorAt y n hI)).val n = x.val
  rw [ha, show e a = t from e.apply_symm_apply t]
  exact congrArg Subtype.val ht

private theorem fromPadicHom_eq_zero_iff (x : ι → ℚ_[2]) :
    fromPadicHom A e x = 0 ↔ ∀ i, x i ∈ PadicInt.subring 2 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_integralAt x
    change fromPadic A e x = 0 at h
    rw [fromPadic_eq A e x n hn] at h
    have hkernel : e (numeratorAt x n hn) ∈ (evalLayer A n).ker := by
      change evalLayer A n (e (numeratorAt x n hn)) = 0
      exact Subtype.ext (congrArg (fun y : DivisiblePrimary A => y.val) h)
    rw [evalLayer_ker_eq_pow_range] at hkernel
    obtain ⟨t, ht⟩ := hkernel
    have hnat : (2^n : ℕ) • t = e (numeratorAt x n hn) := ht
    let a := e.symm t
    have ha : numeratorAt x n hn = (2 : ℤ_[2])^n • a := by
      apply e.injective
      rw [map_smul, show e a = t from e.apply_symm_apply t]
      change e (numeratorAt x n hn) = padicSmul A ((2 : ℤ_[2])^n) t
      rw [← show ((2^n : ℕ) : ℤ_[2]) = (2 : ℤ_[2])^n by simp, padicSmul_natCast]
      exact hnat.symm
    intro i
    have hei : (2 : ℚ_[2])^n * x i = (2 : ℚ_[2])^n * (a i : ℚ_[2]) := by
      have ha' := congrArg (fun v : ι → ℤ_[2] => ((v i : ℤ_[2]) : ℚ_[2])) ha
      change (2 : ℚ_[2])^n * x i = ↑((2 : ℤ_[2])^n * a i) at ha'
      exact_mod_cast ha'
    have he : x i = (a i : ℚ_[2]) :=
      mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℚ_[2]) ≠ 0)) hei
    rw [he]
    exact (a i).property
  · exact fromPadic_zero_of_integral A e x

private noncomputable def quotientCoordinate : (ι → ℚ_[2]) →+ (ι → PadicQuotient) where
  toFun x i := QuotientAddGroup.mk' (PadicInt.subring 2).toAddSubgroup (x i)
  map_zero' := by ext i; exact map_zero _
  map_add' _ _ := by ext i; exact map_add _ _ _

omit [Finite ι] in
private theorem quotientCoordinate_surj : Function.Surjective (quotientCoordinate (ι := ι)) := by
  intro x
  choose a ha using fun i => (QuotientAddGroup.mk'_surjective (PadicInt.subring 2).toAddSubgroup) (x i)
  exact ⟨a, funext ha⟩

private theorem quotientCoordinate_ker_eq : (quotientCoordinate (ι := ι)).ker =
    (fromPadicHom A e).ker := by
  ext x
  change quotientCoordinate x = 0 ↔ fromPadicHom A e x = 0
  rw [fromPadicHom_eq_zero_iff]
  constructor
  · intro h i
    exact (QuotientAddGroup.eq_zero_iff _).mp (congrFun h i)
  · intro h
    funext i
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h i)

/-- A finite free Tate basis identifies the divisible primary subgroup with
one copy of `ℚ_[2]/ℤ_[2]` for each basis element. -/
noncomputable def divisiblePrimaryEquiv
    (hf : {x : A | (2 : ℕ) • x = 0}.Finite) : (ι → PadicQuotient) ≃+ DivisiblePrimary A :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (quotientCoordinate_surj (ι := ι))).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (quotientCoordinate_ker_eq A e)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (fromPadicHom_surjective A e hf)))

/-- The number of copies in the divisible primary subgroup is the Tate-module rank. -/
noncomputable def divisiblePrimaryPower (hf : {x : A | (2 : ℕ) • x = 0}.Finite) :
    (Fin (padicRank A) → PadicQuotient) ≃+ DivisiblePrimary A := by
  rw [padicRank_eq_log_persistentTwo A hf]
  exact divisiblePrimaryEquiv A (finiteFreeEquiv A hf) hf

/-- The subgroup described by the Tate module is divisible by every nonzero integer. -/
theorem divisiblePrimary_surjective_zsmul (hf : {x : A | (2 : ℕ) • x = 0}.Finite)
    {m : ℤ} (hm : m ≠ 0) : Function.Surjective (fun x : DivisiblePrimary A => m • x) := by
  let e := divisiblePrimaryPower A hf
  intro x
  obtain ⟨a, ha⟩ := quotientCoordinate_surj (e.symm x)
  have hm' : (m : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr hm
  let b : Fin (padicRank A) → ℚ_[2] := fun i => a i / (m : ℚ_[2])
  have hb : m • b = a := by
    funext i
    change m • (a i / (m : ℚ_[2])) = a i
    rw [zsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hm']
  refine ⟨e (quotientCoordinate b), ?_⟩
  change m • e (quotientCoordinate b) = x
  rw [← map_zsmul, ← map_zsmul, hb, ha, e.apply_symm_apply]

/-- Every divisible subgroup of the two-primary torsion lies in this subgroup. -/
theorem le_divisiblePrimary {D : AddSubgroup A} (hD : D ≤ twoPrimary A)
    (hdiv : ∀ m : ℤ, m ≠ 0 → Function.Surjective (fun x : D => m • x)) :
    D ≤ DivisiblePrimary A := by
  intro x hx
  refine ⟨?_, hD hx⟩
  change x ∈ infinitelyDivisible A
  rw [mem_infinitelyDivisible]
  intro n
  obtain ⟨y, hy⟩ := hdiv ((2 : ℤ)^n) (pow_ne_zero _ (by decide)) ⟨x, hx⟩
  refine ⟨y.val, ?_⟩
  have he := congrArg (fun t : D => t.val) hy
  change ((2 : ℤ)^n) • y.val = x at he
  exact_mod_cast he

end BSDPrimaryDivisibleDecomposition

#print axioms BSDPrimaryDivisibleDecomposition.divisiblePrimaryPower
#print axioms BSDPrimaryDivisibleDecomposition.divisiblePrimary_surjective_zsmul
#print axioms BSDPrimaryDivisibleDecomposition.le_divisiblePrimary
