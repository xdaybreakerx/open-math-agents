import OMAStatements.S_mo_325777

-- Disproof of mo-325777: the R-coalgebra dual to C is simple over R
-- but splits over C after base change to C ⊗[R] DualC.

namespace OMA.Disproof_mo_325777

open scoped TensorProduct
open OMA.S_mo_325777

private structure DualC : Type where
  re : ℝ
  im : ℝ

private lemma DualC.ext' {x y : DualC} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; congr

private instance : AddCommGroup DualC where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  nsmul n x := ⟨(n : ℝ) * x.re, (n : ℝ) * x.im⟩
  zsmul z x := ⟨(z : ℝ) * x.re, (z : ℝ) * x.im⟩
  nsmul_zero x := DualC.ext' (by change ((0 : ℕ) : ℝ) * x.re = 0; simp)
    (by change ((0 : ℕ) : ℝ) * x.im = 0; simp)
  nsmul_succ n x := DualC.ext'
    (by change ((n + 1 : ℕ) : ℝ) * x.re = (n : ℝ) * x.re + x.re; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℝ) * x.im = (n : ℝ) * x.im + x.im; push_cast; ring)
  zsmul_zero' x := DualC.ext' (by change ((0 : ℤ) : ℝ) * x.re = 0; simp)
    (by change ((0 : ℤ) : ℝ) * x.im = 0; simp)
  zsmul_succ' n x := DualC.ext'
    (by change ((Int.ofNat n.succ : ℤ) : ℝ) * x.re = ((Int.ofNat n : ℤ) : ℝ) * x.re + x.re
        simp only [Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.ofNat n.succ : ℤ) : ℝ) * x.im = ((Int.ofNat n : ℤ) : ℝ) * x.im + x.im
        simp only [Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' n x := DualC.ext'
    (by change ((Int.negSucc n : ℤ) : ℝ) * x.re = -(((Int.ofNat n.succ : ℤ) : ℝ) * x.re)
        simp only [Int.cast_negSucc, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.negSucc n : ℤ) : ℝ) * x.im = -(((Int.ofNat n.succ : ℤ) : ℝ) * x.im)
        simp only [Int.cast_negSucc, Int.ofNat_eq_natCast]; push_cast; ring)
  add_assoc _ _ _ := DualC.ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := DualC.ext' (zero_add _) (zero_add _)
  add_zero _ := DualC.ext' (add_zero _) (add_zero _)
  neg_add_cancel _ := DualC.ext' (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := DualC.ext' (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := DualC.ext' (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

private instance : Module ℝ DualC where
  smul r x := ⟨r * x.re, r * x.im⟩
  one_smul _ := DualC.ext' (one_mul _) (one_mul _)
  mul_smul _ _ _ := DualC.ext' (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := DualC.ext' (mul_zero _) (mul_zero _)
  smul_add _ _ _ := DualC.ext' (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := DualC.ext' (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := DualC.ext' (zero_mul _) (zero_mul _)

private lemma DualC.add_re (x y : DualC) : (x + y).re = x.re + y.re := rfl
private lemma DualC.add_im (x y : DualC) : (x + y).im = x.im + y.im := rfl
private lemma DualC.neg_re (x : DualC) : (-x).re = -x.re := rfl
private lemma DualC.neg_im (x : DualC) : (-x).im = -x.im := rfl
private lemma DualC.zero_re : (0 : DualC).re = 0 := rfl
private lemma DualC.zero_im : (0 : DualC).im = 0 := rfl
private lemma DualC.smul_re (r : ℝ) (x : DualC) : (r • x).re = r * x.re := rfl
private lemma DualC.smul_im (r : ℝ) (x : DualC) : (r • x).im = r * x.im := rfl

private def e0 : DualC := ⟨1, 0⟩
private def e1 : DualC := ⟨0, 1⟩

private noncomputable def comulDualC : DualC →ₗ[ℝ] DualC ⊗[ℝ] DualC where
  toFun v := v ⊗ₜ[ℝ] e0 + ⟨v.im, -v.re⟩ ⊗ₜ[ℝ] e1
  map_add' v w := by
    have h1 : (⟨(v + w).im, -(v + w).re⟩ : DualC) = ⟨v.im, -v.re⟩ + ⟨w.im, -w.re⟩ := by
      apply DualC.ext'
      · exact DualC.add_im v w
      · change -(v.re + w.re) = -v.re + -w.re; ring
    rw [h1, TensorProduct.add_tmul, TensorProduct.add_tmul]
    abel
  map_smul' r v := by
    have h1 : (⟨(r • v).im, -(r • v).re⟩ : DualC) = r • ⟨v.im, -v.re⟩ := by
      apply DualC.ext'
      · exact DualC.smul_im r v
      · change -(r * v.re) = r * -v.re; ring
    rw [h1, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← smul_add]
    rfl

private def counitDualC : DualC →ₗ[ℝ] ℝ where
  toFun v := v.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable instance : Coalgebra ℝ DualC where
  comul := comulDualC
  counit := counitDualC
  coassoc := by
    apply LinearMap.ext
    intro v
    change (TensorProduct.assoc ℝ DualC DualC DualC)
        ((LinearMap.rTensor DualC comulDualC) (comulDualC v)) =
      (LinearMap.lTensor DualC comulDualC) (comulDualC v)
    simp only [comulDualC, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.assoc_tmul]
    have hneg : (⟨-v.re, -v.im⟩ : DualC) = -v := DualC.ext' rfl rfl
    have he01 : (⟨e0.im, -e0.re⟩ : DualC) = -e1 :=
      DualC.ext' (by simp [e0, e1, DualC.neg_re]) (by simp [e0, e1, DualC.neg_im])
    have he10 : (⟨e1.im, -e1.re⟩ : DualC) = e0 :=
      DualC.ext' (by simp [e0, e1]) (by simp [e0, e1])
    rw [hneg, he01, he10, TensorProduct.neg_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro v
    change (LinearMap.rTensor DualC counitDualC) (comulDualC v) = (1 : ℝ) ⊗ₜ[ℝ] v
    simp only [comulDualC, counitDualC, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      LinearMap.rTensor_tmul]
    have ha : v.re ⊗ₜ[ℝ] e0 = (1 : ℝ) ⊗ₜ[ℝ] (⟨v.re, 0⟩ : DualC) := by
      rw [show v.re = v.re • (1 : ℝ) by simp, TensorProduct.smul_tmul]
      congr 1
      exact DualC.ext' (by simp [DualC.smul_re, e0]) (by simp [DualC.smul_im, e0])
    have hb : v.im ⊗ₜ[ℝ] e1 = (1 : ℝ) ⊗ₜ[ℝ] (⟨0, v.im⟩ : DualC) := by
      rw [show v.im = v.im • (1 : ℝ) by simp, TensorProduct.smul_tmul]
      congr 1
      exact DualC.ext' (by simp [DualC.smul_re, e1]) (by simp [DualC.smul_im, e1])
    rw [ha, hb, ← TensorProduct.tmul_add]
    congr 1
    exact DualC.ext' (by rw [DualC.add_re]; ring) (by rw [DualC.add_im]; ring)
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro v
    change (LinearMap.lTensor DualC counitDualC) (comulDualC v) = v ⊗ₜ[ℝ] (1 : ℝ)
    simp only [comulDualC, counitDualC, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      LinearMap.lTensor_tmul, e0, e1, TensorProduct.tmul_zero, add_zero]

private noncomputable def contractSnd : (DualC ⊗[ℝ] DualC) →ₗ[ℝ] DualC :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y => y.im • x
          map_add' := fun y z => by rw [DualC.add_im, add_smul]
          map_smul' := fun r y => by rw [DualC.smul_im, mul_smul]; rfl }
      map_add' := fun x y => by apply LinearMap.ext; intro z; exact smul_add z.im x y
      map_smul' := fun r x => by apply LinearMap.ext; intro z; exact smul_comm z.im r x }

private lemma contractSnd_mem_of_range (D : Submodule ℝ DualC) (t : D ⊗[ℝ] D) :
    contractSnd (TensorProduct.map D.subtype D.subtype t) ∈ D := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul d1 d2 =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, contractSnd, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact D.smul_mem d2.1.im d1.2
  | add x y hx hy =>
    rw [map_add, map_add]
    exact D.add_mem hx hy

private lemma isSimple_DualC : IsSimpleCoalgebra ℝ DualC := by
  refine ⟨⟨⟨0, e0, fun h => by have := congrArg DualC.re h; simp [e0, DualC.zero_re] at this⟩⟩,
    fun D hD => ?_⟩
  by_cases hbot : D = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    have hne : ∃ v ∈ D, v ≠ (0 : DualC) := by
      by_contra hall
      push Not at hall
      apply hbot
      rw [Submodule.eq_bot_iff]
      exact hall
    rcases hne with ⟨v, hvD, hv0⟩
    rcases hD v hvD with ⟨t, ht⟩
    have hwD : (⟨v.im, -v.re⟩ : DualC) ∈ D := by
      have hmem := contractSnd_mem_of_range D t
      rw [ht] at hmem
      have hval : contractSnd (Coalgebra.comul (R := ℝ) v) = ⟨v.im, -v.re⟩ := by
        change contractSnd (v ⊗ₜ[ℝ] e0 + ⟨v.im, -v.re⟩ ⊗ₜ[ℝ] e1) = _
        rw [map_add]
        simp only [contractSnd, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          e0, e1, zero_smul, one_smul, zero_add]
      rwa [hval] at hmem
    have hr_pos : 0 < v.re ^ 2 + v.im ^ 2 := by
      have hsq : v.re ≠ 0 ∨ v.im ≠ 0 := by
        by_contra h
        push Not at h
        apply hv0
        exact DualC.ext' h.1 h.2
      rcases hsq with h1 | h2
      · positivity
      · positivity
    have hr_ne : v.re ^ 2 + v.im ^ 2 ≠ 0 := ne_of_gt hr_pos
    intro x
    let r : ℝ := v.re ^ 2 + v.im ^ 2
    let c1 : ℝ := (v.re * x.re + v.im * x.im) / r
    let c2 : ℝ := (v.im * x.re - v.re * x.im) / r
    have hcomb : c1 • v + c2 • (⟨v.im, -v.re⟩ : DualC) = x := by
      apply DualC.ext'
      · rw [DualC.add_re, DualC.smul_re, DualC.smul_re]
        dsimp [c1, c2, r]
        field_simp [hr_ne]
        ring
      · rw [DualC.add_im, DualC.smul_im, DualC.smul_im]
        dsimp [c1, c2, r]
        field_simp [hr_ne]
        ring
    rw [← hcomb]
    exact D.add_mem (D.smul_mem c1 hvD) (D.smul_mem c2 hwD)

private noncomputable def evalPlus : (ℂ ⊗[ℝ] DualC) →ₗ[ℝ] ℂ :=
  TensorProduct.lift
    { toFun := fun z =>
        { toFun := fun v => z * ((v.re : ℂ) + Complex.I * (v.im : ℂ))
          map_add' := fun v w => by
            rw [DualC.add_re, DualC.add_im]
            push_cast
            ring
          map_smul' := fun r v => by
            rw [DualC.smul_re, DualC.smul_im]
            simp only [Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
            ring }
      map_add' := fun z w => by apply LinearMap.ext; intro v; simp [add_mul]
      map_smul' := fun r z => by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          Complex.real_smul]
        ring }

private noncomputable def evalMinus : (ℂ ⊗[ℝ] DualC) →ₗ[ℝ] ℂ :=
  TensorProduct.lift
    { toFun := fun z =>
        { toFun := fun v => z * ((v.re : ℂ) - Complex.I * (v.im : ℂ))
          map_add' := fun v w => by
            rw [DualC.add_re, DualC.add_im]
            push_cast
            ring
          map_smul' := fun r v => by
            rw [DualC.smul_re, DualC.smul_im]
            simp only [Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
            ring }
      map_add' := fun z w => by apply LinearMap.ext; intro v; simp [add_mul]
      map_smul' := fun r z => by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          Complex.real_smul]
        ring }

private lemma evalPlus_smul (c : ℂ) (x : ℂ ⊗[ℝ] DualC) :
    evalPlus (c • x) = c * evalPlus x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    simp only [evalPlus, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, hx, hy, mul_add]

private lemma evalMinus_smul (c : ℂ) (x : ℂ ⊗[ℝ] DualC) :
    evalMinus (c • x) = c * evalMinus x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    simp only [evalMinus, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, hx, hy, mul_add]

private lemma not_isSimple_baseChange :
    ¬ IsSimpleCoalgebra ℂ (ℂ ⊗[ℝ] DualC) := by
  intro hS
  let x0 : ℂ ⊗[ℝ] DualC := (1 : ℂ) ⊗ₜ[ℝ] e0
  let x1 : ℂ ⊗[ℝ] DualC := (1 : ℂ) ⊗ₜ[ℝ] e1
  let u : ℂ ⊗[ℝ] DualC := x0 - Complex.I • x1
  let D : Submodule ℂ (ℂ ⊗[ℝ] DualC) := Submodule.span ℂ {u}
  have huD : u ∈ D := Submodule.subset_span (Set.mem_singleton u)
  have hcomul_x0 : Coalgebra.comul (R := ℂ) x0 = x0 ⊗ₜ[ℂ] x0 - x1 ⊗ₜ[ℂ] x1 := by
    dsimp [x0]
    have hce0 : Coalgebra.comul (R := ℝ) e0 = e0 ⊗ₜ[ℝ] e0 - e1 ⊗ₜ[ℝ] e1 := by
      change e0 ⊗ₜ[ℝ] e0 + (⟨e0.im, -e0.re⟩ : DualC) ⊗ₜ[ℝ] e1 = e0 ⊗ₜ[ℝ] e0 - e1 ⊗ₜ[ℝ] e1
      have hneg : (⟨e0.im, -e0.re⟩ : DualC) = -e1 :=
        DualC.ext' (by simp [e0, e1, DualC.neg_re]) (by simp [e0, e1, DualC.neg_im])
      rw [hneg, TensorProduct.neg_tmul, sub_eq_add_neg]
    rw [hce0, TensorProduct.tmul_sub, map_sub]
    simp [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, x1]
  have hcomul_x1 : Coalgebra.comul (R := ℂ) x1 = x1 ⊗ₜ[ℂ] x0 + x0 ⊗ₜ[ℂ] x1 := by
    dsimp [x1]
    have hce1 : Coalgebra.comul (R := ℝ) e1 = e1 ⊗ₜ[ℝ] e0 + e0 ⊗ₜ[ℝ] e1 := by
      change e1 ⊗ₜ[ℝ] e0 + (⟨e1.im, -e1.re⟩ : DualC) ⊗ₜ[ℝ] e1 = e1 ⊗ₜ[ℝ] e0 + e0 ⊗ₜ[ℝ] e1
      have he10 : (⟨e1.im, -e1.re⟩ : DualC) = e0 :=
        DualC.ext' (by simp [e0, e1]) (by simp [e0, e1])
      rw [he10]
    rw [hce1, TensorProduct.tmul_add, map_add]
    simp [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, x0]
  have hcomul_u : Coalgebra.comul (R := ℂ) u = u ⊗ₜ[ℂ] u := by
    have hlhs : Coalgebra.comul (R := ℂ) u =
        Coalgebra.comul (R := ℂ) x0 - Complex.I • Coalgebra.comul (R := ℂ) x1 := by
      dsimp [u]
      rw [map_sub, map_smul]
    rw [hlhs, hcomul_x0, hcomul_x1, smul_add]
    have ht1 : x0 ⊗ₜ[ℂ] (Complex.I • x1) = Complex.I • (x0 ⊗ₜ[ℂ] x1) :=
      TensorProduct.tmul_smul Complex.I x0 x1
    have ht2 : (Complex.I • x1) ⊗ₜ[ℂ] x0 = Complex.I • (x1 ⊗ₜ[ℂ] x0) :=
      TensorProduct.smul_tmul' Complex.I x1 x0
    have ht3 : (Complex.I • x1) ⊗ₜ[ℂ] (Complex.I • x1) = -(x1 ⊗ₜ[ℂ] x1) :=
      calc (Complex.I • x1) ⊗ₜ[ℂ] (Complex.I • x1)
          = Complex.I • (x1 ⊗ₜ[ℂ] (Complex.I • x1)) :=
            TensorProduct.smul_tmul' Complex.I x1 (Complex.I • x1)
        _ = Complex.I • (Complex.I • (x1 ⊗ₜ[ℂ] x1)) := by
            rw [TensorProduct.tmul_smul Complex.I x1 x1]
        _ = -(x1 ⊗ₜ[ℂ] x1) := by
            rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    have hrhs : u ⊗ₜ[ℂ] u =
        x0 ⊗ₜ[ℂ] x0 - Complex.I • (x0 ⊗ₜ[ℂ] x1) - Complex.I • (x1 ⊗ₜ[ℂ] x0) -
          x1 ⊗ₜ[ℂ] x1 := by
      dsimp [u]
      rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub, ht1, ht2, ht3]
      abel
    rw [hrhs]
    abel
  have hDsub : IsSubcoalgebra ℂ (ℂ ⊗[ℝ] DualC) D := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    refine ⟨c • (⟨u, huD⟩ ⊗ₜ[ℂ] ⟨u, huD⟩), ?_⟩
    rw [map_smul, TensorProduct.map_tmul, Submodule.coe_subtype, map_smul, hcomul_u]
  rcases hS.2 D hDsub with hbot | htop
  · have hu0 : u = 0 := by simpa [hbot] using huD
    have hev := congrArg evalPlus hu0
    have hval : evalPlus u = 2 := by
      dsimp [u, x0, x1]
      rw [map_sub, evalPlus_smul]
      simp only [evalPlus, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        e0, e1, Complex.ofReal_one, Complex.ofReal_zero]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -hI2
    rw [hval, map_zero] at hev
    norm_num at hev
  · have hwD : x0 ∈ D := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at hwD
    rcases hwD with ⟨c, hc⟩
    have hev := congrArg evalMinus hc
    rw [evalMinus_smul] at hev
    have hu_ev : evalMinus u = 0 := by
      dsimp [u, x0, x1]
      rw [map_sub, evalMinus_smul]
      simp only [evalMinus, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        e0, e1, Complex.ofReal_one, Complex.ofReal_zero]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination hI2
    have hw_ev : evalMinus x0 = 1 := by
      dsimp [x0]
      simp [evalMinus, e0]
    rw [hu_ev, hw_ev, mul_zero] at hev
    norm_num at hev

end OMA.Disproof_mo_325777

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325777.main) := fun hmain =>
  OMA.Disproof_mo_325777.not_isSimple_baseChange
    (hmain ℝ ℂ OMA.Disproof_mo_325777.DualC OMA.Disproof_mo_325777.isSimple_DualC)
