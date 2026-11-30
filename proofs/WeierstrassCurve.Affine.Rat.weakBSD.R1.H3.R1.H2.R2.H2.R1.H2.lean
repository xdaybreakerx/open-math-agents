import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1
import Mathlib

/-!
# Prime depletion at raised level

For γ in Γ₀(Np²), multiplication by d² permutes the translation indices
modulo p. The conjugating integral matrix is in Γ₀(N). This proves invariance
of the sum of rational translates. Each translated form still vanishes at all
rational cusps, since rational conjugation preserves arithmetic subgroups.
-/


open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped MatrixGroups

private lemma trace_cosets {N p : ℕ} (hp : p.Prime) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (N * p ^ 2)) :
    ∃ e : Equiv.Perm (ZMod p), ∀ j : ZMod p, ∃ δ ∈ Gamma0 N,
      upperRightHom (j.val / (p : ℝ)) * (mapGL ℝ γ) =
        mapGL ℝ δ * upperRightHom ((e j).val / (p : ℝ)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let a := γ 0 0
  let b := γ 0 1
  let c := γ 1 0
  let d := γ 1 1
  have hdet : a * d - b * c = 1 := (Matrix.det_fin_two γ.val).symm.trans γ.property
  obtain ⟨u, hu⟩ : ((N : ℤ) * (p : ℤ)^2) ∣ c := by
    simpa [c] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hc : (c : ZMod p) = 0 := by simp [hu]
  have had : (a : ZMod p) * (d : ZMod p) = 1 := by
    simpa [hc] using congrArg (fun x : ℤ => (x : ZMod p)) hdet
  have hd : (d : ZMod p) ≠ 0 := by intro h; simp [h] at had
  let e := Equiv.mulRight₀ ((d : ZMod p)^2) (pow_ne_zero _ hd)
  refine ⟨e, fun j => ?_⟩
  let i : ℤ := j.val
  let k : ℤ := (e j).val
  have hik : ((i * d - a * k : ℤ) : ZMod p) = 0 := by
    simp only [Int.cast_sub, Int.cast_mul, i, k, Int.cast_natCast, ZMod.natCast_zmod_val]
    change j * d - a * (j * (d : ZMod p)^2) = 0
    linear_combination -(j * (d : ZMod p)) * had
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hik
  let δm : Matrix (Fin 2) (Fin 2) ℤ :=
    !![a + i * N * p * u, b + t - i * k * N * u;
       c, d - k * N * p * u]
  have hδ : δm.det = 1 := by
    simp only [δm, det_fin_two, of_apply, cons_val_zero, cons_val_one]
    rw [hu] at hdet ⊢
    linear_combination hdet + (N : ℤ) * p * u * ht
  let δ : SL(2, ℤ) := ⟨δm, hδ⟩
  refine ⟨δ, ?_, ?_⟩
  · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (N : ℤ) ∣ c
    rw [hu]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have ht' : (i : ℝ) * d - a * k = p * t := by exact_mod_cast ht
    have hc' : (c : ℝ) = N * (p : ℝ)^2 * u := by exact_mod_cast hu
    change upperRightHom ((i : ℝ) / p) * mapGL ℝ γ =
      mapGL ℝ δ * upperRightHom ((k : ℝ) / p)
    have entries (g : SL(2, ℤ)) (l m : Fin 2) : (mapGL ℝ g).val l m = (g.val l m : ℝ) := rfl
    apply Units.ext
    ext l m
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, entries]
    fin_cases l <;> fin_cases m <;>
      simp [upperRightHom, δ, δm, ← show a = γ 0 0 from rfl,
        ← show b = γ 0 1 from rfl, ← show c = γ 1 0 from rfl, ← show d = γ 1 1 from rfl] <;>
      field_simp
    all_goals try rw [hc']
    all_goals first | (solve | ring) | linear_combination ht'
open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup
open UpperHalfPlane ModularForm Filter ConjAct
open scoped MatrixGroups Pointwise ModularForm

private lemma shift_eq_slash (f : ℍ → ℂ) (x : ℝ) :
    f ∣[(2 : ℤ)] upperRightHom x = fun z : ℍ => f (x +ᵥ z) := by
  have h (τ : ℍ) : upperRightHom x • τ = x +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  funext z
  rw [slash_def]
  simp only [h]
  simp [σ, denom, GeneralLinearGroup.val_det_apply]

private lemma translated_cuspidal {N M : ℕ} [NeZero N] [NeZero M]
    (f : CuspForm (Gamma0 N) 2) (r : ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma0 M)) : c.IsZeroAt (⇑f ∣[(2 : ℤ)] upperRightHom (r : ℝ)) 2 := by
  let U := upperRightHom r
  let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  have hmap : U.map (Rat.castHom ℝ) = upperRightHom (r : ℝ) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, upperRightHom]
  let G := U.map (Rat.castHom ℝ)
  have hbar : (toConjAct G⁻¹ • Γ).IsArithmetic := by
    simpa only [G, map_inv] using Subgroup.IsArithmetic.conj Γ U⁻¹
  have : IsCusp c (toConjAct G⁻¹ • Γ) := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc
  rw [← hmap]
  exact (CuspForm.translate f G).zero_at_cusps' this

set_option maxHeartbeats 800000 in
private lemma projection_level {N p : ℕ} [NeZero p] (hN : 0 < N) (hp : p.Prime)
    (f : CuspForm (Gamma0 N) 2)
    (cosets : ∀ γ ∈ Gamma0 (N * p ^ 2), ∃ e : Equiv.Perm (ZMod p),
      ∀ j : ZMod p, ∃ δ ∈ Gamma0 N,
        upperRightHom (j.val / (p : ℝ)) * mapGL ℝ γ =
          mapGL ℝ δ * upperRightHom ((e j).val / (p : ℝ))) :
    ∃ g : CuspForm (Gamma0 (N * p ^ 2)) 2, ∀ z : ℍ,
      g z = f z - (p : ℂ)⁻¹ * ∑ j : ZMod p, f ((j.val / (p : ℝ)) +ᵥ z) := by
  classical
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero (N * p ^ 2) := ⟨Nat.mul_ne_zero hN.ne' (pow_ne_zero _ hp.ne_zero)⟩
  let H : Subgroup (GL (Fin 2) ℝ) := Gamma0 (N * p ^ 2)
  have hle : H ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
    apply Subgroup.map_mono
    intro γ hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    exact dvd_trans (by push_cast; exact dvd_mul_right _ _) hγ
  let old : CuspForm H 2 := {
    toFun := f
    slash_action_eq' := fun g hg => SlashInvariantFormClass.slash_action_eq f g (hle hg)
    holo' := f.holo'
    zero_at_cusps' := fun hc => f.zero_at_cusps' (hc.mono hle) }
  let u := fun j : ZMod p => upperRightHom (j.val / (p : ℝ))
  let F := fun j : ZMod p => ⇑f ∣[(2 : ℤ)] u j
  let avg : CuspForm H 2 := {
    toFun := ∑ j, F j
    slash_action_eq' := by
      rintro g ⟨γ, hγ, rfl⟩
      obtain ⟨e, he⟩ := cosets γ hγ
      rw [SlashAction.sum_slash]
      refine (Finset.sum_congr rfl (fun j _ => ?_)).trans (Equiv.sum_comp e F)
      obtain ⟨δ, hδ, hd⟩ := he j
      change (⇑f ∣[(2 : ℤ)] u j) ∣[(2 : ℤ)] mapGL ℝ γ = _
      rw [← SlashAction.slash_mul, hd, SlashAction.slash_mul,
        SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hδ)]
    holo' := .sum fun j _ => f.holo'.slash 2 (u j)
    zero_at_cusps' := by
      intro c hc γ hγ
      change IsZeroAtImInfty ((∑ j, F j) ∣[(2 : ℤ)] γ)
      rw [SlashAction.sum_slash]
      simp only [IsZeroAtImInfty, ZeroAtFilter, Finset.sum_fn]
      rw [show (0 : ℂ) = ∑ _j : ZMod p, (0 : ℂ) by simp]
      apply tendsto_finsetSum
      intro j _
      have h := translated_cuspidal f ((j.val : ℚ) / p) hc γ hγ
      change IsZeroAtImInfty ((⇑f ∣[(2 : ℤ)] u j) ∣[(2 : ℤ)] γ)
      simpa only [u, Rat.cast_div, Rat.cast_natCast] using h }
  refine ⟨old - ((p : ℝ)⁻¹ • avg), fun z => ?_⟩
  change f z - ((p : ℝ)⁻¹ • ((∑ j, F j) z)) = _
  rw [Finset.sum_apply]
  simp only [F, u, shift_eq_slash, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1.H2 := by
  intro N p hp₀ hN hp f
  exact projection_level hN hp f (fun γ hγ => trace_cosets hp γ hγ)
