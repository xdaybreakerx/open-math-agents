import OMAStatements.S_mo_203958

namespace OMA.Proof_mo_203958

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

private lemma int_dist_ge_half (k : ℤ) : (1 / 2 : ℝ) ≤ |1 / 2 - (k : ℝ)| := by
  have hk : k ≤ 0 ∨ 1 ≤ k := by omega
  rcases hk with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith [le_abs_self (1 / 2 - (k : ℝ))]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [neg_le_abs (1 / 2 - (k : ℝ))]

private lemma dense_of_small_pos {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : AddSubgroup B} {σ : B →L[ℝ] ℝ} (hsmall : ∀ ε > 0, ∃ h ∈ H, 0 < σ h ∧ σ h < ε) :
    Dense (σ '' (H : Set B)) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨h, hhH, ha_pos, ha_lt⟩ := hsmall ε hε
  let k : ℤ := ⌊y / σ h⌋
  refine ⟨σ (k • h), ?_, ⟨k • h, H.zsmul_mem hhH k, rfl⟩⟩
  have hmul : σ (k • h) = (k : ℝ) * σ h := by simp [map_zsmul]
  rw [Metric.mem_ball, dist_comm, Real.dist_eq, hmul]
  have hfl : (k : ℝ) ≤ y / σ h := Int.floor_le (y / σ h)
  have hlt : y / σ h < (k : ℝ) + 1 := Int.lt_floor_add_one (y / σ h)
  have h1 : (k : ℝ) * σ h ≤ y := (le_div_iff₀ ha_pos).mp hfl
  have h2 : y < ((k : ℝ) + 1) * σ h := (div_lt_iff₀ ha_pos).mp hlt
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma exists_subset_Ioc_setIntegral_pos {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_int : Integrable f (volume.restrict (Ioc (0 : ℝ) 1)))
    {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_pos : volume.restrict (Ioc (0 : ℝ) 1) E ≠ 0)
    (hf_pos : ∀ x ∈ E, 0 < f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioc (0 : ℝ) 1, 0 < ∫ x in E ∩ Ioc 0 t, f x ∂volume ∧
      ∫ x in E ∩ Ioc 0 t, f x ∂volume < ε := by
  let F : ℝ → ℝ := fun t => ∫ x in Ioc 0 t, E.indicator f x ∂volume
  have h_icc : IntegrableOn (E.indicator f) (Icc (0 : ℝ) 1) volume := by
    have hf_icc : IntegrableOn f (Icc (0 : ℝ) 1) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hf_int
    exact hf_icc.indicator hE_meas
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := intervalIntegral.continuousOn_primitive h_icc
  have hF0 : F 0 = 0 := by simp [F]
  have hF_eq : ∀ t, F t = ∫ x in E ∩ Ioc 0 t, f x ∂volume := by
    intro t
    dsimp [F]
    rw [setIntegral_indicator hE_meas, inter_comm]
  have hF1 : 0 < F 1 := by
    rw [hF_eq 1, inter_comm]
    have hrest : volume.restrict (Ioc (0 : ℝ) 1 ∩ E) =
        (volume.restrict (Ioc (0 : ℝ) 1)).restrict E := by
      rw [inter_comm, Measure.restrict_restrict hE_meas]
    rw [hrest]
    have h_int_E : Integrable f ((volume.restrict (Ioc (0 : ℝ) 1)).restrict E) :=
      hf_int.restrict
    rw [integral_pos_iff_support_of_nonneg_ae _ h_int_E]
    · have hsupp : E ⊆ Function.support f := fun x hx => (hf_pos x hx).ne'
      have hne : (volume.restrict (Ioc (0 : ℝ) 1)).restrict E (Function.support f) ≠ 0 := by
        rw [Measure.restrict_apply (measurableSet_support hf_meas)]
        intro hzero
        apply hE_pos
        exact measure_mono_null (subset_inter hsupp Subset.rfl) hzero
      exact pos_iff_ne_zero.mpr hne
    · exact ae_restrict_of_forall_mem hE_meas fun x hx => (hf_pos x hx).le
  let target : ℝ := min (F 1 / 2) (ε / 2)
  have htarget_pos : 0 < target := lt_min (by linarith) (by linarith)
  have htarget_lt : target < F 1 := (min_le_left _ _).trans_lt (by linarith)
  have hmem : target ∈ Icc (F 0) (F 1) := by
    rw [hF0]
    exact ⟨htarget_pos.le, htarget_lt.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hF_cont hmem
  have ht_ne0 : t ≠ 0 := by
    intro h0
    rw [h0, hF0] at ht_eq
    linarith
  have ht_ioc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht_icc.1 ht_ne0.symm, ht_icc.2⟩
  refine ⟨t, ht_ioc, ?_, ?_⟩
  · rw [← hF_eq t, ht_eq]
    exact htarget_pos
  · rw [← hF_eq t, ht_eq]
    exact (min_le_right _ _).trans_lt (by linarith)

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_203958.main) := by
  intro hmain
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let B := Lp ℝ 2 μ
  let H : AddSubgroup B :=
    { carrier := {f : B | ∀ᵐ x ∂μ, ∃ k : ℤ, f x = (k : ℝ)}
      zero_mem' := by
        show ∀ᵐ x ∂μ, ∃ k : ℤ, (0 : B) x = (k : ℝ)
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
        exact ⟨0, by rw [hx, Pi.zero_apply, Int.cast_zero]⟩
      add_mem' := fun {f g} hf hg => by
        change ∀ᵐ x ∂μ, ∃ k : ℤ, f x = (k : ℝ) at hf
        change ∀ᵐ x ∂μ, ∃ k : ℤ, g x = (k : ℝ) at hg
        show ∀ᵐ x ∂μ, ∃ k : ℤ, (f + g) x = (k : ℝ)
        filter_upwards [Lp.coeFn_add f g, hf, hg] with x hadd ⟨kf, hkf⟩ ⟨kg, hkg⟩
        exact ⟨kf + kg, by rw [hadd, Pi.add_apply, hkf, hkg, Int.cast_add]⟩
      neg_mem' := fun {f} hf => by
        change ∀ᵐ x ∂μ, ∃ k : ℤ, f x = (k : ℝ) at hf
        show ∀ᵐ x ∂μ, ∃ k : ℤ, (-f) x = (k : ℝ)
        filter_upwards [Lp.coeFn_neg f, hf] with x hneg ⟨k, hk⟩
        exact ⟨-k, by rw [hneg, Pi.neg_apply, hk, Int.cast_neg]⟩ }
  have h_all : ∀ σ : B →L[ℝ] ℝ, (∀ h ∈ H, σ h = 0) ∨ Dense (σ '' (H : Set B)) := by
    intro σ
    let g : B := (InnerProductSpace.toDual ℝ B).symm σ
    by_cases hg0 : g = 0
    · left
      intro h _
      have hinner : σ h = ⟪g, h⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
      rw [hinner, hg0, inner_zero_left]
    · right
      let g0 : ℝ → ℝ := (Lp.aestronglyMeasurable g).mk g
      have hg0_meas : Measurable g0 := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
      have hg0_ae : (g : ℝ → ℝ) =ᵐ[μ] g0 := (Lp.aestronglyMeasurable g).ae_eq_mk
      have hg_int : Integrable g0 μ := ((Lp.memLp g).integrable one_le_two).congr hg0_ae
      have hg0_nz : ¬ (∀ᵐ x ∂μ, g0 x = 0) := by
        intro h0
        apply hg0
        exact Lp.ext ((hg0_ae.trans h0).trans (Lp.coeFn_zero ℝ 2 μ).symm)
      let Ep : Set ℝ := {x | 0 < g0 x}
      let En : Set ℝ := {x | g0 x < 0}
      have hEp_meas : MeasurableSet Ep := measurableSet_lt measurable_const hg0_meas
      have hEn_meas : MeasurableSet En := measurableSet_lt hg0_meas measurable_const
      have hsplit : μ Ep ≠ 0 ∨ μ En ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hp0 : ∀ᵐ x ∂μ, ¬ (0 < g0 x) := ae_iff.mpr (by simpa [Ep] using hboth.1)
        have hn0 : ∀ᵐ x ∂μ, ¬ (g0 x < 0) := ae_iff.mpr (by simpa [En] using hboth.2)
        exact hg0_nz ((hp0.and hn0).mono fun x ⟨h1, h2⟩ => le_antisymm (not_lt.mp h1) (not_lt.mp h2))
      apply dense_of_small_pos
      intro ε hε
      rcases hsplit with hEp | hEn
      · obtain ⟨t, ht_ioc, hpos, hlt⟩ :=
          exists_subset_Ioc_setIntegral_pos hg0_meas hg_int hEp_meas hEp (fun x hx => hx) hε
        let s : Set ℝ := Ep ∩ Ioc 0 t
        have hs_meas : MeasurableSet s := hEp_meas.inter measurableSet_Ioc
        have hμs : μ s ≠ ∞ := measure_ne_top μ s
        let f : B := indicatorConstLp 2 hs_meas hμs (1 : ℝ)
        have hfH : f ∈ H :=
          (indicatorConstLp_coeFn (p := 2) (hs := hs_meas) (hμs := hμs) (c := (1 : ℝ))).mono
            fun x hx => by
              dsimp [f]
              rw [hx]
              by_cases hxs : x ∈ s
              · exact ⟨1, by simp [hxs]⟩
              · exact ⟨0, by simp [hxs]⟩
        have hs_sub : s ⊆ Ioc 0 1 := inter_subset_right.trans (Ioc_subset_Ioc_right ht_ioc.2)
        have hσf : σ f = ∫ x in s, g0 x ∂volume := by
          have h1 : σ f = ⟪g, f⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
          rw [h1, real_inner_comm, L2.inner_indicatorConstLp_one hs_meas hμs g]
          have hcongr : ∫ x in s, g x ∂μ = ∫ x in s, g0 x ∂μ :=
            setIntegral_congr_ae hs_meas (hg0_ae.mono fun x hx _ => hx)
          rw [hcongr]
          dsimp [μ]
          rw [Measure.restrict_restrict hs_meas, inter_eq_left.mpr hs_sub]
        refine ⟨f, hfH, ?_, ?_⟩ <;> rwa [hσf]
      · have hg_neg_int : Integrable (-g0) μ := hg_int.neg
        obtain ⟨t, ht_ioc, hpos, hlt⟩ :=
          exists_subset_Ioc_setIntegral_pos hg0_meas.neg hg_neg_int hEn_meas hEn
            (fun x hx => neg_pos.mpr hx) hε
        let s : Set ℝ := En ∩ Ioc 0 t
        have hs_meas : MeasurableSet s := hEn_meas.inter measurableSet_Ioc
        have hμs : μ s ≠ ∞ := measure_ne_top μ s
        let f : B := -indicatorConstLp 2 hs_meas hμs (1 : ℝ)
        have hfH : f ∈ H := H.neg_mem
          ((indicatorConstLp_coeFn (p := 2) (hs := hs_meas) (hμs := hμs) (c := (1 : ℝ))).mono
            fun x hx => by
              rw [hx]
              by_cases hxs : x ∈ s
              · exact ⟨1, by simp [hxs]⟩
              · exact ⟨0, by simp [hxs]⟩)
        have hs_sub : s ⊆ Ioc 0 1 := inter_subset_right.trans (Ioc_subset_Ioc_right ht_ioc.2)
        have hσf : σ f = ∫ x in s, (-g0) x ∂volume := by
          have h1 : σ f = -σ (indicatorConstLp 2 hs_meas hμs (1 : ℝ)) := map_neg σ _
          have h2 : σ (indicatorConstLp 2 hs_meas hμs (1 : ℝ)) = ⟪g, indicatorConstLp 2 hs_meas hμs (1 : ℝ)⟫_ℝ :=
            (InnerProductSpace.toDual_symm_apply).symm
          rw [h1, h2, real_inner_comm, L2.inner_indicatorConstLp_one hs_meas hμs g]
          have hcongr : ∫ x in s, g x ∂μ = ∫ x in s, g0 x ∂μ :=
            setIntegral_congr_ae hs_meas (hg0_ae.mono fun x hx _ => hx)
          rw [hcongr]
          dsimp [μ]
          rw [Measure.restrict_restrict hs_meas, inter_eq_left.mpr hs_sub, integral_neg]
        refine ⟨f, hfH, ?_, ?_⟩ <;> rwa [hσf]
  obtain ⟨V, hV⟩ := hmain B H h_all
  have hμ_univ : μ univ ≠ ∞ := measure_ne_top μ univ
  let f1 : B := indicatorConstLp 2 MeasurableSet.univ hμ_univ (1 : ℝ)
  have hf1H : f1 ∈ H :=
    (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ) (c := (1 : ℝ))).mono
      fun x hx => by
        dsimp [f1]
        rw [hx]
        exact ⟨1, by simp⟩
  have hf1V : f1 ∈ V := by
    rw [← SetLike.mem_coe, hV]
    exact subset_closure hf1H
  have hhalfV : (1 / 2 : ℝ) • f1 ∈ V := V.smul_mem (1 / 2 : ℝ) hf1V
  have hhalf_cl : (1 / 2 : ℝ) • f1 ∈ closure (H : Set B) := by
    rwa [← hV]
  rw [Metric.mem_closure_iff] at hhalf_cl
  obtain ⟨h, hhH, hdist⟩ := hhalf_cl (1 / 2) (by norm_num)
  let c_half : B := indicatorConstLp 2 MeasurableSet.univ hμ_univ (1 / 2 : ℝ)
  have hnorm_half : ‖c_half‖ = 1 / 2 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    have hμ_real : μ.real univ = 1 := by simp [μ, measureReal_def]
    rw [hμ_real]
    norm_num
  have h_ae : ∀ᵐ x ∂μ, ‖c_half x‖ ≤ ‖((1 / 2 : ℝ) • f1 - h) x‖ := by
    have h1 := indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ) (c := (1 : ℝ))
    have h2 := indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hμ_univ) (c := (1 / 2 : ℝ))
    have h3 := Lp.coeFn_sub ((1 / 2 : ℝ) • f1) h
    have h4 := Lp.coeFn_smul (1 / 2 : ℝ) f1
    filter_upwards [h1, h2, h3, h4, hhH] with x hx1 hx2 hx3 hx4 ⟨k, hk⟩
    have hfx1 : f1 x = 1 := by
      dsimp [f1]
      rw [hx1]
      simp
    have hcx2 : c_half x = 1 / 2 := by
      dsimp [c_half]
      rw [hx2]
      simp
    rw [hcx2, hx3, Pi.sub_apply, hx4, Pi.smul_apply, smul_eq_mul, hfx1, hk, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact int_dist_ge_half k
  have hle : ‖c_half‖ ≤ ‖(1 / 2 : ℝ) • f1 - h‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae h_ae)
  rw [dist_eq_norm] at hdist
  linarith

end OMA.Proof_mo_203958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203958.main) := OMA.Proof_mo_203958.main_disproof
