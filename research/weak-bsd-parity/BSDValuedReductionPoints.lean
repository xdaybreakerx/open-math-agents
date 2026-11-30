import Mathlib

/-! Reduction of points on a good Weierstrass model over a nonarchimedean
normed field. The proofs use the affine addition formulas and the chart
at infinity. -/

namespace BSDValuedReductionPoints

open WeierstrassCurve Affine
open scoped Classical Projective NNReal

section AffineFormulas
private theorem secant_identity {L : Type*} [CommRing L] (W : Affine L) {a b c d : L}
    (h₁ : W.Equation a b) (h₂ : W.Equation c d) :
    (b-d)*(b - W.negY a d) = (a-c)*
      (a^2 + a*c + c^2 + W.a₂*(a+c) + W.a₄ - W.a₁*d) := by
  rw [equation_iff'] at h₁ h₂
  unfold negY
  linear_combination h₁ - h₂

private theorem slope_eq_of_nonvertical {L : Type*} [Field L] [DecidableEq L]
    (W : Affine L) {a b c d : L} (h₁ : W.Equation a b) (h₂ : W.Equation c d)
    (hne : b - W.negY a d ≠ 0) :
    W.slope a c b d = (a^2 + a*c + c^2 + W.a₂*(a+c) + W.a₄ - W.a₁*d) / (b - W.negY a d) := by
  by_cases hx : a = c
  · subst c
    have hy := sub_ne_zero.mp hne
    obtain rfl := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    rw [slope_of_Y_ne rfl hy]
    congr 1
    ring
  · rw [slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.mpr hx) hne, mul_comm _ (a-c)]
    exact secant_identity W h₁ h₂

private theorem exists_quotient_of_unit {R : Type*} [CommRing R] (a b : R) (hb : IsUnit b) :
    ∃ m : R, m*b = a := by
  obtain ⟨u, rfl⟩ := hb
  exact ⟨a * (↑(u⁻¹) : R), by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩

private theorem mapped_division {R L : Type*} [CommRing R] [Field L] (f : R →+* L)
    {a b m : R} (hm : m*b = a) (hb : IsUnit b) : f a / f b = f m :=
  (div_eq_iff (hb.map f).ne_zero).mpr (by rw [← map_mul, hm])

private theorem slope_maps_of_unit_nonvertical {R L : Type*} [CommRing R] [Field L] [DecidableEq L]
    (W : Affine R) (f : R →+* L) {a b c d m : R} (h₁ : W.Equation a b) (h₂ : W.Equation c d)
    (hd : IsUnit (b-W.negY a d))
    (hm : m*(b-W.negY a d) = a^2+a*c+c^2+W.a₂*(a+c)+W.a₄-W.a₁*d) :
    (W.map f).slope (f a) (f c) (f b) (f d) = f m := by
  have hfD : f (b-W.negY a d) = f b - (W.map f).negY (f a) (f d) := by rw [map_sub, map_negY]
  have hfN : f (a^2+a*c+c^2+W.a₂*(a+c)+W.a₄-W.a₁*d) =
      (f a)^2+f a*f c+(f c)^2+(W.map f).a₂*(f a+f c)+(W.map f).a₄-(W.map f).a₁*f d := by
    simp [map_a₁, map_a₂, map_a₄]
  rw [slope_eq_of_nonvertical (W.map f) (h₁.map f) (h₂.map f) (hfD ▸ (hd.map f).ne_zero), ← hfD, ← hfN]
  exact mapped_division f hm hd

private theorem slope_maps_of_unit_abscissa_difference {R L : Type*} [CommRing R] [Field L] [DecidableEq L]
    (W : Affine R) (f : R →+* L) {a b c d m : R} (hd : IsUnit (a-c)) (hm : m*(a-c) = b-d) :
    (W.map f).slope (f a) (f c) (f b) (f d) = f m := by
  have hn : f a ≠ f c := sub_ne_zero.mp (by simpa only [map_sub] using (hd.map f).ne_zero)
  rw [slope_of_X_ne hn, ← map_sub, ← map_sub]
  exact mapped_division f hm hd

/-- When a pair of integral points has a finite sum in the residue field,
the same integral affine coordinates give their sum over both fields. -/
theorem exists_integral_sum_coordinates {R L k : Type*} [CommRing R] [IsLocalRing R]
    [Field L] [Field k] [DecidableEq L] [DecidableEq k]
    (W : Affine R) (f : R →+* L) (g : R →+* k) (hg : Function.Surjective g)
    {a b c d : R} (h₁ : W.Equation a b) (h₂ : W.Equation c d)
    (hn : ¬(g a = g c ∧ g b = (W.map g).negY (g c) (g d))) :
    ∃ x y : R,
      (W.map f).addX (f a) (f c) ((W.map f).slope (f a) (f c) (f b) (f d)) = f x ∧
      (W.map f).addY (f a) (f c) (f b) ((W.map f).slope (f a) (f c) (f b) (f d)) = f y ∧
      (W.map g).addX (g a) (g c) ((W.map g).slope (g a) (g c) (g b) (g d)) = g x ∧
      (W.map g).addY (g a) (g c) (g b) ((W.map g).slope (g a) (g c) (g b) (g d)) = g y := by
  have unit_of_ne_zero (z : R) (hz : g z ≠ 0) : IsUnit z := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rwa [← IsLocalRing.ker_eq_maximalIdeal g hg, RingHom.mem_ker]
  have hex : ∃ m : R,
      (W.map f).slope (f a) (f c) (f b) (f d) = f m ∧
      (W.map g).slope (g a) (g c) (g b) (g d) = g m := by
    by_cases hx : g a = g c
    · have hy := fun hy => hn ⟨hx, hy⟩
      have hd : IsUnit (b-W.negY a d) := unit_of_ne_zero _ (by
        simpa only [map_sub, ← map_negY, hx] using sub_ne_zero.mpr hy)
      obtain ⟨m, hm⟩ := exists_quotient_of_unit (a^2+a*c+c^2+W.a₂*(a+c)+W.a₄-W.a₁*d) _ hd
      exact ⟨m, slope_maps_of_unit_nonvertical W f h₁ h₂ hd hm, slope_maps_of_unit_nonvertical W g h₁ h₂ hd hm⟩
    · have hd : IsUnit (a-c) := unit_of_ne_zero _ (by simpa only [map_sub] using sub_ne_zero.mpr hx)
      obtain ⟨m, hm⟩ := exists_quotient_of_unit (b-d) _ hd
      exact ⟨m, slope_maps_of_unit_abscissa_difference W f hd hm, slope_maps_of_unit_abscissa_difference W g hd hm⟩
  obtain ⟨m, hf, hr⟩ := hex
  exact ⟨W.addX a c m, W.addY a c b m, by rw [hf, map_addX], by rw [hf, map_addY],
    by rw [hr, map_addX], by rw [hr, map_addY]⟩

end AffineFormulas

variable {K k : Type*} [NormedField K] [IsUltrametricDist K] [Field k]

/-- The closed unit ball, viewed as a valuation ring. -/
noncomputable abbrev Integers (K : Type*) [NormedField K] [IsUltrametricDist K] :=
  (NormedField.valuation (K := K)).valuationSubring

local notation "I" => (Integers K)

variable (res : Integers K →+* k) (hres : Function.Surjective res)

include hres in
private theorem norm_of_residue_zero (a : I) (ha : res a = 0) :
    ‖algebraMap I K a‖ < 1 := by
  change NormedField.valuation (algebraMap I K a) < 1
  apply (Valuation.mem_maximalIdeal_iff (v := NormedField.valuation (K := K))).mp
  rwa [← IsLocalRing.ker_eq_maximalIdeal res hres, RingHom.mem_ker]

include hres in
private theorem norm_of_residue_ne_zero (a : I) (ha : res a ≠ 0) :
    ‖algebraMap I K a‖ = 1 := by
  apply le_antisymm a.property
  by_contra! h
  have hm : a ∈ IsLocalRing.maximalIdeal I :=
    (Valuation.mem_maximalIdeal_iff (v := NormedField.valuation (K := K))).mpr h
  rw [← IsLocalRing.ker_eq_maximalIdeal res hres, RingHom.mem_ker] at hm
  exact ha hm

private theorem norm_add_eq_max_of_ne {a b : K} (h : ‖a‖ ≠ ‖b‖) :
    ‖a+b‖ = max ‖a‖ ‖b‖ := by
  have hv : NormedField.valuation a ≠ NormedField.valuation b :=
    fun he => h (congrArg NNReal.toReal he)
  exact congrArg NNReal.toReal (NormedField.valuation.map_add_of_distinct_val hv)

variable [DecidableEq K] [DecidableEq k]

/-- The reduction of a point on a good Weierstrass model. Nonintegral
affine coordinates reduce to the point at infinity. -/
noncomputable def reducePoint (W : Affine I) [(W.map res).IsElliptic] :
    (W.map (algebraMap I K)).Point → (W.map res).Point
  | .zero => .zero
  | .some x y h => by
    by_cases hi : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
    · let a : I := ⟨x, hi.1⟩
      let b : I := ⟨y, hi.2⟩
      have he := (W.map_equation ((FaithfulSMul.algebraMap_injective I K)) a b).mp h.1
      exact Point.mk (he.map res)
    · exact .zero

include hres in
omit [DecidableEq k] in
/-- The `Y = 1` chart with `Z` in the maximal ideal maps to the point at
infinity on the reduced curve. -/
theorem reducePoint_of_infinity_coordinates (W : Affine I) [(W.map res).IsElliptic]
    (x z : I) (hz : res z = 0) :
    let f := algebraMap I K
    reducePoint res W (Projective.Point.toAffine (W.map f).toProjective ![f x, 1, f z]) = 0 := by
  intro f
  let P : Fin 3 → K := ![f x, 1, f z]
  change reducePoint res W (Projective.Point.toAffine (W.map f).toProjective P) = 0
  by_cases hP : (W.map f).toProjective.Nonsingular P
  · by_cases hz₀ : f z = 0
    · rw [Projective.Point.toAffine_of_Z_eq_zero (show P 2 = 0 from hz₀)]
      rfl
    · rw [Projective.Point.toAffine_of_Z_ne_zero hP (show P 2 ≠ 0 from hz₀)]
      have hsmall : ‖f z‖ < 1 := norm_of_residue_zero res hres z hz
      have hlarge : 1 < ‖(1 : K) / f z‖ := by
        rw [norm_div, norm_one, one_div, one_lt_inv₀ (norm_pos_iff.mpr hz₀)]
        exact hsmall
      change reducePoint res W (Point.some (f x / f z) (1 / f z) _) = 0
      simp only [reducePoint, dif_neg (fun h : ‖f x / f z‖ ≤ 1 ∧ ‖(1 : K) / f z‖ ≤ 1 =>
        (not_le_of_gt hlarge) h.2)]
      rfl
  · rw [Projective.Point.toAffine_of_singular hP]
    rfl

omit [DecidableEq K] [DecidableEq k] in
/-- Reduction sends integral affine coordinates to their images in the residue field. -/
theorem reducePoint_of_integral_coordinates (W : Affine I) [(W.map res).IsElliptic]
    {x y : K} {x' y' : k} (h : (W.map (algebraMap I K)).Nonsingular x y)
    (h' : (W.map res).Nonsingular x' y') (a b : I)
    (ha : x = algebraMap I K a) (hb : y = algebraMap I K b)
    (ha' : x' = res a) (hb' : y' = res b) :
    reducePoint res W (.some x y h) = .some x' y' h' := by
  subst x y x' y'
  have hi : ‖algebraMap I K a‖ ≤ 1 ∧ ‖algebraMap I K b‖ ≤ 1 := ⟨a.property, b.property⟩
  simp only [reducePoint, dif_pos hi, Point.mk, Point.some.injEq]
  exact ⟨rfl, rfl⟩

include hres in
private theorem reducePoint_add_of_finite_sum (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I)
    (hn : ¬(res a = res c ∧ res b = (W.map res).negY (res c) (res d)))
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint res W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint res W (Point.some _ _ h₁) + reducePoint res W (Point.some _ _ h₂) := by
  let f := algebraMap I K
  have hf := FaithfulSMul.algebraMap_injective I K
  have e₁ := (W.map_equation hf a b).mp h₁.1
  have e₂ := (W.map_equation hf c d).mp h₂.1
  have h₁' := equation_iff_nonsingular.mp (e₁.map res)
  have h₂' := equation_iff_nonsingular.mp (e₂.map res)
  have hnK : ¬(f a = f c ∧ f b = (W.map f).negY (f c) (f d)) := by
    rintro ⟨hX, hY⟩
    apply hn
    rw [map_negY] at hY ⊢
    exact ⟨congrArg res (hf hX), congrArg res (hf hY)⟩
  obtain ⟨x,y,hx,hy,hx',hy'⟩ := exists_integral_sum_coordinates W f res hres e₁ e₂ hn
  rw [reducePoint_of_integral_coordinates res W h₁ h₁' a b rfl rfl rfl rfl,
    reducePoint_of_integral_coordinates res W h₂ h₂' c d rfl rfl rfl rfl,
    Point.add_some hnK, Point.add_some hn]
  exact reducePoint_of_integral_coordinates res W _ _ x y hx hy hx' hy'

omit [DecidableEq K] in
private theorem norm_addX_of_large_slope (W : Affine I) (a c : I) (m : K) (hm : 1 < ‖m‖) :
    1 < ‖(W.map (algebraMap I K)).addX (algebraMap I K a) (algebraMap I K c) m‖ := by
  let f := algebraMap I K
  let b := W.a₂ + a + c
  have hb : ‖f b‖ ≤ 1 := b.property
  have ha : ‖f W.a₁ * m‖ ≤ ‖m‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) W.a₁.property
  have ht : ‖f W.a₁ * m - f b‖ ≤ ‖m‖ := by
    have h := IsUltrametricDist.norm_add_le_max (f W.a₁ * m) (-f b)
    rw [← sub_eq_add_neg, norm_neg] at h
    exact h.trans (max_le ha (hb.trans hm.le))
  have hsq : ‖m‖ < ‖m^2‖ := by
    rw [norm_pow, pow_two]
    nlinarith
  have he : (W.map f).addX (f a) (f c) m = m^2 + (f W.a₁*m - f b) := by
    simp only [b, addX, map_a₁, map_a₂, map_add]
    ring
  rw [he, norm_add_eq_max_of_ne (ht.trans_lt hsq).ne', max_eq_left (ht.trans_lt hsq).le]
  exact hm.trans hsq

include hres in
/-- If the reductions are opposite, the sum reduces to the point at infinity. -/
theorem reducePoint_add_of_opposite_reduction (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I) (hx : res a = res c) (hy : res b = (W.map res).negY (res c) (res d))
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint res W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint res W (Point.some _ _ h₁) + reducePoint res W (Point.some _ _ h₂) := by
  classical
  let f := algebraMap I K
  let V := W.map f
  have hi := FaithfulSMul.algebraMap_injective I K
  have e₁ := (W.map_equation hi a b).mp h₁.1
  have e₂ := (W.map_equation hi c d).mp h₂.1
  have h₁' := equation_iff_nonsingular.mp (e₁.map res)
  have h₂' := equation_iff_nonsingular.mp (e₂.map res)
  rw [reducePoint_of_integral_coordinates res W h₁ h₁' a b rfl rfl rfl rfl,
    reducePoint_of_integral_coordinates res W h₂ h₂' c d rfl rfl rfl rfl, Point.add_of_Y_eq hx hy]
  by_cases hV : f a = f c ∧ f b = V.negY (f c) (f d)
  · rw [Point.add_of_Y_eq hV.1 hV.2]
    rfl
  rw [Point.add_some hV]
  let m := V.slope (f a) (f c) (f b) (f d)
  have large_ratio (num den : I) (hnum : res num ≠ 0) (hden : res den = 0) (hdenK : f den ≠ 0) :
      1 < ‖f num / f den‖ := by
    rw [norm_div, norm_of_residue_ne_zero res hres num hnum, one_div, one_lt_inv₀ (norm_pos_iff.mpr hdenK)]
    exact norm_of_residue_zero res hres den hden
  have hm : 1 < ‖m‖ := by
    by_cases hbd : res b = res d
    · let D := b - W.negY a d
      let N := a^2 + a*c + c^2 + W.a₂*(a+c) + W.a₄ - W.a₁*d
      have hD : res D = 0 := by simpa only [D, map_sub, ← map_negY, hx, sub_eq_zero] using hy
      have hder : 2 * res b + (W.map res).a₁ * res a + (W.map res).a₃ = 0 := by
        rw [← hx, ← hbd, negY] at hy
        linear_combination hy
      have hN : res N ≠ 0 := by
        have hX := ((nonsingular_iff' _ _).mp h₁').2.resolve_right (not_not.mpr hder)
        convert neg_ne_zero.mpr hX using 1
        simp [N, ← hx, ← hbd, map_a₁, map_a₂, map_a₄]
        ring
      have hDn : f D ≠ 0 := by
        intro hzero
        have hDz : D = 0 := hi (hzero.trans f.map_zero.symm)
        by_cases hac : a = c
        · subst c
          apply hV
          refine ⟨rfl, ?_⟩
          change f b = (W.map f).negY (f a) (f d)
          rw [map_negY, sub_eq_zero.mp hDz]
        · have hs : (b-d)*D = (a-c)*N := secant_identity W e₁ e₂
          rw [hDz, mul_zero, eq_comm, mul_eq_zero] at hs
          exact hN ((hs.resolve_left (sub_ne_zero.mpr hac)) ▸ (map_zero res))
      have hfD : f D = f b - V.negY (f a) (f d) := by simp [D, V, negY, map_a₁, map_a₃]
      have hfN : f N = (f a)^2 + f a*f c + (f c)^2 + V.a₂*(f a+f c) +
           V.a₄ - V.a₁*f d := by simp [N, V, map_a₁, map_a₂, map_a₄]
      dsimp [m]
      rw [slope_eq_of_nonvertical V h₁.1 h₂.1 (hfD ▸ hDn), ← hfD, ← hfN]
      exact large_ratio N D hN hD hDn
    · have hac : f a ≠ f c := by
        intro he
        have hb := (Y_eq_of_X_eq h₁.1 h₂.1 he).resolve_right (fun h => hV ⟨he, h⟩)
        exact hbd (congrArg res (hi hb))
      dsimp [m]
      rw [slope_of_X_ne hac, ← map_sub, ← map_sub]
      exact large_ratio (b-d) (a-c) (by simpa only [map_sub] using (sub_ne_zero.mpr hbd))
        (by simpa only [map_sub] using (sub_eq_zero.mpr hx)) (by simpa only [map_sub] using (sub_ne_zero.mpr hac))
  have hlarge := norm_addX_of_large_slope W a c m hm
  change reducePoint res W (Point.some (V.addX (f a) (f c) m) (V.addY (f a) (f c) (f b) m) _) = 0
  simp only [reducePoint, dif_neg (fun h : ‖V.addX (f a) (f c) m‖ ≤ 1 ∧ _ => (not_le_of_gt hlarge) h.1)]
  rfl


include hres in
/-- Reduction preserves the sum of two points with integral affine coordinates. -/
theorem reducePoint_add_of_integral_coordinates (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I)
    (h₁ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (h₂ : (W.map (algebraMap I K)).Nonsingular (algebraMap I K c) (algebraMap I K d)) :
    reducePoint res W (Point.some _ _ h₁ + Point.some _ _ h₂) =
      reducePoint res W (Point.some _ _ h₁) + reducePoint res W (Point.some _ _ h₂) := by
  by_cases h : res a = res c ∧ res b = (W.map res).negY (res c) (res d)
  · exact reducePoint_add_of_opposite_reduction res hres W a b c d h.1 h.2 h₁ h₂
  · exact reducePoint_add_of_finite_sum res hres W a b c d h h₁ h₂

omit [DecidableEq K] in
theorem norm_abscissa_lt_ordinate (W : Affine I) {x y : K}
    (h : (W.map (algebraMap I K)).Equation x y) (hintegral : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)) :
    ‖x‖ < ‖y‖ := by
  let f := algebraMap I K
  by_contra! hy
  have hx : 1 < ‖x‖ := lt_of_not_ge fun h => hintegral ⟨h, hy.trans h⟩
  have hx₂ : ‖x‖ ≤ ‖x‖^2 := by nlinarith [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx.le)]
  have hcoeff (a : I) : ‖f a‖ ≤ 1 := a.property
  have bound_add {a b : K} (ha : ‖a‖ ≤ ‖x‖^2) (hb : ‖b‖ ≤ ‖x‖^2) : ‖a+b‖ ≤ ‖x‖^2 :=
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  have bound_sub {a b : K} (ha : ‖a‖ ≤ ‖x‖^2) (hb : ‖b‖ ≤ ‖x‖^2) : ‖a-b‖ ≤ ‖x‖^2 := by
    rw [sub_eq_add_neg]
    exact bound_add ha (by simpa only [norm_neg] using hb)
  have hY₂ : ‖y^2‖ ≤ ‖x‖^2 := by rw [norm_pow]; gcongr
  have h₁ : ‖f W.a₁*x*y‖ ≤ ‖x‖^2 := by
    rw [norm_mul, norm_mul, pow_two]
    calc
      ‖f W.a₁‖ * ‖x‖ * ‖y‖ ≤ 1 * ‖x‖ * ‖x‖ := by
        gcongr
        exact hcoeff _
      _ = _ := by rw [one_mul]
  have h₂ : ‖f W.a₂*x^2‖ ≤ ‖x‖^2 := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hcoeff _)
  have h₃ : ‖f W.a₃*y‖ ≤ ‖x‖^2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoeff _)).trans (hy.trans hx₂)
  have h₄ : ‖f W.a₄*x‖ ≤ ‖x‖^2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoeff _)).trans hx₂
  have hyx : x^3 = y^2 + f W.a₁*x*y + f W.a₃*y - f W.a₂*x^2 - f W.a₄*x - f W.a₆ := by
    have he := (equation_iff' x y).mp h
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at he
    linear_combination -he
  have hbound : ‖x^3‖ ≤ ‖x‖^2 := hyx ▸
    bound_sub (bound_sub (bound_sub (bound_add (bound_add hY₂ h₁) h₃) h₂) h₄)
      ((hcoeff _).trans (hx.le.trans hx₂))
  rw [norm_pow] at hbound
  have hgt : ‖x‖^2 < ‖x‖^3 := by
    simpa using (pow_lt_pow_right₀ hx (show (2 : ℕ) < 3 by decide))
  exact hgt.not_ge hbound

include hres in
private theorem exists_infinity_coordinates_of_nonintegral (W : Affine I) {x y : K}
    (h : (W.map (algebraMap I K)).Nonsingular x y) (hi : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1)) :
    let f := algebraMap I K
    ∃ a b : I, res a = 0 ∧ res b = 0 ∧
      (W.map f).toProjective.Nonsingular ![f a, 1, f b] ∧
      Projective.Point.toAffine (W.map f).toProjective ![f a, 1, f b] = .some x y h := by
  intro f
  have hxy := norm_abscissa_lt_ordinate W h.1 hi
  have hy : 1 < ‖y‖ := lt_of_not_ge fun he => hi ⟨hxy.le.trans he, he⟩
  have hy₀ : y ≠ 0 := by
    intro hz
    exact (not_lt_of_ge (by simp [hz])) hy
  have ha : ‖x / y‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hy₀)]; exact hxy
  have hb : ‖(1 : K) / y‖ < 1 := by rw [norm_div, norm_one, div_lt_one (norm_pos_iff.mpr hy₀)]; exact hy
  let a : I := ⟨x/y, ha.le⟩
  let b : I := ⟨1/y, hb.le⟩
  have hzero (t : I) (ht : ‖f t‖ < 1) : res t = 0 := by
    by_contra hne
    exact ht.ne (norm_of_residue_ne_zero res hres t hne)
  have hscale : ![f a, 1, f b] = y⁻¹ • ![x, y, 1] := by
    rw [Projective.smul_fin3]
    funext i
    fin_cases i
    · change x / y = y⁻¹*x
      rw [div_eq_mul_inv, mul_comm]
    · change (1 : K) = y⁻¹*y
      exact (inv_mul_cancel₀ hy₀).symm
    · change (1 : K) / y = y⁻¹*1
      simp
  have hu : IsUnit y⁻¹ := (inv_ne_zero hy₀).isUnit
  have hp := (Projective.nonsingular_some x y).mpr h
  refine ⟨a, b, hzero a ha, hzero b hb, hscale ▸ ?_, ?_⟩
  · exact (Projective.nonsingular_smul _ hu).mpr hp
  · rw [hscale, Projective.Point.toAffine_smul _ hu, Projective.Point.toAffine_some hp]

include hres in
private theorem reducePoint_of_projective_unit_last (W : Affine I) [(W.map res).IsElliptic]
    (P : Fin 3 → I) (hz : res (P 2) ≠ 0)
    (hK : (W.map (algebraMap I K)).toProjective.Nonsingular ((algebraMap I K) ∘ P))
    (hR : (W.map res).toProjective.Nonsingular (res ∘ P)) :
    reducePoint res W (Projective.Point.toAffine (W.map (algebraMap I K)).toProjective ((algebraMap I K) ∘ P)) =
      Projective.Point.toAffine (W.map res).toProjective (res ∘ P) := by
  let f := algebraMap I K
  have hzK : f (P 2) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_of_residue_ne_zero res hres _ hz]; exact one_ne_zero)
  have hU : IsUnit (P 2) := IsLocalRing.notMem_maximalIdeal.mp (by
    rwa [← IsLocalRing.ker_eq_maximalIdeal res hres, RingHom.mem_ker])
  obtain ⟨u, hu⟩ := show IsUnit (P 2) from hU
  let a := P 0 * (↑(u⁻¹) : I)
  let b := P 1 * (↑(u⁻¹) : I)
  have mul_z (i : Fin 3) : (P i * (↑(u⁻¹) : I)) * P 2 = P i := by
    rw [← hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  rw [Projective.Point.toAffine_of_Z_ne_zero hK hzK, Projective.Point.toAffine_of_Z_ne_zero hR hz]
  exact reducePoint_of_integral_coordinates res W _ _ a b
    (mapped_division f (mul_z 0) hU) (mapped_division f (mul_z 1) hU)
    (mapped_division res (mul_z 0) hU) (mapped_division res (mul_z 1) hU)

include hres in
private theorem reducePoint_add_of_infinity_chart (W : Affine I) [(W.map res).IsElliptic]
    (a b c d : I) (hc : res c = 0) (hd : res d = 0)
    (hP : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b))
    (hQ : (W.map (algebraMap I K)).toProjective.Nonsingular ![algebraMap I K c, 1, algebraMap I K d]) :
    let f := algebraMap I K
    reducePoint res W (Point.some _ _ hP + Projective.Point.toAffine (W.map f).toProjective ![f c,1,f d]) =
      reducePoint res W (Point.some _ _ hP) := by
  classical
  intro f
  let V := (W.map f).toProjective
  let Vbar := (W.map res).toProjective
  let P : Fin 3 → I := ![a,b,1]
  let Q : Fin 3 → I := ![c,1,d]
  let S := W.toProjective.addXYZ P Q
  have hfP : f ∘ P = ![f a,f b,1] := by simp [P, Projective.comp_fin3]
  have hfQ : f ∘ Q = ![f c,1,f d] := by simp [Q, Projective.comp_fin3]
  have hrP : res ∘ P = ![res a,res b,1] := by simp [P, Projective.comp_fin3]
  have hrQ : res ∘ Q = ![0,1,0] := by simp [Q, Projective.comp_fin3, hc, hd]
  have hkP : V.Nonsingular (f ∘ P) := hfP ▸ (Projective.nonsingular_some _ _).mpr hP
  have hkQ : V.Nonsingular (f ∘ Q) := hfQ ▸ hQ
  have hbarP : Vbar.Nonsingular (res ∘ P) := by
    rw [hrP, Projective.nonsingular_some]
    apply equation_iff_nonsingular.mp
    exact ((W.map_equation (FaithfulSMul.algebraMap_injective I K) a b).mp hP.1).map res
  have hne : ¬ f ∘ P ≈ f ∘ Q := by
    intro he
    have h := Projective.Y_eq_of_equiv he
    rw [hfP, hfQ] at h
    change f b * f d = (1 : K)*1 at h
    have hi := FaithfulSMul.algebraMap_injective I K
    have hbd : b*d = 1 := hi (by simpa only [map_mul, map_one, mul_one] using h)
    have hh := congrArg res hbd
    simp [hd] at hh
  have hkS : V.add (f ∘ P) (f ∘ Q) = f ∘ S := by
    rw [Projective.add_of_not_equiv hne]
    exact Projective.map_addXYZ (W' := W.toProjective) f P Q
  have hrS : res ∘ S = (-1 : k) • (res ∘ P) := by
    rw [← Projective.map_addXYZ (W' := W.toProjective) res P Q, hrQ]
    rw [Projective.addXYZ_of_Z_eq_zero_right (W' := Vbar) Projective.equation_zero rfl]
    rw [hrP]
    change -((1 : k)^2 * 1) • ![res a,res b,1] = (-1 : k) • ![res a,res b,1]
    simp only [one_pow, mul_one]
  have hz : res (S 2) ≠ 0 := by
    have h := congrFun hrS 2
    rw [hrP] at h
    change res (S 2) = (-1 : k)*1 at h
    simp [h]
  have hkSn : V.Nonsingular (f ∘ S) := hkS ▸ Projective.nonsingular_add hkP hkQ
  have hu : IsUnit (-1 : k) := isUnit_one.neg
  have hrSn : Vbar.Nonsingular (res ∘ S) := hrS ▸ (Projective.nonsingular_smul _ hu).mpr hbarP
  change reducePoint res W (Point.some _ _ hP + Projective.Point.toAffine V ![f c,1,f d]) = _
  rw [← Projective.Point.toAffine_some ((Projective.nonsingular_some _ _).mpr hP), ← hfP, ← hfQ,
    ← Projective.Point.toAffine_add hkP hkQ, hkS,
    reducePoint_of_projective_unit_last res hres W S hz hkSn hrSn, hrS, Projective.Point.toAffine_smul _ hu,
    ← reducePoint_of_projective_unit_last res hres W P (by simp [P]) hkP hbarP]

omit [DecidableEq K] [DecidableEq k] in
private theorem exists_integral_coordinates_of_reduction_ne_zero (W : Affine I) [(W.map res).IsElliptic]
    (P : (W.map (algebraMap I K)).Point) (hP : reducePoint res W P ≠ 0) :
    ∃ a b : I, ∃ h : (W.map (algebraMap I K)).Nonsingular (algebraMap I K a) (algebraMap I K b),
      P = .some _ _ h := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
      by_cases hi : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
      · exact ⟨⟨x, hi.1⟩, ⟨y, hi.2⟩, h, rfl⟩
      · exact (hP (by simp [reducePoint, hi]; rfl)).elim

include hres in
private theorem reducePoint_add_of_nonzero_zero (W : Affine I) [(W.map res).IsElliptic]
    (P Q : (W.map (algebraMap I K)).Point) (hP : reducePoint res W P ≠ 0) (hQ : reducePoint res W Q = 0) :
    reducePoint res W (P + Q) = reducePoint res W P := by
  obtain ⟨a, b, h, rfl⟩ := exists_integral_coordinates_of_reduction_ne_zero res W P hP
  cases Q with
  | zero => rw [show Point.zero = (0 : (W.map (algebraMap I K)).Point) from rfl, add_zero]
  | some x y hxy =>
      have hi : ¬(‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1) := by
        intro hi
        simp [reducePoint, hi, Point.mk, Point.some_ne_zero] at hQ
      obtain ⟨c, d, hc, hd, hchart, hEq⟩ := exists_infinity_coordinates_of_nonintegral res hres W hxy hi
      rw [← hEq]
      exact reducePoint_add_of_infinity_chart res hres W a b c d hc hd h hchart

include hres in
/-- The reduction map for a nonsingular integral Weierstrass model
preserves addition on all points. -/
theorem reducePoint_add (W : Affine I) [(W.map res).IsElliptic]
    (P Q : (W.map (algebraMap I K)).Point) :
    reducePoint res W (P + Q) = reducePoint res W P + reducePoint res W Q := by
  let V := W.map (algebraMap I K)
  have hAffine (P Q : V.Point) (hP : reducePoint res W P ≠ 0) (hQ : reducePoint res W Q ≠ 0) :
      reducePoint res W (P + Q) = reducePoint res W P + reducePoint res W Q := by
    obtain ⟨a, b, h₁, rfl⟩ := exists_integral_coordinates_of_reduction_ne_zero res W P hP
    obtain ⟨c, d, h₂, rfl⟩ := exists_integral_coordinates_of_reduction_ne_zero res W Q hQ
    exact reducePoint_add_of_integral_coordinates res hres W a b c d h₁ h₂
  by_cases hP : reducePoint res W P = 0
  · by_cases hQ : reducePoint res W Q = 0
    · rw [hP, hQ, add_zero]
      by_cases hT : ∃ T : V.Point, reducePoint res W T ≠ 0
      · obtain ⟨T, hT⟩ := hT
        have hTP := reducePoint_add_of_nonzero_zero res hres W T P hT hP
        have hTPn : reducePoint res W (T + P) ≠ 0 := hTP.symm ▸ hT
        have hTPQ : reducePoint res W (T + (P + Q)) = reducePoint res W T := by
          rw [← add_assoc, reducePoint_add_of_nonzero_zero res hres W (T + P) Q hTPn hQ, hTP]
        by_contra hSum
        have hz := hAffine T (P + Q) hT hSum
        rw [hTPQ] at hz
        exact hSum (add_left_cancel (hz.symm.trans (add_zero _).symm))
      · by_contra hsum
        exact hT ⟨P + Q, hsum⟩
    · rw [add_comm P Q, hP, zero_add, reducePoint_add_of_nonzero_zero res hres W Q P hQ hP]
  · by_cases hQ : reducePoint res W Q = 0
    · rw [hQ, add_zero, reducePoint_add_of_nonzero_zero res hres W P Q hP hQ]
    · exact hAffine P Q hP hQ

/-- The additive reduction map for an integral model with elliptic special fibre. -/
noncomputable def reductionHom (W : Affine I) [(W.map res).IsElliptic] :
    (W.map (algebraMap I K)).Point →+ (W.map res).Point where
  toFun := reducePoint res W
  map_zero' := rfl
  map_add' := reducePoint_add res hres W

/-- A point reduction presented with another model of the same valuation
ring and the same curves preserves addition if it sends the integral
coordinates to their residues and every nonintegral point to infinity. -/
theorem add_of_coordinates (O : ValuationSubring K) (hO : Integers K = O)
    (r : O →+* k) (hr : Function.Surjective r)
    (W : Affine O) (V : Affine K) (B : Affine k) [B.IsElliptic]
    (hV : W.map (algebraMap O K) = V) (hB : W.map r = B)
    (reduce : V.Point → B.Point) (hzero : reduce 0 = 0)
    (hfinite : ∀ (a b : O) (h : V.Nonsingular (algebraMap O K a) (algebraMap O K b)),
      ∃ h' : B.Nonsingular (r a) (r b), reduce (.some _ _ h) = .some _ _ h')
    (hinfinity : ∀ (x y : K) (h : V.Nonsingular x y),
      ¬(x ∈ O ∧ y ∈ O) → reduce (.some _ _ h) = 0) (P Q : V.Point) :
    reduce (P + Q) = reduce P + reduce Q := by
  subst O V B
  have he : reduce = reducePoint r W := by
    funext T
    cases T with
    | zero => exact hzero
    | some x y h =>
      by_cases hi : ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1
      · let a : Integers K := ⟨x, hi.1⟩
        let b : Integers K := ⟨y, hi.2⟩
        obtain ⟨h', hh⟩ := hfinite a b h
        exact hh.trans (reducePoint_of_integral_coordinates r W h h' a b rfl rfl rfl rfl).symm
      · rw [hinfinity x y h hi]
        simp only [reducePoint, dif_neg hi]
        rfl
  rw [he]
  exact reducePoint_add r hr W P Q

end BSDValuedReductionPoints

#print axioms BSDValuedReductionPoints.reductionHom
#print axioms BSDValuedReductionPoints.add_of_coordinates
