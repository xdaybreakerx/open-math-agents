import BSDLocalDyadicComparison
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! Local affine points can be approximated by points with algebraic coordinates. -/

namespace BSDLocalPointDensity

open WeierstrassCurve Polynomial Filter Set
open scoped Topology Classical

private def squareRhs {F : Type*} [Field F] (W : Affine F) (x : F) : F :=
  4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆

private theorem equation_iff_square {F : Type*} [Field F] [CharZero F]
    (W : Affine F) (x y : F) :
    W.Equation x y ↔ (2*y + W.a₁*x + W.a₃)^2 = squareRhs W x := by
  rw [W.equation_iff']
  simp only [squareRhs, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    linear_combination h / 4

variable {K M : Type*} [Field K] [CharZero K] [Field M] [Algebra K M]

private noncomputable def squarePolynomial (W : Affine K) : K[X] :=
  C 4 * X^3 + C W.b₂ * X^2 + C (2*W.b₄) * X + C W.b₆

private theorem squarePolynomial_ne_zero (W : Affine K) : squarePolynomial W ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : K[X] => p.coeff 3) h
  norm_num [squarePolynomial, coeff_C_mul_X_pow, coeff_C_mul_X] at hcoeff

omit [CharZero K] in
private theorem squarePolynomial_aeval (W : Affine K) (x : M) :
    (squarePolynomial W).aeval x = squareRhs (W⁄M) x := by
  simp [squarePolynomial, squareRhs, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆,
    map_ofNat]

omit [CharZero K] in
private theorem algebraic_y_of_x (W : Affine K) {x y : M} (hx : IsAlgebraic K x)
    (heq : Affine.Equation (W⁄M) x y) : IsAlgebraic K y := by
  let A := algebraicClosure K M
  let a : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  let V : Affine A := W⁄A
  let p : A[X] := X^2 + C (V.a₁*a + V.a₃) * X - C (a^3 + V.a₂*a^2 + V.a₄*a + V.a₆)
  have hp : p ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun p : A[X] => p.coeff 2) h
    change (X^2 + C (V.a₁*a + V.a₃) * X - C (a^3 + V.a₂*a^2 + V.a₄*a + V.a₆)).coeff 2 =
      (0 : A[X]).coeff 2 at hcoeff
    simp only [coeff_sub, coeff_add, coeff_X_pow_self, coeff_C_mul_X, coeff_C, coeff_zero,
      if_neg (show (2 : ℕ) ≠ 1 by decide), if_neg (show (2 : ℕ) ≠ 0 by decide),
      add_zero, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  apply IsAlgebraic.restrictScalars (S := A) K
  refine ⟨p, hp, ?_⟩
  have hv (t : K) : algebraMap A M (algebraMap K A t) = algebraMap K M t := rfl
  have ha : algebraMap A M a = x := rfl
  let V' : Affine M := W⁄M
  have he := (V'.equation_iff' x y).mp heq
  simp only [p, V, V', map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, ha,
    WeierstrassCurve.baseChange, WeierstrassCurve.map, hv] at he ⊢
  linear_combination he

section LocalSection

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]

/-- Where the derivative in the ordinate is nonzero, the affine equation
has a local section of its projection to the abscissa. -/
theorem local_ordinate_section (W : Affine F) {x y : F} (hxy : W.Equation x y)
    (hreg : 2*y + W.a₁*x + W.a₃ ≠ 0) :
    ∃ w : F → F, Tendsto w (𝓝 x) (𝓝 y) ∧ ∀ᶠ a in 𝓝 x, W.Equation a (w a) := by
  let z := 2*y + W.a₁*x + W.a₃
  have hsq : z^2 = squareRhs W x := (equation_iff_square W x y).mp hxy
  have hs : HasStrictDerivAt (fun t : F => t^2) (2*z) z := by
    simpa using hasStrictDerivAt_pow 2 z
  have hd : 2*z ≠ 0 := mul_ne_zero two_ne_zero hreg
  let inv := hs.localInverse (fun t : F => t^2) (2*z) z hd
  have hi : inv (z^2) = z := (hs.eventually_left_inverse hd).self_of_nhds
  have hright : ∀ᶠ t in 𝓝 (z^2), (inv t)^2 = t := hs.eventually_right_inverse hd
  have hInv : Tendsto inv (𝓝 (z^2)) (𝓝 z) := by
    have h := (hs.to_localInverse hd).hasDerivAt.continuousAt.tendsto
    change Tendsto inv (𝓝 (z^2)) (𝓝 (inv (z^2))) at h
    rwa [hi] at h
  have hDisc : Tendsto (squareRhs W) (𝓝 x) (𝓝 (z^2)) := by
    rw [hsq]
    exact (show ContinuousAt (squareRhs W) x by unfold squareRhs; fun_prop).tendsto
  let w (a : F) : F := (inv (squareRhs W a) - W.a₁*a - W.a₃)/2
  have hy : (z - W.a₁*x - W.a₃)/2 = y := by dsimp only [z]; ring
  refine ⟨w, ?_, ?_⟩
  · rw [← hy]
    exact (((hInv.comp hDisc).sub (tendsto_const_nhds.mul tendsto_id)).sub
      tendsto_const_nhds).div_const _
  · filter_upwards [hDisc.eventually hright] with a ha
    apply (equation_iff_square W _ _).mpr
    rw [show 2*w a + W.a₁*a + W.a₃ = inv (squareRhs W a) by dsimp only [w]; ring]
    exact ha

end LocalSection

/-- The abscissa of twice a point, away from the two-torsion. -/
def duplicationX {F : Type*} [Field F] (W : Affine F) (x : F) : F :=
  (x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈) / squareRhs W x

section LocalDoubling

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]

omit [CompleteSpace F] in
private theorem addX_self_eq_duplicationX (W : Affine F) {x y : F} (hxy : W.Equation x y)
    (hreg : 2*y + W.a₁*x + W.a₃ ≠ 0) (hy : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) = duplicationX W x := by
  let D := 2*y + W.a₁*x + W.a₃
  let N := 3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y
  have hD : D^2 = squareRhs W x := (equation_iff_square W x y).mp hxy
  have hN : N^2 + W.a₁*N*D - (W.a₂+2*x)*D^2 = x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈ := by
    have he := (W.equation_iff' x y).mp hxy
    dsimp [D, N, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -(W.a₁^2 + 4*W.a₂ + 8*x) * he
  have he : y - W.negY x y = D := by dsimp [D, Affine.negY]; ring
  rw [Affine.slope_of_Y_ne rfl hy, Affine.addX, he]
  change (N/D)^2 + W.a₁*(N/D) - W.a₂ - x - x = duplicationX W x
  unfold duplicationX
  rw [← hD]
  have hDne : D ≠ 0 := hreg
  field_simp [hDne]
  linear_combination hN

/-- Around a point where the duplication abscissa has nonzero derivative,
all nearby target abscissas give points that have a local half. -/
theorem nearby_abscissas_have_halves (W : Affine F) [W.IsElliptic] {x y d : F}
    (hxy : W.Nonsingular x y) (hreg : 2*y + W.a₁*x + W.a₃ ≠ 0)
    (hderiv : HasStrictDerivAt (duplicationX W) d x) (hd : d ≠ 0) :
    ∀ᶠ t in 𝓝 (duplicationX W x), ∀ v (htv : W.Nonsingular t v),
      ∃ P : W.Point, (2 : ℕ) • P = Affine.Point.some t v htv := by
  obtain ⟨w, hw, hEq⟩ := local_ordinate_section W hxy.1 hreg
  have hT : Tendsto (fun a => 2*w a + W.a₁*a + W.a₃) (𝓝 x) (𝓝 (2*y + W.a₁*x + W.a₃)) :=
    ((tendsto_const_nhds.mul hw).add (tendsto_const_nhds.mul tendsto_id)).add tendsto_const_nhds
  have hnz : ∀ᶠ a in 𝓝 x, 2*w a + W.a₁*a + W.a₃ ≠ 0 := by
    exact hT.eventually (isOpen_compl_singleton.mem_nhds hreg)
  let g := hderiv.localInverse (duplicationX W) d x hd
  have hg0 : g (duplicationX W x) = x := (hderiv.eventually_left_inverse hd).self_of_nhds
  have hg : Tendsto g (𝓝 (duplicationX W x)) (𝓝 x) := by
    have h := (hderiv.to_localInverse hd).hasDerivAt.continuousAt.tendsto
    change Tendsto g (𝓝 (duplicationX W x)) (𝓝 (g (duplicationX W x))) at h
    rwa [hg0] at h
  have hright : ∀ᶠ t in 𝓝 (duplicationX W x), duplicationX W (g t) = t :=
    hderiv.eventually_right_inverse hd
  filter_upwards [hright, hg.eventually hEq, hg.eventually hnz] with t ht hE hD v htv
  let a := g t
  let b := w a
  have hab : W.Nonsingular a b := W.equation_iff_nonsingular.mp hE
  have hby : b ≠ W.negY a b := by
    intro hy
    apply hD
    change 2*b + W.a₁*a + W.a₃ = 0
    unfold Affine.negY at hy
    linear_combination hy
  let Q : W.Point := .some a b hab
  have hsum : Q + Q = .some _ _ (Affine.nonsingular_add hab hab (fun h => hby h.2)) :=
    Affine.Point.add_self_of_Y_ne hby
  have hsumX : W.addX a a (W.slope a a b b) = t :=
    (addX_self_eq_duplicationX W hE hD hby).trans ht
  have hor : Q + Q = .some t v htv ∨ Q + Q = -.some t v htv := by
    rw [hsum]
    exact Affine.Point.X_eq_iff.mp hsumX
  rcases hor with h | h
  · exact ⟨Q, (two_nsmul Q).trans h⟩
  · exact ⟨-Q, by rw [smul_neg, two_nsmul, h, neg_neg]⟩

/-- Near the point at infinity there are affine points with regular ordinate,
and their abscissas can avoid any prescribed finite set. -/
theorem exists_regular_affine_outside_finite (W : Affine F) [W.IsElliptic]
    {s : Set F} (hs : s.Finite) : ∃ x y : F,
      W.Nonsingular x y ∧ 2*y + W.a₁*x + W.a₃ ≠ 0 ∧ x ∉ s := by
  let ratio (t : F) := 1 + (W.b₂/4)*t^2 + (W.b₄/2)*t^4 + (W.b₆/4)*t^6
  have hratio : Tendsto ratio (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt ratio 0 := by unfold ratio; fun_prop
    simpa [ratio] using hc.tendsto
  have hsqu : HasStrictDerivAt (fun t : F => t^2) 2 1 := by
    simpa using hasStrictDerivAt_pow 2 (1 : F)
  let g := hsqu.localInverse (fun t : F => t^2) (2 : F) 1 (by norm_num)
  have hsquare : ∀ᶠ a in 𝓝 (1 : F), (g a)^2 = a := by
    simpa using hsqu.eventually_right_inverse (by norm_num : (2 : F) ≠ 0)
  have hratio_ne : ∀ᶠ t in 𝓝 (0 : F), ratio t ≠ 0 :=
    hratio.eventually (isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : F) ≠ 0))
  have havoid : ∀ᶠ t in 𝓝 (0 : F), ∀ a ∈ s, 1 - a*t^2 ≠ 0 := by
    refine hs.eventually_all.mpr fun a _ => ?_
    have ht : Tendsto (fun t : F => 1 - a*t^2) (𝓝 0) (𝓝 1) := by
      have hc : ContinuousAt (fun t : F => 1 - a*t^2) 0 := by fun_prop
      simpa using hc.tendsto
    exact ht.eventually (isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : F) ≠ 0))
  have hevent : ∀ᶠ t in 𝓝[≠] (0 : F), t ≠ 0 ∧ (g (ratio t))^2 = ratio t ∧
      ratio t ≠ 0 ∧ ∀ a ∈ s, 1 - a*t^2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, (hratio.eventually hsquare).filter_mono nhdsWithin_le_nhds,
      hratio_ne.filter_mono nhdsWithin_le_nhds, havoid.filter_mono nhdsWithin_le_nhds]
    exact fun t hn hsq hratio0 ha => ⟨hn, hsq, hratio0, ha⟩
  obtain ⟨t, ht, hsq, hratio0, htavoid⟩ := hevent.exists
  let x := (t^2)⁻¹
  let z := 2 * g (ratio t) / t^3
  let y := (z - W.a₁*x - W.a₃)/2
  have hgz : g (ratio t) ≠ 0 := fun h => hratio0 (by simpa [h] using hsq.symm)
  have hz : z ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hgz) (pow_ne_zero _ ht)
  have hzEq : 2*y + W.a₁*x + W.a₃ = z := by dsimp only [y]; ring
  have hX : z^2 = squareRhs W x := by
    calc
      z^2 = 4 * (g (ratio t))^2 / t^6 := by dsimp only [z]; field_simp [ht]; ring
      _ = 4 * ratio t / t^6 := by rw [hsq]
      _ = _ := by dsimp only [ratio, x, squareRhs]; field_simp [ht]; ring
  have hXY : W.Equation x y := (equation_iff_square W x y).mpr (hzEq ▸ hX)
  refine ⟨x, y, W.equation_iff_nonsingular.mp hXY, hzEq ▸ hz, fun h => ?_⟩
  have hn := htavoid x h
  change 1 - (t^2)⁻¹*t^2 ≠ 0 at hn
  rw [inv_mul_cancel₀ (pow_ne_zero 2 ht), sub_self] at hn
  exact hn rfl

private noncomputable def numeratorPolynomial (W : Affine F) : F[X] :=
  X^4 - C W.b₄*X^2 - C (2*W.b₆)*X - C W.b₈

private noncomputable def derivativeNumerator (W : Affine F) : F[X] :=
  C 4*X^6 + C (2*W.b₂)*X^5 + C (10*W.b₄)*X^4 + C (20*W.b₆)*X^3 +
    C (2*W.b₂*W.b₆ - 2*W.b₄^2 + 12*W.b₈)*X^2 +
    C (2*W.b₂*W.b₈ - 2*W.b₄*W.b₆)*X + C (2*W.b₄*W.b₈ - 2*W.b₆^2)

omit [CompleteSpace F] in
private theorem derivativeNumerator_ne_zero (W : Affine F) : derivativeNumerator W ≠ 0 := by
  intro h
  have h6 := congrArg (fun p : F[X] => p.coeff 6) h
  simp only [derivativeNumerator, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    coeff_zero] at h6
  norm_num at h6

omit [CompleteSpace F] in
private theorem numerator_sub_denominator_ne_zero (W : Affine F) (t : F) :
    numeratorPolynomial W - C t * squarePolynomial W ≠ 0 := by
  have hn : (numeratorPolynomial W).coeff 4 = 1 := by
    simp only [numeratorPolynomial, coeff_sub, coeff_X_pow_self, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C]
    norm_num
  have hd : (squarePolynomial W).coeff 4 = 0 := by
    simp only [squarePolynomial, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  intro h
  have h4 := congrArg (fun p : F[X] => p.coeff 4) h
  rw [coeff_sub, coeff_C_mul, hn, hd, mul_zero, sub_zero, coeff_zero] at h4
  exact one_ne_zero h4

omit [CompleteSpace F] [CharZero F] in
private theorem strictDerivative_duplicationX (W : Affine F) {x : F} (hx : squareRhs W x ≠ 0) :
    HasStrictDerivAt (duplicationX W) ((derivativeNumerator W).eval x / (squareRhs W x)^2) x := by
  let N := numeratorPolynomial W
  let D := squarePolynomial W
  have hD (t : F) : D.eval t = squareRhs W t := by simp [D, squarePolynomial, squareRhs]
  have hN (t : F) : N.eval t = t^4-W.b₄*t^2-2*W.b₆*t-W.b₈ := by
    simp [N, numeratorPolynomial]
  have hq := (N.hasStrictDerivAt x).fun_div (D.hasStrictDerivAt x) (by rwa [hD])
  have he : (fun t => N.eval t / D.eval t) = duplicationX W := by
    funext t
    rw [hD, hN]
    rfl
  rw [he] at hq
  have hdN : N.derivative.eval x = 4*x^3-2*W.b₄*x-2*W.b₆ := by
    simp [N, numeratorPolynomial]
    ring
  have hdD : D.derivative.eval x = 12*x^2+2*W.b₂*x+2*W.b₄ := by
    simp [D, squarePolynomial]
    ring
  have hp : N.derivative.eval x * D.eval x - N.eval x * D.derivative.eval x =
      (derivativeNumerator W).eval x := by
    rw [hdN, hdD, hD, hN]
    simp [derivativeNumerator, squareRhs]
    ring
  rw [hp, hD] at hq
  exact hq

/-- The abscissa of a regular doubled point may be chosen outside any finite
set, including the exceptional abscissas for affine translation. -/
theorem exists_regular_double_outside_finite (W : Affine F) [W.IsElliptic]
    {s : Set F} (hs : s.Finite) : ∃ x y d : F, W.Nonsingular x y ∧
      2*y + W.a₁*x + W.a₃ ≠ 0 ∧ HasStrictDerivAt (duplicationX W) d x ∧
      d ≠ 0 ∧ duplicationX W x ∉ s := by
  let B := {x : F | (derivativeNumerator W).IsRoot x}
  let A (t : F) := {x : F | (numeratorPolynomial W - C t * squarePolynomial W).IsRoot x}
  have hB : B.Finite := finite_setOfPred_isRoot (derivativeNumerator_ne_zero W)
  have hA : (⋃ t ∈ s, A t).Finite := hs.biUnion fun t _ =>
    finite_setOfPred_isRoot (numerator_sub_denominator_ne_zero W t)
  obtain ⟨x, y, hxy, hreg, hnot⟩ := exists_regular_affine_outside_finite W (hB.union hA)
  have hx : squareRhs W x ≠ 0 := by
    rw [← (equation_iff_square W x y).mp hxy.1]
    exact pow_ne_zero _ hreg
  refine ⟨x, y, _, hxy, hreg, strictDerivative_duplicationX W hx,
    div_ne_zero (fun h => hnot (Or.inl h)) (pow_ne_zero _ hx), fun ht => ?_⟩
  apply hnot
  right
  refine mem_iUnion.mpr ⟨duplicationX W x, mem_iUnion.mpr ⟨ht, ?_⟩⟩
  change (numeratorPolynomial W - C (duplicationX W x) * squarePolynomial W).IsRoot x
  rw [Polynomial.IsRoot.def]
  simp [numeratorPolynomial, squarePolynomial]
  change x^4-W.b₄*x^2-2*W.b₆*x-W.b₈ - duplicationX W x * squareRhs W x = 0
  rw [duplicationX, div_mul_cancel₀ _ hx, sub_self]

end LocalDoubling

section Topology

variable {K M : Type*} [Field K] [CharZero K] [NontriviallyNormedField M]
  [CompleteSpace M] [Algebra K M]

/-- Near any affine point over a complete field with dense base field, there
is a nonsingular point whose coordinates are algebraic over the base field. -/
theorem exists_algebraic_coordinates_in_open (W : Affine K) [W.IsElliptic]
    (hdense : DenseRange (algebraMap K M)) {x y : M} (hxy : Affine.Nonsingular (W⁄M) x y)
    {U : Set (M × M)} (hopen : IsOpen U) (hU : (x,y) ∈ U) :
    ∃ a b : M, (a,b) ∈ U ∧ Affine.Nonsingular (W⁄M) a b ∧
      IsAlgebraic K a ∧ IsAlgebraic K b := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let V : Affine M := W⁄M
  have : V.IsElliptic := inferInstanceAs ((W.map (algebraMap K M)).IsElliptic)
  let z := 2*y + V.a₁*x + V.a₃
  have hsq : z^2 = squareRhs V x := (equation_iff_square V x y).mp hxy.1
  by_cases hz : z = 0
  · have hxalg : IsAlgebraic K x := by
      refine ⟨squarePolynomial W, squarePolynomial_ne_zero W, ?_⟩
      rw [squarePolynomial_aeval, ← hsq, hz]
      norm_num
    exact ⟨x, y, hU, hxy, hxalg, algebraic_y_of_x W hxalg hxy.1⟩
  · obtain ⟨w, hw, hEq⟩ := local_ordinate_section V hxy.1 hz
    have hNear : ∀ᶠ a in 𝓝 x, (a, w a) ∈ U :=
      (tendsto_id.prodMk_nhds hw).eventually (hopen.mem_nhds hU)
    obtain ⟨a, haU, haEq⟩ := hdense.mem_nhds (hNear.and hEq)
    let b := w (algebraMap K M a)
    have ha := isAlgebraic_algebraMap (R := K) (A := M) a
    exact ⟨algebraMap K M a, b, haU, V.equation_iff_nonsingular.mp haEq, ha,
      algebraic_y_of_x W ha haEq⟩

end Topology

section Cover

open BSDLocalDyadicComparison

universe u

variable {K M : Type u} [Field K] [NumberField K] [NontriviallyNormedField M] [CompleteSpace M]

private def abscissaOrZero (V : Affine M) : V.Point → M
  | .zero => 0
  | .some x _ _ => x

private def subtractX (V : Affine M) (x y : M) (a b : M) : M :=
  V.addX x a ((y - V.negY a b)/(x-a))

omit [CompleteSpace M] in
private theorem subtract_some (V : Affine M) {x y a b : M}
    (hP : V.Nonsingular x y) (hQ : V.Nonsingular a b) (hne : x ≠ a) :
    ∃ (v : M) (hv : V.Nonsingular (subtractX V x y a b) v),
      Affine.Point.some x y hP - Affine.Point.some a b hQ =
        Affine.Point.some (subtractX V x y a b) v hv := by
  have hn : ¬(x = a ∧ y = V.negY a (V.negY a b)) := fun h => hne h.1
  let hQneg := (V.nonsingular_neg a b).mpr hQ
  have hns := Affine.nonsingular_add hP hQneg hn
  have hx : V.addX x a (V.slope x a y (V.negY a b)) = subtractX V x y a b := by
    rw [Affine.slope_of_X_ne hne]
    rfl
  refine ⟨_, hx ▸ hns, ?_⟩
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_some hn]
  simp only [Affine.Point.some.injEq]
  exact ⟨hx, trivial⟩

/-- For a dense subfield of a complete local field, algebraic-coordinate
points represent all cosets modulo doubling. Only ordinary affine charts are
needed: each coset is translated to a regular doubled point. -/
theorem localPointsCoverModTwo_of_dense (f : K →+* M) (W : Affine K)
    [W.IsElliptic] (hdense : DenseRange f) : localPointsCoverModTwo f W := by
  let : Algebra K M := f.toAlgebra
  let : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let V : Affine M := W⁄M
  have : V.IsElliptic := inferInstanceAs ((W.map (algebraMap K M)).IsElliptic)
  apply (localPointsCoverModTwo_iff f W).mpr
  rintro (_ | ⟨x, y, hP⟩)
  · refine ⟨0,0,trivial,?_⟩
    change (0 : V.Point) + (2 : ℕ) • 0 = 0
    simp
  · let P : V.Point := .some x y hP
    let F : Set M := {x, abscissaOrZero V ((2 : ℕ) • P)}
    have hF : F.Finite := (finite_singleton _).insert _
    obtain ⟨a, b, d, hab, hreg, hd, hd0, havoid⟩ := exists_regular_double_outside_finite V hF
    let Q : V.Point := .some a b hab
    have hby : b ≠ V.negY a b := by
      intro hn
      apply hreg
      unfold Affine.negY at hn
      linear_combination hn
    let t := V.addX a a (V.slope a a b b)
    let v := V.addY a a b (V.slope a a b b)
    have hT : V.Nonsingular t v := Affine.nonsingular_add hab hab (fun h => hby h.2)
    let T : V.Point := .some t v hT
    have hdouble : (2 : ℕ) • Q = T := (two_nsmul Q).trans (Affine.Point.add_self_of_Y_ne hby)
    have ht : t = duplicationX V a := addX_self_eq_duplicationX V hab.1 hreg hby
    have ht1 : x ≠ t := by
      intro hn
      apply havoid
      rw [← ht, ← hn]
      exact mem_insert _ _
    have ht2 : t ≠ abscissaOrZero V ((2 : ℕ) • P) := by
      intro hn
      apply havoid
      rw [← ht, hn]
      exact mem_insert_of_mem _ (mem_singleton _)
    obtain ⟨b₀, hA, hAeq⟩ := subtract_some V hP hT ht1
    let a₀ := subtractX V x y t v
    let A₀ : V.Point := .some a₀ b₀ hA
    have hAeq' : P - T = A₀ := hAeq
    have hxt : x ≠ a₀ := by
      intro hn
      have hor : A₀ = P ∨ A₀ = -P := Affine.Point.X_eq_iff.mp hn.symm
      have hT_eq : T = P - A₀ := by rw [← hAeq', sub_sub_cancel]
      rcases hor with hor | hor
      · have hz : T = 0 := by rw [hT_eq, hor, sub_self]
        change Affine.Point.some t v hT = Affine.Point.zero at hz
        cases hz
      · have he : T = (2 : ℕ) • P := by rw [hT_eq, hor, sub_neg_eq_add, two_nsmul]
        exact ht2 (congrArg (abscissaOrZero V) he)
    obtain ⟨v₀, hv₀, hPv₀⟩ := subtract_some V hP hA hxt
    have hPsub : P - A₀ = T := by rw [← hAeq', sub_sub_cancel]
    have hcenter : subtractX V x y a₀ b₀ = t :=
      (Affine.Point.some.inj (hPv₀.symm.trans hPsub)).1
    have hcont : ContinuousAt (fun q : M×M => subtractX V x y q.1 q.2) (a₀,b₀) := by
      have hn : x-a₀ ≠ 0 := sub_ne_zero.mpr hxt
      unfold subtractX Affine.addX Affine.negY
      fun_prop (disch := exact hn)
    have hNear : Tendsto (fun q : M×M => subtractX V x y q.1 q.2) (𝓝 (a₀,b₀)) (𝓝 t) := by
      rw [← hcenter]
      exact hcont.tendsto
    have hHalf := nearby_abscissas_have_halves V hab hreg hd hd0
    rw [← ht] at hHalf
    have hDiff : ∀ᶠ q : M×M in 𝓝 (a₀,b₀), x ≠ q.1 :=
      continuous_fst.continuousAt.tendsto.eventually (isOpen_compl_singleton.mem_nhds hxt.symm) |>.mono
        (fun _ h => Ne.symm h)
    obtain ⟨U, hU, hUopen, hUpt⟩ := mem_nhds_iff.mp (hDiff.and (hNear.eventually hHalf))
    obtain ⟨c, e, hceU, hce, hc, he⟩ :=
      exists_algebraic_coordinates_in_open W hdense hA hUopen hUpt
    obtain ⟨hnc, hcHalf⟩ := hU hceU
    obtain ⟨z, hz, hPce⟩ := subtract_some V hP hce hnc
    obtain ⟨R, hR⟩ := hcHalf z hz
    refine ⟨.some c e hce, R, ⟨hc,he⟩, ?_⟩
    rw [hR, ← hPce]
    abel

end Cover

section RationalPlaces

open NumberField IsDedekindDomain BSDLocalDyadicComparison BSDClassicalSelmerComparison
open BSDDyadicSelmerLimit

variable {K L M : Type u} [Field K] [NumberField K] [Field L] [Field M] [Algebra K L] [Algebra K M]

private def coordinateCover (K M : Type u) [Field K] [Field M] [Algebra K M]
    (W : Affine K) : Prop := ∀ P : Affine.Point (W⁄M),
  ∃ A B : Affine.Point (W⁄M), algebraicCoordinates W A ∧ A + 2 • B = P

private theorem localPointsCoverModTwo_iff_coordinateCover (W : Affine K) :
    localPointsCoverModTwo (algebraMap K M) W ↔ coordinateCover K M W := by
  have h := localPointsCoverModTwo_iff (algebraMap K M) W
  change _ ↔ @coordinateCover K M _ _ (algebraMap K M).toAlgebra W at h
  rw [toAlgebra_algebraMap] at h
  exact h

private theorem localPointsCoverModTwo_of_algEquiv (W : Affine K) (e : L ≃ₐ[K] M)
    (h : localPointsCoverModTwo (algebraMap K M) W) : localPointsCoverModTwo (algebraMap K L) W := by
  have h' := (localPointsCoverModTwo_iff_coordinateCover (M := M) W).mp h
  apply (localPointsCoverModTwo_iff_coordinateCover (M := L) W).mpr
  intro P
  let m := Affine.Point.map (W' := W) e.toAlgHom
  let r := Affine.Point.map (W' := W) e.symm.toAlgHom
  have hback : r (m P) = P := by
    dsimp only [m, r]
    have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K L := by
      ext x
      exact e.symm_apply_apply x
    rw [Affine.Point.map_map, he]
    cases P <;> rfl
  obtain ⟨A, B, hA, hAB⟩ := h' (m P)
  have hcoord : algebraicCoordinates W (r A) := by
    cases A with
    | zero => trivial
    | some a b hab =>
      change IsAlgebraic K a ∧ IsAlgebraic K b at hA
      exact ⟨hA.1.algHom e.symm.toAlgHom, hA.2.algHom e.symm.toAlgHom⟩
  exact ⟨r A, r B, hcoord, by rw [← map_nsmul, ← map_add, hAB, hback]⟩

/-- Approximation modulo doubling holds at every real and finite completion
of the rational field. -/
theorem rat_pointsCoverModTwo_at_places (W : Affine ℚ) [W.IsElliptic] :
    pointsCoverModTwo_at_places W := by
  constructor
  · intro v
    let : NontriviallyNormedField v.Completion :=
      { toNormedField := inferInstance
        non_trivial := ⟨((2 : ℚ) : v.Completion), by
          rw [InfinitePlace.Completion.Rat.norm_infinitePlace_completion]
          norm_num⟩ }
    refine localPointsCoverModTwo_of_dense (algebraMap ℚ v.Completion) W
      ((InfinitePlace.Completion.denseRange_coe v).mono ?_)
    rintro _ ⟨a, rfl⟩
    refine ⟨WithAbs.equiv v.1 a, ?_⟩
    exact (eq_ratCast (algebraMap ℚ v.Completion) _).trans
      (InfinitePlace.Completion.WithAbs.ratCast_equiv v a)
  · intro v
    let : Fact (Nat.Prime ↑(Rat.HeightOneSpectrum.primesEquiv v)) :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
    let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
    exact localPointsCoverModTwo_of_algEquiv W e.toAlgEquiv
      (localPointsCoverModTwo_of_dense _ W (Padic.denseRange_ratCast _))

/-- Over `ℚ` the primary Selmer cocycles have the classical local conditions. -/
theorem rat_mem_primaryCocycles_iff_classical (W : Affine ℚ) [W.IsElliptic]
    (d : Field.absoluteGaloisGroup ℚ → W.galoisRepresentation) :
    d ∈ primaryCocycles W ↔ classicalPrimaryCondition W d :=
  mem_primaryCocycles_iff_classical_modTwo W (rat_pointsCoverModTwo_at_places W) d

/-- The registered two-primary Sha layers over `ℚ` are the classical layers. -/
theorem rat_mem_sha_iff_classical (W : Affine ℚ) [W.IsElliptic]
    (η : continuousCohomology 1 W.galoisRepresentation) (n : ℕ) (hη : (2^n : ℕ) • η = 0) :
    η ∈ W.tateShafarevich ↔ classicalShaCondition W η :=
  mem_registeredSha_iff_classical_modTwo W (rat_pointsCoverModTwo_at_places W) η n hη

/-- The additive group of primary cocycles with the classical local conditions. -/
noncomputable def classicalPrimaryCocycles (W : Affine ℚ) [W.IsElliptic] :
    AddSubgroup (Field.absoluteGaloisGroup ℚ → W.galoisRepresentation) :=
  (primaryCocycles W).copy {d | classicalPrimaryCondition W d} (by
    ext d
    exact (rat_mem_primaryCocycles_iff_classical W d).symm)

private noncomputable def primaryCocycleEquivClassical (W : Affine ℚ) [W.IsElliptic] :
    PrimaryCocycle W ≃+ classicalPrimaryCocycles W where
  toFun d := ⟨d.val, (rat_mem_primaryCocycles_iff_classical W d.val).mp d.property⟩
  invFun d := ⟨d.val, (rat_mem_primaryCocycles_iff_classical W d.val).mpr d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def classicalPrimaryCoboundary (W : Affine ℚ) [W.IsElliptic] :
    primaryPoints W →+ classicalPrimaryCocycles W :=
  (primaryCocycleEquivClassical W).toAddMonoidHom.comp (primaryCoboundary W)

/-- The classical `2^∞` Selmer group, in continuous cocycle form. -/
abbrev ClassicalPrimaryGroup (W : Affine ℚ) [W.IsElliptic] :=
  classicalPrimaryCocycles W ⧸ (classicalPrimaryCoboundary W).range

/-- The finite-level limit is isomorphic to the classical primary Selmer group. -/
noncomputable def primarySelmerEquivClassical (W : Affine ℚ) [W.IsElliptic] :
    PrimaryGroup W ≃+ ClassicalPrimaryGroup W :=
  QuotientAddGroup.congr _ _ (primaryCocycleEquivClassical W)
    (AddMonoidHom.range_comp _ _).symm

end RationalPlaces

end BSDLocalPointDensity

#print axioms BSDLocalPointDensity.exists_algebraic_coordinates_in_open
#print axioms BSDLocalPointDensity.nearby_abscissas_have_halves
#print axioms BSDLocalPointDensity.exists_regular_affine_outside_finite
#print axioms BSDLocalPointDensity.exists_regular_double_outside_finite
#print axioms BSDLocalPointDensity.localPointsCoverModTwo_of_dense
#print axioms BSDLocalPointDensity.rat_mem_primaryCocycles_iff_classical
#print axioms BSDLocalPointDensity.rat_mem_sha_iff_classical
#print axioms BSDLocalPointDensity.primarySelmerEquivClassical
