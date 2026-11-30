import BSDQuadraticNorm
import BSDEllipticAbsoluteConvergence

/-! The quadratic norm on elliptic curves over finite fields. -/

namespace BSDResidueFieldNorm

open WeierstrassCurve Affine BSDQuadraticNorm

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The quadratic twist in completed-square coordinates, valid in odd characteristic. -/
def residueTwist (W : Affine F) (d : F) : Affine F :=
  ⟨0, d*W.b₂/4, 0, d^2*W.b₄/2, d^3*W.b₆/4⟩

private theorem four_ne_zero {R : Type*} [Field R] (h₂ : (2 : R) ≠ 0) : (4 : R) ≠ 0 := by
  rw [show (4 : R) = 2^2 by norm_num]
  exact pow_ne_zero _ h₂

theorem residueTwist_elliptic (W : Affine F) [W.IsElliptic] {d : F} (hd : d ≠ 0) (h₂ : (2 : F) ≠ 0) :
    (residueTwist W d).IsElliptic := by
  have hΔ : (residueTwist W d).Δ = d^6 * W.Δ := by
    simp only [residueTwist, Δ, b₂, b₄, b₆, b₈]
    field_simp [h₂, four_ne_zero h₂]
    ring
  exact ⟨isUnit_iff_ne_zero.mpr (hΔ ▸ mul_ne_zero (pow_ne_zero _ hd) W.isUnit_Δ.ne_zero)⟩

private theorem completed_square_equation (W : Affine F) (x y : F) (h₂ : (2 : F) ≠ 0) :
    W.Equation x y ↔ (y + (W.a₁*x+W.a₃)/2)^2 = x^3 + (W.b₂/4)*x^2 + (W.b₄/2)*x + W.b₆/4 := by
  rw [equation_iff']
  have he : (y + (W.a₁*x+W.a₃)/2)^2 - (x^3 + (W.b₂/4)*x^2 + (W.b₄/2)*x + W.b₆/4) =
      y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) := by
    simp only [b₂, b₄, b₆]
    field_simp [h₂, four_ne_zero h₂]
    ring
  rw [← he]
  exact sub_eq_zero

omit [Algebra F L] in
private theorem map_residueTwist (W : Affine F) (d : F) (f : F →+* L) :
    (residueTwist W d).map f = residueTwist (W.map f) (f d) := by
  ext <;> simp [residueTwist, map_div₀, map_ofNat, map_b₂, map_b₄, map_b₆]

private theorem residueTwist_equation (W : Affine F) (d r x y : F)
    (h₂ : (2 : F) ≠ 0) (hd : d ≠ 0) (hr : r^2 = d) :
    (residueTwist W d).Equation (d*x) (d*r*(y + (W.a₁*x+W.a₃)/2)) ↔ W.Equation x y := by
  rw [equation_iff, completed_square_equation W x y h₂]
  have hLeft : (d*r*(y + (W.a₁*x+W.a₃)/2))^2 = d^3*(y + (W.a₁*x+W.a₃)/2)^2 := by
    rw [mul_pow, mul_pow, hr, ← pow_succ]
  have hRight : (d*x)^3 + (d*W.b₂/4)*(d*x)^2 + (d^2*W.b₄/2)*(d*x) + d^3*W.b₆/4 =
      d^3*(x^3 + (W.b₂/4)*x^2 + (W.b₄/2)*x + W.b₆/4) := by ring
  simp only [residueTwist, zero_mul, add_zero, hLeft, hRight]
  exact (mul_right_injective₀ (pow_ne_zero _ hd)).eq_iff

private noncomputable def twistPoint (W : Affine F) [W.IsElliptic] (d r : F)
    (h₂ : (2 : F) ≠ 0) (hd : d ≠ 0) (hr : r^2 = d) : W.Point → (residueTwist W d).Point
  | .zero => .zero
  | .some x y h => by
    let := residueTwist_elliptic W hd h₂
    exact Point.mk ((residueTwist_equation W d r x y h₂ hd hr).mpr h.1)

private theorem twistPoint_bijective (W : Affine F) [W.IsElliptic] (d r : F)
    (h₂ : (2 : F) ≠ 0) (hd : d ≠ 0) (hr : r^2 = d) : Function.Bijective (twistPoint W d r h₂ hd hr) := by
  have hr₀ : r ≠ 0 := fun h => hd (by simpa [h] using hr.symm)
  constructor
  · rintro (_ | ⟨x, y, h⟩) (_ | ⟨a, b, k⟩) he
    · rfl
    · cases he
    · cases he
    · simp only [twistPoint, Point.mk, Point.some.injEq] at he
      obtain rfl := mul_left_cancel₀ hd he.1
      obtain rfl := add_right_cancel (mul_left_cancel₀ (mul_ne_zero hd hr₀) he.2)
      rfl
  · rintro (_ | ⟨a, b, h⟩)
    · exact ⟨.zero, rfl⟩
    let x := a/d
    let y := b/(d*r) - (W.a₁*x+W.a₃)/2
    have hx : d*x = a := mul_div_cancel₀ a hd
    have hy : d*r*(y + (W.a₁*x+W.a₃)/2) = b := by
      dsimp only [y]
      rw [sub_add_cancel, mul_div_cancel₀ _ (mul_ne_zero hd hr₀)]
    have he : W.Equation x y := (residueTwist_equation W d r x y h₂ hd hr).mp (by
      rw [hx, hy]
      exact h.1)
    refine ⟨Point.mk he, ?_⟩
    simp only [Point.mk, twistPoint, Point.some.injEq]
    exact ⟨hx, hy⟩

private def pointEquivOfModelEq {W V : Affine F} (h : W = V) : W.Point ≃ V.Point :=
  h ▸ Equiv.refl W.Point

private theorem pointEquivOfModelEq_zero {W V : Affine F} (h : W = V) :
    pointEquivOfModelEq h Point.zero = Point.zero := by
  subst V
  rfl

private theorem pointEquivOfModelEq_some {W V : Affine F} (h : W = V) {a b : F} (e : W.Nonsingular a b) :
    pointEquivOfModelEq h (Point.some a b e) = Point.some a b (h ▸ e) := by
  subst V
  rfl

section Galois

open scoped Classical

variable [IsGalois F L] [DecidableEq F] [DecidableEq L]

omit [IsGalois F L] [DecidableEq F] [DecidableEq L] in
private theorem twist_affine_coordinates_fixed_iff (W : Affine F) (σ : L ≃ₐ[F] L)
    (d : F) (r : L) (hneg : σ r = -r) (h₂ : (2 : L) ≠ 0)
    (hd : d ≠ 0) (hr : r ≠ 0) (x y : L) :
    (σ (algebraMap F L d * x) = algebraMap F L d * x ∧
     σ (algebraMap F L d * r * (y + ((W⁄L).a₁*x+(W⁄L).a₃)/2)) =
       algebraMap F L d * r * (y + ((W⁄L).a₁*x+(W⁄L).a₃)/2)) ↔
    (σ x = x ∧ σ y = (W⁄L).negY x y) := by
  let f := algebraMap F L
  let c := f d*r
  have hdL : f d ≠ 0 := (map_ne_zero f).mpr hd
  have hc : c ≠ 0 := mul_ne_zero hdL hr
  have ha₁ : σ ((W⁄L).a₁) = (W⁄L).a₁ := σ.commutes W.a₁
  have ha₃ : σ ((W⁄L).a₃) = (W⁄L).a₃ := σ.commutes W.a₃
  have hfd : σ (f d) = f d := σ.commutes d
  have first : σ (f d*x) = f d*x ↔ σ x = x := by
    rw [map_mul, hfd]
    exact (mul_right_injective₀ hdL).eq_iff
  rw [first]
  refine and_congr_right (fun hx => ?_)
  have hmap : σ (c*(y+((W⁄L).a₁*x+(W⁄L).a₃)/2)) =
      c*(-σ y - ((W⁄L).a₁*x+(W⁄L).a₃)/2) := by
    simp only [c, map_mul, hfd, hneg, map_add, map_div₀, ha₁, ha₃, hx, map_ofNat]
    ring
  change σ (c*_) = c*_ ↔ _
  rw [hmap, (mul_right_injective₀ hc).eq_iff]
  constructor <;> intro he
  · simp only [negY]
    linear_combination (norm := (field_simp [h₂]; ring)) -he
  · simp only [negY] at he
    linear_combination (norm := (field_simp [h₂]; ring)) -he

private theorem mem_norm_ker_iff_neg {G : Type*} [AddCommGroup G] (s : G →+ G)
    (hs : Function.Involutive s) (P : G) : P ∈ (norm s hs).ker ↔ s P = -P := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have h' : P + s P = 0 := congrArg Subtype.val h
    exact eq_neg_of_add_eq_zero_right h'
  · intro h
    apply Subtype.ext
    change P + s P = 0
    simp only [h, add_neg_cancel]

/-- The kernel of the quadratic norm has the same point set as the twist
over the base field, after transporting geometric coordinates. -/
noncomputable def normKernelEquivTwist (W : Affine F) [W.IsElliptic]
    (σ : L ≃ₐ[F] L) (hσ : σ*σ = 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ)
    (d : F) (r : L) (h₂ : (2 : F) ≠ 0) (hd : d ≠ 0) (hr : r^2 = algebraMap F L d)
    (hneg : σ r = -r) :
    (norm (Point.map (W' := W) σ.toAlgHom) (conjugation_involutive W σ hσ)).ker ≃
      (residueTwist W d).Point := by
  let V := W⁄L
  let T := residueTwist W d
  let f := algebraMap F L
  let s := Point.map (W' := W) σ.toAlgHom
  let t := Point.map (W' := T) σ.toAlgHom
  let hinv := conjugation_involutive W σ hσ
  have hdL : f d ≠ 0 := (map_ne_zero f).mpr hd
  have h₂L : (2 : L) ≠ 0 := by
    have h : f (2 : F) ≠ 0 := (map_ne_zero f).mpr h₂
    simpa only [map_ofNat] using h
  have hr₀ : r ≠ 0 := fun h => hdL (by simpa [h] using hr.symm)
  let : V.IsElliptic := inferInstanceAs (W.map f).IsElliptic
  let : (residueTwist V (f d)).IsElliptic := residueTwist_elliptic V hdL h₂L
  have hm : T⁄L = residueTwist V (f d) := map_residueTwist W d f
  let e₀ := Equiv.ofBijective (twistPoint V (f d) r h₂L hdL hr)
    (twistPoint_bijective V (f d) r h₂L hdL hr)
  let e : V.Point ≃ (T⁄L).Point := e₀.trans (pointEquivOfModelEq hm.symm)
  have he (P : V.Point) : P ∈ (norm s hinv).ker ↔ e P ∈ fixed t := by
    rw [mem_norm_ker_iff_neg, mem_fixed]
    cases P with
    | zero =>
      have he₀ : e 0 = 0 := by
        exact pointEquivOfModelEq_zero hm.symm
      change s 0 = -0 ↔ t (e 0) = e 0
      simp only [he₀, map_zero, neg_zero]
    | some x y h =>
      have hx := twist_affine_coordinates_fixed_iff W σ d r hneg h₂L hd hr₀ x y
      have hN := equation_iff_nonsingular.mp ((residueTwist_equation V (f d) r x y h₂L hdL hr).mpr h.1)
      have hE : e (Point.some x y h) = Point.some (f d*x)
          (f d*r*(y+(V.a₁*x+V.a₃)/2)) (hm.symm ▸ hN) := by
        change pointEquivOfModelEq hm.symm (twistPoint V (f d) r h₂L hdL hr (Point.some x y h)) = _
        rw [twistPoint, Point.mk, pointEquivOfModelEq_some]
      rw [hE]
      change Point.map (W' := W) σ.toAlgHom (Point.some x y h) = -Point.some x y h ↔ _
      rw [Point.map_some, Point.neg_some, Point.some.injEq]
      change (σ x = x ∧ σ y = V.negY x y) ↔ Point.map _ (Point.some _ _ _) = _
      rw [Point.map_some, Point.some.injEq]
      exact hx.symm
  exact (e.subtypeEquiv he).trans (basePointsEquivFixed T σ hgen).symm.toEquiv

/-- The quadratic norm is onto for an odd-characteristic finite base
field with at least 64 elements. -/
theorem pointNorm_surjective_of_large_residue_field [Fintype F] [Fintype L] [FiniteDimensional F L]
    (W : Affine F) [W.IsElliptic] (σ : L ≃ₐ[F] L) (hσ : σ*σ = 1)
    (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ) (hdeg : Module.finrank F L = 2) (hsize : 64 ≤ Nat.card F)
    (d : F) (r : L) (h₂ : (2 : F) ≠ 0) (hd : d ≠ 0) (hr : r^2 = algebraMap F L d)
    (hneg : σ r = -r) : Function.Surjective (pointNorm W σ hσ hgen) := by
  let s := Point.map (W' := W) σ.toAlgHom
  let hi := conjugation_involutive W σ hσ
  let T := residueTwist W d
  let : T.IsElliptic := residueTwist_elliptic W hd h₂
  let : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap F L)).IsElliptic
  have hk : Nat.card (norm s hi).ker = Nat.card T.Point :=
    Nat.card_congr (normKernelEquivTwist W σ hσ hgen d r h₂ hd hr hneg)
  have hf : Nat.card (fixed s) = Nat.card W.Point :=
    Nat.card_congr (basePointsEquivFixed W σ hgen).symm.toEquiv
  have hL : Nat.card L = (Nat.card F)^2 := by
    rw [Nat.card_congr (Module.finBasisOfFinrankEq F L hdeg).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
  have hLc : (Nat.card L : ℤ) = (Nat.card F : ℤ)^2 := by exact_mod_cast hL
  open MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted in
  have hn : Function.Surjective (norm s hi) := by
    apply norm_surjective_of_hasse_bounds s hi (Nat.card F : ℤ) (by exact_mod_cast hsize)
    · rw [hf]
      exact hasse_bound W
    · rw [hk]
      exact hasse_bound T
    · rw [← hLc]
      exact hasse_bound (W⁄L)
  exact (basePointsEquivFixed W σ hgen).symm.surjective.comp hn

/-- The norm for a quadratic Galois extension of a finite field with at
least 64 elements, expressed using a generator of its Galois group. -/
theorem pointNorm_surjective_of_quadratic [Fintype F] [Fintype L] [FiniteDimensional F L]
    (W : Affine F) [W.IsElliptic] (σ : L ≃ₐ[F] L) (hσ : σ*σ = 1)
    (hσ₀ : σ ≠ 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ)
    (hdeg : Module.finrank F L = 2) (hsize : 64 ≤ Nat.card F) (h₂ : (2 : F) ≠ 0) :
    Function.Surjective (pointNorm W σ hσ hgen) := by
  obtain ⟨x, hx⟩ : ∃ x : L, σ x ≠ x := by
    by_contra! h
    exact hσ₀ (AlgEquiv.ext h)
  let r := x - σ x
  have hr₀ : r ≠ 0 := sub_ne_zero.mpr hx.symm
  have hsx : σ (σ x) = x := congrArg (fun τ : L ≃ₐ[F] L => τ x) hσ
  have hneg : σ r = -r := by
    simp only [r, map_sub, hsx, neg_sub]
  have hfixed (τ : L ≃ₐ[F] L) : τ (r^2) = r^2 := by
    rcases hgen τ with rfl | rfl
    · rfl
    · rw [map_pow, hneg, neg_sq]
  obtain ⟨d, hd⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (r^2)).mpr hfixed
  have hdn : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact pow_ne_zero 2 hr₀ hd.symm
  exact pointNorm_surjective_of_large_residue_field W σ hσ hgen hdeg hsize d r h₂ hdn hd.symm hneg

end Galois

end BSDResidueFieldNorm

#print axioms BSDResidueFieldNorm.residueTwist_elliptic
#print axioms BSDResidueFieldNorm.normKernelEquivTwist
#print axioms BSDResidueFieldNorm.pointNorm_surjective_of_large_residue_field
#print axioms BSDResidueFieldNorm.pointNorm_surjective_of_quadratic
