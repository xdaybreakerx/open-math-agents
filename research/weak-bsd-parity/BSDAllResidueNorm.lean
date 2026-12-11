import BSDOddDescent

/-! Quadratic point norms over finite fields of arbitrary odd characteristic. -/
namespace BSDAllResidueNorm
open WeierstrassCurve Affine BSDQuadraticNorm BSDOddDescent
open scoped Classical

variable {F M : Type*} [Field F] [Field M] [Algebra F M]
variable [DecidableEq F] [DecidableEq M]

private def transport {U V : Affine M} (h : U = V) : U.Point ≃+ V.Point :=
  h ▸ AddEquiv.refl U.Point

private theorem transport_some {U V : Affine M} (h : U = V) (x y : M) (e : U.Nonsingular x y) :
    transport h (.some x y e) = .some x y (h ▸ e) := by subst V; rfl

private theorem two_elements {G : Type*} [Group G] [Fintype G] (h : Nat.card G = 2)
    (t : G) (ht : t ≠ 1) (g : G) : g = 1 ∨ g = t := by
  classical
  have he : ({1, t} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_eq_nat_card, h]; simp [Ne.symm ht]
  simpa using (show g ∈ ({1, t} : Finset G) by rw [he]; simp)

omit [DecidableEq F] in
theorem large_fixed [Finite F] [Finite M] (W : Affine F) [W.IsElliptic]
    (t : M ≃ₐ[F] M) (ht : t*t = 1) (hne : t ≠ 1)
    (hdeg : Module.finrank F M = 14) (h₂ : (2 : F) ≠ 0) :
    ∀ P : (W⁄M).Point, Point.map (W' := W) t.toAlgHom P = P →
      ∃ Q, Q + Point.map (W' := W) t.toAlgHom Q = P := by
  let B := IntermediateField.fixedField (Subgroup.zpowers t)
  let : Fintype M := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have hd : Module.finrank B M = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [sq, ht]) hne
  have hcard : Nat.card (M ≃ₐ[B] M) = 2 := (IsGalois.card_aut_eq_finrank B M).trans hd
  have hB : Module.finrank F B = 7 := by
    have h := Module.finrank_mul_finrank F B M
    rw [hd, hdeg] at h
    omega
  have hsize : 64 ≤ Nat.card B := by
    rw [Module.natCard_eq_pow_finrank (K := F), hB]
    exact le_trans (by decide : 64 ≤ (2 : ℕ)^7) (Nat.pow_le_pow_left Finite.one_lt_card 7)
  let u : M ≃ₐ[B] M := { t.toRingEquiv with
    commutes' := fun b => (IntermediateField.mem_fixedField_iff _ _).mp b.property
      t (Subgroup.mem_zpowers t) }
  have hu : u * u = 1 := by
    ext x
    exact congrArg (fun v : M ≃ₐ[F] M => v x) ht
  have hne' : u ≠ 1 := by
    intro h
    exact hne (AlgEquiv.ext fun x => congrArg (fun v : M ≃ₐ[B] M => v x) h)
  have hg := two_elements hcard u hne'
  have h₂B : (2 : B) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F B)).mpr h₂
  let V := W⁄B
  let : V.IsElliptic := inferInstanceAs (W.map (algebraMap F B)).IsElliptic
  have hn := BSDResidueFieldNorm.pointNorm_surjective_of_quadratic V u hu hne' hg hd hsize h₂B
  have hW : V⁄M = W⁄M := W.map_baseChange (Algebra.ofId B M)
  let e := transport hW
  let s := Point.map (W' := V) u.toAlgHom
  let a := Point.map (W' := W) t.toAlgHom
  have he (X : (V⁄M).Point) : a (e X) = e (s X) := by
    cases X with
    | zero => change a (e 0) = e (s 0); simp
    | some x y h =>
      change Point.map _ (transport hW (.some x y h)) = transport hW (Point.map _ _)
      rw [transport_some, Point.map_some, Point.map_some, transport_some]
      rfl
  intro P hp
  obtain ⟨X, rfl⟩ := e.surjective P
  have hs : s X = X := e.injective ((he X).symm.trans hp)
  let R : fixed s := ⟨X, (mem_fixed _ _).mpr hs⟩
  let j := basePointsEquivFixed V u hg
  obtain ⟨Q, hQ⟩ := hn (j.symm R)
  have hX : Q + s Q = X := congrArg Subtype.val
    (show norm s (conjugation_involutive V u hu) Q = R from j.symm.injective hQ)
  refine ⟨e Q, ?_⟩
  change e Q + a (e Q) = e X
  rw [he, ← map_add, hX]

variable {L : Type*} [Field L] [Algebra F L] [DecidableEq L]

/-- Extension by seven suffices even for the smallest odd residue field. -/
theorem pointNorm_surjective [Finite F] [Finite L] [IsGalois F L]
    (W : Affine F) [W.IsElliptic] (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1)
    (hσ₀ : σ ≠ 1) (hgen : ∀ τ : L ≃ₐ[F] L, τ = 1 ∨ τ = σ)
    (hdeg : Module.finrank F L = 2) (h₂ : (2 : F) ≠ 0) :
    Function.Surjective (pointNorm W σ hσ hgen) := by
  obtain ⟨p, hp⟩ := CharP.exists L
  let : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let K := FiniteField.Extension L p 7
  let : Algebra F K := Algebra.compHom K (algebraMap F L)
  let : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq' rfl
  have hodd : Module.finrank L K = 7 := FiniteField.finrank_extension L p 7
  have hk : Module.finrank F K = 14 := by
    rw [← Module.finrank_mul_finrank F L K, hdeg, hodd]
  obtain ⟨t, ht, hne, hact⟩ := lift_involution σ hσ hσ₀ hdeg hodd
  exact norm_of_seven W σ hσ hgen t hact hodd (large_fixed W t ht hne hk h₂)

end BSDAllResidueNorm
#print axioms BSDAllResidueNorm.pointNorm_surjective
