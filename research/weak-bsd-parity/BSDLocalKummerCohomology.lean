import BSDTwoKummer
import BSDLocalKummerNorm
import BSDMetabolicParity

/-! The two local Kummer images as subgroups of one cohomology group. -/

namespace BSDLocalKummerCohomology

open CategoryTheory TopRep WeierstrassCurve BSDTwoKummer
open BSDQuadraticTwist BSDLocalKummerNorm
open scoped Classical

variable {K : Type*} [Field K]

local notation "G" => Field.absoluteGaloisGroup K
local notation "Ω" => AlgebraicClosure K

private noncomputable abbrev transportCocycles {W V : Affine K}
    (e : W.galoisRepresentation ≃+ V.galoisRepresentation)
    (he : ∀ (g : G) (P : W.galoisRepresentation), (2 : ℕ) • P = 0 →
      V.galoisRepresentation.ρ g (e P) = e (W.galoisRepresentation.ρ g P)) :
    cocycles W →+ cocycles V :=
  mapCocycles W (ContinuousMonoidHom.id G) e.toAddMonoidHom he

private noncomputable abbrev transportH1 {W V : Affine K}
    (e : W.galoisRepresentation ≃+ V.galoisRepresentation)
    (he : ∀ (g : G) (P : W.galoisRepresentation), (2 : ℕ) • P = 0 →
      V.galoisRepresentation.ρ g (e P) = e (W.galoisRepresentation.ρ g P)) : H1 W →+ H1 V :=
  mapH1 W (ContinuousMonoidHom.id G) e.toAddMonoidHom he

variable [CharZero K]

private noncomputable def twistPointEquiv (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) :
    W.galoisRepresentation ≃+ (twist W d).galoisRepresentation :=
  pointEquivTwist W hr hs

private theorem twistPointEquiv_symm_equivariant (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (g : G)
    (P : (twist W d).galoisRepresentation) (hP : (2 : ℕ) • P = 0) :
    W.galoisRepresentation.ρ g ((twistPointEquiv W hr hs).symm P) =
      (twistPointEquiv W hr hs).symm ((twist W d).galoisRepresentation.ρ g P) := by
  let e := twistPointEquiv W hr hs
  have hQ : (2 : ℕ) • e.symm P = 0 := by rw [← map_nsmul, hP, map_zero]
  have h := pointEquivTwist_two_torsion_action W hr hs g (e.symm P) hQ
  change (twist W d).galoisRepresentation.ρ g (e (e.symm P)) =
    e (W.galoisRepresentation.ρ g (e.symm P)) at h
  rw [e.apply_symm_apply] at h
  exact (e.symm_apply_eq.mpr h).symm

/-- Transport the twist's two-torsion cohomology classes to the original curve. -/
noncomputable def twistComparison (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) : H1 (twist W d) →+ H1 W :=
  transportH1 (twistPointEquiv W hr hs).symm (twistPointEquiv_symm_equivariant W hr hs)

/-- Apply the twist's two-torsion identification to a cocycle. -/
noncomputable def twistCocycle (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) : cocycles (twist W d) →+ cocycles W :=
  transportCocycles (twistPointEquiv W hr hs).symm (twistPointEquiv_symm_equivariant W hr hs)

theorem twistCocycle_eval (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (c : cocycles (twist W d)) (g : G) :
    (twistCocycle W hr hs c).val g = (pointEquivTwist W hr hs).symm (c.val g) := rfl

theorem twistComparison_class_eval (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (c : cocycles (twist W d)) :
    twistComparison W hr hs (classOf (twist W d) c) =
    classOf W (twistCocycle W hr hs c) := rfl

/-- The twist comparison on cohomology is independent of the square root. -/
theorem twistComparison_eq_of_roots (W : Affine K) [W.IsElliptic] {d : K} {r s : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hr' : s ≠ 0) (hs' : s^2 = algebraMap K Ω d) :
    twistComparison W hr hs = twistComparison W hr' hs' := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨c, rfl⟩ := classOf_surjective (twist W d) x
  rw [twistComparison_class_eval, twistComparison_class_eval]
  apply congrArg (classOf W)
  apply Subtype.ext
  funext g
  rw [twistCocycle_eval, twistCocycle_eval]
  let e := twistPointEquiv W hr hs
  let e' := twistPointEquiv W hr' hs'
  let P := e.symm (c.val g)
  have hP : (2 : ℕ) • P = 0 := by
    change (2 : ℕ) • e.symm (c.val g) = 0
    rw [← map_nsmul, c.property.2.1 g, map_zero]
  have he : e P = e' P := pointEquivTwist_eq_on_two_torsion W hr hs hr' hs' P hP
  change e.symm (c.val g) = e'.symm (c.val g)
  exact e'.injective ((he.symm.trans (e.apply_symm_apply _)).trans (e'.apply_symm_apply _).symm)

theorem twistComparison_bijective (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) :
    Function.Bijective (twistComparison W hr hs) := by
  let e := twistPointEquiv W hr hs
  have he (g : G) (P : W.galoisRepresentation) (hP : (2 : ℕ) • P = 0) :
      (twist W d).galoisRepresentation.ρ g (e P) = e (W.galoisRepresentation.ρ g P) :=
    pointEquivTwist_two_torsion_action W hr hs g P hP
  let forward := transportH1 e he
  have hleft : Function.LeftInverse forward (twistComparison W hr hs) := by
    intro x
    obtain ⟨c, rfl⟩ := classOf_surjective (twist W d) x
    change classOf (twist W d)
      (transportCocycles e he (transportCocycles e.symm _ c)) = classOf (twist W d) c
    apply congrArg (classOf (twist W d))
    exact Subtype.ext (funext fun g => e.apply_symm_apply (c.val g))
  have hright : Function.RightInverse forward (twistComparison W hr hs) := by
    intro x
    obtain ⟨c, rfl⟩ := classOf_surjective W x
    change classOf W
      (transportCocycles e.symm _ (transportCocycles e he c)) = classOf W c
    apply congrArg (classOf W)
    exact Subtype.ext (funext fun g => e.symm_apply_apply (c.val g))
  exact ⟨hleft.injective, hright.surjective⟩

/-- The Kummer image of the twisted curve inside the original cohomology group. -/
noncomputable def twistImage (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0) : AddSubgroup (H1 W) :=
  letI := twist_isElliptic W hd
  ((twistComparison W hr hs).comp (pointKummer (twist W d))).range

theorem pointKummer_mem_twistImage_iff (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0) (P : W.Point) :
    pointKummer W P ∈ twistImage W hr hs hd ↔ P ∈ localOverlap W hs := by
  let : (twist W d).IsElliptic := twist_isElliptic W hd
  let V := twist W d
  let e := twistPointEquiv W hr hs
  let m := transportCocycles e.symm (twistPointEquiv_symm_equivariant W hr hs)
  have hK (Q : V.Point) (U : HalfPoints W) (T : HalfPoints V)
      (hU : halfDouble W U = pointEquivFixed W P) (hT : halfDouble V T = pointEquivFixed V Q) :
      pointKummer W P = twistComparison W hr hs (pointKummer V Q) ↔
        ∃ b : TwoPoints W, ∀ σ : G,
          (W.galoisRepresentation.ρ σ U.val - U.val) -
          e.symm (V.galoisRepresentation.ρ σ T.val - T.val) =
          W.galoisRepresentation.ρ σ b.val - b.val := by
    rw [pointKummer_half W P U (congrArg Subtype.val hU),
      pointKummer_half V Q T (congrArg Subtype.val hT), twistComparison_class_eval]
    exact classOf_eq_iff W (halfCocycle W U) (m (halfCocycle V T))
  rw [mem_localOverlap W hr hs P]
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨U, hU⟩ := halfDouble_surjective W (pointEquivFixed W P)
    obtain ⟨T, hT⟩ := halfDouble_surjective V (pointEquivFixed V Q)
    obtain ⟨b, hb⟩ := (hK Q U T hU hT).mp hQ.symm
    exact ⟨U.val, b.val, T.val, congrArg Subtype.val hU, b.property, T.property, hb⟩
  · rintro ⟨u, b, t, hu, hb, ht, h⟩
    let U : HalfPoints W := ⟨u, by
      change (2 : ℕ) • u ∈ Fixed W
      exact hu.symm ▸ (pointEquivFixed W P).property⟩
    let T : HalfPoints V := ⟨t, ht⟩
    let Q := (pointEquivFixed V).symm (halfDouble V T)
    have hU : halfDouble W U = pointEquivFixed W P := Subtype.ext hu
    have hT : halfDouble V T = pointEquivFixed V Q := ((pointEquivFixed V).apply_symm_apply _).symm
    exact ⟨Q, ((hK Q U T hU hT).mpr ⟨⟨b, hb⟩, h⟩).symm⟩

/-- At a split place, both curves have the same Kummer subgroup of
two-torsion cohomology. -/
theorem twistImage_eq_of_square (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0)
    (hsquare : ∃ a : K, a^2 = d) : twistImage W hr hs hd = (pointKummer W).range := by
  let : (twist W d).IsElliptic := twist_isElliptic W hd
  let V := twist W d
  let e : W.galoisRepresentation ≃+ V.galoisRepresentation := pointEquivTwist W hr hs
  have hfix (g : Ω ≃ₐ[K] Ω) : g r = r := by
    obtain ⟨a, ha⟩ := hsquare
    have he : r^2 = (algebraMap K Ω a)^2 := by rw [hs, ← map_pow, ha]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h, g.commutes]
    · rw [h, map_neg, g.commutes]
  have he (g : G) (P : W.galoisRepresentation) :
      V.galoisRepresentation.ρ g (e P) = e (W.galoisRepresentation.ρ g P) := by
    change Affine.Point.map (W' := V) g.toAlgHom (pointEquivTwist W hr hs P) =
      pointEquivTwist W hr hs (Affine.Point.map (W' := W) g.toAlgHom P)
    exact (pointEquivTwist_action W hr hs g P).trans (if_pos (hfix g))
  have hsym (g : G) (Q : V.galoisRepresentation) :
      W.galoisRepresentation.ρ g (e.symm Q) = e.symm (V.galoisRepresentation.ρ g Q) := by
    apply e.injective
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  ext x
  constructor
  · rintro ⟨Q, rfl⟩
    obtain ⟨T, hT⟩ := halfDouble_surjective V (pointEquivFixed V Q)
    have hdouble : (2 : ℕ) • e.symm T.val = e.symm ((2 : ℕ) • T.val) := (map_nsmul _ _ _).symm
    let U : HalfPoints W := ⟨e.symm T.val, by
      intro g
      change W.galoisRepresentation.ρ g ((2 : ℕ) • e.symm T.val) = (2 : ℕ) • e.symm T.val
      rw [hdouble, hsym, show V.galoisRepresentation.ρ g ((2 : ℕ) • T.val) = (2 : ℕ) • T.val
        from T.property g]⟩
    let P := (pointEquivFixed W).symm (halfDouble W U)
    have hU : halfDouble W U = pointEquivFixed W P := ((pointEquivFixed W).apply_symm_apply _).symm
    refine ⟨P, ?_⟩
    change pointKummer W P = twistComparison W hr hs (pointKummer V Q)
    rw [pointKummer_half W P U (congrArg Subtype.val hU),
      pointKummer_half V Q T (congrArg Subtype.val hT), twistComparison_class_eval]
    apply congrArg (classOf W)
    apply Subtype.ext
    funext g
    rw [halfCocycle_eval, twistCocycle_eval, halfCocycle_eval]
    change W.galoisRepresentation.ρ g (e.symm T.val) - e.symm T.val =
      e.symm (V.galoisRepresentation.ρ g T.val - T.val)
    rw [map_sub]
    exact congrArg (fun y => y - e.symm T.val) (hsym g T.val)
  · rintro ⟨P, rfl⟩
    exact (pointKummer_mem_twistImage_iff W hr hs hd P).mpr (by simp [localOverlap, hsquare])

/-- If both point norm quotients vanish, the two local Kummer images agree. -/
theorem twistImage_eq_of_overlaps_top (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0)
    (hW : localOverlap W hs = ⊤) (hV : localOverlap (twist W d) hs = ⊤) :
    twistImage W hr hs hd = (pointKummer W).range := by
  by_cases hsplit : ∃ a : K, a^2 = d
  · exact twistImage_eq_of_square W hr hs hd hsplit
  let V := twist W d
  let : V.IsElliptic := twist_isElliptic W hd
  rw [localOverlap, dif_neg hsplit] at hV
  ext x
  constructor
  · rintro ⟨Q, rfl⟩
    obtain ⟨u, t, hu, ht, he⟩ := sharedTwistedKummer_of_norm W hr hs hd hsplit Q
      (by rw [hV]; exact AddSubgroup.mem_top Q)
    let T : HalfPoints V := ⟨u, by
      change (2 : ℕ) • u ∈ Fixed V
      exact hu.symm ▸ (pointEquivFixed V Q).property⟩
    let U : HalfPoints W := ⟨t, ht⟩
    let P := (pointEquivFixed W).symm (halfDouble W U)
    have hU : halfDouble W U = pointEquivFixed W P := ((pointEquivFixed W).apply_symm_apply _).symm
    refine ⟨P, ?_⟩
    change pointKummer W P = twistComparison W hr hs (pointKummer V Q)
    rw [pointKummer_half W P U (congrArg Subtype.val hU), pointKummer_half V Q T hu,
      twistComparison_class_eval]
    apply congrArg (classOf W)
    apply Subtype.ext
    funext g
    rw [halfCocycle_eval, twistCocycle_eval, halfCocycle_eval]
    exact he g
  · rintro ⟨P, rfl⟩
    exact (pointKummer_mem_twistImage_iff W hr hs hd P).mpr (by rw [hW]; exact AddSubgroup.mem_top P)

/-- The quotient of the original Kummer image by its intersection with
the twisted Kummer image. -/
noncomputable abbrev kummerImageQuotient (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0) :=
  (pointKummer W).range ⧸ (twistImage W hr hs hd).comap (pointKummer W).range.subtype

/-- The Kummer image quotient is the base point group modulo quadratic norms
at a nonsplit place, and is zero at a split place. -/
noncomputable def pointOverlapEquivKummerQuotient (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0) :
    (W.Point ⧸ localOverlap W hs) ≃+ kummerImageQuotient W hr hs hd := by
  let A := (pointKummer W).range
  let D := (twistImage W hr hs hd).comap A.subtype
  let π := QuotientAddGroup.mk' D
  let f := π.comp (pointKummer W).rangeRestrict
  have hf : Function.Surjective f :=
    (QuotientAddGroup.mk'_surjective D).comp (pointKummer W).rangeRestrict_surjective
  have hk : f.ker = localOverlap W hs := by
    ext P
    change π ((pointKummer W).rangeRestrict P) = 0 ↔ _
    rw [QuotientAddGroup.coe_mk', QuotientAddGroup.eq_zero_iff]
    exact pointKummer_mem_twistImage_iff W hr hs hd P
  exact (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

noncomputable local instance (W : Affine K) : Module (ZMod 2) (H1 W) :=
  cohomologyModule W

/-- The original two-Kummer image, as a vector subspace. -/
noncomputable def originalSubmodule (W : Affine K) [W.IsElliptic] : Submodule (ZMod 2) (H1 W) :=
  AddSubgroup.toZModSubmodule 2 (pointKummer W).range

/-- The twisted two-Kummer image, as a subspace of the original cohomology. -/
noncomputable def twistSubmodule (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0) : Submodule (ZMod 2) (H1 W) :=
  AddSubgroup.toZModSubmodule 2 (twistImage W hr hs hd)

/-- Dimension of the local norm quotient, with value zero in the split case. -/
noncomputable def localDifference (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) : ℕ :=
  letI := localOverlapQuotientModule W hr hs
  Module.finrank (ZMod 2) (W.Point ⧸ localOverlap W hs)

/-- The dimension of a finite norm quotient is the base-two logarithm of its order. -/
theorem localDifference_eq_log_card (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) [Finite (W.Point ⧸ localOverlap W hs)] :
    localDifference W hr hs = Nat.log 2 (Nat.card (W.Point ⧸ localOverlap W hs)) := by
  let := localOverlapQuotientModule W hr hs
  let : Fintype (W.Point ⧸ localOverlap W hs) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Nat.log_pow (by decide : 1 < 2)]
  rfl

open scoped Padic in
/-- For good reduction and a ramified twist at an odd prime, the local
term in the Selmer parity formula is the dimension of the residue two-torsion. -/
theorem localDifference_eq_log_card_residueTwoTorsion_of_model {p : ℕ} [Fact p.Prime]
    (e : K ≃+* ℚ_[p]) (W : Affine K) [W.IsElliptic] (W₀ : Affine ℤ_[p])
    (hW : W.map e.toRingHom = W₀.map (algebraMap ℤ_[p] ℚ_[p]))
    [(W₀.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    {d : K} {r : Ω} (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d)
    (hd : e d = algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u)) :
    localDifference W hr hs = Nat.log 2 (Nat.card {P : (W₀.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0}) := by
  let : CharZero K := charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  let V := W₀.map (algebraMap ℤ_[p] ℚ_[p])
  let j := (pointEquivOfRingEquiv W e).trans (BSDSplitCubic.pointModelCongr hW)
  let D := (nsmulAddMonoidHom (2 : ℕ) : V.Point →+ V.Point).range
  have hN := localOverlap_eq_doubles_of_ramified_model e W W₀ hW hp u hs hd
  have hmap : (localOverlap W hs).map j.toAddMonoidHom = D := by
    rw [hN]
    ext P
    constructor
    · rintro ⟨_, ⟨X, rfl⟩, he⟩
      exact ⟨j X, (map_nsmul j 2 X).symm.trans he⟩
    · rintro ⟨X, rfl⟩
      obtain ⟨Y, rfl⟩ := j.surjective X
      exact ⟨(2 : ℕ) • Y, ⟨Y, rfl⟩, map_nsmul j 2 Y⟩
  let f := BSDGoodReductionPoints.reductionHom W₀
  let eq₁ := QuotientAddGroup.congr (localOverlap W hs) D j hmap
  let eq₂ := BSDQuadraticNorm.quotientDoublesEquivOfReduction f
    (BSDGoodReductionPoints.reductionHom_surjective W₀)
    (BSDGoodReductionPoints.two_nsmul_bijective_on_reduction_kernel W₀ hp).surjective
  have hC : Nat.card (W.Point ⧸ localOverlap W hs) =
      Nat.card {P : (W₀.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0} :=
    (Nat.card_congr (eq₁.trans eq₂).toEquiv).trans BSDQuadraticNorm.card_quotientDoubles_eq_card_twoTorsion
  let : Nonempty {P : (W₀.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0} := ⟨⟨0, nsmul_zero _⟩⟩
  let : Finite (W.Point ⧸ localOverlap W hs) := Nat.finite_of_card_ne_zero (by
    rw [hC]
    exact Nat.card_pos.ne')
  exact (localDifference_eq_log_card W hr hs).trans (congrArg (Nat.log 2) hC)

open scoped Padic in
theorem localDifference_eq_log_card_residueTwoTorsion {p : ℕ} [Fact p.Prime]
    (W : Affine ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    {r : AlgebraicClosure ℚ_[p]} (hr : r ≠ 0)
    (hs : r^2 = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
      (algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u))) :
    letI := BSDGoodReductionPoints.genericFibre_isElliptic W
    localDifference (W.map (algebraMap ℤ_[p] ℚ_[p])) hr hs =
      Nat.log 2 (Nat.card {P : (W.map PadicInt.toZMod).Point // (2 : ℕ) • P = 0}) := by
  let V := W.map (algebraMap ℤ_[p] ℚ_[p])
  let : V.IsElliptic := BSDGoodReductionPoints.genericFibre_isElliptic W
  exact localDifference_eq_log_card_residueTwoTorsion_of_model (RingEquiv.refl ℚ_[p]) V W
    (WeierstrassCurve.map_id V) hp u hr hs rfl

open scoped Padic in
/-- At a good odd place with a ramified twist, the local term contributes
the quadratic character of the residue discriminant to the parity sign. -/
theorem localDifference_ramified_sign {p : ℕ} [Fact p.Prime]
    (W : Affine ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    {r : AlgebraicClosure ℚ_[p]} (hr : r ≠ 0)
    (hs : r^2 = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
      (algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u))) :
    letI := BSDGoodReductionPoints.genericFibre_isElliptic W
    (-1 : ℤ) ^ localDifference (W.map (algebraMap ℤ_[p] ℚ_[p])) hr hs =
      quadraticChar (ZMod p) (PadicInt.toZMod W.Δ) := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  let := BSDGoodReductionPoints.genericFibre_isElliptic W
  change (-1 : ℤ) ^ localDifference (W.map (algebraMap ℤ_[p] ℚ_[p])) hr hs = _
  rw [localDifference_eq_log_card_residueTwoTorsion W hp u hr hs, ← map_Δ]
  exact (BSDResidueDiscriminant.ellipticDiscriminant_character_eq _ h₂).symm

open scoped Padic in
/-- The actual Kummer local parity term for a good odd place with a
ramified twist satisfies the negative-discriminant Hilbert sign formula. -/
theorem localDifference_ramified_hilbertFactor {p : ℕ} [Fact p.Prime]
    (W : Affine ℤ_[p]) [(W.map PadicInt.toZMod).IsElliptic] (hp : p ≠ 2) (u : ℤ_[p]ˣ)
    {r : AlgebraicClosure ℚ_[p]} (hr : r ≠ 0)
    (hs : r^2 = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])
      (algebraMap ℤ_[p] ℚ_[p] (BSDRamifiedPadic.radicand u)))
    (a b : ℚ_[p]ˣ) (ha : a.val = algebraMap ℤ_[p] ℚ_[p] (-W.Δ))
    (hb : b.val = (p : ℚ_[p])*algebraMap ℤ_[p] ℚ_[p] u.val) :
    letI := BSDGoodReductionPoints.genericFibre_isElliptic W
    (-1 : ℤ) ^ localDifference (W.map (algebraMap ℤ_[p] ℚ_[p])) hr hs =
      quadraticChar (ZMod p) (-1) * ((BSDPadicHilbertNorm.oddSymbol a b : ℤˣ) : ℤ) := by
  exact (localDifference_ramified_sign W hp u hr hs).trans
    (BSDRamifiedPointNorm.ramified_hilbertFactor_eq_discriminantCharacter W hp a b ha u hb).symm

/-- Equal norm subgroups give equal indices in the local parity formula. -/
theorem localDifference_eq_of_overlap_eq (W : Affine K) [W.IsElliptic] {d d' : K} {r s : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hr' : s ≠ 0) (hs' : s^2 = algebraMap K Ω d')
    (he : localOverlap W hs = localOverlap W hs') : localDifference W hr hs = localDifference W hr' hs' := by
  let e := QuotientAddGroup.quotientAddEquivOfEq he
  let : Module (ZMod 2) (W.Point ⧸ localOverlap W hs) := localOverlapQuotientModule W hr hs
  let : Module (ZMod 2) (W.Point ⧸ localOverlap W hs') := localOverlapQuotientModule W hr' hs'
  let f := e.toAddMonoidHom.toZModLinearMap 2
  exact (LinearEquiv.ofBijective f e.bijective).finrank_eq

/-- The local norm index depends only on the twist parameter. -/
theorem localDifference_eq_of_roots (W : Affine K) [W.IsElliptic] {d : K} {r s : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hr' : s ≠ 0) (hs' : s^2 = algebraMap K Ω d)
    (hd : d ≠ 0) : localDifference W hr hs = localDifference W hr' hs' := by
  apply localDifference_eq_of_overlap_eq W hr hs hr' hs'
  ext P
  rw [← pointKummer_mem_twistImage_iff W hr hs hd P,
    ← pointKummer_mem_twistImage_iff W hr' hs' hd P]
  unfold twistImage
  rw [twistComparison_eq_of_roots W hr hs hr' hs']

/-- A surjective local point norm makes the norm quotient trivial. -/
theorem localDifference_eq_zero_of_overlap_top (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (h : localOverlap W hs = ⊤) :
    localDifference W hr hs = 0 := by
  have hzero (Q : W.Point ⧸ localOverlap W hs) : Q = 0 := by
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ Q
    exact (QuotientAddGroup.eq_zero_iff _).mpr (by rw [h]; exact AddSubgroup.mem_top P)
  let : Subsingleton (W.Point ⧸ localOverlap W hs) := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  let := localOverlapQuotientModule W hr hs
  exact Module.finrank_zero_of_subsingleton

/-- Equal Kummer images make the norm quotient trivial, even without a
finite-dimensionality assumption on the ambient cohomology. -/
theorem localDifference_eq_zero_of_images_eq (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0)
    (he : twistImage W hr hs hd = (pointKummer W).range) : localDifference W hr hs = 0 := by
  apply localDifference_eq_zero_of_overlap_top W hr hs
  apply top_unique
  intro P _
  apply (pointKummer_mem_twistImage_iff W hr hs hd P).mp
  rw [he]
  exact ⟨P, rfl⟩

/-- The codimension in the original Kummer image is the dimension of the
local norm quotient. -/
theorem localDifference_eq_codimension (W : Affine K) [W.IsElliptic] {d : K} {r : Ω}
    (hr : r ≠ 0) (hs : r^2 = algebraMap K Ω d) (hd : d ≠ 0)
    [FiniteDimensional (ZMod 2) (H1 W)] :
    localDifference W hr hs =
      Module.finrank (ZMod 2) (originalSubmodule W) -
      Module.finrank (ZMod 2) (originalSubmodule W ⊓ twistSubmodule W hr hs hd :
        Submodule (ZMod 2) (H1 W)) := by
  let := localOverlapQuotientModule W hr hs
  let X := originalSubmodule W
  let Y := twistSubmodule W hr hs hd
  let D := Y.comap X.subtype
  let e : (W.Point ⧸ localOverlap W hs) ≃+ (X ⧸ D) :=
    pointOverlapEquivKummerQuotient W hr hs hd
  let j : (W.Point ⧸ localOverlap W hs) ≃ₗ[ZMod 2] (X ⧸ D) :=
    LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective
  have hD : D.map X.subtype = X ⊓ Y := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hdim : Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) (H1 W)) := by
    rw [← hD, Submodule.finrank_map_subtype_eq]
  change Module.finrank (ZMod 2) (W.Point ⧸ localOverlap W hs) =
    Module.finrank (ZMod 2) X - Module.finrank (ZMod 2) (X ⊓ Y : Submodule (ZMod 2) (H1 W))
  rw [j.finrank_eq, ← hdim]
  exact Submodule.finrank_quotient D

/-- Given the local quadratic forms and the Lagrangian property of the
localization image, changing to quadratic-twist Kummer conditions changes
the Selmer dimension by the sum of the local norm indices modulo two. -/
theorem localization_parity_of_twists
    {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Field (L i)] [∀ i, CharZero (L i)]
    (W : ∀ i, Affine (L i)) [∀ i, (W i).IsElliptic]
    [∀ i, FiniteDimensional (ZMod 2) (H1 (W i))]
    {d : ∀ i, L i} {r : ∀ i, AlgebraicClosure (L i)}
    (hr : ∀ i, r i ≠ 0) (hs : ∀ i, (r i)^2 = algebraMap (L i) (AlgebraicClosure (L i)) (d i))
    (hd : ∀ i, d i ≠ 0)
    {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    (q : ∀ i, QuadraticForm (ZMod 2) (H1 (W i)))
    (f : U →ₗ[ZMod 2] ∀ i, H1 (W i))
    (hnd : ∀ i, (BSDMetabolicParity.polarForm (q i)).Nondegenerate)
    (hX : ∀ i, BSDMetabolicParity.Lagrangian (q i) (originalSubmodule (W i)))
    (hY : ∀ i, BSDMetabolicParity.Lagrangian (q i) (twistSubmodule (W i) (hr i) (hs i) (hd i)))
    (hf : BSDMetabolicParity.Lagrangian (QuadraticMap.pi q) f.range) :
    (Module.finrank (ZMod 2) ((Submodule.pi Set.univ fun i => originalSubmodule (W i)).comap f) +
      Module.finrank (ZMod 2) ((Submodule.pi Set.univ fun i =>
        twistSubmodule (W i) (hr i) (hs i) (hd i)).comap f)) % 2 =
      (∑ i, localDifference (W i) (hr i) (hs i)) % 2 := by
  rw [BSDMetabolicParity.localization_parity q f hnd _ _ hX hY hf]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (localDifference_eq_codimension (W i) (hr i) (hs i) (hd i)).symm

end BSDLocalKummerCohomology
#print axioms BSDLocalKummerCohomology.pointKummer_mem_twistImage_iff
#print axioms BSDLocalKummerCohomology.twistImage_eq_of_square
#print axioms BSDLocalKummerCohomology.twistImage_eq_of_overlaps_top
#print axioms BSDLocalKummerCohomology.pointOverlapEquivKummerQuotient
#print axioms BSDLocalKummerCohomology.localDifference_eq_codimension
#print axioms BSDLocalKummerCohomology.localization_parity_of_twists
#print axioms BSDLocalKummerCohomology.twistComparison_bijective
#print axioms BSDLocalKummerCohomology.twistComparison_eq_of_roots
#print axioms BSDLocalKummerCohomology.localDifference_eq_of_roots
#print axioms BSDLocalKummerCohomology.localDifference_eq_log_card_residueTwoTorsion
#print axioms BSDLocalKummerCohomology.localDifference_eq_log_card_residueTwoTorsion_of_model
#print axioms BSDLocalKummerCohomology.localDifference_ramified_sign
#print axioms BSDLocalKummerCohomology.localDifference_ramified_hilbertFactor
