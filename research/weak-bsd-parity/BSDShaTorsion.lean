import BSDUnconditionalSelmerCriterionVerification

/-! The continuous first cohomology of a compact group with discrete
coefficients is torsion. The finite image of each cocycle can be averaged. -/

namespace BSDShaTorsion

open CategoryTheory TopRep ContinuousCohomology BSDContinuousCohomology

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem average_cocycle (X : TopRep k G) (c : G → X)
    (hc : (Set.range c).Finite)
    (law : ∀ g h, c (g*h) = c g + X.ρ g (c h)) :
    ∃ (n : ℕ) (b : X), 0 < n ∧ ∀ g, n • c g = X.ρ g b - b := by
  classical
  let S := hc.toFinset
  let s := ∑ x ∈ S, x
  have hc1 : c 1 = 0 := by
    have h := law 1 1
    simpa using h
  let action (g : G) (x : X) := c g + X.ρ g x
  have next (g h : G) (x : X) : action g (action h x) = action (g*h) x := by
    change c g + X.ρ g (c h + X.ρ h x) = c (g*h) + X.ρ (g*h) x
    rw [map_add, law, map_mul]
    change c g + (X.ρ g (c h) + X.ρ g (X.ρ h x)) =
      c g + X.ρ g (c h) + X.ρ g (X.ρ h x)
    rw [add_assoc]
  have one (x : X) : action 1 x = x := by simp [action, hc1]
  have hmem (g : G) (x : X) (hx : x ∈ S) : action g x ∈ S := by
    change x ∈ hc.toFinset at hx
    obtain ⟨h, rfl⟩ := hc.mem_toFinset.mp hx
    exact hc.mem_toFinset.mpr ⟨g*h, law g h⟩
  refine ⟨S.card, -s, Finset.card_pos.mpr ⟨c 1, hc.mem_toFinset.mpr ⟨1, rfl⟩⟩, ?_⟩
  intro g
  have hsum : (∑ x ∈ S, action g x) = ∑ x ∈ S, x := by
    refine Finset.sum_nbij' (action g) (action g⁻¹) (hmem g) (hmem g⁻¹)
      (fun x _ => by rw [next, inv_mul_cancel, one])
      (fun x _ => by rw [next, mul_inv_cancel, one]) (fun _ _ => rfl)
  have hs : S.card • c g + X.ρ g s = s := by
    calc
      S.card • c g + X.ρ g s =
          S.card • c g + ∑ x ∈ S, X.ρ g x := by rw [map_sum]
      _ = ∑ x ∈ S, action g x := Finset.card_nsmul_add_sum
      _ = s := hsum
  rw [map_neg, sub_neg_eq_add, add_comm]
  simpa only [sub_eq_add_neg] using eq_sub_iff_add_eq.mpr hs

/-- Every class has positive finite order, without a bound on the orders of
the individual coefficient elements. -/
theorem cohomologyOne_torsion [CompactSpace G] (X : TopRep k G)
    [DiscreteTopology X] (orbit : ∀ b : X, Continuous fun g : G => X.ρ g b)
    (η : continuousCohomology 1 X) : ∃ n : ℕ, 0 < n ∧ n • η = 0 := by
  let S := cohomologyOneComplex X
  let e := cohomologyOneIso X
  obtain ⟨z, hz⟩ := cycleClass_surjective S (e.hom η)
  let σ : (homogeneousCochains X).X 1 := z.val
  let c : G → X := σ.val 1
  have hσ : σ ∈ ((homogeneousCochains X).d 1 2).hom.ker := z.property
  obtain ⟨n, b, hn, hb⟩ := average_cocycle X c
    (isCompact_range (σ.val 1).continuous).finite_of_discrete
    (bundled_evaluate_cocycle X σ hσ)
  refine ⟨n, hn, ?_⟩
  have hzero := cycleClass_zero_of_coboundary X (n • z) b (orbit b) hb
  change (cycleClass S).hom (n • z) = 0 at hzero
  rw [map_nsmul, show (cycleClass S).hom z = e.hom η from hz] at hzero
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  change e.hom.hom (n • η) = e.hom.hom 0
  simpa only [map_nsmul, map_zero] using hzero

/-- Every class in the global Galois cohomology of geometric points is torsion. -/
theorem ellipticCohomology_torsion {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve.Affine K) (η : continuousCohomology 1 W.galoisRepresentation) :
    ∃ n : ℕ, 0 < n ∧ n • η = 0 := by
  let X := W.galoisRepresentation
  have : DiscreteTopology X := ⟨rfl⟩
  have : CompactSpace (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  exact cohomologyOne_torsion X (elliptic_orbit_continuous W) η

/-- Every class in the registered Tate–Shafarevich group is torsion. -/
theorem registeredSha_torsion {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve.Affine K) (η : W.tateShafarevich) :
    ∃ n : ℕ, 0 < n ∧ n • η = 0 := by
  obtain ⟨n, hn, he⟩ := ellipticCohomology_torsion W η.val
  exact ⟨n, hn, Subtype.ext he⟩

end BSDShaTorsion

#print axioms BSDShaTorsion.registeredSha_torsion
