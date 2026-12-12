import BSDOrbitCharacters

/-! Bound two-torsion cohomology by the number of orbits on the three nonzero points. -/
namespace BSDOrbitCohomology
open BSDTwoKummer BSDThreeCoordinates WeierstrassCurve Affine BSDContinuousCohomology
open CategoryTheory TopRep BSDCharacterCount
open scoped Classical Padic

variable {K : Type*} [Field K] (W : Affine K)
local notation "G" => Field.absoluteGaloisGroup K
local notation "M" => (TwoPoints W)
local notation "I" => (Pts M)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F
local instance : TopologicalSpace B := ⊥
local instance : DiscreteTopology B := ⟨rfl⟩

private theorem representation_apply_mul (g h : G) (x : W.galoisRepresentation) :
    W.galoisRepresentation.ρ (g*h) x = W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ h x) :=
  DFunLike.congr_fun (map_mul W.galoisRepresentation.ρ g h) x

noncomputable def action (g : G) : M ≃+ M where
  toFun x := ⟨W.galoisRepresentation.ρ g x.val, by
    change (2 : ℕ) • W.galoisRepresentation.ρ g x.val = 0
    rw [← map_nsmul, show (2 : ℕ) • x.val = 0 from x.property, map_zero]⟩
  invFun x := ⟨W.galoisRepresentation.ρ g⁻¹ x.val, by
    change (2 : ℕ) • W.galoisRepresentation.ρ g⁻¹ x.val = 0
    rw [← map_nsmul, show (2 : ℕ) • x.val = 0 from x.property, map_zero]⟩
  left_inv x := Subtype.ext (by
    change W.galoisRepresentation.ρ g⁻¹ (W.galoisRepresentation.ρ g x.val) = x.val
    rw [← representation_apply_mul W, inv_mul_cancel, map_one]
    rfl)
  right_inv x := Subtype.ext (by
    change W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ g⁻¹ x.val) = x.val
    rw [← representation_apply_mul W, mul_inv_cancel, map_one]
    rfl)
  map_add' x y := Subtype.ext (map_add (W.galoisRepresentation.ρ g) x.val y.val)

noncomputable instance pointsAction : MulAction G I where
  smul g t := ⟨action W g t.val, (map_ne_zero_iff _ (action W g).injective).mpr t.property⟩
  one_smul t := Subtype.ext (Subtype.ext (by
    change W.galoisRepresentation.ρ 1 t.val.val = t.val.val
    rw [map_one]
    rfl))
  mul_smul g h t := Subtype.ext (Subtype.ext (representation_apply_mul W g h t.val.val))

theorem stabilizer_open (t : I) : IsOpen (MulAction.stabilizer G t : Set G) := by
  let : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
  have he : (MulAction.stabilizer G t : Set G) =
      {g : G | W.galoisRepresentation.ρ g t.val.val = t.val.val} := by
    ext g
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact ⟨fun h => congrArg (fun x : I => x.val.val) h, fun h => Subtype.ext (Subtype.ext h)⟩
  rw [he]
  exact (isOpen_discrete ({t.val.val} : Set W.galoisRepresentation)).preimage
    (elliptic_orbit_continuous W t.val.val)

noncomputable def rep (u : H1 W) := (classOf_surjective W u).choose
noncomputable def value (u : H1 W) (g : G) : M := ⟨(rep W u).val g,(rep W u).property.2.1 g⟩

local notation "D" => (H1 W × Chars G)

noncomputable def data (a : D) (g : G) (t : I) : F :=
  bit (g • t).val (value W a.1 g) + (a.2.val g).toAdd

theorem continuous_data (a : D) (t : I) : Continuous (fun g => data W a g t) := by
  let : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
  have hc : Continuous (value W a.1) := (rep W a.1).property.1.subtype_mk _
  have ht : Continuous (fun g : G => (g • t).val) :=
    (elliptic_orbit_continuous W t.val.val).subtype_mk _
  exact ((continuous_of_discreteTopology (f := fun p : M × M => bit p.1 p.2)).comp
    (ht.prodMk hc)).add ((continuous_of_discreteTopology (f := Multiplicative.toAdd)).comp a.2.property)

theorem two (x : M) : (2 : ℕ) • x = 0 := Subtype.ext x.property

variable [CharZero K] [W.IsElliptic]

theorem law (a : D) (g h : G) (t : I) : data W a (g*h) t = data W a g (h • t) + data W a h t := by
  have he : value W a.1 (g*h) = value W a.1 g + action W g (value W a.1 h) :=
    Subtype.ext ((rep W a.1).property.2.2 g h)
  unfold data
  erw [he, mul_smul, bit_add (BSDFourPoints.card W) (two W) (g • h • t),
    map_mul, show ∀ x y : B, (x*y).toAdd = x.toAdd + y.toAdd from fun _ _ => rfl, add_add_add_comm]
  erw [show (g • h • t).val = action W g (h • t).val from rfl, bit_map]

theorem detect (a b : D) (he : ∃ f : I → F, ∀ g t, data W a g t - data W b g t =
    f (g • t) - f t) : a = b := by
  obtain ⟨f,hf⟩ := he
  obtain ⟨⟨P,c⟩,hP⟩ := (bijective (BSDFourPoints.card W) (two W)).surjective f
  subst f
  have hadd := bit_add (BSDFourPoints.card W) (two W)
  have hj (g : G) :
      (value W a.1 g + P, (a.2.val g).toAdd) =
      (value W b.1 g + action W g P, (b.2.val g).toAdd) := by
    apply (bijective (BSDFourPoints.card W) (two W)).injective
    funext t
    obtain ⟨s,rfl⟩ := MulAction.surjective g t
    dsimp only
    rw [hadd, hadd, show (g • s).val = action W g s.val from rfl, bit_map]
    have hz := hf g s
    dsimp only [data] at hz
    have hm : bit (g • s).val P - bit s.val P =
        bit s.val P - bit (g • s).val P := by
      exact (show ∀ a b : F, a - b = b - a by decide) _ _
    rw [add_sub_add_right_eq_sub, hm] at hz
    rw [show (g • s).val = action W g s.val from rfl] at hz
    linear_combination hz
  apply Prod.ext
  · rw [← (classOf_surjective W a.1).choose_spec, ← (classOf_surjective W b.1).choose_spec]
    apply (classOf_eq_iff W _ _).mpr
    refine ⟨P,fun g => ?_⟩
    have ht : value W a.1 g - value W b.1 g = action W g P - P :=
      sub_eq_sub_iff_add_eq_add.mpr ((congrArg Prod.fst (hj g)).trans (add_comm _ _))
    exact congrArg Subtype.val ht
  · apply Subtype.ext
    ext g
    exact Multiplicative.toAdd.injective (congrArg Prod.snd (hj g))

theorem count {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (e : K ≃+* ℚ_[p]) :
    Nat.card (H1 W) * 4 ≤ 4 ^ Nat.card (MulAction.orbitRel.Quotient G I) := by
  let : Finite M := Nat.finite_of_card_ne_zero (by rw [BSDFourPoints.card]; decide)
  have hb := BSDOrbitCharacters.bound (data W) (continuous_data W) (law W) (detect W)
    (fun t => upper hp e _ (stabilizer_open W t))
  rw [Nat.card_prod] at hb
  exact (Nat.mul_le_mul_left _ (BSDFourCharacters.chars_lower hp e)).trans hb

end BSDOrbitCohomology
#print axioms BSDOrbitCohomology.count
