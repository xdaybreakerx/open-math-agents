import BSDDivisibilityParity

/-! An additive map from primary Selmer cocycles to the registered Sha. -/
namespace BSDShaClass
open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve BSDContinuousCohomology
open BSDDyadicSelmerLimit BSDPersistentTateModule
open scoped Classical

variable (E : Affine ℚ)
local notation "X" => Affine.galoisRepresentation E
local notation "S" => cohomologyOneComplex X
local notation "A" => Affine.tateShafarevich E
local notation "G" => Field.absoluteGaloisGroup ℚ

def Represents (c : PrimaryCocycle E) (x : A) : Prop :=
  ∃ z : TopModuleCat.ker (S).g, cycleClass S z = (cohomologyOneIso X).hom x.val ∧ ∀ g, z.val.val 1 g = c.val g

theorem exists_class (c : PrimaryCocycle E) : ∃ x, Represents E c x := by
  obtain ⟨n, hn⟩ := bounded_primary_values E c.val c.property.1 c.property.2.1
  let d : DyadicSelmerCocycle E n :=
    ⟨fun g => ⟨c.val g, hn g⟩, c.property.1.subtype_mk hn,c.property.2.2⟩
  obtain ⟨x,z,hz,he⟩ := registered_sha_class_of_selmer E n d
  exact ⟨x.val,z,hz,he⟩

theorem unique {c : PrimaryCocycle E} {x y : A} (hx : Represents E c x) (hy : Represents E c y) :
    x = y := by
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨w,hw,hf⟩ := hy
  have hc := cycleClass_eq_of_coboundary X z w 0 (elliptic_orbit_continuous E _)
    (fun g => by rw [he,hf]; simp)
  rw [hz,hw] at hc
  exact Subtype.ext ((ConcreteCategory.bijective_of_isIso (cohomologyOneIso X).hom).1 hc)

theorem plus {c d : PrimaryCocycle E} {x y : A} (hx : Represents E c x) (hy : Represents E d y) :
    Represents E (c+d) (x+y) := by
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨w,hw,hf⟩ := hy
  refine ⟨z+w,?_,fun g => congrArg₂ (· + ·) (he g) (hf g)⟩
  change (cycleClass S).hom (z+w) = (cohomologyOneIso X).hom.hom (x.val+y.val)
  rw [map_add,map_add]
  exact congrArg₂ (· + ·) hz hw

noncomputable def sha : PrimaryCocycle E →+ A :=
  AddMonoidHom.mk' (fun c => (exists_class E c).choose) (fun c d =>
    unique E (exists_class E _).choose_spec (plus E (exists_class E c).choose_spec
      (exists_class E d).choose_spec))

theorem spec (c : PrimaryCocycle E) : Represents E c (sha E c) := (exists_class E c).choose_spec


theorem zero_iff (c : PrimaryCocycle E) :
    sha E c = 0 ↔ ∃ p : X, ∀ g : G, c.val g = (X).ρ g p - p := by
  obtain ⟨z,hz,he⟩ := spec E c
  have h : sha E c = 0 ↔ cycleClass S z = 0 := by
    rw [hz]
    change sha E c = 0 ↔ (cohomologyOneIso X).hom.hom (sha E c).val = 0
    rw [← map_zero (cohomologyOneIso X).hom.hom]
    exact ⟨fun h => by rw [h]; rfl,fun h => Subtype.ext
      ((ConcreteCategory.bijective_of_isIso (cohomologyOneIso X).hom).1 h)⟩
  rw [h]
  constructor
  · intro hzero
    obtain ⟨τ,hτ⟩ := (cycleClass_eq_zero_iff S z).mp hzero
    let t : (homogeneousCochains X).X 0 := τ
    refine ⟨t.val 1,?_⟩
    intro g
    have ht := congrArg (fun a : (homogeneousCochains X).X 1 => a.val 1 g) hτ
    change (((homogeneousCochains X).d 0 1).hom t).val 1 g = z.val.val 1 g at ht
    rw [homogeneousCochains.d_apply X 0 t,bundled_evaluate_boundary,he] at ht
    exact ht.symm
  · rintro ⟨p,hp⟩
    exact cycleClass_zero_of_coboundary X z p (elliptic_orbit_continuous E p)
      (fun g => (he g).trans (hp g))

theorem equal_iff (c d : PrimaryCocycle E) :
    sha E c = sha E d ↔ ∃ p : X, ∀ g : G, c.val g - d.val g = (X).ρ g p - p := by
  rw [← sub_eq_zero,← map_sub,zero_iff]
  rfl

variable [E.IsElliptic]

theorem lift (n : ℕ) (x : layer A n) :
    ∃ c : PrimaryCocycle E, sha E c = x.val ∧ ∀ g, (2^n : ℕ) • c.val g = 0 := by
  obtain ⟨z,hz,d,p,hd,hc,hr,hl⟩ := registered_sha_lift E n x.val x.property
  let c : PrimaryCocycle E := ⟨fun g => (d g).val,
    continuous_subtype_val.comp hd,fun g => ⟨n,(d g).property⟩,hc,hl⟩
  refine ⟨c,?_,fun g => (d g).property⟩
  obtain ⟨w,hw,he⟩ := spec E c
  have heq := cycleClass_eq_of_coboundary X z w p (elliptic_orbit_continuous E p)
    (fun g => by rw [hr,he]; change (d g).val + _ - (d g).val = _; abel)
  rw [hz,hw] at heq
  exact Subtype.ext ((ConcreteCategory.bijective_of_isIso (cohomologyOneIso X).hom).1 heq.symm)

end BSDShaClass
#print axioms BSDShaClass.equal_iff
#print axioms BSDShaClass.lift
