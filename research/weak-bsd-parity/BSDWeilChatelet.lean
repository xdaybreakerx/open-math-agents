import BSDShaClass

/-! Inhomogeneous continuous cohomology with all geometric points as coefficients. -/
namespace BSDWeilChatelet
open CategoryTheory TopRep WeierstrassCurve BSDTwoKummer BSDContinuousCohomology
open scoped Classical
variable {K : Type*} [Field K] (W : Affine K)
local notation "G" => Field.absoluteGaloisGroup K
local notation "X" => Affine.galoisRepresentation W

def cycles : AddSubgroup (G → X) where
  carrier := {c | Continuous c ∧ ∀ g h, c (g*h) = c g + (X).ρ g (c h)}
  zero_mem' := ⟨continuous_const,fun g h => by simp⟩
  add_mem' := by
    rintro a b ⟨ha,hc⟩ ⟨hb,hd⟩
    refine ⟨ha.add hb,fun g h => ?_⟩
    simp only [Pi.add_apply,hc,hd,map_add]
    abel
  neg_mem' := by
    rintro a ⟨ha,hc⟩
    refine ⟨ha.neg,fun g h => ?_⟩
    simp only [Pi.neg_apply,hc,map_neg]
    abel

noncomputable def delta : X →+ cycles W :=
  AddMonoidHom.mk' (fun p => ⟨fun g => (X).ρ g p - p,
    (elliptic_orbit_continuous W p).sub continuous_const,fun g h => by
      have he := DFunLike.congr_fun (map_mul (X).ρ g h) p
      change (X).ρ (g*h) p = (X).ρ g ((X).ρ h p) at he
      dsimp only
      rw [he,map_sub]; abel⟩)
    (fun p q => Subtype.ext (funext fun g => by
      change (X).ρ g (p+q) - (p+q) = (X).ρ g p - p + ((X).ρ g q - q)
      rw [map_add]; abel))

abbrev H := cycles W ⧸ (delta W).range

noncomputable def cls : cycles W →+ H W := QuotientAddGroup.mk' (delta W).range

theorem cls_zero (c : cycles W) : cls W c = 0 ↔ ∃ p : X, ∀ g, c.val g = (X).ρ g p - p := by
  refine (QuotientAddGroup.eq_zero_iff c).trans ?_
  exact ⟨fun ⟨p,hp⟩ => ⟨p,fun g => congrArg (fun z : cycles W => z.val g) hp.symm⟩,
    fun ⟨p,hp⟩ => ⟨p,Subtype.ext (funext fun g => (hp g).symm)⟩⟩

noncomputable def inc : cocycles W →+ cycles W :=
  AddSubgroup.inclusion (fun _ hc => ⟨hc.1,hc.2.2⟩)

noncomputable def forget : H1 W →+ H W :=
  QuotientAddGroup.map (coboundaries W).range (delta W).range (inc W) (by
    rintro _ ⟨t,rfl⟩
    exact ⟨t.val,rfl⟩)

theorem forget_apply (c : cocycles W) : forget W (classOf W c) = cls W (inc W c) := rfl

variable [CharZero K] [W.IsElliptic]

theorem exactness (x : H1 W) : forget W x = 0 ↔ x ∈ (pointKummer W).range := by
  obtain ⟨c,rfl⟩ := classOf_surjective W x
  constructor
  · rw [forget_apply,cls_zero]
    rintro ⟨p,hp⟩
    have hd : (2 : ℕ) • p ∈ Fixed W := by
      intro g
      have hz := c.property.2.1 g
      have h : c.val g = (X).ρ g p - p := hp g
      rw [h,nsmul_sub,← map_nsmul,sub_eq_zero] at hz
      exact hz
    let t : HalfPoints W := ⟨p,hd⟩
    obtain ⟨P,hP⟩ := (pointEquivFixed W).surjective (halfDouble W t)
    refine ⟨P,?_⟩
    rw [pointKummer_half W P t (congrArg Subtype.val hP.symm)]
    exact congrArg (classOf W) (Subtype.ext (funext fun g => (hp g).symm))
  · rintro ⟨P,hP⟩
    obtain ⟨t,ht⟩ := halfDouble_surjective W (pointEquivFixed W P)
    rw [← hP,pointKummer_half W P t (congrArg Subtype.val ht),forget_apply,cls_zero]
    exact ⟨t.val,fun _ => rfl⟩

end BSDWeilChatelet
#print axioms BSDWeilChatelet.exactness
