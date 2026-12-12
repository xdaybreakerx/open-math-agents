import BSDSplitConic
import BSDOrbitDimension

/-! The component of an elliptic cocycle indexed by a root of the cubic. -/
namespace BSDSplitCharacter
open BSDTwoKummer BSDThreeCoordinates WeierstrassCurve Affine BSDSplitCubic
open BSDQuadraticCharacters BSDSplitConic BSDContinuousCohomology CategoryTheory TopRep
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (W : Affine K) [W.IsElliptic]
local notation "Ω" => AlgebraicClosure K
local notation "i" => (algebraMap K Ω)
local notation "G" => (Ω ≃ₐ[K] Ω)
local notation "F" => ZMod 2
local notation "B" => Multiplicative F

def tag {L : Type*} [Field L] {E : Affine L} (a : L) (P : E.Point) : Prop :=
  P = 0 ∨ ∃ h : E.Nonsingular a 0, P = Point.some a 0 h

def Witness (a : K) (C : cocycles W) (u : Kˣ) : Prop :=
  ∃ z : Ω, z^2 = i u.val ∧ ∀ g : G, g z = z ↔ tag (E := W⁄Ω) (i a) (C.val g)

theorem scalar {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (a b c : L) [(model a b c).IsElliptic] (hab : a ≠ b) :
    ∃ χ : TwoTorsion a b c →+ F, χ ≠ 0 ∧ χ (firstTorsion a b c) = 0 := by
  let t : Pts (TwoTorsion a b c) :=
    ⟨firstTorsion a b c, fun h => Point.some_ne_zero _ (congrArg Subtype.val h)⟩
  have hc : Nat.card (TwoTorsion a b c) = 4 := BSDFourPoints.count (model a b c)
  have ht (x : TwoTorsion a b c) : (2 : ℕ) • x = 0 := Subtype.ext x.property
  let χ : TwoTorsion a b c →+ F :=
    ⟨⟨bit t.val,by simp [bit]⟩,bit_add hc ht t⟩
  refine ⟨χ, ?_, by change bit t.val _ = 0; simp [bit,t]⟩
  intro he
  have hz := DFunLike.congr_fun he (secondTorsion a b c)
  change bit (firstTorsion a b c) (secondTorsion a b c) = 0 at hz
  have hn : secondTorsion a b c ≠ 0 := fun h => Point.some_ne_zero _ (congrArg Subtype.val h)
  have hne : secondTorsion a b c ≠ firstTorsion a b c := by
    intro h
    exact hab.symm (Point.some.inj (congrArg Subtype.val h)).1
  simp [bit, hn, hne] at hz

variable {a b c : K} (hW : W = model a b c)
local notation "V" => (model (i a) (i b) (i c))

omit [CharZero K] in
theorem eqn (hW : W = model a b c) : W⁄Ω = V := by
  subst W
  exact model_baseChange a b c

include hW in
omit [CharZero K] in
theorem equivariant (g : G) (Q : W.galoisRepresentation) :
    pointModelCongr (eqn W hW) (W.galoisRepresentation.ρ g Q) =
      splitPointMap a b c g (pointModelCongr (eqn W hW) Q) := by
  subst W
  change pointModelCongr (model_baseChange a b c) (Point.map (W' := model a b c) g.toAlgHom Q) = _
  unfold splitPointMap
  exact congrArg (fun P => pointModelCongr (model_baseChange a b c)
    (Point.map (W' := model a b c) g.toAlgHom P)) (pointModelCongr_symm_apply (model_baseChange a b c) Q).symm

include hW in
theorem fixed (g : G) (P : TwoPoints W) : W.galoisRepresentation.ρ g P.val = P.val := by
  let := (show (V).IsElliptic from (eqn W hW) ▸
    (inferInstanceAs (W.map i).IsElliptic))
  let e := pointModelCongr (eqn W hW)
  let T : TwoTorsion (i a) (i b) (i c) :=
    ⟨e P.val, by change (2 : ℕ) • e P.val = 0
                 exact (map_nsmul e 2 P.val).symm.trans
                   ((congrArg e (show (2 : ℕ) • P.val = 0 from P.property)).trans (map_zero e))⟩
  exact e.injective ((equivariant W hW g _).trans (splitPointMap_fixes_two_torsion a b c g T))

theorem tag_congr {L : Type*} [Field L] {E E' : Affine L} (e : E = E') (s : L) (P : E.Point) :
    tag s (pointModelCongr e P) ↔ tag s P := by
  subst E'
  rfl

theorem tag_iff {L : Type*} [Field L] {a b c : L} [(model a b c).IsElliptic]
    (T : (model a b c).Point) :
    tag a T ↔ T = 0 ∨ T = firstRoot a b c := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨_,rfl⟩
    rfl
  · rintro rfl
    exact ⟨_,rfl⟩

theorem fixed_iff {χ : Character K Ω} {u : Kˣ} {z : Ωˣ}
    (hz : Represents χ u z) (g : G) : g z.val = z.val ↔ χ g = 1 := by
  rw [hz.2]
  by_cases h : χ g = 1
  · simp [sign,h]
  have hn : -(z : Ω) ≠ z := fun he => z.ne_zero ((mul_eq_zero.mp
    (show (2 : Ω)*z.val = 0 by linear_combination -he)).resolve_left two_ne_zero)
  simp [sign,h,hn]

include hW in
theorem exists_witness (hab : a ≠ b) (C : cocycles W) : ∃ u, Witness W a C u := by
  let := (show (V).IsElliptic from (eqn W hW) ▸ (inferInstanceAs (W.map i).IsElliptic))
  let e := pointModelCongr (eqn W hW)
  let d (g : G) : TwoPoints W := ⟨C.val g,C.property.2.1 g⟩
  let T (P : TwoPoints W) : TwoTorsion (i a) (i b) (i c) :=
    ⟨e P.val,(map_nsmul e 2 P.val).symm.trans
      ((congrArg e (show (2 : ℕ) • P.val = 0 from P.property)).trans (map_zero e))⟩
  have hab' := (algebraMap K Ω).injective.ne hab
  obtain ⟨χ,hn,ht⟩ := scalar (i a) (i b) (i c) hab'
  let ψ : Character K Ω := {
    toFun := fun g => Multiplicative.ofAdd (χ (T (d g)))
    map_one' := by
      have he := C.property.2.2 1 1
      rw [one_mul,map_one] at he
      have hz : C.val 1 = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
      have hh : T (d 1) = 0 := Subtype.ext ((congrArg e hz).trans (map_zero e))
      rw [hh,map_zero]
      rfl
    map_mul' := by
      intro g g'
      have he : C.val (g*g') = C.val g + C.val g' :=
        (C.property.2.2 g g').trans (congrArg (C.val g + ·) (fixed W hW g (d g')))
      have hh : T (d (g*g')) = T (d g) + T (d g') :=
        Subtype.ext ((congrArg e he).trans (map_add e _ _))
      rw [hh,map_add]
      rfl }
  have hc : @Continuous _ _ _ ⊥ ψ := by
    let : TopologicalSpace B := ⊥
    let : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
    have hd : Continuous d := C.property.1.subtype_mk _
    exact (continuous_of_discreteTopology (f := fun x => Multiplicative.ofAdd (χ (T x)))).comp hd
  obtain ⟨u,z,hz⟩ := exists_representation ψ hc
  refine ⟨u,z.val,hz.1,?_⟩
  intro g
  rw [fixed_iff hz]
  exact (scalar_zero_iff_first _ _ _ hab' χ hn ht (T (d g))).trans
    ((tag_iff (T (d g)).val).symm.trans (tag_congr (eqn W hW) (i a) (C.val g)))

end BSDSplitCharacter
#print axioms BSDSplitCharacter.exists_witness
