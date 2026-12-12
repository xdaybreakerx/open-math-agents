import BSDFourCharacters
import BSDThreeCoordinates

/-! Detect a permutation cocycle by the stabilizers of orbit representatives. -/
namespace BSDOrbitCharacters
open MulAction BSDCharacterCount
open scoped Classical
local notation "F" => ZMod 2
variable {G I : Type*} [Group G] [MulAction G I]
local notation "O" => orbitRel.Quotient G I

theorem potential (d : G → I → F)
    (hm : ∀ g h t, d (g*h) t = d g (h • t) + d h t)
    (hz : ∀ q : O, ∀ g : stabilizer G q.out, d g.val q.out = 0) :
    ∃ f : I → F, ∀ g t, d g t = f (g • t) - f t := by
  let π : I → O := Quotient.mk _
  have he (t : I) : ∃ g : G, g • (π t).out = t :=
    Quotient.exact (show π t = π (π t).out from (Quotient.out_eq (π t)).symm)
  choose a ha using he
  have hind (q : O) (g h : G) (hgh : g • q.out = h • q.out) : d g q.out = d h q.out := by
    have hh : h⁻¹*g ∈ stabilizer G q.out := by
      rw [mem_stabilizer_iff, mul_smul, hgh, inv_smul_smul]
    have hj := hm h (h⁻¹*g) q.out
    rw [mul_inv_cancel_left, mem_stabilizer_iff.mp hh, hz q ⟨_,hh⟩, add_zero] at hj
    exact hj
  refine ⟨fun t => d (a t) (π t).out, ?_⟩
  intro g t
  have hq : π (g • t) = π t := orbitRel.Quotient.quotient_smul_eq
  have hg := ha (g • t)
  dsimp only
  rw [hq] at hg ⊢
  rw [hind (π t) (a (g • t)) (g*a t) (by rw [hg,mul_smul,ha]), hm, ha, add_sub_cancel_right]

variable [TopologicalSpace G]
local notation "B" => Multiplicative F
local instance : TopologicalSpace B := ⊥
local instance : DiscreteTopology B := ⟨rfl⟩

noncomputable def record (d : G → I → F) (hc : ∀ t, Continuous (fun g => d g t))
    (hm : ∀ g h t, d (g*h) t = d g (h • t) + d h t) (q : O) :
    Chars (stabilizer G q.out) := by
  let j : stabilizer G q.out →* B := {
    toFun := fun g => Multiplicative.ofAdd (d g.val q.out)
    map_one' := by
      have he := hm 1 1 q.out
      rw [one_mul,one_smul] at he
      exact congrArg Multiplicative.ofAdd (add_left_cancel (he.symm.trans (add_zero _).symm))
    map_mul' := by
      intro g h
      change Multiplicative.ofAdd (d (g.val*h.val) q.out) = _
      rw [hm, mem_stabilizer_iff.mp h.property]
      rfl }
  exact ⟨j, (continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp
    ((hc q.out).comp continuous_subtype_val)⟩

theorem bound [Finite I] {D : Type*} (d : D → G → I → F)
    (hc : ∀ a t, Continuous (fun g => d a g t))
    (hm : ∀ a g h t, d a (g*h) t = d a g (h • t) + d a h t)
    (hi : ∀ a b, (∃ f : I → F, ∀ g t, d a g t - d b g t = f (g • t) - f t) → a = b)
    (hs : ∀ t : I, Finite (Chars (stabilizer G t)) ∧ Nat.card (Chars (stabilizer G t)) ≤ 4) :
    Nat.card D ≤ 4 ^ Nat.card O := by
  let j (a : D) := record (d a) (hc a) (hm a)
  have hinj : Function.Injective j := by
    intro a b he
    apply hi
    apply potential (fun g t => d a g t - d b g t)
    · intro g h t
      rw [hm, hm, add_sub_add_comm]
    · intro q g
      exact sub_eq_zero.mpr (congrArg Multiplicative.toAdd
        (DFunLike.congr_fun (congrArg Subtype.val (congrFun he q)) g))
  let (q : O) := (hs q.out).1
  let := Fintype.ofFinite O
  refine (Nat.card_le_card_of_injective j hinj).trans ?_
  rw [Nat.card_pi, Nat.card_eq_fintype_card (α := O), ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => (hs q.out).2)

end BSDOrbitCharacters
#print axioms BSDOrbitCharacters.bound
