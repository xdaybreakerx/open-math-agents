import BSDSplitReal

/-! An index calculation on a finite-index subgroup free of rational two-torsion. -/
namespace BSDLocalDoublingIndex
open AddSubgroup

variable {G : Type*} [AddCommGroup G] (U : AddSubgroup G)

abbrev dbl (G : Type*) [AddCommGroup G] : G →+ G := nsmulAddMonoidHom (2 : ℕ)

theorem index_formula (hf : U.index ≠ 0)
    (h : ∀ x ∈ U, (2 : ℕ) • x = 0 → x = 0) :
    (dbl G).range.index = (U.map (dbl G)).relIndex U * Nat.card (dbl G).ker := by
  let m := dbl G
  have hle : U.map m ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact U.nsmul_mem hx 2
  have he : U.addSubgroupOf m.ker = ⊥ := by
    apply bot_unique
    intro x hx
    exact AddSubgroup.mem_bot.mpr (Subtype.ext (h x.val hx x.property))
  have hk : U.relIndex (U ⊔ m.ker) = Nat.card m.ker := by
    rw [relIndex_sup_left,relIndex,he,index_bot]
  have h₁ := relIndex_mul_index (show U ≤ U ⊔ m.ker from le_sup_left)
  rw [hk] at h₁
  have h₂ := relIndex_mul_index hle
  rw [index_map,← h₁] at h₂
  have hn : (U ⊔ m.ker).index ≠ 0 := fun hz => hf (by rw [← h₁,hz,mul_zero])
  apply mul_right_cancel₀ hn
  change m.range.index * _ = (U.map m).relIndex U * Nat.card m.ker * _
  rw [mul_assoc, h₂,mul_comm]

theorem lower (hf : U.index ≠ 0) (hg : (dbl G).range.index ≠ 0)
    (h : ∀ x ∈ U, (2 : ℕ) • x = 0 → x = 0) (ht : 4 ≤ Nat.card (dbl G).ker) :
    4 ≤ (dbl G).range.index ∧
    (¬ U ≤ U.map (dbl G) → 8 ≤ (dbl G).range.index) := by
  rw [index_formula U hf h] at hg ⊢
  have hn : (U.map (dbl G)).relIndex U ≠ 0 := left_ne_zero_of_mul hg
  constructor
  · exact (show 4 = 1*4 by decide).le.trans (Nat.mul_le_mul (by omega) ht)
  intro he
  have hh := mt relIndex_eq_one.mp he
  exact (show 8 = 2*4 by decide).le.trans (Nat.mul_le_mul (by omega) ht)


open BSDSplitCubic WeierstrassCurve Affine
open scoped Classical

theorem four {K : Type*} [Field K] [CharZero K] {a b c : K} [(model a b c).IsElliptic]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card (dbl (model a b c).Point).ker = 4 := by
  let A := firstTorsion a b c
  let B := secondTorsion a b c
  let C : TwoTorsion a b c := ⟨thirdRoot a b c,rootPoint_double a b c _ _⟩
  have hA : A ≠ 0 := fun h => Point.some_ne_zero _ (congrArg Subtype.val h)
  have hB : B ≠ 0 := fun h => Point.some_ne_zero _ (congrArg Subtype.val h)
  have hC : C ≠ 0 := fun h => Point.some_ne_zero _ (congrArg Subtype.val h)
  have hAB : A ≠ B := fun h => hab (Point.some.inj (congrArg Subtype.val h)).1
  have hAC : A ≠ C := fun h => hac (Point.some.inj (congrArg Subtype.val h)).1
  have hBC : B ≠ C := fun h => hbc (Point.some.inj (congrArg Subtype.val h)).1
  let S : Finset (TwoTorsion a b c) := {A,B,C,0}
  have hs : (↑S : Set (TwoTorsion a b c)) = Set.univ := by
    ext x
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,Set.mem_univ,iff_true]
    rcases two_torsion_cases a b c x.val x.property with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
  change Nat.card (TwoTorsion a b c) = 4
  rw [← Nat.card_univ,← hs]
  simp [S,hA,hB,hC,hAB,hAC,hBC]

end BSDLocalDoublingIndex
#print axioms BSDLocalDoublingIndex.lower
#print axioms BSDLocalDoublingIndex.four
