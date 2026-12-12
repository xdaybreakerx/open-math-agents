import BSDCharacterCount
import BSDRamifiedPadic

/-! Four distinct quadratic characters over an odd p-adic field. -/
namespace BSDFourCharacters
open BSDCharacterCount BSDQuadraticCharacters BSDRamifiedPadic
open scoped Classical Padic

private theorem four {G : Type*} [CommGroup G] [Finite G] {a b : G}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : a*b ≠ 1) (hs : a^2 = 1) : 4 ≤ Nat.card G := by
  have h : a ≠ b := by rintro rfl; exact hc (pow_two a ▸ hs)
  let s : Finset G := {1,a,b,a*b}
  have he : s.card = 4 := by
    simp [s, ha.symm, hb.symm, hc.symm, h, ha, hb]
  let := Fintype.ofFinite G
  rw [← he, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ s

variable {p : ℕ} [Fact p.Prime]
local notation "I" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "i" => (algebraMap I K)

theorem lower (hp : p ≠ 2) : 4 ≤ Nat.card (SquareClasses K) := by
  let := (BSDSquareBound.padic hp (RingEquiv.refl K) K).1
  have hn : ¬ Function.Surjective (fun x : ZMod p => x^2) := by
    intro h
    have he : (-1 : ZMod p) = 1 := (Finite.injective_iff_surjective.mpr h) (by simp)
    have hz : (2 : ZMod p) = 0 := by linear_combination -he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  let t : I := z.val
  have ht : PadicInt.toZMod t = z := by simp [t]
  have hu : IsUnit t := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, ht]
    exact fun h => hz 0 (by simp [h])
  let u := hu.unit
  let a := Units.map (i).toMonoidHom u
  let b := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let q := QuotientGroup.mk' ((powMonoidHom 2 : Kˣ →* Kˣ).range)
  have ns (w : Kˣ) (h : ∀ x : K, x^2 ≠ w.val) : q w ≠ 1 := by
    intro he
    obtain ⟨x,hx⟩ := (QuotientGroup.eq_one_iff w).mp he
    exact h x.val (congrArg Units.val hx)
  have odd (v : Iˣ) (x : K) : x^2 ≠ i (radicand v) := by
    intro he
    have hv := congrArg Padic.valuation he
    rw [Padic.valuation_pow, radicand_valuation] at hv
    omega
  apply four (a := q a) (b := q b)
  · exact ns a (BSDUnramifiedPadic.nonsquare_of_nonsquare_residue t (ht.symm ▸ hz))
  · apply ns
    simpa [radicand, b] using odd 1
  · rw [← map_mul]
    apply ns
    simpa [radicand, b, a, mul_comm] using odd u
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩

open scoped Classical in
theorem chars_lower {M : Type*} [Field M] [CharZero M] (hp : p ≠ 2) (e : M ≃+* K) :
    let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    4 ≤ Nat.card (Chars (AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M)) := by
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let := (BSDSquareBound.padic hp e M).1
  have hl := (lower hp).trans (BSDSquareBound.transfer e.symm)
  obtain ⟨j⟩ := continuous_characters_embed_in_square_classes (F := M) (L := AlgebraicClosure M)
  let := Finite.of_injective j j.injective
  choose χ b hb using (fun a : Mˣ => from_unit a)
  choose f hf using (QuotientGroup.mk'_surjective ((powMonoidHom 2 : Mˣ →* Mˣ).range))
  apply hl.trans
  apply Nat.card_le_card_of_injective (fun x => χ (f x))
  intro x y he
  change χ (f x) = χ (f y) at he
  have hx := hb (f x)
  rw [he] at hx
  exact (hf x).symm.trans ((eq_square_class_of_same_character hx (hb (f y))).trans (hf y))

end BSDFourCharacters
#print axioms BSDFourCharacters.chars_lower
