import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace MolloyReed

open Finset

/-- Each distinct color appearing twice under `c` pays for one permanently
unused color in the palette, provided the neighborhood size is at most the
palette size. The argument holds for every extension `p` of `c`. -/
theorem persistent_reserve_of_repeated_colors {V P : Type*}
    [DecidableEq V] [DecidableEq P] [Fintype P]
    (neighbors : Finset V) (c p : V → Option P) (repeated : Finset P)
    (extension : ∀ v a, c v = some a → p v = some a)
    (size : neighbors.card ≤ Fintype.card P)
    (witnesses : ∀ a ∈ repeated, ∃ v ∈ neighbors, ∃ w ∈ neighbors,
      v ≠ w ∧ c v = some a ∧ c w = some a) :
    repeated.card ≤ {a : P | ∀ v ∈ neighbors, p v ≠ some a}.ncard := by
  classical
  have hPair (a : {a // a ∈ repeated}) : ∃ v w : V,
      v ∈ neighbors ∧ w ∈ neighbors ∧ v ≠ w ∧
        c v = some a.val ∧ c w = some a.val := by
    obtain ⟨v, hv, w, hw, hne, hvc, hwc⟩ := witnesses a.val a.property
    exact ⟨v, w, hv, hw, hne, hvc, hwc⟩
  choose first second h using hPair
  let omitted := repeated.attach.image first
  have hInj : Function.Injective first := by
    intro a b hab
    apply Subtype.ext
    exact Option.some.inj ((h a).2.2.2.1.symm.trans
      ((congrArg c hab).trans (h b).2.2.2.1))
  have hCard : omitted.card = repeated.card := by
    rw [show omitted = repeated.attach.image first from rfl,
      Finset.card_image_of_injective _ hInj, Finset.card_attach]
  have hOmitted : omitted ⊆ neighbors := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact (h a).1
  have hSecond (a : {a // a ∈ repeated}) : second a ∉ omitted := by
    intro hmem
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
    have hab : a = b := Subtype.ext <| Option.some.inj <|
      (h a).2.2.2.2.symm.trans ((congrArg c hb.symm).trans (h b).2.2.2.1)
    exact (h a).2.2.1 (hab ▸ hb)
  let used := (Finset.univ : Finset P).filter fun a => ∃ v ∈ neighbors, p v = some a
  let someEmbedding : P ↪ Option P := ⟨some, fun _ _ h => Option.some.inj h⟩
  have hUsed : used.map someEmbedding ⊆ (neighbors \ omitted).image p := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v, hv, hpv⟩ := (Finset.mem_filter.mp ha).2
    by_cases homit : v ∈ omitted
    · obtain ⟨b, _, hb⟩ := Finset.mem_image.mp homit
      have hpFirst : p (first b) = some b.val := extension _ _ (h b).2.2.2.1
      have hab : b.val = a := Option.some.inj (hpFirst.symm.trans ((congrArg p hb).trans hpv))
      exact Finset.mem_image.mpr ⟨second b,
        Finset.mem_sdiff.mpr ⟨(h b).2.1, hSecond b⟩,
        (extension _ _ (h b).2.2.2.2).trans (congrArg some hab)⟩
    · exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, homit⟩, hpv⟩
  have hCount : used.card ≤ (neighbors \ omitted).card := by
    simpa using (Finset.card_le_card hUsed).trans Finset.card_image_le
  have hSubtract : (neighbors \ omitted).card + repeated.card = neighbors.card := by
    rw [← hCard, Finset.card_sdiff_add_card_eq_card hOmitted]
  have hAvail : (↑(usedᶜ) : Set P) = {a : P | ∀ v ∈ neighbors, p v ≠ some a} := by
    ext a
    simp [used]
  rw [← hAvail, Set.ncard_coe_finset, Finset.card_compl]
  omega

/-- The repeated colors of Phase 3 give a reserve of at least the same size
in every extension of the partial coloring. -/
theorem graph_reserve_from_repeated_colors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (regular : G.IsRegularOfDegree d)
    (c : V → Option (Fin (d + 1))) {reserve : ℕ}
    (repeats : ∀ v, c v = none → ∃ repeated : Finset (Fin (d + 1)),
      reserve ≤ repeated.card ∧
      ∀ a ∈ repeated, ∃ w ∈ G.neighborFinset v, ∃ x ∈ G.neighborFinset v,
        w ≠ x ∧ c w = some a ∧ c x = some a) :
    ∀ p : V → Option (Fin (d + 1)), (∀ v a, c v = some a → p v = some a) →
      ∀ v, p v = none → reserve ≤ {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  intro p hExtension v hp
  have hc : c v = none := by
    cases h : c v with
    | none => rfl
    | some a => have := hExtension v a h; simp [hp] at this
  obtain ⟨repeated, count, witnesses⟩ := repeats v hc
  have degreeBound : (G.neighborFinset v).card ≤ Fintype.card (Fin (d + 1)) := by
    rw [G.card_neighborFinset_eq_degree, regular.degree_eq, Fintype.card_fin]
    exact Nat.le_succ d
  exact count.trans (by
    simpa only [G.mem_neighborFinset] using
      persistent_reserve_of_repeated_colors (G.neighborFinset v) c p repeated hExtension degreeBound witnesses)

/-- The square-root bound of the sparsification phase is eventually less
than half of any fixed positive linear reserve of colors. -/
theorem sparse_neighborhood_below_reserve_at {d k divisor : ℕ} (positive : 0 < divisor)
    (large : (2 * divisor + 1) ^ 2 ≤ d) (sparse : k ≤ d.sqrt) : 2 * k < d / divisor := by
  have hSqrt : 2 * divisor + 1 ≤ d.sqrt := Nat.le_sqrt'.mpr large
  have hSquare : (2 * divisor + 1) * d.sqrt ≤ d :=
    (Nat.mul_le_mul_right d.sqrt hSqrt).trans (Nat.sqrt_le d)
  have hDiv : 2 * d.sqrt + 1 ≤ d / divisor := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    calc
      (2 * d.sqrt + 1) * divisor = 2 * divisor * d.sqrt + divisor := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 2]
      _ ≤ (2 * divisor + 1) * d.sqrt := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left (by omega) _
      _ ≤ d := hSquare
  omega

theorem sparse_neighborhood_below_reserve {d k : ℕ}
    (large : 2049 ^ 2 ≤ d) (sparse : k ≤ d.sqrt) : 2 * k < d / 1024 :=
  sparse_neighborhood_below_reserve_at (by decide) large sparse

end MolloyReed
