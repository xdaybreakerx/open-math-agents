import BSDResidueFieldNorm
import Mathlib.FieldTheory.Finite.Extension

/-! Descend quadratic point norms from an auxiliary extension of degree seven. -/
namespace BSDOddDescent
open WeierstrassCurve Affine BSDQuadraticNorm
open scoped Classical

variable {F L M : Type*} [Field F] [Field L] [Field M]
variable [Algebra F L] [Algebra F M] [Algebra L M] [IsScalarTower F L M]
variable [DecidableEq F] [DecidableEq L] [DecidableEq M]

omit [DecidableEq F] in
theorem descend [IsGalois L M] (W : Affine F) (P : (W⁄M).Point)
    (h : ∀ g : M ≃ₐ[L] M, Point.map (W' := W) g.toAlgHom P = P) :
    ∃ Q : (W⁄L).Point, Point.baseChange L M (W' := W) Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y hxy =>
    have hf (g : M ≃ₐ[L] M) : g x = x ∧ g y = y := Point.some.inj (h g)
    obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun g => (hf g).1)
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun g => (hf g).2)
    have he := (W.baseChange_nonsingular (Algebra.ofId L M).injective a b).mp hxy
    exact ⟨.some a b he, rfl⟩

omit [DecidableEq F] [DecidableEq L] in
theorem commute [IsCyclic (M ≃ₐ[F] M)] (W : Affine F) (t : M ≃ₐ[F] M) (g : M ≃ₐ[L] M)
    (P : (W⁄M).Point) :
    Point.map (W' := W) t.toAlgHom (Point.map (W' := W) g.toAlgHom P) =
    Point.map (W' := W) g.toAlgHom (Point.map (W' := W) t.toAlgHom P) := by
  let := IsCyclic.commGroup (α := M ≃ₐ[F] M)
  have hc := mul_comm t (g.restrictScalars F)
  have he (x : M) : t (g x) = g (t x) := congrArg (fun u : M ≃ₐ[F] M => u x) hc
  cases P with
  | zero => rfl
  | some x y h => exact Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨he x, he y⟩

omit [DecidableEq F] in
theorem trace_norm [IsGalois L M] [FiniteDimensional L M] [IsCyclic (M ≃ₐ[F] M)]
    (W : Affine F) (t : M ≃ₐ[F] M) (P : (W⁄L).Point) (Q : (W⁄M).Point)
    (hQ : Q + Point.map (W' := W) t.toAlgHom Q = Point.baseChange L M (W' := W) P) :
    ∃ X : (W⁄L).Point, let Y := Point.baseChange L M (W' := W) X
                       Y + Point.map (W' := W) t.toAlgHom Y =
                        Module.finrank L M • Point.baseChange L M (W' := W) P := by
  let f := fun g : M ≃ₐ[L] M => Point.map (W' := W) g.toAlgHom
  let R := ∑ g : M ≃ₐ[L] M, f g Q
  have hf (g : M ≃ₐ[L] M) : f g R = R := by
    unfold R
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro k
    exact Point.map_map k.toAlgHom g.toAlgHom Q
  obtain ⟨X, hx⟩ := descend W R hf
  refine ⟨X, ?_⟩
  dsimp only
  rw [hx]
  unfold R
  rw [map_sum, ← Finset.sum_add_distrib]
  have hterm (g : M ≃ₐ[L] M) :
      f g Q + Point.map (W' := W) t.toAlgHom (f g Q) = Point.baseChange L M (W' := W) P := by
    unfold f
    rw [commute W t g, ← map_add, hQ, Point.map_baseChange]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank]

omit [DecidableEq F] [DecidableEq L] [DecidableEq M] in
theorem lift_involution [Finite F] [Finite L] [Finite M]
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hσ₀ : σ ≠ 1)
    (hdeg : Module.finrank F L = 2) (hodd : Module.finrank L M = 7) :
    ∃ t : M ≃ₐ[F] M, t * t = 1 ∧ t ≠ 1 ∧
      ∀ x : L, t (algebraMap L M x) = algebraMap L M (σ x) := by
  obtain ⟨u, hu⟩ := AlgEquiv.restrictNormalHom_surjective M σ
  have hc : Nat.card (M ≃ₐ[F] M) = 14 := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank F L M, hdeg, hodd]
  have hpow : u ^ 14 = 1 := hc ▸ (pow_card_eq_one' (x := u))
  have hm : AlgEquiv.restrictNormalHom L (u ^ 7) = σ := by
    rw [map_pow, hu, show 7 = 2*3+1 from rfl, pow_succ, pow_mul, sq, hσ, one_pow, one_mul]
  refine ⟨u ^ 7, ?_, ?_, ?_⟩
  · rw [← pow_add]; exact hpow
  · intro he
    rw [he, map_one] at hm
    exact hσ₀ hm.symm
  · intro x
    rw [← hm]
    exact ((u ^ 7).restrictNormal_commutes L x).symm

theorem norm_of_seven [IsGalois F L] [IsGalois L M] [FiniteDimensional L M]
    [IsCyclic (M ≃ₐ[F] M)] (W : Affine F)
    (σ : L ≃ₐ[F] L) (hσ : σ * σ = 1) (hgen : ∀ g : L ≃ₐ[F] L, g = 1 ∨ g = σ)
    (t : M ≃ₐ[F] M) (ht : ∀ x : L, t (algebraMap L M x) = algebraMap L M (σ x))
    (hodd : Module.finrank L M = 7)
    (hbig : ∀ P : (W⁄M).Point, Point.map (W' := W) t.toAlgHom P = P →
      ∃ Q, Q + Point.map (W' := W) t.toAlgHom Q = P) :
    Function.Surjective (pointNorm W σ hσ hgen) := by
  intro P
  let i := Point.baseChange F L (W' := W)
  let j := Point.baseChange L M (W' := W)
  let s := Point.map (W' := W) σ.toAlgHom
  let v := Point.map (W' := W) t.toAlgHom
  have hv (X : (W⁄L).Point) : v (j X) = j (s X) := by
    cases X with
    | zero => rfl
    | some x y h => exact Point.some.injEq _ _ _ _ _ _ |>.mpr ⟨ht x, ht y⟩
  have hs : s (i P) = i P := Point.map_baseChange (W' := W) σ.toAlgHom P
  obtain ⟨Q, hQ⟩ := hbig (j (i P)) ((hv _).trans (congrArg j hs))
  obtain ⟨X, hX⟩ := trace_norm W t (i P) Q hQ
  change j X + v (j X) = Module.finrank L M • j (i P) at hX
  rw [hv, ← map_add, hodd, ← map_nsmul] at hX
  have hj : Function.Injective j := Point.map_injective _
  have hi : Function.Injective i := Point.map_injective _
  refine ⟨X - 3 • i P, hi ?_⟩
  change Point.map (W' := W) (Algebra.ofId F L) _ = _
  rw [baseChange_pointNorm]
  change X - 3 • i P + s (X - 3 • i P) = i P
  rw [map_sub, map_nsmul, hs]
  have h := hj hX
  calc
    _ = X + s X - 6 • i P := by abel
    _ = _ := by rw [h]; abel

end BSDOddDescent
#print axioms BSDOddDescent.norm_of_seven
