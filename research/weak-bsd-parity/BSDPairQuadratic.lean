import BSDSplitEquiv

/-! A translated Hilbert symbol gives a nondegenerate quadratic form in characteristic two. -/
namespace BSDPairQuadratic
open BSDHilbertForm BSDMetabolicParity

local notation "F" => ZMod 2
variable {H V : Type*} [AddCommGroup H] [Module F H] [AddCommGroup V] [Module F V]
  (j : H ≃ₗ[F] V × V) (B : LinearMap.BilinForm F V) (s t : V)

noncomputable def quadratic : QuadraticForm F H :=
  let a := (LinearMap.fst F V V).comp j.toLinearMap
  let b := (LinearMap.snd F V V).comp j.toLinearMap
  let f := (B.flip t).comp a
  let g := (B s).comp b
  LinearMap.BilinMap.toQuadraticMap ((B.comp a b) + f.smulRight f + g.smulRight g)

theorem evaluate (x : H) :
    quadratic j B s t x = B (j x).1 (j x).2 + B (j x).1 t + B s (j x).2 := by
  change B (j x).1 (j x).2 + B (j x).1 t * B (j x).1 t + B s (j x).2 * B s (j x).2 = _
  have he : ∀ a : F, a*a = a := by decide
  rw [he,he]

theorem translated (h : B s t = 0) (x : H) :
    quadratic j B s t x = B ((j x).1 + s) ((j x).2 + t) := by
  rw [evaluate,map_add B,LinearMap.add_apply,map_add,map_add,h,add_zero]

theorem polar (x y : H) : polarForm (quadratic j B s t) x y =
    B (j x).1 (j y).2 + B (j y).1 (j x).2 := by
  change quadratic j B s t (x+y) - quadratic j B s t x - quadratic j B s t y = _
  simp only [evaluate,map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply]
  abel

theorem nondegenerate (h : B.Nondegenerate) : (polarForm (quadratic j B s t)).Nondegenerate := by
  have hl (x : H) (hx : ∀ y, polarForm (quadratic j B s t) x y = 0) : x = 0 := by
    apply j.injective
    rw [map_zero]
    apply Prod.ext
    · apply h.1
      intro v
      have he := hx (j.symm (0,v))
      rw [polar,j.apply_symm_apply] at he
      simpa using he
    · apply h.2
      intro v
      have he := hx (j.symm (v,0))
      rw [polar,j.apply_symm_apply] at he
      simpa using he
  exact ⟨hl,fun x hx => hl x (fun y => by rw [polar,add_comm,← polar]; exact hx y)⟩

end BSDPairQuadratic
#print axioms BSDPairQuadratic.nondegenerate
