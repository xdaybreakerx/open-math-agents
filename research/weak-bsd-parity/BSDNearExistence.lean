import BSDNearSubgroup

/-! Arbitrarily large abscissas via a square root on a neighbourhood of one. -/
namespace BSDNearExistence
open Filter BSDSplitCubic BSDNearArithmetic BSDNearSubgroup BSDLocalDoublingIndex
open scoped Classical Topology
variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]

theorem unbounded (a b c : K) (R : ℝ) : ∃ x y, (model a b c).Equation x y ∧ R < ‖x‖ := by
  let f (t : K) := (1-a*t^2)*(1-b*t^2)*(1-c*t^2)
  have hf : Tendsto f (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt f 0 := by unfold f; fun_prop
    simpa [f] using hc.tendsto
  have hs : HasStrictDerivAt (fun t : K => t^2) 2 1 := by
    simpa using hasStrictDerivAt_pow 2 (1 : K)
  let g := hs.localInverse (fun t : K => t^2) (2 : K) 1 two_ne_zero
  have hg : ∀ᶠ u in 𝓝 (1 : K), (g u)^2 = u := by
    simpa using hs.eventually_right_inverse (two_ne_zero : (2 : K) ≠ 0)
  have hr : ∀ᶠ t in 𝓝 (0 : K), R*‖t‖^2 < 1 := by
    exact (isOpen_lt (by fun_prop : Continuous (fun t : K => R*‖t‖^2))
      continuous_const).mem_nhds (by simp)
  have hev : ∀ᶠ t in 𝓝[≠] (0 : K), t ≠ 0 ∧ (g (f t))^2 = f t ∧ R*‖t‖^2 < 1 := by
    filter_upwards [self_mem_nhdsWithin,(hf.eventually hg).filter_mono nhdsWithin_le_nhds,
      hr.filter_mono nhdsWithin_le_nhds] with t ht he h
    exact ⟨ht,he,h⟩
  obtain ⟨t,ht,he,h⟩ := hev.exists
  refine ⟨1/t^2,g (f t)/t^3,(model_equation_iff _ _ _ _ _).mpr ?_,?_⟩
  · rw [div_pow,he]
    unfold f
    field_simp
  rw [norm_div,norm_one,norm_pow]
  exact (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr ht) 2)).mpr h

end BSDNearExistence
#print axioms BSDNearExistence.unbounded
