import BSDNearSlope

/-! Bounded representatives of distinct cosets cannot accumulate at a smooth point. -/
namespace BSDNearCompact
open BSDSplitCubic BSDNearArithmetic BSDNearSubgroup BSDNearSlope WeierstrassCurve Affine
open Filter Metric
open scoped Classical Topology
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [ProperSpace K]
variable {a b c : K} [(model a b c).IsElliptic] {R : ℝ}
local notation "W" => (model a b c)

omit [IsUltrametricDist K] [ProperSpace K] in
theorem limit_impossible {x y z w m : ℕ → K} {u v r : K}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (hz : Tendsto z atTop (𝓝 u)) (hw : Tendsto w atTop (𝓝 v))
    (hm : Tendsto m atTop (𝓝 r))
    (he : ∀ n, (W).Equation (x n) (y n))
    (hs : ∀ n, m n*(x n-z n) = y n+w n ∧ m n*(y n-w n) = D a b c (x n) (z n)) : False := by
  have huv : (W).Equation u v := by
    rw [model_equation_iff]
    refine tendsto_nhds_unique_of_eventuallyEq (hy.pow 2)
      (((hx.sub_const a).mul (hx.sub_const b)).mul (hx.sub_const c)) ?_
    exact Eventually.of_forall (fun n => (model_equation_iff _ _ _ _ _).mp (he n))
  have h₁ : r*(u-u) = v+v := tendsto_nhds_unique_of_eventuallyEq (hm.mul (hx.sub hz)) (hy.add hw)
    (Eventually.of_forall (fun n => (hs n).1))
  have hd : Tendsto (fun n => D a b c (x n) (z n)) atTop (𝓝 (D a b c u u)) := by
    unfold D
    exact ((((hx.pow 2).add (hx.mul hz)).add (hz.pow 2)).sub
      ((hx.add hz).const_mul _)).add_const _
  have h₂ : r*(v-v) = D a b c u u := tendsto_nhds_unique_of_eventuallyEq (hm.mul (hy.sub hw)) hd
    (Eventually.of_forall (fun n => (hs n).2))
  rw [sub_self,mul_zero] at h₁ h₂
  exact no_diagonal huv h₁.symm h₂.symm

theorem impossible (h : Bound a b c R) (x y : ℕ → K)
    (he : ∀ n, (W).Nonsingular (x n) (y n)) (hx : ∀ n, ‖x n‖ ≤ R)
    (hd : ∀ n k, n ≠ k →
      Point.some _ _ (he n) - Point.some _ _ (he k) ∉ group h) : False := by
  have hy (n : ℕ) : ‖y n‖ ≤ R^3+1 := by
    nlinarith [ordinate h (hx n) (he n).1,sq_nonneg (‖y n‖-1)]
  have hk := (isCompact_closedBall (0 : K) R).prod (isCompact_closedBall (0 : K) (R^3+1))
  let p (n : ℕ) := (x n,y n)
  have hp (n : ℕ) : p n ∈ closedBall 0 R ×ˢ closedBall 0 (R^3+1) :=
    ⟨by simpa [p,mem_closedBall] using hx n,by simpa [p,mem_closedBall] using hy n⟩
  obtain ⟨⟨u,v⟩,_,φ,hφ,hp'⟩ := hk.tendsto_subseq hp
  have h₁ : Tendsto (fun n => x (φ n)) atTop (𝓝 u) := (continuous_fst.tendsto (u,v)).comp hp'
  have h₂ : Tendsto (fun n => y (φ n)) atTop (𝓝 v) := (continuous_snd.tendsto (u,v)).comp hp'
  have h₃ := h₁.comp (tendsto_add_atTop_nat 1)
  have h₄ := h₂.comp (tendsto_add_atTop_nat 1)
  choose m hm hs using fun n => BSDNearSlope.bounded h (he := he (φ n)) (hf := he (φ (n+1))) (hx (φ n)) (hx (φ (n+1)))
    (hd _ _ (hφ (Nat.lt_succ_self n)).ne)
  have hq (n : ℕ) : m n ∈ closedBall 0 R := by simpa [mem_closedBall] using hm n
  obtain ⟨r,_,ψ,hψ,hr⟩ := (isCompact_closedBall (0 : K) R).tendsto_subseq hq
  exact limit_impossible (h₁.comp hψ.tendsto_atTop) (h₂.comp hψ.tendsto_atTop)
    (h₃.comp hψ.tendsto_atTop) (h₄.comp hψ.tendsto_atTop) hr
    (fun n => (he (φ (ψ n))).1) (fun n => hs (ψ n))

theorem seq_nonzero (A : Type*) [Zero A] [Infinite A] :
    ∃ j : ℕ → A, Function.Injective j ∧ ∀ n, j n ≠ 0 := by
  let j := Infinite.natEmbedding A
  by_cases h : ∃ k, j k = 0
  · obtain ⟨k,hk⟩ := h
    exact ⟨fun n => j (k+n+1),fun _ _ he => by have := j.injective he; omega,
      fun n he => by have := j.injective (he.trans hk.symm); omega⟩
  push Not at h
  exact ⟨j,j.injective,h⟩

theorem finite_index (h : Bound a b c R) : (group h).index ≠ 0 := by
  let U := group h
  suffices Finite ((W).Point ⧸ U) from Nat.card_pos.ne'
  by_contra hf
  let : Infinite ((W).Point ⧸ U) := ⟨hf⟩
  obtain ⟨j,hj,hn⟩ := seq_nonzero ((W).Point ⧸ U)
  let π := QuotientAddGroup.mk' U
  have hrep (n : ℕ) : ∃ (x y : K) (he : (W).Nonsingular x y),
      ‖x‖ ≤ R ∧ π (.some x y he) = j n := by
    obtain ⟨P,hP⟩ := QuotientAddGroup.mk'_surjective U (j n)
    have hp : P ∉ U := fun hm => hn n (hP.symm.trans ((QuotientAddGroup.eq_zero_iff _).mpr hm))
    cases P with
    | zero => exact (hp U.zero_mem).elim
    | some x y he => exact ⟨x,y,he,le_of_not_gt hp,hP⟩
  choose x y he hx hπ using hrep
  apply impossible h x y he hx
  intro n k hn he'
  apply hn
  apply hj
  rw [← hπ n,← hπ k]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr he'

end BSDNearCompact
#print axioms BSDNearCompact.finite_index
