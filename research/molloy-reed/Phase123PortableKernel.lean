import KernelSwapInterface

/-! Flat kernel-recoloring statement suitable for a registered reduction. -/

namespace MolloyReed.Phase123PortableKernel

open scoped Classical Finset
open KernelSwapInterface

/-- Conditional kernel recoloring, stated using only the input graph,
colors, donor lists, and the probability budget. -/
def H2 : Prop :=
∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Option (Fin (d + 1))) (r : V → Fin (d + 1)) (e : V → V → Fin (d + 1))
    (T : Finset V) (L : T → Finset V) (F : Finset ((T × V) × (T × V)))
    (l m s : ℕ) (p n z : ℝ),
    let N := fun v => G.neighborFinset v
    let A := fun v w => ({(v, r w), (w, r v)} : Finset (V × Fin (d + 1)))
    let J := fun (f : V → Option (Fin (d + 1))) u => (N u).filter fun v => f v = some (e u v)
    let P := fun (f : V → Option (Fin (d + 1))) => ∀ v w a, G.Adj v w → f v = some a → f w ≠ some a
    P c → (∀ t : T, c t = none) →
    (∀ t : T, ∀ w ∈ L t, c w = some (r w) ∧ r t ≠ r w ∧
      ∀ a ∈ A t w, ∀ v, G.Adj a.1 v → v ≠ w → c v ≠ some a.2) →
    (∀ f ∈ F, f.1.1 ≠ f.2.1) →
    (∀ t u : T, t ≠ u → ∀ w ∈ L t, ∀ v ∈ L u,
      (w = v ∨ ∃ a ∈ A t w, ∃ b ∈ A u v,
        (G.Adj a.1 b.1 ∧ a.2 = b.2) ∨
        ∃ x, G.Adj x a.1 ∧ G.Adj x b.1 ∧ a.2 = e x a.1 ∧ b.2 = e x b.1) →
      ((t,w),(u,v)) ∈ F) →
    0 < l → (∀ t, l ≤ #(L t)) → (∀ w, #(Finset.univ.filter fun t => w ∈ L t) ≤ m) →
    0 ≤ p → p ≤ 1/2 → 0 ≤ n → n ≤ 1/2 →
    (∀ t : T, (#(Finset.univ.filter fun a : F => t = a.val.1.1 ∨ t = a.val.2.1) : ℝ)*p +
      (#(Finset.univ.filter fun v => (L t ∩ N v).Nonempty) : ℝ)*n ≤ z) →
    (1/(l:ℝ))^2 ≤ p * Real.exp (-4*z) →
    (∀ v, Real.exp ((Real.exp 1 - 1) * ((#(N v) : ℝ) * m / l) - ((s + 1 : ℕ) : ℝ)) ≤
      n * Real.exp (-2*(#(Finset.univ.filter fun t => (L t ∩ N v).Nonempty):ℝ)*z)) →
    ∃ f w, P f ∧ Set.InjOn w (T : Set V) ∧
      (∀ t : T, w t ∈ L t ∧ f t = some (r (w t)) ∧ f (w t) = some (r t)) ∧
      (∀ v ∉ T ∪ T.image w, f v = c v) ∧
      (∀ u, #(J f u) ≤ #(J c u)+2) ∧
      ∀ u, #((N u).filter fun v => ∃ a, c v = some a ∧ f v ≠ some a) ≤ s

set_option maxHeartbeats 1000000 in
theorem kernel_solution : H2 := by
  classical
  intro V _ _ G _ d c r e T L F l m s p n z
  dsimp only
  intro hProper hTarget hSafe hDiff hCover hl hSize hFreq hp hpHalf hn hnHalf hLoad hPair hNeighbors
  have hContains : badPairs G e r T L ⊆ F := by
    intro a ha
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact hCover _ _ ha.1 _ ha.2.1 _ ha.2.2.1 ha.2.2.2
  obtain ⟨f, w, hP, hDistinct, hSwap, hKeep, hReject, hLoss⟩ :=
    exists_bounded_swappedPaint e r c hProper T L hTarget hSafe F hContains hDiff
      l m s hl hSize hFreq p n z hp hpHalf hn hnHalf hLoad hPair hNeighbors
  refine ⟨f, w, hP, hDistinct, hSwap, hKeep, hReject, fun u => ?_⟩
  have hSame : ((G.neighborFinset u).filter fun v => ∃ a, c v = some a ∧ f v ≠ some a) =
      changedColoredVertices (G.neighborFinset u) c f := by
    ext v
    simp only [changedColoredVertices, Finset.mem_filter]
  exact hSame ▸ hLoss u

end MolloyReed.Phase123PortableKernel
