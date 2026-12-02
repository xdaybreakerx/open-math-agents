import Mathlib

namespace OMA.S_mse_3550096

/-- Counterexamples to the order-p proportion bound, with denominators
cleared and the identity excluded from the count of elements of order p. -/
def CounterexampleOrders : Set ℕ :=
  {n | ∃ (G : Type) (_ : Group G) (_ : Finite G) (p : ℕ),
    Nat.card G = n ∧ Nat.Prime p ∧ (∃ x : G, x ^ p ≠ 1) ∧
    (p ^ 2 - (p - 1)) * n < p ^ 2 * Nat.card {x : G // orderOf x = p}}

/-- Is the known order 5^46 the minimum possible order of a counterexample
to the folklore bound on elements of order p?
Source: https://math.stackexchange.com/questions/3550096
Known construction: https://www.sciencedirect.com/science/article/pii/S0021869309002099 -/
theorem main : IsLeast CounterexampleOrders (5 ^ 46) := by
  sorry

end OMA.S_mse_3550096
