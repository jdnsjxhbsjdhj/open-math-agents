import Mathlib

namespace OMA.S_mo_352632

/- Distribution constraint for the finite group model of oriented homotopy spheres. Assuming the embedding dimension of a connected sum is at most the maximum and the identity minimizes dimension, cumulative counts above the minimum divide all later counts and the group order. Inverse closure follows from finiteness. The geometric connected-sum construction and numerical dimensions are not proved. -/

variable {G : Type} [Group G] [Finite G]

def level (k : G → ℕ) (n : ℕ) := {x : G // k x ≤ n}

theorem main : ∀ (G : Type) [Group G] [Finite G] (k : G → ℕ)
    (_ : ∀ x y, k (x*y) ≤ max (k x) (k y))
    (m n : ℕ) (_ : k 1 ≤ m) (_ : m ≤ n),
    Nat.card (level k m) ∣ Nat.card (level k n) ∧
    Nat.card (level k n) ∣ Nat.card G := by sorry

end OMA.S_mo_352632
