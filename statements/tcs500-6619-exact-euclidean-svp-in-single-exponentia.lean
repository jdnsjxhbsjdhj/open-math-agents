import Mathlib

namespace OMA.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia

/-- Euclidean inner product on `ℚ^m`. -/
def dot {m : ℕ} (u v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, u i * v i

/-- Squared Euclidean norm on `ℚ^m`. -/
def normSq {m : ℕ} (u : Fin m → ℚ) : ℚ :=
  dot u u

/-- Membership in the rank-2 lattice `Λ(b₁, b₂) ⊆ ℚ^m` generated over `ℤ`. -/
def inLattice {m : ℕ} (b₁ b₂ v : Fin m → ℚ) : Prop :=
  ∃ x y : ℤ, ∀ i : Fin m, v i = (x : ℚ) * b₁ i + (y : ℚ) * b₂ i

/-- `v` is an exact shortest nonzero Euclidean vector in `Λ(b₁, b₂)`. -/
def isShortestNonzero {m : ℕ} (b₁ b₂ v : Fin m → ℚ) : Prop :=
  inLattice b₁ b₂ v ∧
  v ≠ 0 ∧
  ∀ w : Fin m → ℚ, inLattice b₁ b₂ w → w ≠ 0 → normSq v ≤ normSq w

/-- Deterministic two-register Lagrange-Gauss lattice reduction with iteration budget `fuel`. -/
def gaussReduce {m : ℕ} : ℕ → (Fin m → ℚ) → (Fin m → ℚ) → (Fin m → ℚ) × (Fin m → ℚ)
  | 0, u, v => (u, v)
  | k + 1, u, v =>
    let q : ℤ := ⌊dot u v / normSq u + 1 / 2⌋
    let v' : Fin m → ℚ := fun i => v i - (q : ℚ) * u i
    if normSq u ≤ normSq v' then (u, v')
    else gaussReduce k v' u

/--
Exact Euclidean SVP for rank-2 rational lattices `Λ(b₁, b₂) ⊆ ℚ^m` (for all `m ≥ 1`):
given linearly independent `b₁, b₂ ∈ ℚ^m` with common denominator `D ≥ 1`, the deterministic
constant-register Lagrange-Gauss algorithm `gaussReduce` terminates in at most `K + 1`
reduction steps whenever `D^2 * ‖b₁‖^2 < 3^K`, and its first output vector is an exact
shortest nonzero vector of `Λ(b₁, b₂)` in Euclidean norm.
-/
theorem main :
    ∀ (m : ℕ) (b₁ b₂ : Fin m → ℚ) (D K : ℕ),
      (∀ c₁ c₂ : ℚ, (∀ i : Fin m, c₁ * b₁ i + c₂ * b₂ i = 0) → c₁ = 0 ∧ c₂ = 0) →
      1 ≤ D →
      (∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * b₁ i = (z : ℚ)) →
      (∀ i : Fin m, ∃ z : ℤ, (D : ℚ) * b₂ i = (z : ℚ)) →
      ((D : ℚ) ^ 2) * normSq b₁ < (3 : ℚ) ^ K →
      isShortestNonzero b₁ b₂ (gaussReduce (K + 1) b₁ b₂).1 := by
  sorry

end OMA.S_tcs500_6619_exact_euclidean_svp_in_single_exponentia
