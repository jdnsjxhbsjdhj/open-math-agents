import Mathlib

/-!
# Split and Non-Split Quadratic Tori as Commutative Subgroups of `GL_n`

Source: https://mathoverflow.net/questions/282717 (question body on special
points of Hodge-type Shimura varieties, whose Mumford–Tate group is a torus).

This statement formalizes two exact algebraic-torus facts over any field `F`:
1. **Diagonal torus and its conjugates:** any two diagonal matrices
   `Matrix (Fin n) (Fin n) F` commute, and hence any two matrices simultaneously
   conjugable to diagonal matrices (`P * D₁ * Q` and `P * D₂ * Q` with
   `P * Q = 1` and `Q * P = 1`) commute.
2. **Non-split quadratic torus `Res_{F(√d)/F} 𝔾_m ↪ GL_2(F)`:** for any `d : F`
   that is not a square in `F` (`∀ x : F, x ^ 2 ≠ d`), the matrices
   `M(a, b) = !![a, b * d; b, a]` satisfy:
   - closure under multiplication:
     `M(a₁, b₁) * M(a₂, b₂) = M(a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + a₂ * b₁)`,
   - commutativity: `M(a₁, b₁) * M(a₂, b₂) = M(a₂, b₂) * M(a₁, b₁)`,
   - determinant `M(a, b).det = a ^ 2 - d * b ^ 2`, and
   - every nonzero pair `(a, b) ≠ (0, 0)` gives an invertible matrix with
     explicit inverse `(a ^ 2 - d * b ^ 2)⁻¹ • M(a, -b)`.

What is not formalized: Mumford–Tate groups of Hodge structures, Shimura data,
or reduction modulo `v` of special and generic abelian varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_282717

theorem main : (∀ (F : Type) [Field F] (n : ℕ) (d₁ d₂ : Fin n → F) (P Q : Matrix (Fin n) (Fin n) F), P * Q = 1 → Q * P = 1 → (P * Matrix.diagonal d₁ * Q) * (P * Matrix.diagonal d₂ * Q) = (P * Matrix.diagonal d₂ * Q) * (P * Matrix.diagonal d₁ * Q)) ∧ (∀ (F : Type) [Field F] (d : F), (∀ x : F, x ^ 2 ≠ d) → let M : F → F → Matrix (Fin 2) (Fin 2) F := fun a b ↦ !![a, b * d; b, a]; (∀ a₁ b₁ a₂ b₂ : F, M a₁ b₁ * M a₂ b₂ = M (a₁ * a₂ + d * b₁ * b₂) (a₁ * b₂ + a₂ * b₁)) ∧ (∀ a₁ b₁ a₂ b₂ : F, M a₁ b₁ * M a₂ b₂ = M a₂ b₂ * M a₁ b₁) ∧ (∀ a b : F, (M a b).det = a ^ 2 - d * b ^ 2) ∧ (∀ a b : F, (a ≠ 0 ∨ b ≠ 0) → (a ^ 2 - d * b ^ 2) ≠ 0 ∧ M a b * ((a ^ 2 - d * b ^ 2)⁻¹ • M a (-b)) = 1)) := by sorry

end OMA.S_mo_282717
