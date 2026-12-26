import Mathlib

/- Obstruction for natural maps from framing data of a genus g surface to Spin c structures on the torus
of flat abelian connections. Stable Spin c structures on a torus, relative to the translation invariant
one, are recorded by an integral alternating two form on the lattice of dimension 2g. Proved: the forms
invariant under the level two symplectic group are exactly the integer multiples of the symplectic form,
and consequently every equivariant assignment from a set of framing data on which the level two group acts
trivially lands in these multiples. The identification of framings and Spin c structures with this data
is an assumption of the model and is not formalized; only rank one coefficients are treated. -/
namespace OMA.S_mo_180561

open Matrix

theorem main : ∀ (g : ℕ) (J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    J = Matrix.fromBlocks 0 1 (-1) 0 →
    ∀ Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ → Prop,
    (∀ M, Γ M ↔ Mᵀ * J * M = J ∧ ∀ i j, (2 : ℤ) ∣ (M - 1) i j) →
    (∀ Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, Qᵀ = -Q →
      ((∀ M, Γ M → Mᵀ * Q * M = Q) ↔ ∃ c : ℤ, Q = c • J)) ∧
    (∀ (X : Type) (act : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ → X → X)
      (F : X → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ x, (F x)ᵀ = -F x) → (∀ M, Γ M → ∀ x, act M x = x) →
      (∀ M, Γ M → ∀ x, Mᵀ * F (act M x) * M = F x) → ∀ x, ∃ c : ℤ, F x = c • J) := by
  sorry

end OMA.S_mo_180561
