import Mathlib

/-!
# Commensurable `ℤ_p`-Lattices in a `ℚ_p`-Vector Space

Source: https://mathoverflow.net/questions/46469 (question body on comparing
the integral `ℤ_p`-lattices `H^i_dR(𝔛/ℤ_p)`, `H^i_cris(𝔛, ℤ_p)`, and
`H^i_et(X, ℤ_p)` inside `ℚ_p`-cohomology).

For any prime `p` and `ℚ_[p]`-vector space `V`, call two `ℤ_[p]`-submodules
`L₁, L₂ : Submodule ℤ_[p] V` **commensurable** if there exists `k : ℕ` such
that `p ^ k • L₁ ⊆ L₂` and `p ^ k • L₂ ⊆ L₁` (i.e., `L₁` and `L₂` agree up to
bounded powers of `p`):
1. Commensurability is reflexive, symmetric, and transitive.
2. Any two commensurable `ℤ_[p]`-lattices generate the **exact same**
   `ℚ_[p]`-subspace: `Submodule.span ℚ_[p] (L₁ : Set V) = Submodule.span ℚ_[p] (L₂ : Set V)`.

What is not formalized: integral comparison theorems between `H^i_dR(𝔛/ℤ_p)`,
`H^i_cris(𝔛, ℤ_p)`, and `H^i_et(X, ℤ_p)`.

Credit: @yhay81
-/

namespace OMA.S_mo_46469

theorem main : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V], let Comm : Submodule ℤ_[p] V → Submodule ℤ_[p] V → Prop := fun L₁ L₂ ↦ ∃ k : ℕ, (∀ v ∈ L₁, (p : ℚ_[p]) ^ k • v ∈ L₂) ∧ (∀ v ∈ L₂, (p : ℚ_[p]) ^ k • v ∈ L₁); (∀ L, Comm L L) ∧ (∀ L₁ L₂, Comm L₁ L₂ → Comm L₂ L₁) ∧ (∀ L₁ L₂ L₃, Comm L₁ L₂ → Comm L₂ L₃ → Comm L₁ L₃) ∧ (∀ L₁ L₂, Comm L₁ L₂ → Submodule.span ℚ_[p] (L₁ : Set V) = Submodule.span ℚ_[p] (L₂ : Set V)) := by sorry

end OMA.S_mo_46469
