import Mathlib

/-!
# Opposite Filtrations in Hodge Theory: Complementarity and Dimension Criterion

Source: https://mathoverflow.net/questions/330689 (question body on mixed
`p`-adic Hodge theory and the three opposite filtrations of classical mixed
Hodge theory).

1. Finite-dimensional complementarity criterion: for any field `K`,
   finite-dimensional `K`-vector space `V`, and subspaces `F, Fbar : Submodule K V`:
   `IsCompl F Fbar ↔ F ⊓ Fbar = ⊥ ∧ Module.finrank K ↥F + Module.finrank K ↥Fbar = Module.finrank K V`.
2. Projection equivalence: if `IsCompl F Fbar`, then `V ⧸ Fbar ≃ₗ[K] F` and
   `V ≃ₗ[K] (F × Fbar)`.
3. Unique decomposition: every `v : V` writes uniquely as `v = f + fb` with
   `f ∈ F` and `fb ∈ Fbar`.

What is not formalized: mixed `p`-adic Hodge theory, simplicial resolutions a
la Deligne, or comparison theorems for singular varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_330689

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (F Fbar : Submodule K V), (IsCompl F Fbar ↔ F ⊓ Fbar = ⊥ ∧ Module.finrank K ↥F + Module.finrank K ↥Fbar = Module.finrank K V) ∧ (IsCompl F Fbar → Nonempty (V ≃ₗ[K] (↥F × ↥Fbar)) ∧ ∀ v : V, ∃! p : ↥F × ↥Fbar, (p.1 : V) + (p.2 : V) = v) := by sorry

end OMA.S_mo_330689
