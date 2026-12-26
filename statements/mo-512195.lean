import Mathlib

/-!
# Transverse Intersections: Tangent-Space Dimension and Codimension Formula

Source: https://mathoverflow.net/questions/512195 (question body recalling
Definition 3.6 of transversality `T_p Y + T_p Z = T_p X` and the Moving Lemma
for Chow rings).

For any field `K`, finite-dimensional `K`-vector space `V` (modeling `T_p X`),
and subspaces `W₁, W₂ : Submodule K V` (modeling `T_p Y` and `T_p Z`):
1. `W₁ ⊔ W₂ = ⊤ ↔ Module.finrank K ↥(W₁ ⊓ W₂) + Module.finrank K V = Module.finrank K ↥W₁ + Module.finrank K ↥W₂`.
2. When `W₁ ⊔ W₂ = ⊤`, `Module.finrank K V ≤ Module.finrank K ↥W₁ + Module.finrank K ↥W₂`,
   and the codimension of the intersection equals the sum of codimensions:
   `Module.finrank K V - Module.finrank K ↥(W₁ ⊓ W₂) = (Module.finrank K V - Module.finrank K ↥W₁) + (Module.finrank K V - Module.finrank K ↥W₂)`.

What is not formalized: proving the Moving Lemma for algebraic cycles on
smooth projective varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_512195

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W₁ W₂ : Submodule K V), (W₁ ⊔ W₂ = ⊤ ↔ Module.finrank K ↥(W₁ ⊓ W₂) + Module.finrank K V = Module.finrank K ↥W₁ + Module.finrank K ↥W₂) ∧ (W₁ ⊔ W₂ = ⊤ → Module.finrank K V ≤ Module.finrank K ↥W₁ + Module.finrank K ↥W₂ ∧ Module.finrank K V - Module.finrank K ↥(W₁ ⊓ W₂) = (Module.finrank K V - Module.finrank K ↥W₁) + (Module.finrank K V - Module.finrank K ↥W₂)) := by sorry

end OMA.S_mo_512195
