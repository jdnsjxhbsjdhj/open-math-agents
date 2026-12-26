import Mathlib

/-!
# S-Equivalent Modules with Non-Isomorphic `Quot_1` Spaces

Source: https://mathoverflow.net/questions/220516 (question body and comment
[2] pointing out that S-equivalent sheaves `E₁, E₂` need not have isomorphic
Quot schemes `Quot(E₁) ≃ Quot(E₂)`).

Over ANY field `K`, compare two `2`-dimensional `K[t]`-modules (modeled as
`K × K` equipped with a nilpotent endomorphism `T : Module.End K (K × K)`):
- `E₁`: `T₁ (a, b) := (0, a)` (modeling `K[t] / (t²)`),
- `E₂`: `T₂ := 0` (modeling `K ⊕ K`).
Both are extensions of `(K, 0)` by `(K, 0)` (hence S-equivalent!). Define
`Inv1 T := {W : Submodule K (K × K) // Module.finrank K W = 1 ∧ ∀ x ∈ W, T x ∈ W}`
(parameterizing `1`-dimensional quotients `(K × K) ⧸ W` of the `K[t]`-module).
This statement proves:
1. `Inv1 T₁` is a **singleton** (`Subsingleton` and `Nonempty`): its unique
   element is `K · (0, 1)`.
2. `Inv1 T₂` contains **at least three** distinct elements: `K · (1, 0)`,
   `K · (0, 1)`, and `K · (1, 1)`.
3. Therefore, there is **NO bijection** `Inv1 T₁ ≃ Inv1 T₂` over any field `K`!

What is not formalized: semistable sheaves on a projective variety `X` or the
coarse moduli scheme `M` and algebraic space `𝒬(v)` on the stable locus.

Credit: @yhay81
-/

namespace OMA.S_mo_220516

theorem main : ∀ (K : Type) [Field K], let T₁ : Module.End K (K × K) := { toFun := fun p ↦ (0, p.1), map_add' := fun _ _ ↦ by ext <;> simp, map_smul' := fun _ _ ↦ by ext <;> simp }; let T₂ : Module.End K (K × K) := 0; let Inv1 := fun T : Module.End K (K × K) ↦ {W : Submodule K (K × K) // Module.finrank K W = 1 ∧ ∀ x ∈ W, T x ∈ W}; Nonempty (Inv1 T₁) ∧ Subsingleton (Inv1 T₁) ∧ (∃ W₁ W₂ W₃ : Inv1 T₂, W₁ ≠ W₂ ∧ W₁ ≠ W₃ ∧ W₂ ≠ W₃) ∧ IsEmpty (Inv1 T₁ ≃ Inv1 T₂) := by sorry

end OMA.S_mo_220516
