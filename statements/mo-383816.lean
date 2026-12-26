import Mathlib

/-!
# Kronecker Dimension Arithmetic and Exact-Sequence Dimension Additivity

Source: https://mathoverflow.net/questions/383816 (question body recalling
Beilinson's conjecture that mixed motives over a finitely generated field `k`
have cohomological dimension at most the Kronecker dimension of `k`).

1. Short-exact-sequence dimension additivity (underlying `Ext^i` long exact
   sequences): for any field `K`, finite-dimensional `K`-vector spaces
   `A, B, C`, and exact sequence `0 → A →[f] B →[g] C → 0`,
   `Module.finrank K B = Module.finrank K A + Module.finrank K C`.
2. Kronecker dimension `κ(trdeg, char0) := trdeg + (if char0 then 1 else 0)`:
   - Number fields (`trdeg = 0`, `char0 = true`) have `κ = 1`.
   - Function fields of curves over finite fields (`trdeg = 1`, `char0 = false`)
     have `κ = 1`.
   - Purely transcendental extension `k(t)` increases `κ` by `1`.
   - `κ ≤ 1` whenever `(char0 = true ∧ trdeg = 0) ∨ (char0 = false ∧ trdeg ≤ 1)`.

What is not formalized: vanishing of `Ext²` in the category of geometric
`p`-adic Galois representations over a number field (Fontaine–Perrin-Riou
Conjecture II.3.2.2).

Credit: @yhay81
-/

namespace OMA.S_mo_383816

theorem main : (∀ (K A B C : Type) [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A] [AddCommGroup B] [Module K B] [FiniteDimensional K B] [AddCommGroup C] [Module K C] [FiniteDimensional K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C), Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g → Module.finrank K B = Module.finrank K A + Module.finrank K C) ∧ (let κ : ℕ → Bool → ℕ := fun trdeg char0 ↦ trdeg + if char0 then 1 else 0; κ 0 true = 1 ∧ κ 1 false = 1 ∧ (∀ d b, κ (d + 1) b = κ d b + 1) ∧ (∀ d b, κ d b ≤ 1 ↔ (b = true ∧ d = 0) ∨ (b = false ∧ d ≤ 1))) := by sorry

end OMA.S_mo_383816
