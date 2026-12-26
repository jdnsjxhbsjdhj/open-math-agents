import Mathlib

/-!
# Additivity of Frobenius Trace and Dimension on Short Exact Sequences

Source: https://mathoverflow.net/questions/323231 (question body on rigid
cohomology extending crystalline cohomology to singular schemes, with
finiteness and functorial Frobenius compatibility).

For any field `K`, short exact sequence of finite-dimensional `K`-vector
spaces `0 → A →[i] B →[p] C → 0` (modeling excision/localization sequences
in rigid cohomology), and compatible endomorphisms `FA, FB, FC`
(`FB.comp i = i.comp FA` and `FC.comp p = p.comp FB`), this statement
formalizes:
1. **Dimension additivity:** `Module.finrank K B = Module.finrank K A + Module.finrank K C`.
2. **Trace additivity (Lefschetz compatibility):**
   `LinearMap.trace K B FB = LinearMap.trace K A FA + LinearMap.trace K C FC`.
3. **Determinant multiplicativity (Euler-factor / zeta-function compatibility):**
   `LinearMap.det FB = LinearMap.det FA * LinearMap.det FC`.

What is not formalized: Berthelot's rigid cohomology `H^*_{rig}(X / K)` or
`p`-adic Hodge comparison theorems for singular projective varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_323231

theorem main : ∀ (K A B C : Type) [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A] [AddCommGroup B] [Module K B] [Module.Finite K B] [AddCommGroup C] [Module K C] [Module.Finite K C] (i : A →ₗ[K] B) (p : B →ₗ[K] C) (FA : Module.End K A) (FB : Module.End K B) (FC : Module.End K C), Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p → FB.comp i = i.comp FA → FC.comp p = p.comp FB → Module.finrank K B = Module.finrank K A + Module.finrank K C ∧ LinearMap.trace K B FB = LinearMap.trace K A FA + LinearMap.trace K C FC ∧ LinearMap.det FB = LinearMap.det FA * LinearMap.det FC := by sorry

end OMA.S_mo_323231
