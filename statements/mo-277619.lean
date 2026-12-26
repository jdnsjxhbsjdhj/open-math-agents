import Mathlib

/-!
# Extension by Zero `j_!` vs Ambient Cohomology: Exact Obstruction and Counterexample

Source: https://mathoverflow.net/questions/277619 (question body asking where
the asserted isomorphism `H•(S_{K_f}, ℱ) ≅ H•_{L²}(S̃_{K_f}, ℱ̃)` goes wrong
when extending `ℱ` by zero to the Borel–Serre compactification `S̃_{K_f}`).

This statement formalizes two exact algebraic facts diagnosing the failure of
identifying cohomology of `j_! ℱ` with cohomology of `ℱ`:
1. **Short exact sequence obstruction:** for any short exact sequence of
   finite-dimensional `K`-vector spaces `0 → A →f B →g C → 0` (modeling
   `0 → j_! ℱ → ℱ̃ → i_* i^* ℱ̃ → 0` or the resulting cohomology sequence),
   `Module.finrank K B = Module.finrank K A + Module.finrank K C`; hence
   `Module.finrank K A = Module.finrank K B ↔ Module.finrank K C = 0` (and
   equivalently `C` is trivial).
2. **Concrete constant-sheaf counterexample on `[0, 1)` vs `(0, 1)`:** for
   any field `K`, the space of constant functions `f : Set.Ioo (0 : ℝ) 1 → K`
   has `K`-dimension `1`, whereas its extension-by-zero subspace of functions
   on `Set.Icc (0 : ℝ) 1` that are constant on `Set.Ioo (0 : ℝ) 1` and vanish
   at `{0, 1}` and are continuous at `0` has dimension `0` (only the zero
   function survives!) — proving `H⁰(S, ℂ) ≇ H⁰_c(S, ℂ)` even for `S = (0, 1)`!

What is not formalized: adelic locally symmetric spaces `S_{K_f}`, Borel–Serre
compactifications, or `L²`-cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_277619

theorem main : (∀ (K A B C : Type) [Field K] [AddCommGroup A] [Module K A] [Module.Finite K A] [AddCommGroup B] [Module K B] [Module.Finite K B] [AddCommGroup C] [Module K C] [Module.Finite K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C), Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g → Module.finrank K B = Module.finrank K A + Module.finrank K C ∧ (Module.finrank K A = Module.finrank K B ↔ Module.finrank K C = 0)) ∧ (∀ f : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, x ∈ Set.Ioo (0 : ℝ) 1 → f x = f y) → f 0 = 0 → ContinuousAt f 0 → ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = 0) ∧ (∃ c : ℝ → ℝ, (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, c x = c y) ∧ ∃ x ∈ Set.Ioo (0 : ℝ) 1, c x ≠ 0) := by sorry

end OMA.S_mo_277619
