import Mathlib

/-!
# Mordell–Weil Reduction to `X ∩ Γ` and Chabauty's Annihilating Differential

Source: https://mathoverflow.net/questions/161939 (question body reducing
Faltings' theorem `|X(k)| < ∞` to finiteness of `X ∩ Γ` for a finitely
generated subgroup `Γ ⊂ Jac(X)` and mentioning Chabauty's method).

1. Mordell–Weil reduction: for any injective Abel–Jacobi map `ι : X → J`
   and subsets `Xk ⊆ X`, `Γ ⊆ J` with `ι '' Xk ⊆ Γ`, if `(Set.range ι ∩ Γ).Finite`,
   then `Xk.Finite`.
2. Chabauty–Coleman linear-algebraic core: on a `g`-dimensional vector space
   `V` (modeling `H⁰(X, Ω¹_X)^*` over `ℚ_p`), if a subspace `W ≤ V` (modeling
   the `p`-adic closure of the Mordell–Weil group `Γ`) satisfies
   `Module.finrank K W < Module.finrank K V` (the Chabauty bound `r < g`), then
   there exists a nonzero linear functional `ω : Module.Dual K V` vanishing on
   all of `W` (`ω ≠ 0 ∧ ∀ w ∈ W, ω w = 0`)!
3. Genus threshold for `r < g`: for `g ≤ 1`, NO positive rank `r ≥ 1` satisfies
   `r < g`, whereas for every `g ≥ 2`, `r = 1 < g` holds.

What is not formalized: Faltings' theorem, the Mordell–Weil theorem, or
Coleman's `p`-adic integration on curves.

Credit: @yhay81
-/

namespace OMA.S_mo_161939

theorem main : (∀ (X J : Type) (ι : X → J) (Xk : Set X) (Γ : Set J), Function.Injective ι → ι '' Xk ⊆ Γ → (Set.range ι ∩ Γ).Finite → Xk.Finite) ∧ (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V), Module.finrank K W < Module.finrank K V → ∃ ω : Module.Dual K V, ω ≠ 0 ∧ ∀ w ∈ W, ω w = 0) ∧ (∀ g r : ℕ, (g ≤ 1 → 1 ≤ r → ¬ r < g) ∧ (2 ≤ g → 1 < g)) := by sorry

end OMA.S_mo_161939
