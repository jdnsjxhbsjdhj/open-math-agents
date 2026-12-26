import Mathlib

/-!
# Finite-Index Tower Multiplicativity and Persistence of Algebraic Hyperbolicity

Source: https://mathoverflow.net/questions/510950 (question body asking whether
in a projective system `Sh_K(G)` of connected Shimura varieties, all levels `K`
of index `≥ M` inside `𝒢(ℤ̂)` are algebraically hyperbolic — i.e., admit no
nontrivial maps from an algebraic group).

This statement formalizes two exact structural facts for such towers:
1. **Finite-index tower multiplicativity and persistence:** for any group `Γ`
   and subgroups `K' ≤ K`, `K'.index = K.index * (K'.subgroupOf K).index`;
   hence if `M ≤ K.index` and `K' ≤ K` with `K.index ≠ 0` and
   `K'.index ≠ 0`, then `M ≤ K'.index` (the condition index `≥ M` is
   upward-closed under passing to deeper finite-index levels!).
2. **Persistence of algebraic hyperbolicity under finite covers:** modeling
   a cover `π : Y → X` where connected group maps `f : A → Y` are trivial
   whenever `π ∘ f : A → X` is trivial (rigidity of connected lifts through
   a finite étale cover), if `X` admits no nontrivial homomorphisms from any
   group `A` in a class `𝒞`, then neither does `Y` (and if `π` is a group
   homomorphism with trivial kernel, `∀ f : A →* Y, (∀ a, π (f a) = 1) → ∀ a, f a = 1`).

What is not formalized: connected Shimura varieties `Sh_K(G)`, hyperspecial
models `𝒢 / ℤ`, or Lang's conjecture relating hyperbolicity to Mordellicity.

Credit: @yhay81
-/

namespace OMA.S_mo_510950

theorem main : (∀ (Γ : Type) [Group Γ] (K' K : Subgroup Γ), K' ≤ K → (K'.subgroupOf K).index * K.index = K'.index ∧ (∀ M : ℕ, M ≤ K.index → K'.index ≠ 0 → M ≤ K'.index)) ∧ (∀ (X Y : Type) (x₀ : X) (y₀ : Y) (π : Y → X) (𝒞 : Type → Prop), (∀ (A : Type), 𝒞 A → ∀ (f : A → Y), (∀ a : A, π (f a) = x₀) → ∀ a : A, f a = y₀) → (∀ (A : Type), 𝒞 A → ∀ (g : A → X), (∀ a : A, g a = x₀)) → ∀ (A : Type), 𝒞 A → ∀ (f : A → Y) (a : A), f a = y₀) ∧ (∀ (A Y X : Type) [Group A] [Group Y] [Group X] (π : Y →* X), Function.Injective π → ∀ f : A →* Y, π.comp f = 1 → f = 1) := by sorry

end OMA.S_mo_510950
