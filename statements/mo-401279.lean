import Mathlib

/-!
# Profinitely Dense Subgroups: Normal-Subgroup Criterion and Infinite Index

Source: https://mathoverflow.net/questions/401279 (question body on finitely
generated infinite-index subgroups of `Sp(2g, ℤ)` that surject onto every
finite quotient).

For any group `G` and subgroup `H ≤ G`:
1. `H` surjects onto every finite quotient of `G` (for every finite group `Q`
   and surjective homomorphism `π : G →* Q`, `π '' H = Set.univ`) **if and only if**
   `H ⊔ N = ⊤` for every finite-index normal subgroup `N ◁ G`.
2. Any **proper** profinitely dense subgroup `H < ⊤` necessarily has **infinite
   index** (`¬ H.FiniteIndex`): if `H.FiniteIndex`, then `H.normalCore` is a
   finite-index normal subgroup contained in `H`, forcing `H = H ⊔ H.normalCore = ⊤`.

What is not formalized: realizing a proper profinitely dense thin subgroup of
`Sp(2g, ℤ)` as the monodromy group of a family of abelian varieties over a
smooth projective complex curve.

Credit: @yhay81
-/

namespace OMA.S_mo_401279

theorem main : ∀ (G : Type) [Group G] (H : Subgroup G), ((∀ (Q : Type) [Group Q] [Finite Q] (π : G →* Q), Function.Surjective π → ∀ q : Q, ∃ h ∈ H, π h = q) ↔ (∀ N : Subgroup G, N.Normal → N.FiniteIndex → H ⊔ N = ⊤)) ∧ ((∀ N : Subgroup G, N.Normal → N.FiniteIndex → H ⊔ N = ⊤) → H.FiniteIndex → H = ⊤) := by sorry

end OMA.S_mo_401279
