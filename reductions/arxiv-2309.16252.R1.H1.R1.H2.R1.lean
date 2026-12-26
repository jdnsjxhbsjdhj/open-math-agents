import OMAReductions.R_arxiv_2309_16252_R1_H1_R1

/-!
Split tail 2 ≤ d at d = 302.
-/

namespace OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1

open Function
open scoped commutatorElement

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

-- The center-quotient argument follows the reduction proposed in PR #143625.
-- The finite perfect presentation and its simultaneous central lifting theorem
-- above discharge the entire lifting step of that reduction.

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ N : Subgroup H, N.Normal ∧ (∀ x y : N, x*y = y*x) ∧ N ≠ ⊥) →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

-- The center-quotient argument follows the reduction proposed in PR #143625.
-- The finite perfect presentation and its simultaneous central lifting theorem
-- above discharge the entire lifting step of that reduction.

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2309_16252_R1_H1_R1_H2_R1
