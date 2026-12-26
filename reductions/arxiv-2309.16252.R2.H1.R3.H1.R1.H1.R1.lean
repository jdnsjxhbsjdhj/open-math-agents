import OMAReductions.R_arxiv_2309_16252_R2_H1_R3_H1_R1

/-!
Split H1 interval 2 ≤ d at d = 302.
-/

namespace OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1_H1_R1

open Function Subgroup

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∀ (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
      ∀ U : Subgroup G, N ⊔ U = ⊤ →
        ∃ u : Fin (d * 4) → N, (⨆ j, U.map (MulAut.conj (u j : G)).toMonoidHom) = ⊤

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ t : Finset G, t.card ≤ d ∧ closure (t : Set G) = ⊤) →
    ∀ (N : Subgroup G) [N.Normal] [Group.IsSolvable N],
      ∀ U : Subgroup G, N ⊔ U = ⊤ →
        ∃ u : Fin (d * 4) → N, (⨆ j, U.map (MulAut.conj (u j : G)).toMonoidHom) = ⊤

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1_H1_R1
