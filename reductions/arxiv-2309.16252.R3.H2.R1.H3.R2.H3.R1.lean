import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R2

/-!
Split H3 interval 2 ≤ d at d = 302.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H3_R1

open Function Monoid
open Subgroup
open Subgroup

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (n : I → ℕ)
      (J : Type) (_ : Finite J) (S : J → Type) (_ : ∀ j, Group (S j))
      (_ : ∀ j, Finite (S j)) (_ : ∀ j, IsSimpleGroup (S j))
      (p : G →* (∀ i, alternatingGroup (Fin (n i)))) (q : G →* (∀ j, S j)),
      (∀ i, 21 ≤ n i) ∧ (∀ j, commutator (S j) = ⊤) ∧
      (∀ j k, 21 ≤ k → ¬ Nonempty (S j ≃* alternatingGroup (Fin k))) ∧
      Surjective (p.prod q) ∧ ∀ K : Subgroup G, K.map (p.prod q) = ⊤ →
        (∃ v : Finset G, v.card ≤ d+d ∧ Subgroup.closure (v : Set G) = K) →
        ∃ c : Fin m → G, (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2309.16252.R3.H2.R1.H3.R1.lean#L27-L89
-- The free product and minimal supplement lemmas are due to @Ethant35.

variable {Γ G Q : Type} [Group Γ] [Group G] [Group Q]

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → ∃ m : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ → (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (n : I → ℕ)
      (J : Type) (_ : Finite J) (S : J → Type) (_ : ∀ j, Group (S j))
      (_ : ∀ j, Finite (S j)) (_ : ∀ j, IsSimpleGroup (S j))
      (p : G →* (∀ i, alternatingGroup (Fin (n i)))) (q : G →* (∀ j, S j)),
      (∀ i, 21 ≤ n i) ∧ (∀ j, commutator (S j) = ⊤) ∧
      (∀ j k, 21 ≤ k → ¬ Nonempty (S j ≃* alternatingGroup (Fin k))) ∧
      Surjective (p.prod q) ∧ ∀ K : Subgroup G, K.map (p.prod q) = ⊤ →
        (∃ v : Finset G, v.card ≤ d+d ∧ Subgroup.closure (v : Set G) = K) →
        ∃ c : Fin m → G, (⨆ i, K.map (MulAut.conj (c i)).toMonoidHom) = ⊤

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2309.16252.R3.H2.R1.H3.R1.lean#L27-L89
-- The free product and minimal supplement lemmas are due to @Ethant35.

variable {Γ G Q : Type} [Group Γ] [Group G] [Group Q]

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2.H3 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R2_H3_R1
