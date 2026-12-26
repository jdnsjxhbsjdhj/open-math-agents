import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2

/-!
Split H2 at d = 300.
-/

namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2_H2_R1

open Function

def H1 : Prop :=
  ∀ d r : ℕ, d ≤ 300 → 2 ≤ d → 2 ≤ r → ∃ m h : ℕ,
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i))
      (J : I → Type) (_ : ∀ i, Finite (J i)) (_ : ∀ i, Nonempty (J i))
      (p : G →* (∀ a : Σ i, J i, S a.1)),
      (∀ i, commutator (S i) = ⊤) ∧ (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      Surjective p ∧ ∀ K : Subgroup G, K.map p = ⊤ →
        (∃ v : Finset G, v.card ≤ r ∧ Subgroup.closure (v : Set G) = K) →
          ∃ (a : Fin m → G) (N : ℕ → Subgroup G),
            N 0 = ⊥ ∧ (∀ i, (N i).Normal) ∧ (∀ i < h, N i ≤ N (i+1)) ∧
            (∀ i < h, ∃ (A : Type) (_ : Group A) (_ : Finite A) (_ : Group.IsNilpotent A)
              (q : N (i+1) →* A), Surjective q ∧ ∀ x : N (i+1), q x = 1 → (x : G) ∈ N i) ∧
            (⨆ i, K.map (MulAut.conj (a i)).toMonoidHom) ⊔ N h = ⊤

def H2 : Prop :=
  ∀ d r : ℕ, 300 < d → 2 ≤ d → 2 ≤ r → ∃ m h : ℕ,
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∃ (I : Type) (_ : Finite I) (S : I → Type) (_ : ∀ i, Group (S i))
      (_ : ∀ i, Finite (S i)) (_ : ∀ i, IsSimpleGroup (S i))
      (J : I → Type) (_ : ∀ i, Finite (J i)) (_ : ∀ i, Nonempty (J i))
      (p : G →* (∀ a : Σ i, J i, S a.1)),
      (∀ i, commutator (S i) = ⊤) ∧ (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) ∧
      Surjective p ∧ ∀ K : Subgroup G, K.map p = ⊤ →
        (∃ v : Finset G, v.card ≤ r ∧ Subgroup.closure (v : Set G) = K) →
          ∃ (a : Fin m → G) (N : ℕ → Subgroup G),
            N 0 = ⊥ ∧ (∀ i, (N i).Normal) ∧ (∀ i < h, N i ≤ N (i+1)) ∧
            (∀ i < h, ∃ (A : Type) (_ : Group A) (_ : Finite A) (_ : Group.IsNilpotent A)
              (q : N (i+1) →* A), Surjective q ∧ ∀ x : N (i+1), q x = 1 → (x : G) ∈ N i) ∧
            (⨆ i, K.map (MulAut.conj (a i)).toMonoidHom) ⊔ N h = ⊤

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2.H2 := by
  intro h1 h2 d r
  by_cases hle : d ≤ 300
  · exact h1 d r hle
  · exact h2 d r (by omega)

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H2_R2_H2_R1
