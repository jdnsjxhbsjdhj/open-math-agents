import OMAReductions.R_opg_high_connectivity_no_k_n_R1_H2_R2

/-!
Split H1 at w = 300.
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H1_R1

open OMA.S_opg_high_connectivity_no_k_n

def H1 : Prop :=
  ∀ w : ℕ, w ≤ 300 → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsKVertexConnected G 6 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    (∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
      T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
      (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
    ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ)

def H2 : Prop :=
  ∀ w : ℕ, 300 < w → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsKVertexConnected G 6 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    (∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset V),
      T.IsTree ∧ (∀ i, (bag i).card ≤ w+1) ∧
      (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
      (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)) →
    ∃ a : V, IsPlanar (G.induce ({a} : Set V)ᶜ)

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2.H1 := by
  intro h1 h2 w
  by_cases hle : w ≤ 300
  · exact h1 w hle
  · exact h2 w (by omega)

end OMA.R_opg_high_connectivity_no_k_n_R1_H2_R2_H1_R1
