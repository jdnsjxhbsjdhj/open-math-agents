import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1

/-!
Split H1 interval 1 ≤ m at m = 301.
-/

namespace OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∀ a ∈ G, ∀ b ∈ G, ¬ Disjoint a b) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∀ a ∈ G, ∀ b ∈ G, ¬ Disjoint a b) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1_H1_R1
