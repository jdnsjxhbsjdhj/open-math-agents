import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1

/-!
Split H1 interval 5 ≤ e at e = 305.
-/

namespace OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H1_R1

open Finset Filter

def H1 : Prop :=
  ∀ e : ℕ, 5 ≤ e → e ≤ 305 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin 7 × Fin n)), G.IsUniform 3 → G.IsLinearHypergraph →
      ¬ G.ContainsSubgraph (e + 3) e →
      (∃ D : Finset (Finset (Finset (Fin 7 × Fin n))), D.biUnion id = G ∧
        (D : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint ∧
        ∀ B ∈ D, B.card = 4 ∧ (B.biUnion id).card = 7 ∧
          Set.InjOn Prod.fst (B.biUnion id : Set (Fin 7 × Fin n)) ∧
          ∀ x : Fin 7 × Fin n, (B.filter (fun a => x ∈ a)).card ≤ 2) →
      (G.card : ℝ) ≤ ε * (n : ℝ)^2

def H2 : Prop :=
  ∀ e : ℕ, 305 < e → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin 7 × Fin n)), G.IsUniform 3 → G.IsLinearHypergraph →
      ¬ G.ContainsSubgraph (e + 3) e →
      (∃ D : Finset (Finset (Finset (Fin 7 × Fin n))), D.biUnion id = G ∧
        (D : Set (Finset (Finset (Fin 7 × Fin n)))).Pairwise Disjoint ∧
        ∀ B ∈ D, B.card = 4 ∧ (B.biUnion id).card = 7 ∧
          Set.InjOn Prod.fst (B.biUnion id : Set (Fin 7 × Fin n)) ∧
          ∀ x : Fin 7 × Fin n, (B.filter (fun a => x ∈ a)).card ≤ 2) →
      (G.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 305
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H1_R1
