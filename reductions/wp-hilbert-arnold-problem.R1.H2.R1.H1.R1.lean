import OMAReductions.R_wp_hilbert_arnold_problem_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H1_R1

open Set TopologicalSpace OMA.S_wp_hilbert_arnold_problem

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → n ≤ 2 → ∀ (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → n ≤ 2 → ∀ (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

theorem main : H1 → H2 → OMA.R_wp_hilbert_arnold_problem_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H1_R1
