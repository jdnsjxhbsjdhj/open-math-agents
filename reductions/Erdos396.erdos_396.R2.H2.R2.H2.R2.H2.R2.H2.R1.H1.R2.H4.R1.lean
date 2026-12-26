import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

/-!
Split H4 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2_H4_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 8 * D * (k + 1) ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, 64 * D ^ 2 * (k + 1) ^ 2 * M ≤ T ∧ 8 * D * (k + 1) < T ∧
      T ≤ D * ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          p ∣ M * (t + 1) - 1 - i → p ≤ 2 * ((M * (t + 1) - 1 - i) / p))).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 8 * D * (k + 1) ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, 64 * D ^ 2 * (k + 1) ^ 2 * M ≤ T ∧ 8 * D * (k + 1) < T ∧
      T ≤ D * ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          p ∣ M * (t + 1) - 1 - i → p ≤ 2 * ((M * (t + 1) - 1 - i) / p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H4 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2_H4_R1
