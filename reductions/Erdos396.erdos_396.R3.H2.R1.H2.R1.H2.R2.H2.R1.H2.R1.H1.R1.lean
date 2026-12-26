import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 2 * k + 2 ≤ B → ∀ T0 : ℕ, ∃ T : ℕ, T0 ≤ T ∧
    T ≤ D * ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        p * p ≤ 2 * (B.factorial ^ (k + 1) * (t + 1) - 1))).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ D : ℕ, 0 < D ∧ ∀ B : ℕ, 2 * k + 2 ≤ B → ∀ T0 : ℕ, ∃ T : ℕ, T0 ≤ T ∧
    T ≤ D * ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        p * p ≤ 2 * (B.factorial ^ (k + 1) * (t + 1) - 1))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
