import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → (M * (t + 1) - 1) % p ≤ k →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p) / p ^ r) % p))).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → (M * (t + 1) - 1) % p ≤ k →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1_H1_R1
