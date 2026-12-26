import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H3_R2

/-!
Split tail 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H3_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H3_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3_H3_R2_H2_R1
