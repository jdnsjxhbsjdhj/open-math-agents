import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    (k + 1) * (T / B + Nat.sqrt (B.factorial ^ (k + 1) * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p))).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    (k + 1) * (T / B + Nat.sqrt (B.factorial ^ (k + 1) * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R2_H2_R1
