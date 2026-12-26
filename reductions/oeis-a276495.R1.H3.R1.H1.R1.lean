import OMAReductions.R_oeis_a276495_R1_H3_R1

/-!
Split H1 interval 31951 ≤ n at n = 15349044.
-/

namespace OMA.R_oeis_a276495_R1_H3_R1_H1_R1

open OMA.S_oeis_a276495 (IsDePolignac)

def H1 : Prop :=
  ∀ n : ℕ, 31951 ≤ n → n ≤ 15349044 → n < 30666137 → IsDePolignac n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 983 ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ 65535 → d ∣ n + 2^k → d = n + 2^k

def H2 : Prop :=
  ∀ n : ℕ, 15349044 < n → n < 30666137 → IsDePolignac n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 983 ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ 65535 → d ∣ n + 2^k → d = n + 2^k

theorem main : H1 → H2 → OMA.R_oeis_a276495_R1_H3_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 15349044
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a276495_R1_H3_R1_H1_R1
