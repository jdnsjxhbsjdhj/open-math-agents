import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R4

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → Even k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → Even k → ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R4_H1_R1
