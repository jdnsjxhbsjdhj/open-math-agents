import OMAReductions.R_mse_4815847_R2_H2_R1

/-!
Split H1 interval 5 ≤ N at N = 305.
-/

namespace OMA.R_mse_4815847_R2_H2_R1_H1_R1

open OMA.S_mse_4815847 OMA.R_mse_4815847_R2 Finset

def H1 : Prop :=
  ∀ N : ℕ, 5 ≤ N → N ≤ 305 → ∀ a b c : ℝ,
    0 < a → b < 0 → 0 < a + b → a + 2 * b ≤ 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    OMA.S_mse_4815847.side a b c (2, 1) < 0 →
    0 < OMA.S_mse_4815847.side a b c (N, N / 2) →
    OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

def H2 : Prop :=
  ∀ N : ℕ, 305 < N → ∀ a b c : ℝ,
    0 < a → b < 0 → 0 < a + b → a + 2 * b ≤ 0 →
    (∀ p ∈ OMA.S_mse_4815847.entries N, OMA.S_mse_4815847.side a b c p ≠ 0) →
    OMA.S_mse_4815847.side a b c (2, 1) < 0 →
    0 < OMA.S_mse_4815847.side a b c (N, N / 2) →
    OMA.S_mse_4815847.side a b c (N, N - 2) < 0 →
    ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => 0 < OMA.S_mse_4815847.side a b c p), Nat.choose p.1 p.2 ≠
      ∑ p ∈ (OMA.S_mse_4815847.entries N).filter
        (fun p => OMA.S_mse_4815847.side a b c p < 0), Nat.choose p.1 p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R2_H2_R1.H1 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 305
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_mse_4815847_R2_H2_R1_H1_R1
