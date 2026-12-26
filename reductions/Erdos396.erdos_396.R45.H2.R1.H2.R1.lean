import OMAReductions.R_Erdos396_erdos_396_R45_H2_R1

/-!
Split tail 0 < w at w = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R45_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ w : ℕ, 0 < w → w ≤ 300 → ∃ n : ℕ, w ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ w → p ^ (2*w) ∣ n+1) ∧
    ∀ p : ℕ, p.Prime → w < p → n % p < w →
      w ≤ n % (p^2) ∧ ∃ t ∈ Ico 1 (Nat.log p (2*n)+1), p^t ≤ 2*(n % p^t)

def H2 : Prop :=
  ∀ w : ℕ, 300 < w → ∃ n : ℕ, w ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ w → p ^ (2*w) ∣ n+1) ∧
    ∀ p : ℕ, p.Prime → w < p → n % p < w →
      w ≤ n % (p^2) ∧ ∃ t ∈ Ico 1 (Nat.log p (2*n)+1), p^t ≤ 2*(n % p^t)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R45_H2_R1.H2 := by
  intro h1 h2 w hlo
  by_cases hle : w ≤ 300
  · exact h1 w hlo hle
  · exact h2 w (by omega)

end OMA.R_Erdos396_erdos_396_R45_H2_R1_H2_R1
