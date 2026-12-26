import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1

/-!
Split H1 interval 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ, k+2 < p →
        p.Prime → p ∣ a+i+1 → p ∣ (a+i+1).centralBinom).card

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ, k+2 < p →
        p.Prime → p ∣ a+i+1 → p ∣ (a+i+1).centralBinom).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R1_H1_R1
