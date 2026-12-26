import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2_H2_R1

/-!
Split tail 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∀ J₀ : ℕ, ∃ J ≥ J₀, 0 < J ∧ ∀ B : ℕ, ∃ b ≥ B,
      (k+4)*b^J ≤ 2^(J/2)*((range (b^J)).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ,
          p.Prime → b < p → p ∣ a+i+1 → ∃ r : ℕ, r ≤ J ∧ p ≤ 2*((a+i+1) / p^r % p)).card

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∀ J₀ : ℕ, ∃ J ≥ J₀, 0 < J ∧ ∀ B : ℕ, ∃ b ≥ B,
      (k+4)*b^J ≤ 2^(J/2)*((range (b^J)).filter fun a => ∀ i ∈ range (k+2), ∀ p : ℕ,
          p.Prime → b < p → p ∣ a+i+1 → ∃ r : ℕ, r ≤ J ∧ p ≤ 2*((a+i+1) / p^r % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R1_H2_R2_H2_R1_H2_R1
