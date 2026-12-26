import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1

/-!
Split tail 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∀ D Y : ℕ, ∃ y ≥ max (2 * k + 1) Y, ∀ B : ℕ, ∃ X ≥ B,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → n % p = i → p ^ 2 ≤ 2 * n
    D * X < y * smooth.card

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∀ D Y : ℕ, ∃ y ≥ max (2 * k + 1) Y, ∀ B : ℕ, ∃ X ≥ B,
    let smooth := (range X).filter fun t =>
      let n := y.factorial ^ 2 * (t + 1) - 1
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → y < p → n % p = i → p ^ 2 ≤ 2 * n
    D * X < y * smooth.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R1_H1_R1_H2_R1
