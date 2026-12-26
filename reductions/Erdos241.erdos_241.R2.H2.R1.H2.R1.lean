import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1

open Filter Finset
open scoped Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos241_erdos_241_R2_H2_R1_H2_R1
