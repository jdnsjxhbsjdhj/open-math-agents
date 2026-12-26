import OMAReductions.R_Erdos727_erdos_727_R1_H4_R3

/-!
Split H4 (k ≥ 7) at k = 307.
-/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≥ 7 → k ≤ 307 → Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

def H2 : Prop :=
  ∀ k : ℕ, 307 < k → Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}

theorem main : H1 → H2 → OMA.R_Erdos727_erdos_727_R1_H4_R3.H4 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 307
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos727_erdos_727_R1_H4_R3_H4_R1
