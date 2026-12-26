import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 2 ^ 24 ≤ n → n < 2 ^ 50 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 2 ^ 24 ≤ n → n < 2 ^ 50 →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H1_R1
