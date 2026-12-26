import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 1000 ≤ n →
    ∃ k l m : ℕ, Squarefree k ∧ n = k + 2 ^ l + 2 ^ m

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 1000 ≤ n →
    ∃ k l m : ℕ, Squarefree k ∧ n = k + 2 ^ l + 2 ^ m

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2_H2_R1
