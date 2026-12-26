import OMAReductions.R_oeis_a234615_R1

/-!
Split H3 interval 36 < n at n = 336.
-/

namespace OMA.R_oeis_a234615_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 36 < n → n ≤ 336 → ∃ k : ℕ, 0 < k ∧ k < n ∧ OMA.S_oeis_a234615.Good n k

def H2 : Prop :=
  ∀ n : ℕ, 336 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ OMA.S_oeis_a234615.Good n k

theorem main : H1 → H2 → OMA.R_oeis_a234615_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 336
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234615_R1_H3_R1
