import OMAReductions.R_oeis_a348319_R1_H2_R1_H3_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H3_R1

open OMA.S_oeis_a348319

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 10 < n → n ≤ 60 → 40 < k → ¬ IsDecimalPalindrome (n ^ k)

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 10 < n → n ≤ 60 → 40 < k → ¬ IsDecimalPalindrome (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a348319_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a348319_R1_H2_R1_H3_R1_H3_R1
