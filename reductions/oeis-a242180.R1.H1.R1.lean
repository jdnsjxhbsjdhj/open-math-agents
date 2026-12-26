import OMAReductions.R_oeis_a242180_R1

/-!
Split H1 interval 1375 < n at n = 2375.
-/

namespace OMA.R_oeis_a242180_R1_H1_R1

open OMA.S_oeis_a242180 Finset

def H1 : Prop :=
  ∀ n : ℕ, 1375 < n → n ≤ 2375 → (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n

def H2 : Prop :=
  ∀ n : ℕ, 2375 < n → (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n

theorem main : H1 → H2 → OMA.R_oeis_a242180_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2375
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242180_R1_H1_R1
