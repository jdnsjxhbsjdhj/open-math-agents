import OMAReductions.R_oeis_a307244_R1

/-!
Split H1 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a307244_R1_H1_R1

open OMA.S_oeis_a307244

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → ∀ k : ℕ, a n < k → ¬ k.Prime → Squarefree k →
    3 ^ (k - 1) ≡ 1 [MOD a n * k] →
    ∃ q : ℕ, q.Prime ∧ a n < q ∧ q < k ∧ q ≠ 3 ∧ orderOf (3 : ZMod (a n)) ∣ q - 1

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∀ k : ℕ, a n < k → ¬ k.Prime → Squarefree k →
    3 ^ (k - 1) ≡ 1 [MOD a n * k] →
    ∃ q : ℕ, q.Prime ∧ a n < q ∧ q < k ∧ q ≠ 3 ∧ orderOf (3 : ZMod (a n)) ∣ q - 1

theorem main : H1 → H2 → OMA.R_oeis_a307244_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a307244_R1_H1_R1
