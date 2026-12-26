import OMAReductions.R_OeisA224_conjecture_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA224_conjecture_R2_H2_R1

open OeisA224 Finset

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 2 ≤ n → Odd n → ¬ n.Prime → IsPrimePow (a n-1) →
    4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →
    n^2 ≠ a n*(a n-1)*k+1

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 2 ≤ n → Odd n → ¬ n.Prime → IsPrimePow (a n-1) →
    4 < k → n.Coprime k → ((k*(2*a n-1))^2 ≡ k*(k-4) [MOD n^2]) →
    n^2 ≠ a n*(a n-1)*k+1

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R2.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_OeisA224_conjecture_R2_H2_R1
