import OMAReductions.R_oeis_a386703_R1_H2_R1

/-!
Split H1 interval 7 < n at n = 307.
-/

namespace OMA.R_oeis_a386703_R1_H2_R1_H1_R1

open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 307 → q n % 4 = 2 → Even (p n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → q n % 4 = 2 → Even (p n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a386703_R1_H2_R1_H1_R1
