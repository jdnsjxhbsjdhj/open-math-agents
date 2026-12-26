import OMAReductions.R_oeis_a141822_R2

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a141822_R2_H2_R1

open OMA.S_oeis_a141822

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → (¬ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b) → (¬ ∃ c : ℕ, n = 5 ^ c) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

-- `main`: the 3-smooth numbers and the powers of 5 are done above; H2 covers the rest.

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → (¬ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b) → (¬ ∃ c : ℕ, n = 5 ^ c) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

-- `main`: the 3-smooth numbers and the powers of 5 are done above; H2 covers the rest.

theorem main : H1 → H2 → OMA.R_oeis_a141822_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a141822_R2_H2_R1
