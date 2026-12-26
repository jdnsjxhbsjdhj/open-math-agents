import OMAReductions.R_oeis_a258580_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a258580_R1_H1_R1

open OMA.S_oeis_a258580 (prime)

def H1 : Prop :=
  ∀ n D : ℕ, n ≤ 300 → 2 ≤ n → 3 ≤ D → ∀ c : ℕ, c = 1 ∨ c = D - 1 →
    ∃ s : ℕ, ∀ t < n, prime (s + t + 1) % D = c

def H2 : Prop :=
  ∀ n D : ℕ, 300 < n → 2 ≤ n → 3 ≤ D → ∀ c : ℕ, c = 1 ∨ c = D - 1 →
    ∃ s : ℕ, ∀ t < n, prime (s + t + 1) % D = c

theorem main : H1 → H2 → OMA.R_oeis_a258580_R1.H1 := by
  intro h1 h2 n D
  by_cases hle : n ≤ 300
  · exact h1 n D hle
  · exact h2 n D (by omega)

end OMA.R_oeis_a258580_R1_H1_R1
