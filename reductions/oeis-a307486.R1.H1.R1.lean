import OMAReductions.R_oeis_a307486_R1

/-!
Split H1 interval 0 < c at c = 300.
-/

namespace OMA.R_oeis_a307486_R1_H1_R1

open OMA.S_oeis_a307486

def H1 : Prop :=
  ∀ c : ℕ, 0 < c → c ≤ 300 → ∃ D N : ℕ, 0 < D ∧ ∀ n : ℕ, N ≤ n →
    ∃ u v : ℕ, prod c n = D * 2 ^ u * 3 ^ v ∧ v * v ≤ u ∧ n ≤ 2 * u

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → ∃ D N : ℕ, 0 < D ∧ ∀ n : ℕ, N ≤ n →
    ∃ u v : ℕ, prod c n = D * 2 ^ u * 3 ^ v ∧ v * v ≤ u ∧ n ≤ 2 * u

theorem main : H1 → H2 → OMA.R_oeis_a307486_R1.H1 := by
  intro h1 h2 c hlo
  by_cases hle : c ≤ 300
  · exact h1 c hlo hle
  · exact h2 c (by omega)

end OMA.R_oeis_a307486_R1_H1_R1
