import OMAReductions.R_oeis_a343020_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a343020_R1_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 8 ≤ n → n % 2 = 0 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 8 ≤ n → n % 2 = 0 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a343020_R1.H2 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_oeis_a343020_R1_H2_R1
