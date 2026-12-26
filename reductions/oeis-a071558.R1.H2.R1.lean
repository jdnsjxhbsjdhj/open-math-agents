import OMAReductions.R_oeis_a071558_R1

namespace OMA.R_oeis_a071558_R1_H2_R1

open OMA.S_oeis_a071558

/-- Exact `sInf`-elimination equivalence: a witness `k` below `sqrt(n) * log(n)` exists iff the set is nonempty and `a(n) < sqrt(n) * log(n)`. -/
def H1 : Prop :=
  ∀ n : ℕ,
    ((∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1)) ∧
      (a n : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ↔
    (∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1) ∧
      (k : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ))

/-- Single existential witness formulation for `n > 20000` free of `sInf`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n →
    ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (n * k - 1) ∧ Nat.Prime (n * k + 1) ∧
      (k : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a071558_R1.H2 := by
  intro h1 h2 n hn
  exact (h1 n).mpr (h2 n hn)

end OMA.R_oeis_a071558_R1_H2_R1
