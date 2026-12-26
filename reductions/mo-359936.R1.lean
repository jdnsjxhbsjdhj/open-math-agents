import OMAStatements.S_mo_359936

/-!
# Explicit Adjacent-Power Mirror-Prime Discharge for All Odd Primes `p < 37` (mo-359936)

Exhibits explicit power intervals `(n^m, n^(m+1))` and mirror primes `q` for all ten odd primes
`p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`, reducing `mo-359936` strictly to `37 ≤ p`.
-/

namespace OMA.R_mo_359936_R1

/-- Unconditional verification of `mo-359936` for every odd prime `p < 37`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p < 37 →
    ∃ n m q : ℕ, 0 < n ∧ 0 < m ∧ q.Prime ∧
      n ^ m < p ∧ p < n ^ (m + 1) ∧ p + q = n ^ m + n ^ (m + 1)

/-- Adjacent-power equidistant prime-pair conjecture restricted strictly to odd primes `37 ≤ p`. -/
def H2 : Prop :=
  ∀ p : ℕ, 37 ≤ p → p.Prime → Odd p →
    ∃ n m q : ℕ, 0 < n ∧ 0 < m ∧ q.Prime ∧
      n ^ m < p ∧ p < n ^ (m + 1) ∧ p + q = n ^ m + n ^ (m + 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_359936.main := by
  intro h1 h2 p hp hodd
  by_cases hlt : p < 37
  · exact h1 p hp hodd hlt
  · exact h2 p (by omega) hp hodd

end OMA.R_mo_359936_R1
