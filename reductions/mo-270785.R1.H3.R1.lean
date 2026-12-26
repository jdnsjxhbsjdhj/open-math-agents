import OMAReductions.R_mo_270785_R1

/-!
Split H3 at r = 300.
-/

namespace OMA.R_mo_270785_R1_H3_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → 5 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, r < n → (∀ q : ℕ, q.Prime → q ∣ n * (n - 1) * (n - 3) * (n - 4) → q ≤ r) → a n ≠ 0

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → 5 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, r < n → (∀ q : ℕ, q.Prime → q ∣ n * (n - 1) * (n - 3) * (n - 4) → q ≤ r) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_mo_270785_R1.H3 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_mo_270785_R1_H3_R1
