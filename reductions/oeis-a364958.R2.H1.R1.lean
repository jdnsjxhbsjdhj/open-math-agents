import OMAReductions.R_oeis_a364958_R2

/-!
Split H1 interval 91 < n at n = 391.
-/

namespace OMA.R_oeis_a364958_R2_H1_R1

open OMA.S_oeis_a364958 Finset
open scoped BigOperators Classical
open OMA.S_oeis_a364958 ParallelA364958

def H1 : Prop :=
  ∀ n : ℕ, 91 < n → n ≤ 391 → ¬3 ∣ n → Even n →
      (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 → a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 391 < n → ¬3 ∣ n → Even n →
      (Nat.digits 3 n).sum = (n.primeFactorsList.filter (fun p : ℕ => p ≠ 3)).length+1 → a n ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a364958_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 391
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a364958_R2_H1_R1
