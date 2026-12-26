import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1

open LychrelNumbers
open Function

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 11 ∣ n → IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 11 ∣ n → IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n))

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1
