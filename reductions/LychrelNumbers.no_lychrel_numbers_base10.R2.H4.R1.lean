import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2

/-!
Split H4 interval 7688 < n at n = 8688.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1

open LychrelNumbers
open Function

def H1 : Prop :=
  ∀ n : ℕ, 7688 < n → n ≤ 8688 → 11 ∣ n → ¬ IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    n ≠ 13783 → n ≠ 17787 → lychrelStep n ≠ 13783 → lychrelStep n ≠ 17787 →
    (∀ m : ℕ, 0 < m → m < n → 11 ∣ m →
      lychrelStep m ≠ n ∧ lychrelStep m ≠ lychrelStep n) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 8688 < n → 11 ∣ n → ¬ IsPalindrome10 n →
    (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
    n ≠ 13783 → n ≠ 17787 → lychrelStep n ≠ 13783 → lychrelStep n ≠ 17787 →
    (∀ m : ℕ, 0 < m → m < n → 11 ∣ m →
      lychrelStep m ≠ n ∧ lychrelStep m ≠ lychrelStep n) →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 8688
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1
