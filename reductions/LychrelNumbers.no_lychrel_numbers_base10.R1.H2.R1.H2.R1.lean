import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1

/-!
Split tail 196 < n at n = 496.
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1

open LychrelNumbers

def H1 : Prop :=
  ∀ n : ℕ, 196 < n → n ≤ 496 → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

def H2 : Prop :=
  ∀ n : ℕ, 496 < n → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 496
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1
