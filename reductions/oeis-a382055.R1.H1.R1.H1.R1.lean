import OMAReductions.R_oeis_a382055_R1_H1_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_oeis_a382055_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → n % 4 = 0 → IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (k : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧ 0 < k ∧
        (Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k + 1)) ∨
         Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → n % 4 = 0 → IsPrimePow (n - 1) →
    ∃ (digits : List ℕ) (k : ℕ),
      digits.Perm (List.range' 1 (n - 2)) ∧ 0 < k ∧
        (Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k + 1)) ∨
         Nat.ofDigits n digits = (n - 1) * (k * ((n - 1) * k - 1)))

theorem main : H1 → H2 → OMA.R_oeis_a382055_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a382055_R1_H1_R1_H1_R1
