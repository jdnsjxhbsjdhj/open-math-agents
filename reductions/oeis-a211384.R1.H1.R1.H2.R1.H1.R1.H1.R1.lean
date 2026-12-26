import OMAReductions.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1

/-!
Split H1 interval 26 ≤ n at n = 326.
-/

namespace OMA.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a211384

def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n → n ≤ 326 → ¬ 2 ∣ n → ¬ IsPrimePow n →
    ¬ IsPrimePow (a (n - 1) + 1) → ¬ 3 ∣ n →
    (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
    n % 4 = 1 → n % 44 ≠ 33 → n % 66 ≠ 55 → n % 234 ≠ 91 → n % 418 ≠ 133 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

def H2 : Prop :=
  ∀ n : ℕ, 326 < n → ¬ 2 ∣ n → ¬ IsPrimePow n →
    ¬ IsPrimePow (a (n - 1) + 1) → ¬ 3 ∣ n →
    (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
    n % 4 = 1 → n % 44 ≠ 33 → n % 66 ≠ 55 → n % 234 ≠ 91 → n % 418 ≠ 133 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

theorem main : H1 → H2 → OMA.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 326
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a211384_R1_H1_R1_H2_R1_H1_R1_H1_R1
