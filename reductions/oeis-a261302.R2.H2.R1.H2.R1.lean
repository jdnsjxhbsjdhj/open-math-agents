import OMAReductions.R_oeis_a261302_R2_H2_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_oeis_a261302_R2_H2_R1_H2_R1

open OMA.S_oeis_a261302 (a)

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → 3 ≤ a n → 2 * n + 1 < a n ^ 2 →
    3 * a n ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 3 ≤ a n → 2 * n + 1 < a n ^ 2 →
    3 * a n ≤ 2 * n + 1 →
    a (n - 1) = a n + 1 → Nat.gcd (a (n - 1)) (2 * (n - 1) + 1) = 1 →
    ¬ a n ∣ (2 * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a261302_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a261302_R2_H2_R1_H2_R1
