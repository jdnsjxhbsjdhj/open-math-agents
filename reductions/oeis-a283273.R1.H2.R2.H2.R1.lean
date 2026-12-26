import OMAReductions.R_oeis_a283273_R1_H2_R2

/-!
Split tail 300 < n at n = 600.
-/

namespace OMA.R_oeis_a283273_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 4 ≠ 0 → n % 8 ≠ 7 →
    n ∉ [1593, 1761, 1857, 1873, 2386, 3441, 3529, 7387, 7406, 16921, 19090, 23313, 33961, 74841, 109153, 472882] →
    (∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2) →
    (∀ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) →
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 →
      s^2+a^2 < 5*(n:ℤ) ∧ ¬ 7 ∣ s) →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 ∧
      7 ∣ 3*a+b-2*s ∧ a+5*b ≤ 0

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 4 ≠ 0 → n % 8 ≠ 7 →
    n ∉ [1593, 1761, 1857, 1873, 2386, 3441, 3529, 7387, 7406, 16921, 19090, 23313, 33961, 74841, 109153, 472882] →
    (∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2) →
    (∀ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) →
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 →
      s^2+a^2 < 5*(n:ℤ) ∧ ¬ 7 ∣ s) →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2 ∧
      7 ∣ 3*a+b-2*s ∧ a+5*b ≤ 0

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283273_R1_H2_R2_H2_R1
