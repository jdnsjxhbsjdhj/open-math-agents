import OMAReductions.R_oeis_a373444_R1_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a373444_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a373444 OMA.R_oeis_a373444_R1_H2_R1
open scoped Classical in
open scoped Classical in
open scoped Classical in

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 10^8 ≤ n → ¬9 ∣ n → n%49 ≠ 1 → n%3 = 1 →
    (∀ d : ℕ, 7 ≤ d → 10*d^4 ≤ n → ¬ d^2 ∣ 40*n+9) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k) → IsRepresentable n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 10^8 ≤ n → ¬9 ∣ n → n%49 ≠ 1 → n%3 = 1 →
    (∀ d : ℕ, 7 ≤ d → 10*d^4 ≤ n → ¬ d^2 ∣ 40*n+9) →
    (∀ a b k : ℕ, 2 ≤ a → polygonal k < n →
      (2^a*5^b) ∣ n - polygonal k →
      (2^a*5^b)*((∑ d ∈ (2^a*5^b).divisors, d)+1) < n - polygonal k) → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373444_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a373444_R1_H2_R1_H2_R1_H1_R1
