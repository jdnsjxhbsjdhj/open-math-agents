import OMAReductions.R_oeis_a236417_R1_H3_R1

/-!
Split H1 interval 451 < n at n = 751.
-/

namespace OMA.R_oeis_a236417_R1_H3_R1_H1_R1

open OMA.S_oeis_a236417

def H1 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 751 → n%4 = 1 →
    ∃ x y e p : ℕ, x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = n ∧
      p.Prime ∧ (r p).Prime ∧
      ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
        12*p = 6*x.totient + 2^e*y.totient + 12) ∨
       (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
        12*p = 6*(2^e*y.totient) + x.totient + 12))

def H2 : Prop :=
  ∀ n : ℕ, 751 < n → n%4 = 1 →
    ∃ x y e p : ℕ, x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = n ∧
      p.Prime ∧ (r p).Prime ∧
      ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
        12*p = 6*x.totient + 2^e*y.totient + 12) ∨
       (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
        12*p = 6*(2^e*y.totient) + x.totient + 12))

theorem main : H1 → H2 → OMA.R_oeis_a236417_R1_H3_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 751
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236417_R1_H3_R1_H1_R1
