import OMAReductions.R_oeis_a262357_R2_H2_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a262357_R2_H2_R1_H1_R1

open OMA.S_oeis_a262357

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → n % 4 ≠ 0 → a n = 1 →
    ∀ w x y z : ℕ, P n w x y z →
    (∀ p : ℕ, p.Prime → p ∣ w → p ∣ x → p ∣ y → p ∣ z → False) →
    n ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 ≠ 0 → a n = 1 →
    ∀ w x y z : ℕ, P n w x y z →
    (∀ p : ℕ, p.Prime → p ∣ w → p ∣ x → p ∣ y → p ∣ z → False) →
    n ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a262357_R2_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a262357_R2_H2_R1_H1_R1
