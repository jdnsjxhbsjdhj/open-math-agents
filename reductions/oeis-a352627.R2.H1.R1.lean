import OMAReductions.R_oeis_a352627_R2

/-!
Split H1 interval 1000000 < n at n = 1001000.
-/

namespace OMA.R_oeis_a352627_R2_H1_R1

open Nat

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1001000 → n % 4 = 1 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

def H2 : Prop :=
  ∀ n : ℕ, 1001000 < n → n % 4 = 1 →
    (∀ t : ℕ, 1 < t → ¬ t^4 ∣ n) →
    (∀ c d : ℕ, c≤8 → d≤8 →
      ∃ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        (p%8=5 ∨ p%8=7) ∧ ¬ Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) →
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))

theorem main : H1 → H2 → OMA.R_oeis_a352627_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a352627_R2_H1_R1
