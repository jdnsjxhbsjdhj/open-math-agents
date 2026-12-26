import OMAReductions.R_oeis_a236567_R1_H2_R1

/-!
Split H3 interval 70 < n at n = 370.
-/

namespace OMA.R_oeis_a236567_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 70 < n → n ≤ 370 → n ≠ 150 → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + 2) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k + Nat.totient (n-k))

def H2 : Prop :=
  ∀ n : ℕ, 370 < n → n ≠ 150 → (n ≤ 2688 ∨ ¬ 8 ∣ n) →
    (¬ ∃ p s : ℕ, p.Prime ∧ p < n ∧ (n-p).Prime ∧ n = s^2 + 2) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k + Nat.totient (n-k))

theorem main : H1 → H2 → OMA.R_oeis_a236567_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 370
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236567_R1_H2_R1_H3_R1
