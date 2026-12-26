import OMAReductions.R_OeisA401006_eventually_prime_R2

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_OeisA401006_eventually_prime_R2_H1_R1

open OeisA401006

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → n % 2 = 1 → ∃ t : ℕ,
    ((a^[t]) n).Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) n = p * q

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → n % 2 = 1 → ∃ t : ℕ,
    ((a^[t]) n).Prime ∨ ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ 2 < p ∧ p ≤ q ∧ (a^[t]) n = p * q

theorem main : H1 → H2 → OMA.R_OeisA401006_eventually_prime_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA401006_eventually_prime_R2_H1_R1
