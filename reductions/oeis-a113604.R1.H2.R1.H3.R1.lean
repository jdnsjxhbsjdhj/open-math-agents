import OMAReductions.R_oeis_a113604_R1_H2_R1

/-!
Split H3 interval 1000 < n at n = 2000.
-/

namespace OMA.R_oeis_a113604_R1_H2_R1_H3_R1

open OMA.S_oeis_a113604

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → (∀ k : ℕ, ¬ 3 ∣ f^[k] n ∧ n + k ≤ f^[k] n) →
    ∃ k : ℕ, (f^[k] n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → (∀ k : ℕ, ¬ 3 ∣ f^[k] n ∧ n + k ≤ f^[k] n) →
    ∃ k : ℕ, (f^[k] n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a113604_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a113604_R1_H2_R1_H3_R1
