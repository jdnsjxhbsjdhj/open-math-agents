import OMAReductions.R_oeis_a055032_R1_H2_R1

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a055032_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a055032_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a055032_R1_H2_R1_H2_R1
