import OMAReductions.R_oeis_a338472_R1_H2_R2

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a338472_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd n →
    (∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n / q - 1) ∧ q ∣ (n / q - 1)) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Odd n →
    (∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n / q - 1) ∧ q ∣ (n / q - 1)) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a338472_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a338472_R1_H2_R2_H2_R1
