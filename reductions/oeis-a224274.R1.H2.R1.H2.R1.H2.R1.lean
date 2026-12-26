import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd n → ¬ n.Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Odd n → ¬ n.Prime →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H2_R1
