import OMAReductions.R_oeis_a224274_R1_H2_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_oeis_a224274_R1_H2_R1_H1_R1

open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → Even n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → Even n →
    (∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) →
    ¬ (OMA.S_oeis_a224274.a n ≡ 1 [MOD n ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a224274_R1_H2_R1_H1_R1
