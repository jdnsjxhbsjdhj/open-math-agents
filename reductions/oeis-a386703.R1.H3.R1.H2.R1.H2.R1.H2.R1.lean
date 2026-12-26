import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1

/-!
Split tail 4096 < n at n = 5096.
-/

namespace OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n : ℕ, 4096 < n → n ≤ 5096 → 8 ∣ q n → (p n).Coprime (q n) →
    p n ≡ 1 [MOD 2 ^ (q n).factorization 2] →
    (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q n → p n ≡ 1 [MOD ℓ]) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n ∧
      ¬ (p n ≡ 1 [MOD ℓ ^ (q n).factorization ℓ])

def H2 : Prop :=
  ∀ n : ℕ, 5096 < n → 8 ∣ q n → (p n).Coprime (q n) →
    p n ≡ 1 [MOD 2 ^ (q n).factorization 2] →
    (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q n → p n ≡ 1 [MOD ℓ]) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n ∧
      ¬ (p n ≡ 1 [MOD ℓ ^ (q n).factorization ℓ])

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5096
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1_H2_R1
