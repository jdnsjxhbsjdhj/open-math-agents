import OMAReductions.R_oeis_a321576_R3

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a321576_R3_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → p ≠ q →
    (2 ^ p - 1 ≡ 1 [MOD p * q]) → (2 ^ q - 1 ≡ 1 [MOD p * q]) →
    ∃ r : ℕ, r.Prime ∧ (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q])

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → p ≠ q →
    (2 ^ p - 1 ≡ 1 [MOD p * q]) → (2 ^ q - 1 ≡ 1 [MOD p * q]) →
    ∃ r : ℕ, r.Prime ∧ (r ∣ 2 ^ p - 1 ∨ r ∣ 2 ^ q - 1) ∧ ¬ (r ≡ 1 [MOD p * q])

theorem main : H1 → H2 → OMA.R_oeis_a321576_R3.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a321576_R3_H2_R1
