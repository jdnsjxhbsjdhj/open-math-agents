import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1

/-!
Split H4 interval 1262 ≤ d at d = 2262.
-/

namespace OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ d : ℕ, 1262 ≤ d → d ≤ 2262 → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

def H2 : Prop :=
  ∀ d : ℕ, 2262 < d → d % 4 = 2 →
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 2 ^ d + 1 → q ∣ 2 ^ d + 1 →
      73 < p → p ≤ q → d = orderOf ((2 : ZMod p), (2 : ZMod q)) / 2 →
        ∀ n : ℕ, n % 2 = 1 → 2 * d ∣ n ^ 2 + 3 → p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1.H4 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 2262
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1_H4_R1
