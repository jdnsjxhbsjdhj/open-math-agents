import OMAReductions.R_mo_331984_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_331984_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime →
    (¬ ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      2 * p - 1 = a ^ i * b ^ j * (a + b - 1)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ 2 * p - 1 = q ^ e) →
    ∃ x : ℕ, x = (2 * p - 1) + x.totient

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime →
    (¬ ∃ a b i j : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      2 * p - 1 = a ^ i * b ^ j * (a + b - 1)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ 2 * p - 1 = q ^ e) →
    ∃ x : ℕ, x = (2 * p - 1) + x.totient

theorem main : H1 → H2 → OMA.R_mo_331984_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_331984_R1_H2_R1
