import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1

open Set

def H1 : Prop :=
  ∀ q a : ℕ, q ≤ 300 → q.Prime → 2 < q → 1 < a →
    q < 2^a → 2^(2*a+1) < q^3 → (19 < q ∨ 16 < a) →
    2^(28 * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(27 * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →
    q^(24 * ((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a) < 2^(25 * ((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ 2^v < q^u) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u < 2^v))

def H2 : Prop :=
  ∀ q a : ℕ, 300 < q → q.Prime → 2 < q → 1 < a →
    q < 2^a → 2^(2*a+1) < q^3 → (19 < q ∨ 16 < a) →
    2^(28 * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(27 * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →
    q^(24 * ((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a) < 2^(25 * ((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a) →
    ∃ u v : ℕ, 0 < v ∧
      ((2^u * a^v < (a+1)^v ∧ 2^v < q^u) ∨
       ((a+1)^v < 2^u * a^v ∧ q^u < 2^v))

theorem main : H1 → H2 → OMA.R_mo_281938_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 q a
  by_cases hle : q ≤ 300
  · exact h1 q a hle
  · exact h2 q a (by omega)

end OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1
