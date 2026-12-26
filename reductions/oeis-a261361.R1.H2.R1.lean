import OMAReductions.R_oeis_a261361_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a261361_R1_H2_R1

open OMA.S_oeis_a261361

def H1 : Prop :=
  ∀ a b c : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → Even (a + b + c) → a ≠ b → {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ (a : ℤ) * prime pq.1 - b * prime pq.2 = c}.Infinite

def H2 : Prop :=
  ∀ a b c : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c → Even (a + b + c) → a ≠ b → {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ (a : ℤ) * prime pq.1 - b * prime pq.2 = c}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a261361_R1.H2 := by
  intro h1 h2 a b c
  by_cases h : a ≤ 300
  · exact h1 a b c h
  · exact h2 a b c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261361_R1_H2_R1
