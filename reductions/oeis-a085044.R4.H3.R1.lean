import OMAReductions.R_oeis_a085044_R4

/-!
Split H3 at a = 300.
-/

namespace OMA.R_oeis_a085044_R4_H3_R1

def H1 : Prop :=
  ∀ a m : ℕ, a ≤ 300 → 0 < a → Odd m → 1 < m → 2^64 ≤ 2^a*m →
    (∀ u v : ℕ, 0 < u → 1 < v → u*v = 2^a*m → Nat.Coprime u v →
      (∃ k : ℕ, 1 ≤ k ∧ u.divisors.card + k.divisors.card = (u+k).divisors.card) ∧
      ∀ k : ℕ, 1 ≤ k → u.divisors.card + k.divisors.card = (u+k).divisors.card →
        ¬ Nat.Coprime (k*(u+k)) v) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^a*m).divisors.card + k.divisors.card = (2^a*m+k).divisors.card

def H2 : Prop :=
  ∀ a m : ℕ, 300 < a → 0 < a → Odd m → 1 < m → 2^64 ≤ 2^a*m →
    (∀ u v : ℕ, 0 < u → 1 < v → u*v = 2^a*m → Nat.Coprime u v →
      (∃ k : ℕ, 1 ≤ k ∧ u.divisors.card + k.divisors.card = (u+k).divisors.card) ∧
      ∀ k : ℕ, 1 ≤ k → u.divisors.card + k.divisors.card = (u+k).divisors.card →
        ¬ Nat.Coprime (k*(u+k)) v) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^a*m).divisors.card + k.divisors.card = (2^a*m+k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R4.H3 := by
  intro h1 h2 a m
  by_cases hle : a ≤ 300
  · exact h1 a m hle
  · exact h2 a m (by omega)

end OMA.R_oeis_a085044_R4_H3_R1
