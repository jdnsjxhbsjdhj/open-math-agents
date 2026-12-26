import OMAReductions.R_oeis_a396018_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a396018_R1_H2_R1

open OMA.S_oeis_a396018

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 18 < n → n < k →
    ∀ a b : ℕ, IsLeast {m : ℕ | IsWitness n m} a →
      IsLeast {m : ℕ | IsWitness k m} b → a < b

theorem main : H1 → H2 → OMA.R_oeis_a396018_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a396018_R1_H2_R1
