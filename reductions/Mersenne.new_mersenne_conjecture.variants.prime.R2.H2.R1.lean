import OMAReductions.R_Mersenne_new_mersenne_conjecture_variants_prime_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → Odd p → 23 < p →
    (((mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p) ∨
     ((mersenne p).Prime ∧ Mersenne.Nat.IsSpecialForm p) ∨
     (Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p)) →
    (mersenne p).Prime ∧ Mersenne.Nat.GivesWagstaffPrime p ∧ Mersenne.Nat.IsSpecialForm p

theorem main : H1 → H2 → OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R2_H2_R1
