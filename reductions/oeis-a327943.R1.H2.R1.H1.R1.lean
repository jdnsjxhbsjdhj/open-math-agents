import OMAReductions.R_oeis_a327943_R1_H2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_oeis_a327943_R1_H2_R1_H1_R1

open Nat

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 3 = 2 → ∀ B : ℕ,
    ∃ c r q : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      ((∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
        (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5))) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 3 = 2 → ∀ B : ℕ,
    ∃ c r q : ℕ, 0 < c ∧ 0 < r ∧ q ∈ r.primeFactors ∧ B < q ∧
      Nat.Coprime r (6 * k * (k - 1) * (k ^ 2 - k + 1)) ∧
      ((∃ a : ℕ, 1 ≤ a ∧ c = 3 ^ a ∧ c ∣ k - 2) ∨
        (c ∣ k ^ 2 - k + 1 ∧ ¬ 3 ∣ c ∧ (c ≠ 1 → r % 6 = 5))) ∧
      ∀ p ∈ r.primeFactors,
        (k : ZMod p) ^ ((c * (r / p ^ r.factorization p)) % orderOf (k : ZMod p)) =
          1 - (k : ZMod p) ∧
        (k - 1) ^ (p - 1) ≡ 1 [MOD p ^ r.factorization p]

theorem main : H1 → H2 → OMA.R_oeis_a327943_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a327943_R1_H2_R1_H1_R1
