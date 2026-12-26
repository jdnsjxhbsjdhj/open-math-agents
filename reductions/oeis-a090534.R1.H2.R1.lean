import OMAReductions.R_oeis_a090534_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_oeis_a090534_R1_H2_R1

open OMA.S_oeis_a090534

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ m : ℕ, B < m ∧ ∃ S : Finset ℕ,
    (∀ x ∈ S, (x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) ∧
        ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ p ^ e = x) ∧
    ∀ A : Finset ℕ, (∀ x ∈ A, x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) →
      A.card ≤ m ^ 2 * S.card

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ m : ℕ, B < m ∧ ∃ S : Finset ℕ,
    (∀ x ∈ S, (x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) ∧
        ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ p ^ e = x) ∧
    ∀ A : Finset ℕ, (∀ x ∈ A, x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) →
      A.card ≤ m ^ 2 * S.card

theorem main : H1 → H2 → OMA.R_oeis_a090534_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a090534_R1_H2_R1
