import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1

/-!
Split H3 at t = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1_H3_R1

open Polynomial Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → ∃ J : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) →
    t.Prime → t%3=1 → 312<t → ¬t^J∣m

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → ∃ J : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) →
    t.Prime → t%3=1 → 312<t → ¬t^J∣m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R1_H3_R1
