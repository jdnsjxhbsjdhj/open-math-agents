import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2

/-!
Split H3 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ n : ℕ, k + 1 ≤ n ∧
    (k + 1 + (Nat.choose n (k + 1)).factorization 2 ≤
      (Nat.digits 2 (k + 1)).count 1 + (Nat.digits 2 n).count 1) ∧
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ n : ℕ, k + 1 ≤ n ∧
    (k + 1 + (Nat.choose n (k + 1)).factorization 2 ≤
      (Nat.digits 2 (k + 1)).count 1 + (Nat.digits 2 n).count 1) ∧
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2_H3_R1
