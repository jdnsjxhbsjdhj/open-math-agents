import OMAReductions.R_oeis_a005809_R1_H2_R1_H3_R1

/-!
Split H1 interval 102 ≤ n at n = 402.
-/

namespace OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n ≤ 402 → n % 2 = 0 → ¬ 3 ∣ n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n) + 1)).filter (fun i =>
        p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e+1) →
      Nat.choose (3*r) r ≡ 3 [MOD p^3]) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, 2 ≤ r → n = r * p ^ (e+1) →
      p^3 ≤ Nat.choose (3*r) r - 3) →
    (∃ a p e : ℕ, 5 ≤ a ∧ p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1)) →
    ¬ Nat.choose (3*n) n ≡ 3 [MOD n^3]

def H2 : Prop :=
  ∀ n : ℕ, 402 < n → n % 2 = 0 → ¬ 3 ∣ n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n) + 1)).filter (fun i =>
        p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e+1) →
      Nat.choose (3*r) r ≡ 3 [MOD p^3]) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, 2 ≤ r → n = r * p ^ (e+1) →
      p^3 ≤ Nat.choose (3*r) r - 3) →
    (∃ a p e : ℕ, 5 ≤ a ∧ p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1)) →
    ¬ Nat.choose (3*n) n ≡ 3 [MOD n^3]

theorem main : H1 → H2 → OMA.R_oeis_a005809_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 402
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1
