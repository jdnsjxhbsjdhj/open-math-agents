import OMAReductions.R_OeisA242174_conjecture_1_R1_H1_R1_H2_R1

/-!
Split tail 4096 < n at n = 5096.
-/

namespace OMA.R_OeisA242174_conjecture_1_R1_H1_R1_H2_R1_H2_R1

open OeisA242174 Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 4096 < n → n ≤ 5096 → (∀ p : ℕ, p.Prime → p ∣ franel 4 n → p ≤ 4*(n-1)+1) →
    (∀ p : ℕ, p.Prime → (4*n=3*p+1 ∨ 4*n+1=3*p) →
      ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ p ∣ franel 4 k) →
    (∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n) →
    ∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ franel 4 k

def H2 : Prop :=
  ∀ n : ℕ, 5096 < n → (∀ p : ℕ, p.Prime → p ∣ franel 4 n → p ≤ 4*(n-1)+1) →
    (∀ p : ℕ, p.Prime → (4*n=3*p+1 ∨ 4*n+1=3*p) →
      ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ p ∣ franel 4 k) →
    (∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n) →
    ∃ p : ℕ, p.Prime ∧ 2*n+1 ≤ p ∧ p ∣ franel 4 n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ franel 4 k

theorem main : H1 → H2 → OMA.R_OeisA242174_conjecture_1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5096
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA242174_conjecture_1_R1_H1_R1_H2_R1_H2_R1
