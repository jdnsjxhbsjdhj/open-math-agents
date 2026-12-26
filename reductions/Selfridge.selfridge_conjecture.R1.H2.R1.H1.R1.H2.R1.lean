import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → 1024 < k → Squarefree k → p.Prime → p.Coprime k →
    10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →
    2 ^ (k - 1) ≡ 1 [MOD p] →
    p ∣ (p + 1).fib.gcd (k - 1).fib →
    2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → 1024 < k → Squarefree k → p.Prime → p.Coprime k →
    10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →
    2 ^ (k - 1) ≡ 1 [MOD p] →
    p ∣ (p + 1).fib.gcd (k - 1).fib →
    2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H2_R1
