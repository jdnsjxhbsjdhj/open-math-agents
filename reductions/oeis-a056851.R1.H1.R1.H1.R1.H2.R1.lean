import OMAReductions.R_oeis_a056851_R1_H1_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a056851_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 257 ≤ k → Even n → n % 128 = 0 → n % 9 = 0 →
    (n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 257 ≤ k → Even n → n % 128 = 0 → n % 9 = 0 →
    (n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → OMA.R_oeis_a056851_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a056851_R1_H1_R1_H1_R1_H2_R1
