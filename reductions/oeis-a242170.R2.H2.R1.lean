import OMAReductions.R_oeis_a242170_R2

/-!
Split tail 2 < n at n = 302.
-/

namespace OMA.R_oeis_a242170_R2_H2_R1

open OMA.S_oeis_a242170 Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 302 → ∀ D : ℕ → ℕ, D 0 = 1 → D 1 = 2*n - 1 →
    (∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) →
    ∀ d : ℕ, Squarefree d → d.Coprime (2*n).factorial →
      d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) →
      d^2 ≤ 2^n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L28-L57 (via LTS Wiki)

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∀ D : ℕ → ℕ, D 0 = 1 → D 1 = 2*n - 1 →
    (∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) →
    ∀ d : ℕ, Squarefree d → d.Coprime (2*n).factorial →
      d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) →
      d^2 ≤ 2^n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L28-L57 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_oeis_a242170_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242170_R2_H2_R1
