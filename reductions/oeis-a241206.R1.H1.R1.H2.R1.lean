import OMAReductions.R_oeis_a241206_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a241206_R1_H1_R1_H2_R1

open OMA.S_oeis_a241206

def H1 : Prop :=
  ∀ k a : ℕ, k ≤ 300 → 2 ≤ k → (a = 1 ∨ a = 7) → ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime →
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime ∧
      (Nat.ofDigits 10 (List.replicate k a ++ [9])) < (10^(k+1)-(1+d*10^j))

def H2 : Prop :=
  ∀ k a : ℕ, 300 < k → 2 ≤ k → (a = 1 ∨ a = 7) → ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime →
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime ∧
      (Nat.ofDigits 10 (List.replicate k a ++ [9])) < (10^(k+1)-(1+d*10^j))

theorem main : H1 → H2 → OMA.R_oeis_a241206_R1_H1_R1.H2 := by
  intro h1 h2 k a
  by_cases hle : k ≤ 300
  · exact h1 k a hle
  · exact h2 k a (by omega)

end OMA.R_oeis_a241206_R1_H1_R1_H2_R1
