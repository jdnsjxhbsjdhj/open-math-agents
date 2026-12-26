import OMAReductions.R_oeis_a374264_R2

/-!
Split H1 interval 6 ≤ n at n = 306.
-/

namespace OMA.R_oeis_a374264_R2_H1_R1

open OMA.S_oeis_a374264

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 306 → n.Prime → ∃ p : ℕ, p.Prime ∧ n < p ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) ∧
    (n ∣ (Nat.digits 2 p).sum ∨ ∃ l : ℕ, l.Prime ∧ n < l ∧
       l < baseVal p (n+1) ∧ l ∣ baseVal p (n+1))

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → n.Prime → ∃ p : ℕ, p.Prime ∧ n < p ∧
    (∀ b : ℕ, 2 ≤ b → b ≤ n → (baseVal p b).Prime) ∧
    (n ∣ (Nat.digits 2 p).sum ∨ ∃ l : ℕ, l.Prime ∧ n < l ∧
       l < baseVal p (n+1) ∧ l ∣ baseVal p (n+1))

theorem main : H1 → H2 → OMA.R_oeis_a374264_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a374264_R2_H1_R1
