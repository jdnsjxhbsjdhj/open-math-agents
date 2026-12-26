import OMAReductions.R_mo_268590_R2_H2_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_mo_268590_R2_H2_R1_H2_R1

open OMA.S_mo_268590

def H1 : Prop :=
  ∀ N b : ℕ, N ≤ 300 → 2 ≤ b →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length < (Nat.digits b N).length →
    (Nat.digits b N).length ≠ 9 →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

def H2 : Prop :=
  ∀ N b : ℕ, 300 < N → 2 ≤ b →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    b < 3 * ((Nat.digits b N).length - 1) →
    (Nat.digits (b + 2) N).length < (Nat.digits b N).length →
    (Nat.digits b N).length ≠ 9 →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R2_H2_R1.H2 := by
  intro h1 h2 N b
  by_cases hle : N ≤ 300
  · exact h1 N b hle
  · exact h2 N b (by omega)

end OMA.R_mo_268590_R2_H2_R1_H2_R1
