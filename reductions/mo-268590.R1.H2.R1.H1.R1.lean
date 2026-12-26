import OMAReductions.R_mo_268590_R1_H2_R1

/-!
Split H1 at N = 300.
-/

namespace OMA.R_mo_268590_R1_H2_R1_H1_R1

open OMA.S_mo_268590

def H1 : Prop :=
  ∀ N b : ℕ, N ≤ 300 → 6 ≤ b → 7 ≤ (Nat.digits b N).length →
    Odd (Nat.digits b N).length →
    (Nat.digits (b + 1) N).length = (Nat.digits b N).length →
    (Nat.digits (b + 2) N).length = (Nat.digits b N).length →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

def H2 : Prop :=
  ∀ N b : ℕ, 300 < N → 6 ≤ b → 7 ≤ (Nat.digits b N).length →
    Odd (Nat.digits b N).length →
    (Nat.digits (b + 1) N).length = (Nat.digits b N).length →
    (Nat.digits (b + 2) N).length = (Nat.digits b N).length →
    (Nat.digits (b + 3) N).length < (Nat.digits b N).length →
    ¬ (∀ i < 4, NontrivPalindrome (b + i) N)

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H2_R1.H1 := by
  intro h1 h2 N b
  by_cases hle : N ≤ 300
  · exact h1 N b hle
  · exact h2 N b (by omega)

end OMA.R_mo_268590_R1_H2_R1_H1_R1
