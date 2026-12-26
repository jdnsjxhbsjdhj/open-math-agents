import OMAReductions.R_oeis_a289194_R1_H2_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a289194_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a289194 Finset

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → (∃ a b : ℕ, 0 < b ∧ b < a ∧ a &&& b = 0 ∧
    d = 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))+1) →
    (∀ k : ℕ, 6≤k → d+3≠8*2^k) →
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ (NoIsolatedOne t ∨ NoIsolatedOne (5*t))

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → (∃ a b : ℕ, 0 < b ∧ b < a ∧ a &&& b = 0 ∧
    d = 4*(Nat.ofDigits (4:ℕ) (Nat.digits 2 a)-Nat.ofDigits (4:ℕ) (Nat.digits 2 b))+1) →
    (∀ k : ℕ, 6≤k → d+3≠8*2^k) →
    ∃ t : ℕ, 0<t ∧ NoIsolatedOne (d*t) ∧ (NoIsolatedOne t ∨ NoIsolatedOne (5*t))

theorem main : H1 → H2 → OMA.R_oeis_a289194_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_oeis_a289194_R1_H2_R1_H2_R1_H1_R1
