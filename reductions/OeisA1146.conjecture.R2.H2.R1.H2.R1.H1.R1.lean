import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k t : ℕ, k ≤ 300 → 9 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    (∃ a b : ℕ, orderOf (2 : ZMod (k + 1)) = 2 ^ a ∧
      orderOf (2 : ZMod (k ^ 2 + 1)) = 2 ^ b) →
    False

def H2 : Prop :=
  ∀ k t : ℕ, 300 < k → 9 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    (∃ a b : ℕ, orderOf (2 : ZMod (k + 1)) = 2 ^ a ∧
      orderOf (2 : ZMod (k ^ 2 + 1)) = 2 ^ b) →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k t
  by_cases hle : k ≤ 300
  · exact h1 k t hle
  · exact h2 k t (by omega)

end OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1
