import OMAReductions.R_OeisA1146_conjecture_R2_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1

open OMA.R_OeisA1146_conjecture_R2

def H1 : Prop :=
  ∀ k q : ℕ, k ≤ 300 → 48 ≤ k → 12 ∣ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 →
    6 ∣ q - 1 → 6 ∣ (k - 1) / q + 1 →
    3 ∣ orderOf (2 : ZMod q) →
    False

def H2 : Prop :=
  ∀ k q : ℕ, 300 < k → 48 ≤ k → 12 ∣ k →
    k ^ 4 - 1 ∣ 2 ^ k - 1 →
    q.Prime → q ∣ k - 1 →
    6 ∣ q - 1 → 6 ∣ (k - 1) / q + 1 →
    3 ∣ orderOf (2 : ZMod q) →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2_H1_R1.H1 := by
  intro h1 h2 k q
  by_cases hle : k ≤ 300
  · exact h1 k q hle
  · exact h2 k q (by omega)

end OMA.R_OeisA1146_conjecture_R2_H1_R1_H1_R1
