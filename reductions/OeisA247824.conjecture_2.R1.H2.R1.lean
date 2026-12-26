import OMAReductions.R_OeisA247824_conjecture_2_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_OeisA247824_conjecture_2_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → k ≤ 64 → ∃ blocks : Finset (ℕ × ℕ),
    (∀ m : ℕ, 1 ≤ m → m < 1748116320732 → ∃ b ∈ blocks, b.1 ≤ m ∧ m ≤ b.2) ∧
    ∀ b ∈ blocks, Nat.primeCounting (k*(b.2+1322164)-20868473) < b.1 ∨
      b.2 ≤ Nat.primeCounting' (k*(b.1+1322164)-20868473) ∨
      (b.1 = b.2 ∧ ¬ Nat.Prime (k*(b.1+1322164)-20868473))

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 64 → ∃ blocks : Finset (ℕ × ℕ),
    (∀ m : ℕ, 1 ≤ m → m < 1748116320732 → ∃ b ∈ blocks, b.1 ≤ m ∧ m ≤ b.2) ∧
    ∀ b ∈ blocks, Nat.primeCounting (k*(b.2+1322164)-20868473) < b.1 ∨
      b.2 ≤ Nat.primeCounting' (k*(b.1+1322164)-20868473) ∨
      (b.1 = b.2 ∧ ¬ Nat.Prime (k*(b.1+1322164)-20868473))

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA247824_conjecture_2_R1_H2_R1
