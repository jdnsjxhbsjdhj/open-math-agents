import OMAReductions.R_Erdos479_erdos_479_R1_H2_R1

/-!
Split H1 at k = 0.
-/

namespace OMA.R_Erdos479_erdos_479_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℤ, k ≤ 0 → k ≠ 1 →
    ¬ (k = 0 ∨ k = -1 ∨ k = -2 ∨ ∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i) →
      { n : ℕ | n.Prime ∧ (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

def H2 : Prop :=
  ∀ k : ℤ, 0 < k → k ≠ 1 →
    ¬ (k = 0 ∨ k = -1 ∨ k = -2 ∨ ∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i) →
      { n : ℕ | n.Prime ∧ (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

theorem main : H1 → H2 → OMA.R_Erdos479_erdos_479_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 0
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos479_erdos_479_R1_H2_R1_H1_R1
