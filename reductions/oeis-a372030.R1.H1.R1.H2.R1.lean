import OMAReductions.R_oeis_a372030_R1_H1_R1

/-!
Split tail 0 < v at v = 300.
-/

namespace OMA.R_oeis_a372030_R1_H1_R1_H2_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ v : ℕ, 0 < v → v ≤ 300 → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

def H2 : Prop :=
  ∀ v : ℕ, 300 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) →
    (∀ n : ℕ, 0 < n → a n ≠ v) →
    (∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ ∃ m : ℕ, v < m ∧ m ≤ a k + v ∧ m ∉ terms (k - 1)) →
    ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧ a k + v ∉ terms (k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H1_R1.H2 := by
  intro h1 h2 v hlo
  by_cases hle : v ≤ 300
  · exact h1 v hlo hle
  · exact h2 v (by omega)

end OMA.R_oeis_a372030_R1_H1_R1_H2_R1
