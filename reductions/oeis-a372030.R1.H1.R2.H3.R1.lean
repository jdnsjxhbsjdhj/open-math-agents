import OMAReductions.R_oeis_a372030_R1_H1_R2

/-!
Split H3 at v = 300.
-/

namespace OMA.R_oeis_a372030_R1_H1_R2_H3_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ v u : ℕ, v ≤ 300 → 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →
    0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →
    (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →
    5 * (2 * u - (5 * u + 2) / 3) ≤
      8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ).ncard

def H2 : Prop :=
  ∀ v u : ℕ, 300 < v → 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →
    0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →
    (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →
    5 * (2 * u - (5 * u + 2) / 3) ≤
      8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ).ncard

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H1_R2.H3 := by
  intro h1 h2 v u
  by_cases hle : v ≤ 300
  · exact h1 v u hle
  · exact h2 v u (by omega)

end OMA.R_oeis_a372030_R1_H1_R2_H3_R1
