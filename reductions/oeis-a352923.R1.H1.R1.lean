import OMAReductions.R_oeis_a352923_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a352923_R1_H1_R1

open OMA.S_oeis_a352923

def H1 : Prop :=
  ∀ n s : ℕ, n ≤ 300 → 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

def H2 : Prop :=
  ∀ n s : ℕ, 300 < n → 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

theorem main : H1 → H2 → OMA.R_oeis_a352923_R1.H1 := by
  intro h1 h2 n s
  by_cases hle : n ≤ 300
  · exact h1 n s hle
  · exact h2 n s (by omega)

end OMA.R_oeis_a352923_R1_H1_R1
