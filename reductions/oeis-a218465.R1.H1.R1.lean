import OMAReductions.R_oeis_a218465_R1

/-!
Split H1 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a218465_R1_H1_R1

open OMA.S_oeis_a218465 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → {b : ℕ | 2 * n + 1 < b ∧ (forward n b).Prime ∧ (backward n b).Prime}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → {b : ℕ | 2 * n + 1 < b ∧ (forward n b).Prime ∧ (backward n b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a218465_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a218465_R1_H1_R1
