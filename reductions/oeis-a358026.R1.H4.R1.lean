import OMAReductions.R_oeis_a358026_R1

/-!
Split H4 at m = 300.
-/

namespace OMA.R_oeis_a358026_R1_H4_R1

open OMA.S_oeis_a358026

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n

theorem main : H1 → H2 → OMA.R_oeis_a358026_R1.H4 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_oeis_a358026_R1_H4_R1
