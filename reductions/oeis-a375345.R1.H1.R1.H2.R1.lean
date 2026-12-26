import OMAReductions.R_oeis_a375345_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a375345_R1_H1_R1_H2_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 300 → 2 ≤ n → m ≤ n - 1 → b n m < 3 * n

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → 2 ≤ n → m ≤ n - 1 → b n m < 3 * n

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1_H1_R1.H2 := by
  intro h1 h2 n m
  by_cases hle : n ≤ 300
  · exact h1 n m hle
  · exact h2 n m (by omega)

end OMA.R_oeis_a375345_R1_H1_R1_H2_R1
