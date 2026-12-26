import OMAReductions.R_oeis_a116997_R1

/-!
Split H1 interval 7 < L at L = 307.
-/

namespace OMA.R_oeis_a116997_R1_H1_R1

open OMA.S_oeis_a116997

def H1 : Prop :=
  ∀ L : ℕ, 7 < L → L ≤ 307 → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

def H2 : Prop :=
  ∀ L : ℕ, 307 < L → L % 2 = 1 →
    ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, k < L → Even (goldbachStep^[k] (2 * n))

theorem main : H1 → H2 → OMA.R_oeis_a116997_R1.H1 := by
  intro h1 h2 L hlo
  by_cases hle : L ≤ 307
  · exact h1 L hlo hle
  · exact h2 L (by omega)

end OMA.R_oeis_a116997_R1_H1_R1
