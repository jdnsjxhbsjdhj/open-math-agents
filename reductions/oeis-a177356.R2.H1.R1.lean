import OMAReductions.R_oeis_a177356_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a177356_R2_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n z : ℕ, n ≤ 300 → 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

def H2 : Prop :=
  ∀ n z : ℕ, 300 < n → 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2.H1 := by
  intro h1 h2 n z
  by_cases hle : n ≤ 300
  · exact h1 n z hle
  · exact h2 n z (by omega)

end OMA.R_oeis_a177356_R2_H1_R1
