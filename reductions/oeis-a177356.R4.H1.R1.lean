import OMAReductions.R_oeis_a177356_R4

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a177356_R4_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n z : ℕ, n ≤ 300 → 2 ≤ n → n % 2 = 0 → z < n → z % 2 = 1 →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

def H2 : Prop :=
  ∀ n z : ℕ, 300 < n → 2 ≤ n → n % 2 = 0 → z < n → z % 2 = 1 →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R4.H1 := by
  intro h1 h2 n z
  by_cases hle : n ≤ 300
  · exact h1 n z hle
  · exact h2 n z (by omega)

end OMA.R_oeis_a177356_R4_H1_R1
