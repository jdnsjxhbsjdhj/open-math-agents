import OMAReductions.R_oeis_a246819_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a246819_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) * |OMA.S_oeis_a246819.a n| ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) * |OMA.S_oeis_a246819.a n| ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a246819_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a246819_R1_H2_R1
