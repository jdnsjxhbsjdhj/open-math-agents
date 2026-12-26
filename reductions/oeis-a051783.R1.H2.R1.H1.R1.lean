import OMAReductions.R_oeis_a051783_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a051783_R1_H2_R1_H1_R1

open OMA.S_oeis_a051783

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 6 = 1 → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 6 = 1 → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

theorem main : H1 → H2 → OMA.R_oeis_a051783_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a051783_R1_H2_R1_H1_R1
