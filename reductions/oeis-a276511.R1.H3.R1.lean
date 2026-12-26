import OMAReductions.R_oeis_a276511_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_oeis_a276511_R1_H3_R1

open OMA.S_oeis_a276511

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → (catalanMersenne k).Prime → (2 ^ catalanMersenne k - 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (catalanMersenne k).Prime → (2 ^ catalanMersenne k - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a276511_R1.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a276511_R1_H3_R1
