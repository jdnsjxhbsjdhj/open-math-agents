import OMAReductions.R_oeis_a000009_R3

/-!
Split H4 interval 7 < n at n = 307.
-/

namespace OMA.R_oeis_a000009_R3_H4_R1

open OMA.S_oeis_a000009

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 307 → ¬ strictPartitionCount n ∣ partitionCount n + 1

/-! ## `q(n)` as a subset count -/

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → ¬ strictPartitionCount n ∣ partitionCount n + 1

/-! ## `q(n)` as a subset count -/

theorem main : H1 → H2 → OMA.R_oeis_a000009_R3.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a000009_R3_H4_R1
