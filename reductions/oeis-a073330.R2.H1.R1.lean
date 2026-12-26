import OMAReductions.R_oeis_a073330_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a073330_R2_H1_R1

open OMA.S_oeis_a073330 Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n)

theorem main : H1 → H2 → OMA.R_oeis_a073330_R2.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a073330_R2_H1_R1
