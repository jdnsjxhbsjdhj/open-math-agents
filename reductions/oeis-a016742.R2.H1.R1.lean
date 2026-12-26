import OMAReductions.R_oeis_a016742_R2

/-!
Split H1 at o = 300.
-/

namespace OMA.R_oeis_a016742_R2_H1_R1

open Matrix OMA.S_oeis_a016742
open scoped Kronecker

def H1 : Prop :=
  ∀ o : ℕ, o ≤ 300 → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

def H2 : Prop :=
  ∀ o : ℕ, 300 < o → Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

theorem main : H1 → H2 → OMA.R_oeis_a016742_R2.H1 := by
  intro h1 h2 o
  by_cases hle : o ≤ 300
  · exact h1 o hle
  · exact h2 o (by omega)

end OMA.R_oeis_a016742_R2_H1_R1
