import OMAReductions.R_oeis_a056777_R1_H2_R1

/-!
Split H1 interval 1 < v at v = 301.
-/

namespace OMA.R_oeis_a056777_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v ≤ 301 → Odd v → ¬ IsPrimePow v →
    v.totient * sigma 1 v + 4*v + 12 ≤ v^2 →
    (v+6).totient = v.totient+12 → sigma 1 (v+6) = sigma 1 v+4 → False

def H2 : Prop :=
  ∀ v : ℕ, 301 < v → Odd v → ¬ IsPrimePow v →
    v.totient * sigma 1 v + 4*v + 12 ≤ v^2 →
    (v+6).totient = v.totient+12 → sigma 1 (v+6) = sigma 1 v+4 → False

theorem main : H1 → H2 → OMA.R_oeis_a056777_R1_H2_R1.H1 := by
  intro h1 h2 v hlo
  by_cases hle : v ≤ 301
  · exact h1 v hlo hle
  · exact h2 v (by omega)

end OMA.R_oeis_a056777_R1_H2_R1_H1_R1
