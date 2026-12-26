import OMAReductions.R_oeis_a064402_R1

/-!
Split H1 interval 8 ≤ d at d = 308.
-/

namespace OMA.R_oeis_a064402_R1_H1_R1

open OMA.S_oeis_a064402
open scoped Classical in
open scoped Classical in

def H1 : Prop :=
  ∀ d : ℕ, 8 ≤ d → d ≤ 308 → d ≠ 12 → d % 4 = 0 →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a064402.a (n + 1) - OMA.S_oeis_a064402.a n = d

def H2 : Prop :=
  ∀ d : ℕ, 308 < d → d ≠ 12 → d % 4 = 0 →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a064402.a (n + 1) - OMA.S_oeis_a064402.a n = d

theorem main : H1 → H2 → OMA.R_oeis_a064402_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 308
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a064402_R1_H1_R1
