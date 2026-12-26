import OMAReductions.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H2_R1

open OMA.S_itp_shannon_capacity_c7 SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k →
    ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, ∃ j ≥ J,
      (strongPow (cycleGraph (2 * k + 1)) (m * j.factorial)).indepNum ≤
        ⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ ^ j.factorial

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ⌊lovaszThetaOddCycle (2 * k + 1)⌋₊ ≤ k →
    ∃ m : ℕ, 0 < m ∧ ∀ J : ℕ, ∃ j ≥ J,
      (strongPow (cycleGraph (2 * k + 1)) (m * j.factorial)).indepNum ≤
        ⌊lovaszThetaOddCycle (2 * k + 1) ^ m⌋₊ ^ j.factorial

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_itp_shannon_capacity_c7_R1_H2_R1_H1_R1_H2_R1
