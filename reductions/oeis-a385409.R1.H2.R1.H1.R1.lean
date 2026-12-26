import OMAReductions.R_oeis_a385409_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a385409_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a385409

def H1 : Prop :=
  ∀ k i : ℕ, k ≤ 300 → 0 < k → i ∈ Icc 1 (k^2) → 102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    ∃ t ∈ Icc 1 (k^2), solCount t < solCount i ∧ solCount i ≤ solCount t + 2

def H2 : Prop :=
  ∀ k i : ℕ, 300 < k → 0 < k → i ∈ Icc 1 (k^2) → 102 ≤ solCount i → solCount i ≤ solCount k →
    (∀ j : ℕ, 0 < j → j < k → solCount j < solCount i) →
    ∃ t ∈ Icc 1 (k^2), solCount t < solCount i ∧ solCount i ≤ solCount t + 2

theorem main : H1 → H2 → OMA.R_oeis_a385409_R1_H2_R1.H1 := by
  intro h1 h2 k i
  by_cases hle : k ≤ 300
  · exact h1 k i hle
  · exact h2 k i (by omega)

end OMA.R_oeis_a385409_R1_H2_R1_H1_R1
