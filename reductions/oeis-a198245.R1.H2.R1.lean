import OMAReductions.R_oeis_a198245_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_oeis_a198245_R1_H2_R1

open OMA.S_oeis_a198245
open scoped BigOperators

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ n : ℕ, 45 < n ∧ Odd n ∧ n.Coprime B.factorial ∧
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ n : ℕ, 45 < n ∧ Odd n ∧ n.Coprime B.factorial ∧
    (∑ j ∈ (Finset.Icc 1 (n / 4)).filter (fun j => j.Coprime n),
      ((j : ZMod n)⁻¹) ^ 2) = 0

theorem main : H1 → H2 → OMA.R_oeis_a198245_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a198245_R1_H2_R1
