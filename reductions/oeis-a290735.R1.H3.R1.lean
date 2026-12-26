import OMAReductions.R_oeis_a290735_R1

/-!
Split H3 interval 6 ≤ k at k = 306.
-/

namespace OMA.R_oeis_a290735_R1_H3_R1

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
      PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m)

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
      PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m)

theorem main : H1 → H2 → OMA.R_oeis_a290735_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a290735_R1_H3_R1
