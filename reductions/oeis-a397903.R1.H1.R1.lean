import OMAReductions.R_oeis_a397903_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a397903_R1_H1_R1

open OMA.S_oeis_a397903 Finset
open OMA.S_oeis_a397903 ParallelA397903

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 23 < p → p % 3 = 1 → ¬(p-2).Prime → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 23 < p → p % 3 = 1 → ¬(p-2).Prime → ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q

theorem main : H1 → H2 → OMA.R_oeis_a397903_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a397903_R1_H1_R1
