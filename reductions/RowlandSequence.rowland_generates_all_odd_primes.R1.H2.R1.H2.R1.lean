import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H2_R1

open RowlandSequence

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 19 ≤ p → p % 4 = 3 → p ≠ 23 → p ≠ 47 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 19 ≤ p → p % 4 = 3 → p ≠ 23 → p ≠ 47 →
    ∃ t : ℕ, (2 * ((fun x => x + ((2 * x - 1).minFac - 1) / 2)^[t] 3) - 1).minFac = p

theorem main : H1 → H2 → OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1_H2_R1
