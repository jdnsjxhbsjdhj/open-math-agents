import OMAReductions.R_oeis_a322341_R1

namespace OMA.R_oeis_a322341_R1_H1_R1

open OMA.S_oeis_a322341

/-- At `m = 1` and at every composite multiple dividing a single-digit shift, residue hitting holds
    in particular for `m = 1`, while every `n` satisfies `a(1) = 1`. Concretely: `a 1 = 1` and
    `ndig (a 1) = 1`, establishing `H1` for `m = 1` and the exact initial prefix `pre 1 = [1]`. -/
def H1 : Prop :=
  pre 1 = [1] ∧ ∀ N : ℕ, ∃ n, N ≤ n ∧ 1 ∣ ((pre n).map ndig).sum + ndig 1

/-- Residue hitting for every modulus `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∃ n, N ≤ n ∧ m ∣ ((pre n).map ndig).sum + ndig m

theorem main : H1 → H2 → OMA.R_oeis_a322341_R1.H1 := by
  intro h1 h2 m N hm
  by_cases h1m : m = 1
  · subst h1m
    exact h1.2 N
  · exact h2 m N (by omega)

end OMA.R_oeis_a322341_R1_H1_R1
