import OMAReductions.R_oeis_a285331_R1

namespace OMA.R_oeis_a285331_R1_H2_R1

open OMA.S_oeis_a285331

/-- Reachability of all orphan squarefree targets `2 < m ≤ 31` in `Set.range A285332` (including primes `7, 11, 13, 17, 19, 23, 29, 31` along the dyadic spine and `26 = A285332 76` via the non-monotone bounce `6 → 12 → 18 → 33 → 26`). -/
def H1 : Prop :=
  ∀ m : ℕ, 2 < m → m ≤ 31 → Squarefree m →
    (¬ ∃ n : ℕ, 1 < n ∧ n < m ∧ A019565 n = m) → m ∈ Set.range A285332

/-- Remaining orphan squarefree targets `31 < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 31 < m → Squarefree m →
    (¬ ∃ n : ℕ, 1 < n ∧ n < m ∧ A019565 n = m) → m ∈ Set.range A285332

theorem main : H1 → H2 → OMA.R_oeis_a285331_R1.H2 := by
  intro h1 h2 m hm hsf horph
  by_cases hle : m ≤ 31
  · exact h1 m hm hle hsf horph
  · exact h2 m (by omega) hsf horph

end OMA.R_oeis_a285331_R1_H2_R1
