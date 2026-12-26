import OMAReductions.R_oeis_a132946_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_oeis_a132946_R1_H1_R1

open OMA.S_oeis_a132946 Finset Function

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ n : ℕ, n + B ≤ 2 * (∑ i ∈ range n,
    if ∀ d ∈ (Nat.nth Nat.Prime (traj i - 1) - 1).divisors,
        d ≤ traj i → d ∈ used (traj i - 1) then (1 : ℕ) else 0)

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ n : ℕ, n + B ≤ 2 * (∑ i ∈ range n,
    if ∀ d ∈ (Nat.nth Nat.Prime (traj i - 1) - 1).divisors,
        d ≤ traj i → d ∈ used (traj i - 1) then (1 : ℕ) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a132946_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a132946_R1_H1_R1
