import FormalConjectures.ErdosProblems.«141»

/-!
Unconditionally discharges `k = 3` via the consecutive prime arithmetic progression `{3, 5, 7}`,
and splits `k ≥ 4` across even (`H1`) and odd (`H2`) progression lengths.
-/

namespace OMA.R_Erdos141_erdos_141_R3

open Erdos141

/-- Even progression lengths `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k ≥ 4, Even k → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k

/-- Odd progression lengths `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k ≥ 5, Odd k → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141 := by
  intro h1 h2 k hk
  by_cases hk3 : k = 3
  · subst hk3
    exact Erdos141.exists_three_consecutive_primes_in_ap
  · rcases Nat.even_or_odd k with hev | hodd
    · have ⟨_m_eo, _hm_eo⟩ := hev
      exact h1 k (by omega) hev
    · have ⟨_m_eo, _hm_eo⟩ := hodd
      exact h2 k (by omega) hodd

end OMA.R_Erdos141_erdos_141_R3
