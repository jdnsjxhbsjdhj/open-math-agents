import FormalConjectures.ErdosProblems.«11»
import Mathlib.Data.Nat.Squarefree

-- Credit: @bigdegenenergy
namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R3

/-- For an odd prime `p`, the witness for `2 * p + 1` uses exponent zero.
The squarefreeness claim does not need the upper bound. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → Squarefree (2 * p)

/-- The remaining bounded odd numbers have no odd prime half-predecessor. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n < 2 ^ 50 → 1 < n →
    ¬ (Nat.Prime ((n - 1) / 2) ∧ Odd ((n - 1) / 2)) →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem h1_proof : H1 := by
  intro p hp ho
  have hne : 2 ≠ p := by
    have hp3 := hp.odd_iff.mp ho
    omega
  exact Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr hne,
      (Nat.prime_iff.mp Nat.prime_two).squarefree, (Nat.prime_iff.mp hp).squarefree⟩

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11.variants.finite_bound2 := by
  intro h1 h2 n hn hb hlo
  by_cases hp : Nat.Prime ((n - 1) / 2) ∧ Odd ((n - 1) / 2)
  · refine ⟨2 * ((n - 1) / 2), 0, h1 _ hp.1 hp.2, ?_⟩
    rw [pow_zero]
    obtain ⟨a, ha⟩ := hn
    omega
  · exact h2 n hn hb hlo hp

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R3
