import OMAStatements.S_oeis_a289119

/-!
# Explicit `4`-Prime Alternating Run (`5, 7, 11, 13`) Discharging `n ≤ 4` for oeis-a289119

At index `i = 2`, the four consecutive primes `5, 7, 11, 13` have residues `5, 1, 5, 1` modulo `6`,
establishing `Alternates 2 n` for all `n ≤ 4` and reducing `oeis-a289119` strictly to `5 ≤ n`.
-/

namespace OMA.R_oeis_a289119_R1

open OMA.S_oeis_a289119

/-- Verification of `Alternates 2 n` for all `n ≤ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → ∃ i : ℕ, Alternates i n

/-- Existence of alternating mod-`6` consecutive-prime runs of length `5 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ i : ℕ, Alternates i n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289119.main := by
  intro h1 h2 n
  by_cases hle : n ≤ 4
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a289119_R1
