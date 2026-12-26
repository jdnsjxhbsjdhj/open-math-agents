import OMAStatements.S_oeis_a295838

/-!
# Zero-Index Discharge (`n = 0`) and Evenness `Even (a n)` for ASCII-Gap Prime Pairs (oeis-a295838)

At `n = 0`, `a 0 = 0`, so `{p | p.Prime ∧ (p + a 0).Prime} = {p | p.Prime}` is infinite by Euclid's
theorem; moreover `Even (a n)` holds for all `n : ℕ`, reducing `oeis-a295838` strictly to `1 ≤ n`.
-/

namespace OMA.R_oeis_a295838_R1

open OMA.S_oeis_a295838

/-- Infinitude at `n = 0` and universal evenness `Even (a n)`. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + a 0).Prime} ∧
  ∀ n : ℕ, Even (a n)

/-- Infinitude of prime pairs with prescribed gap `a n` restricted strictly to `1 ≤ n`. -/
def H2 : Prop :=
  (∀ n : ℕ, Even (a n)) →
  ∀ n : ℕ, 1 ≤ n → Set.Infinite {p : ℕ | p.Prime ∧ (p + a n).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295838.main := by
  rintro ⟨h0, hev⟩ h2 n
  by_cases hn0 : n = 0
  · subst hn0
    exact h0
  · exact h2 hev n (by omega)

end OMA.R_oeis_a295838_R1
