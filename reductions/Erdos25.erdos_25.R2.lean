import FormalConjectures.ErdosProblems.«25»

/-!
# Initial-Modulus Split (`seq_n 0 = 1` vs. `2 ≤ seq_n 0`) for Erdős Problem 25 (`R2`)

Splits `Erdos25.erdos_25` according to the initial modulus `seq_n 0`:
- `H1`: Degenerate initial modulus `seq_n 0 = 1` (where the sieved set is contained in `{0}`).
- `H2`: Nontrivial initial modulus `2 ≤ seq_n 0` (so `2 ≤ seq_n i` for every `i`).
-/

namespace OMA.R_Erdos25_erdos_25_R2

/-- Degenerate initial modulus `seq_n 0 = 1` of Erdős Problem 25. -/
def H1 : Prop :=
  ∀ (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ), seq_n 0 = 1 → StrictMono seq_n →
    ∃ d, Set.HasLogDensity
      { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } d

/-- Nontrivial moduli `2 ≤ seq_n 0` of Erdős Problem 25. -/
def H2 : Prop :=
  ∀ (seq_n : ℕ → ℕ) (seq_a : ℕ → ℤ), 2 ≤ seq_n 0 → StrictMono seq_n →
    ∃ d, Set.HasLogDensity
      { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } d

theorem main : H1 → H2 → type_of% @Erdos25.erdos_25 := by
  intro h1 h2 seq_n seq_a hpos hmono
  have h0 : 0 < seq_n 0 := hpos 0
  by_cases h1eq : seq_n 0 = 1
  · exact h1 seq_n seq_a h1eq hmono
  · exact h2 seq_n seq_a (by omega) hmono

end OMA.R_Erdos25_erdos_25_R2
