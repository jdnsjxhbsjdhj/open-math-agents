import OMAReductions.R_oeis_a036229_R1

namespace OMA.R_oeis_a036229_R1_H2_R1

/-- Appending the units digit `1` to an `(n - 1)`-digit `{1, 2}`-number produces an `n`-digit `{1, 2}`-number. -/
def H1 : Prop :=
  ∀ n q : ℕ, 2 ≤ n → (Nat.digits 10 q).length = n - 1 →
    (∀ d ∈ Nat.digits 10 q, d = 1 ∨ d = 2) →
    (Nat.digits 10 (10 * q + 1)).length = n ∧
      ∀ d ∈ Nat.digits 10 (10 * q + 1), d = 1 ∨ d = 2

/-- Existence of an `(n - 1)`-digit `{1, 2}`-prefix `q` with `10q + 1` prime for every `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ q : ℕ, (10 * q + 1).Prime ∧
    (Nat.digits 10 q).length = n - 1 ∧
    ∀ d ∈ Nat.digits 10 q, d = 1 ∨ d = 2

theorem main : H1 → H2 → OMA.R_oeis_a036229_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨q, hp, hlen, hdig⟩ := h2 n hn
  obtain ⟨hlen', hdig'⟩ := h1 n q (by omega) hlen hdig
  exact ⟨10 * q + 1, hp, hlen', hdig'⟩

end OMA.R_oeis_a036229_R1_H2_R1
