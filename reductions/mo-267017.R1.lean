import OMAStatements.S_mo_267017

/-!
# Super-Linear Power-Interval Width Bound `(n : ℝ) ^ ε < (n + 1)^(1 + ε) - n^(1 + ε)` for mo-267017

For every `0 < ε` and `1 ≤ n`, `(n : ℝ)^(1 + ε) + (n : ℝ)^ε = (n + 1) * n^ε < (n + 1) * (n + 1)^ε = (n + 1)^(1 + ε)`,
equipping the generalized Legendre prime-gap problem `mo-267017` with explicit interval growth `n^ε`.
-/

namespace OMA.R_mo_267017_R1

/-- Strict lower bound `(n : ℝ) ^ ε < ((n : ℝ) + 1) ^ (1 + ε) - (n : ℝ) ^ (1 + ε)` for `0 < ε`, `1 ≤ n`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ε < ((n : ℝ) + 1) ^ (1 + ε) - (n : ℝ) ^ (1 + ε)

/-- Generalized Legendre prime existence on `1 ≤ n₀ ≤ n` equipped with interval width `> n^ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    (n : ℝ) ^ ε < ((n : ℝ) + 1) ^ (1 + ε) - (n : ℝ) ^ (1 + ε) →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ (1 + ε) < p ∧ (p : ℝ) < ((n : ℝ) + 1) ^ (1 + ε)

theorem main : H1 → H2 → type_of% @OMA.S_mo_267017.main := by
  intro h1 h2 ε hε0 hε1
  obtain ⟨n₀, hn₀1, hn₀⟩ := h2 ε hε0 hε1
  exact ⟨n₀, fun n hn => hn₀ n hn (h1 ε hε0 n (hn₀1.trans hn))⟩

end OMA.R_mo_267017_R1
