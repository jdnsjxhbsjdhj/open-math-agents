import OMAStatements.S_mo_368284

/-!
# Odd-Prime Exclusion and Composite Lower Bound `9 ≤ n` for `σ(σ(n)) = σ(σ(n) - n) + σ(n)` (mo-368284)

For every odd prime `p`, `σ(p) = p + 1`, so `σ(σ(p) - p) + σ(p) = 1 + (p + 1) = p + 2`, whereas
`p + 1` is even and `≥ 4`, giving distinct divisors `{1, 2, p + 1}` and `σ(p + 1) ≥ p + 4 > p + 2`.
Consequently every solution `n` in `mo-368284` must be odd composite with `9 ≤ n`.
-/

namespace OMA.R_mo_368284_R1

/-- Every odd prime fails `mo-368284`, and every odd non-prime `n > 1` satisfies `9 ≤ n`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → Odd p →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 p) ≠
      ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 p - p) + ArithmeticFunction.sigma 1 p) ∧
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → 9 ≤ n

/-- Existence of an odd composite `n ≥ 9` satisfying `σ(σ(n)) = σ(σ(n) - n) + σ(n)`. -/
def H2 : Prop :=
  ∃ n : ℕ, 9 ≤ n ∧ Odd n ∧ ¬ n.Prime ∧
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) =
      ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n - n) + ArithmeticFunction.sigma 1 n

theorem main : H1 → H2 → type_of% @OMA.S_mo_368284.main := by
  rintro ⟨_, _⟩ ⟨n, hn9, hodd, _, heq⟩
  exact ⟨n, by omega, hodd, heq⟩

end OMA.R_mo_368284_R1
