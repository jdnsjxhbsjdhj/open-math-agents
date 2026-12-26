import Mathlib.Init

/-!
# Effective Irrationality Measure Bounds and Constant Elimination (MathOverflow 210509)

Core arithmetic formalization of effective irrationality measure inequalities
of the form `|x - p/q| > c / q^μ` (cleared of denominators over `ℕ` / `ℤ`):
1. **Constant-to-threshold elimination**: Given an effective lower bound with
   leading rational constant `c = a / b` (`a ≥ 1, b ≥ 1`) and exponent `μ`,
   weakening the exponent to `μ + k` (`k ≥ 1`) eliminates the constant completely
   for every denominator `q ≥ b`.
2. **Exponent monotonicity**: An effective bound with exponent `μ₁` and threshold
   `q₀ ≥ 1` automatically implies the bound for every `μ₂ ≥ μ₁` with the same `q₀`.
3. **Comparison to Mahler's exponent 42**: Hata's exponent `9` (rounding up `8.0161`)
   and Salikhov's exponent `8` (rounding up `7.6063`) strictly improve on Mahler's `42`,
   and any effective measure `(a, b, μ)` with `μ + 1 < 42` yields an explicit threshold
   `q₀ = b` with exponent strictly below Mahler's `42`.
-/

namespace OMA.S_mo_210509

/-- Cleared-denominator statement that the rational gap `num / den` exceeds `c / q^μ`
    where `c = a / b`. That is, `b * num * q^μ > a * den`. -/
def ExceedsBound (num den a b μ q : Nat) : Prop :=
  a * den < b * num * q ^ μ

/-- Cleared-denominator statement that `num / den > 1 / q^μ`, i.e., `den < num * q^μ`. -/
def ExceedsUnitBound (num den μ q : Nat) : Prop :=
  den < num * q ^ μ

theorem main :
    (∀ (num den a b μ k q : Nat),
      1 ≤ a → 1 ≤ b → 1 ≤ k → b ≤ q →
      ExceedsBound num den a b μ q →
      ExceedsUnitBound num den (μ + k) q) ∧
    (∀ (num den μ₁ μ₂ q : Nat),
      1 ≤ q → μ₁ ≤ μ₂ →
      ExceedsUnitBound num den μ₁ q →
      ExceedsUnitBound num den μ₂ q) ∧
    (∀ (num den a b μ q : Nat),
      1 ≤ a → 1 ≤ b → μ < 41 → b ≤ q →
      ExceedsBound num den a b μ q →
      ∃ μ' : Nat, μ' < 42 ∧ ExceedsUnitBound num den μ' q) := by
  sorry

end OMA.S_mo_210509
