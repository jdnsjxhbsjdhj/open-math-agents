import Mathlib

/-!
# Clergyman's conjecture: anti-recurrence numbers come from an automaton

Source: https://arxiv.org/abs/2506.13337

Following R. Fokkink and G. Joshi, *Anti-Recurrence Sequences* (arXiv:2506.13337, 2025), and the
problem's Lean draft in `content/cs/problems.json`, let `c` specify a positive integer vector of
length `k ≥ 2`, with trace `τ = sum k c` and slope `κ = k * τ + 1`. Two strictly increasing
sequences `A` and `B` (with `A 0 = B 0 = 0`) are complementary on the positive integers and satisfy
`A (n + 1) = sum k (fun i => c i * B (n * k + i + 1))`.

The statement asks whether the deviation `n ↦ (A n : ℤ) - (κ : ℤ) * n` is always `τ`-automatic,
expressed via finiteness of its `τ`-kernel `{n ↦ u (τ^e * n + r) | e : ℕ, r < τ^e}`.
-/

namespace OMA.S_anti_recurrence_automatic

/-- Sum of the first `n` values of `f : Nat → Nat`. -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

/-- `A n` is the `n`-th anti-recurrence number and `B j` is the `j`-th positive number that is not
one (indexed from `1`, with `A 0 = 0` and `B 0 = 0`). -/
def IsAnti (k : Nat) (c : Nat → Nat) (A B : Nat → Nat) : Prop :=
  A 0 = 0 ∧ (∀ n, A n < A (n + 1)) ∧ (∀ j, B j < B (j + 1)) ∧ B 0 = 0 ∧
  (∀ x, 0 < x → ((∃ n, 0 < n ∧ A n = x) ↔ ¬ ∃ j, 0 < j ∧ B j = x)) ∧
  ∀ n, A (n + 1) = sum k (fun i => c i * B (n * k + i + 1))

/-- Every anti-recurrence sequence has a `τ`-automatic deviation from the line of slope
`k * τ + 1`, where `τ = sum k c`. -/
theorem main :
    ∀ (k : ℕ) (c : ℕ → ℕ), 2 ≤ k → (∀ i < k, 0 < c i) → ∀ A B, IsAnti k c A B →
    Set.Finite {v : ℕ → ℤ | ∃ e r, r < (sum k c) ^ e ∧
      ∀ n, v n = (A ((sum k c) ^ e * n + r) : ℤ) -
        (k * sum k c + 1) * ((sum k c) ^ e * n + r)} := by
  sorry

end OMA.S_anti_recurrence_automatic
