import Mathlib.NumberTheory.Bernoulli

/-!
# A two-sweep recurrence for Bernoulli numbers

Source: https://math.stackexchange.com/questions/5091567.
The entries of the initial length-`n` vector are indexed from zero. Each
sweep reads the current state, so a write can affect the next update in
that same sweep. Only the first `n` entries are read or written.
-/

namespace OMA.S_mse5091567_bernoulli_sweeps

/-- At index `i`, update rightward from `i+1`, then leftward back to `i`. -/
def sweep (n i : ℕ) (v : ℕ → ℕ) : ℕ → ℕ :=
  let steps := List.range (n - (i + 1))
  let afterRight := steps.foldl (fun w d =>
    let j := i + 1 + d
    Function.update w j (w j + w (j - 1))) v
  steps.foldl (fun w d =>
    let j := n - 2 - d
    Function.update w j (w j + w (j + 1))) afterRight

/-- Return the final entry at one-based index `k`. -/
def entry (n k : ℕ) : ℕ :=
  let initial : ℕ → ℕ := fun j => if j = 0 then 1 else 0
  ((List.range (n - 1)).foldl (fun v i => sweep n i v) initial) (k - 1)

theorem main :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      ((-1 : ℚ) ^ (k - 1) * (2 * (n : ℚ) + 1) * (entry n k : ℚ)) /
        (2 * ((4 : ℚ) ^ k - 1) * (Nat.choose (2 * n + 1) (2 * k) : ℚ)) =
        bernoulli (2 * k) := by
  sorry

end OMA.S_mse5091567_bernoulli_sweeps
