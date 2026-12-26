import Mathlib

namespace OMA.S_mo_121310

/- For a countable list of proper closed sets and a height bounded below by m, small points outside every finite initial union exist iff a generic sequence has heights tending to m. With a positive gap above m the sequence is eventually minimizing. No arithmetic gap or specific variety is assumed to follow. -/
theorem main : ∀ (X : Type) (Z : ℕ → Set X) (h : X → ℝ) (m : ℝ),
    (∀ x, m ≤ h x) →
    ((∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ x, (∀ i ≤ n, x ∉ Z i) ∧ h x < m + ε) ↔
      ∃ x : ℕ → X, (∀ i, ∀ᶠ n in Filter.atTop, x n ∉ Z i) ∧
        Filter.Tendsto (fun n => h (x n)) Filter.atTop (nhds m) ∧
        ((∃ δ : ℝ, 0 < δ ∧ ∀ y, h y = m ∨ m + δ ≤ h y) →
          ∀ᶠ n in Filter.atTop, h (x n) = m)) := by
  sorry

end OMA.S_mo_121310
