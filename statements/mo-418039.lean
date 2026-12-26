import Mathlib

/-!
Source: https://mathoverflow.net/questions/418039
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the one-cell computation behind well-definedness of Poisson
suspensions. For Poisson weights of intensities a, b > 0 the Radon-Nikodym
derivative is exp(a-b) (b/a)^n (mutual equivalence), the Hellinger affinity is
exactly exp(-(sqrt a - sqrt b)^2 / 2), and it equals 1 iff a = b. This is the
factor whose infinite product gives the Kakutani L^2 criterion for
nonsingularity of T*. The list of Krieger type pairs is not determined here.
-/

namespace OMA.S_mo_418039

/-- Poisson weights with intensity a. -/
noncomputable def pois (a : ℝ) (n : ℕ) : ℝ := Real.exp (-a) * a ^ n / (n.factorial : ℝ)

theorem main :
  ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ n : ℕ, pois b n = Real.exp (a - b) * (b / a) ^ n * pois a n) ∧
    HasSum (fun n : ℕ => Real.sqrt (pois a n * pois b n))
      (Real.exp (-(Real.sqrt a - Real.sqrt b) ^ 2 / 2)) ∧
    (∑' n : ℕ, Real.sqrt (pois a n * pois b n) = 1 ↔ a = b) := by
  sorry

end OMA.S_mo_418039
