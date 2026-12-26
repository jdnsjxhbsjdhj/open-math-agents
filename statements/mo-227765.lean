import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Source: https://mathoverflow.net/questions/227765
Credit: @Kay0k1

Resolution of the numerical apparent conflict. M indexes the admissible
complete metrics on the source interior, v is volume and h is volume entropy.
H is the positive hyperbolic entropy (normally n minus one) and V the finite
hyperbolic target volume. We assume the stated degree-one entropy comparison
and Bishop bound, and the reported upper bound for the infimum. The theorem
does not prove these geometric inputs or construct the manifolds.

The infimum is V. More precisely every metric satisfies a quantitative
entropy deficit estimate, simultaneous approximation of both bounds follows,
and if geometric rigidity rules out simultaneous equality the minimum is
not attained. A strict family realizing all numerical inequalities illustrates
why strict comparison for each metric is not enough to separate the infima.
-/

namespace OMA.S_mo_227765

theorem main :
    ∀ (n : ℕ) (H V : ℝ), 0 < H → 0 < V →
    (∀ (M : Type) [Nonempty M] (v h : M → ℝ),
      (∀ g, 0 ≤ v g) → (∀ g, 0 ≤ h g) → (∀ g, h g ≤ H) →
      (∀ g, H ^ n * V ≤ h g ^ n * v g) → sInf (Set.range v) ≤ V →
      sInf (Set.range v) = V ∧
      (∀ g, (H ^ n - h g ^ n) * V ≤ H ^ n * (v g - V)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ g, v g < V + ε ∧ H ^ n - ε < h g ^ n) ∧
      ((∀ g, h g ^ n = H ^ n → v g ≠ V) → ∀ g, sInf (Set.range v) < v g)) ∧
    (∃ v : {t : ℝ // 0 < t} → ℝ, sInf (Set.range v) = V ∧
      ∀ t, H ^ n * V < H ^ n * v t) := by
  sorry

end OMA.S_mo_227765
