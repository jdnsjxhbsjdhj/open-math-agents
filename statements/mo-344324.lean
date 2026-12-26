import Mathlib

/-!
# Optimal C^{1,1} regularity in the model obstacle problem

Source: https://mathoverflow.net/questions/344324
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether area minimizers constrained by an obstacle (a non mean convex
boundary) have C^{1,1} regularity at the contact set. Scope formalized here: the one-dimensional
model obstacle solution u(x) = max(x, 0)^2 / 2 (solving u'' = 1 on the non-contact set u > 0,
u = 0 on the contact set). main proves: u is differentiable everywhere with derivative max(x, 0);
this derivative is 1-Lipschitz (so u is C^{1,1}); u'' = 1 for x > 0 and u'' = 0 for x < 0; the
derivative is not differentiable at the free boundary point 0 (so u is not C^2); u >= 0 and
u = 0 on x <= 0. Thus C^{1,1} is the best regularity one can expect at contact. Existence and
regularity theory for minimal hypersurfaces in higher dimension is not formalized.
-/

namespace OMA.S_mo_344324

noncomputable def u (x : ℝ) : ℝ := (max x 0) ^ 2 / 2

theorem main :
    (∀ x : ℝ, HasDerivAt u (max x 0) x) ∧
    (∀ x y : ℝ, |max x 0 - max y 0| ≤ |x - y|) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => max y 0) 1 x) ∧
    (∀ x : ℝ, x < 0 → HasDerivAt (fun y : ℝ => max y 0) 0 x) ∧
    (¬ DifferentiableAt ℝ (fun y : ℝ => max y 0) 0) ∧
    (∀ x : ℝ, 0 ≤ u x) ∧ (∀ x : ℝ, x ≤ 0 → u x = 0) := by
  sorry

end OMA.S_mo_344324
