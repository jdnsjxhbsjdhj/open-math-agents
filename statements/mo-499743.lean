import Mathlib

/-!
# So, are the complex numbers perfectoid?

Source: https://mathoverflow.net/questions/499743
Formalization: AI-generated with Claude Code (model claude-opus-5-5).

The question asks for an analogue for `ℂ` of the tilt `K^♭` of a perfectoid field. Its author
notes that for nonnegative reals `lim_{q → ∞} (x ^ q + y ^ q) ^ (1 / q) = max x y`, so addition
degenerates to the tropical ("characteristic one") addition `max`, and that it is unclear how to
extend this to `ℂ`.

## Reading taken

`main` is a modest no-go theorem built on that note. It has two parts.

1. The author's limit holds: for real `x y ≥ 0`, `(x ^ q + y ^ q) ^ (1 / q) → max x y` as
   `q → ∞` through the reals.
2. This tropical addition cannot be extended to `ℂ` compatibly with complex multiplication. There
   is no binary operation `⊕` on `ℂ` that is commutative and associative, over which complex
   multiplication distributes (`u * (z ⊕ w) = u * z ⊕ u * w`), and that agrees with `max` on
   nonnegative reals. Note that `max` together with ordinary multiplication does satisfy all
   these conditions on `[0, ∞)`. No continuity is assumed, so the obstruction is algebraic: it
   comes from the unit `-1`.

## What is not covered

This does not settle the open question. Other notions of "tilt" are not addressed. Neither are structures other than a
semiring-like addition on `ℂ` itself, such as the author's candidate of systems of real powers
`λ ↦ X_λ` with `X_{λn} = X_λ ^ n`.
-/

namespace OMA.S_mo_499743

open Filter Topology

theorem main :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Tendsto (fun q : ℝ => (x ^ q + y ^ q) ^ (1 / q)) atTop (𝓝 (max x y))) ∧
    ¬ ∃ op : ℂ → ℂ → ℂ,
      (∀ z w, op z w = op w z) ∧
      (∀ z w v, op (op z w) v = op z (op w v)) ∧
      (∀ u z w, u * op z w = op (u * z) (u * w)) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → op x y = (max x y : ℝ)) := by
  sorry

end OMA.S_mo_499743
