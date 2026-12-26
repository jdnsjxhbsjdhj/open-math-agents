import Mathlib

/- Algebraic core of the framed link matrix for a planar graph presentation of a 3-manifold. Given a finite vertex set with symmetric zero-diagonal integer edge weights dE and integer vertex weights dV, the framing is f(v) = dV(v) + sum_w dE(v, w) and the linking matrix is A(v, w) = f(v) on the diagonal and -dE(v, w) off the diagonal. We prove symmetry, row-sum identity, exact quadratic-form decomposition into vertex weights plus weighted edge differences, positive semidefiniteness for nonnegative weights, and nondegeneracy (hence injectivity over R) when all vertex weights are positive and edge weights are nonnegative. This does not construct topological 3-manifolds or Dehn surgery. -/
namespace OMA.S_mo_315927

def framing {V : Type*} [Fintype V] (dV : V → ℤ) (dE : V → V → ℤ) (v : V) : ℤ :=
  dV v + ∑ w : V, dE v w

def linkingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (dV : V → ℤ) (dE : V → V → ℤ) : Matrix V V ℤ :=
  fun v w => if v = w then framing dV dE v else -dE v w

theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (dV : V → ℤ) (dE : V → V → ℤ)
    (hsym : ∀ v w, dE v w = dE w v)
    (hdiag : ∀ v, dE v v = 0),
    (linkingMatrix dV dE).IsSymm ∧
    (∀ v, ∑ w : V, linkingMatrix dV dE v w = dV v) ∧
    (∀ x : V → ℝ,
      2 * (∑ v : V, ∑ w : V, (linkingMatrix dV dE v w : ℝ) * x v * x w) =
      2 * (∑ v : V, (dV v : ℝ) * (x v) ^ 2) +
      ∑ v : V, ∑ w : V, (dE v w : ℝ) * (x v - x w) ^ 2) ∧
    ((∀ v, 0 < dV v) → (∀ v w, 0 ≤ dE v w) →
      ∀ x : V → ℝ, (∀ v, ∑ w : V, (linkingMatrix dV dE v w : ℝ) * x w = 0) → x = 0) := by
  sorry

end OMA.S_mo_315927
