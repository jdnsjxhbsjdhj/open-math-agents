import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/473933
Credit: @Kay0k1

Chaos decomposition and conditional limit for the regularized product
at a fixed space-time point. A finite expansion of the differentiated
heat kernel gives noise coordinate a; the differentiated heat convolution
of the Wick square is a weighted sum of second integrals in b and c.
Coordinates are evaluated at a sample, and q is covariance. Wick polynomials
are the finite-rank multiple Wiener integrals on pure tensors.

We identify both possible limits: subtracting the single contractions
leaves exactly the cubic integral; without that subtraction the first
chaos survives. Given convergence of the cubic integrals, convergence
of the product is equivalent to convergence of the explicit two contraction
terms together. This is a pathwise limit criterion, not a proof of
stochastic convergence or Besov estimates for a particular mollifier.
-/

namespace OMA.S_mo_473933

open Filter Topology

variable {H : Type}

def second (w : H → ℝ) (q : H → H → ℝ) (b c : H) :=
  w b * w c - q b c

def third (w : H → ℝ) (q : H → H → ℝ) (a b c : H) :=
  w a * w b * w c - q a b * w c - q a c * w b - q b c * w a

theorem main :
    ∀ (H : Type) (w : H → ℝ) (q : H → H → ℝ) (a : ℕ → H)
      (b c : ℕ → ℕ → H) (k : ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ),
    let W := fun n => w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i)
    let C := fun n => ∑ i ∈ s n, k n i *
      (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i))
    let J := fun n => ∑ i ∈ s n, k n i * third w q (a n) (b n i) (c n i)
    (∀ n, W n - C n = J n) ∧
    ∀ u : ℝ, Tendsto J atTop (𝓝 u) →
      Tendsto (fun n => W n - C n) atTop (𝓝 u) ∧
      ∀ v : ℝ, Tendsto W atTop (𝓝 (u + v)) ↔ Tendsto C atTop (𝓝 v) := by
  sorry

end OMA.S_mo_473933
