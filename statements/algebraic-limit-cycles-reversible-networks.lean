import Mathlib

namespace OMA.S_algebraic_limit_cycles_reversible_networks

open scoped BigOperators

/-- Harnack oval-count bound `M(n) = (n-1)(n-2)/2 + 1` for even `n`, and `(n-1)(n-2)/2` for odd `n`. -/
def harnackM (n : ℕ) : ℕ :=
  (n - 1) * (n - 2) / 2 + if Even n then 1 else 0

/-- Finite index set of integer pairs `(i, j)` with `i + j ≤ m`. -/
def simplexFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)).product (Finset.range (m + 1))).filter (fun p => p.1 + p.2 ≤ m)

/-- A degree-`n` cross-stencil reversible mass-action reaction network in two species `(X, Y)`.
For every `(i, j)` with `i + j ≤ n - 1`, it contains the four reversible reactions
`iX + jY ⇌ (i+1)X + jY` (rates `kfX i j > 0`, `kbX i j > 0`) and
`iX + jY ⇌ iX + (j+1)Y` (rates `kfY i j > 0`, `kbY i j > 0`). -/
structure CrossStencilNetwork (n : ℕ) where
  kfX : ℕ → ℕ → ℝ
  kbX : ℕ → ℕ → ℝ
  kfY : ℕ → ℕ → ℝ
  kbY : ℕ → ℕ → ℝ
  kfX_pos : ∀ i j, i + j ≤ n - 1 → 0 < kfX i j
  kbX_pos : ∀ i j, i + j ≤ n - 1 → 0 < kbX i j
  kfY_pos : ∀ i j, i + j ≤ n - 1 → 0 < kfY i j
  kbY_pos : ∀ i j, i + j ≤ n - 1 → 0 < kbY i j

/-- Mass-action `x'` polynomial vector field component of a degree-`n` cross-stencil network. -/
def netP {n : ℕ} (net : CrossStencilNetwork n) (x y : ℝ) : ℝ :=
  ∑ p ∈ simplexFinset (n - 1),
    (net.kfX p.1 p.2 * x ^ p.1 * y ^ p.2 - net.kbX p.1 p.2 * x ^ (p.1 + 1) * y ^ p.2)

/-- Mass-action `y'` polynomial vector field component of a degree-`n` cross-stencil network. -/
def netQ {n : ℕ} (net : CrossStencilNetwork n) (x y : ℝ) : ℝ :=
  ∑ p ∈ simplexFinset (n - 1),
    (net.kfY p.1 p.2 * x ^ p.1 * y ^ p.2 - net.kbY p.1 p.2 * x ^ p.1 * y ^ (p.2 + 1))

/-- Evaluation of a bivariate polynomial of total degree `≤ n` given by coefficients `c a b`. -/
def evalPoly (n : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ p ∈ simplexFinset n, c p.1 p.2 * x ^ p.1 * y ^ p.2

/-- Exact necessary and sufficient coefficient sign conditions for a degree-`n` bivariate polynomial
vector field `(P, Q)` to arise from a degree-`n` cross-stencil reversible mass-action network. -/
def IsCrossStencilCoeffs (n : ℕ) (p q : ℕ → ℕ → ℝ) : Prop :=
  p 0 n = 0 ∧
  (∀ b, b ≤ n - 1 → 0 < p 0 b) ∧
  (∀ a b, 1 ≤ a → a + b = n → p a b < 0) ∧
  q n 0 = 0 ∧
  (∀ a, a ≤ n - 1 → 0 < q a 0) ∧
  (∀ a b, 1 ≤ b → a + b = n → q a b < 0)

/-- Core structural & constructive theorems for algebraic limit cycles in cross-stencil reversible
reaction networks (`algebraic-limit-cycles-reversible-networks`):
1. **Harnack Oval-Bound Function `M(n)`**: Exact baseline values (`M(1)=0`, `M(2)=1`, `M(3)=1`,
   `M(4)=4`), exact doubled identity, monotonicity on `n ≥ 1`, and strict monotonicity on `n ≥ 3`.
2. **Exact Mass-Action Realizability & Boundary Repulsion (`n ≥ 1`)**:
   - Every degree-`n` cross-stencil reversible network induces polynomial coefficients `(p, q)`
     satisfying `IsCrossStencilCoeffs n p q` with `netP = evalPoly n p`, `netQ = evalPoly n q`,
     and strictly inward boundary repulsion `netP net 0 y > 0` (`y ≥ 0`), `netQ net x 0 > 0` (`x ≥ 0`).
   - Conversely, EVERY coefficient pair `(p, q)` satisfying `IsCrossStencilCoeffs n p q` is
     realized by a degree-`n` cross-stencil reversible network with all rate constants strictly positive.
3. **Explicit Isolated Algebraic Limit Cycle in the Positive Quadrant (`n = 5`)**:
   There exists a degree-5 cross-stencil reversible network `net`, a nonzero quadratic polynomial
   `h(x, y) = 5(x-6)^2 - 6(x-6)(y-6) + 5(y-6)^2 - 16`, and a non-constant periodic solution
   `(x(t), y(t))` of period `T = π / 4 > 0` lying strictly in `{x > 0, y > 0}` on the algebraic
   curve `h(x, y) = 0`, which is strictly isolated among all periodic trajectories in the open
   annular neighborhood `{|h(x, y)| < 8}` (certifying an authentic algebraic limit cycle). -/
theorem main :
    ((harnackM 1 = 0 ∧ harnackM 2 = 1 ∧ harnackM 3 = 1 ∧ harnackM 4 = 4) ∧
      (∀ n, 1 ≤ n → 2 * harnackM n = (n - 1) * (n - 2) + if Even n then 2 else 0) ∧
      (∀ n m, 1 ≤ n → n ≤ m → harnackM n ≤ harnackM m) ∧
      (∀ n, 3 ≤ n → harnackM n < harnackM (n + 1))) ∧
    (∀ n, 1 ≤ n →
      (∀ net : CrossStencilNetwork n,
        (∃ p q : ℕ → ℕ → ℝ,
          IsCrossStencilCoeffs n p q ∧
          (∀ x y, netP net x y = evalPoly n p x y) ∧
          (∀ x y, netQ net x y = evalPoly n q x y)) ∧
        (∀ y, 0 ≤ y → 0 < netP net 0 y) ∧
        (∀ x, 0 ≤ x → 0 < netQ net x 0)) ∧
      (∀ p q : ℕ → ℕ → ℝ, IsCrossStencilCoeffs n p q →
        ∃ net : CrossStencilNetwork n,
          (∀ x y, netP net x y = evalPoly n p x y) ∧
          (∀ x y, netQ net x y = evalPoly n q x y))) ∧
    (∃ (net : CrossStencilNetwork 5) (h : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (T : ℝ),
      0 < T ∧
      (∀ a b, h a b = 5 * (a - 6) ^ 2 - 6 * (a - 6) * (b - 6) + 5 * (b - 6) ^ 2 - 16) ∧
      (∀ t, 0 < x t ∧ 0 < y t) ∧
      (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ∧
      (∃ t₁ t₂, x t₁ ≠ x t₂) ∧
      (∀ t, HasDerivAt x (netP net (x t) (y t)) t ∧ HasDerivAt y (netQ net (x t) (y t)) t) ∧
      (∀ t, h (x t) (y t) = 0) ∧
      (∀ (u v : ℝ → ℝ) (T' : ℝ), 0 < T' →
        (∀ t, u (t + T') = u t ∧ v (t + T') = v t) →
        (∀ t, HasDerivAt u (netP net (u t) (v t)) t ∧ HasDerivAt v (netQ net (u t) (v t)) t) →
        (∀ t, |h (u t) (v t)| < 8) →
        ∀ t, h (u t) (v t) = 0)) := by
  sorry

end OMA.S_algebraic_limit_cycles_reversible_networks
