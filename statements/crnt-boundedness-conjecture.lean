import Mathlib

/-!
# Boundedness Conjecture for weakly reversible mass-action systems

Source: https://arxiv.org/abs/1104.4992
(David F. Anderson, A proof of the global attractor conjecture in the single linkage class case,
SIAM J. Appl. Math. 71 (2011), 1487-1508; Gheorghe Craciun, Fedor Nazarov, and Casian Pantea,
Persistence and permanence of mass-action and power-law dynamical systems, SIAM J. Appl. Math.
73 (2013), 305-329; Polly Y. Yu and Gheorghe Craciun, Mathematical analysis of chemical reaction
systems, Israel J. Chem. 58 (2018), Section 4, https://arxiv.org/abs/1805.10371)
Credit: @TurtlesMaster1

A chemical reaction network has `n ≥ 1` species and finitely many reactions `y → y'` (`y ≠ y'`)
between complexes `y, y' ∈ ℕ^n`. With positive rate constants `k_{y → y'} > 0`, the mass-action
ODE system on `ℝ^n` is
`x'(t) = ∑_{(y, y') ∈ R} k(y, y') (∏_j x_j(t)^{y_j}) (y' - y)`.

The network is weakly reversible if every reaction `(y, y') ∈ R` lies on a directed cycle of the
reaction graph (equivalently, there is a directed path in `R` from `y'` back to `y`).

Boundedness Conjecture: for every weakly reversible reaction network, every choice of positive
rate constants `k`, and every positive initial state `x₀ ∈ (0, ∞)^n`, the unique mass-action
trajectory starting at `x₀` exists for all `t ≥ 0` (no finite-time blow-up), stays strictly
positive (`x(t) ∈ (0, ∞)^n` by Gronwall's inequality along boundary faces), and remains bounded
(`‖x(t)‖ ≤ M` for all `t ≥ 0`, for some `M` depending on the network, rates, and `x₀`).
-/

namespace OMA.S_crnt_boundedness_conjecture

open BigOperators

/-- Mass-action monomial `x^y = ∏_j x_j^{y_j}` for `x ∈ ℝ^n` and complex `y ∈ ℕ^n`. -/
def monomial {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℕ) : ℝ :=
  ∏ j : Fin n, x j ^ y j

/-- Right-hand side of the mass-action ODE system `x' = ∑_{(y, y') ∈ R} k(y, y') x^y (y' - y)`. -/
def massActionRHS {n : ℕ} (R : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
    (k : (Fin n → ℕ) × (Fin n → ℕ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ r ∈ R, k r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ))

/-- A reaction network `R` is weakly reversible if every reaction `r = (y, y') ∈ R` lies on a
directed cycle of `R` (equivalently, there is a directed path in `R` from `y'` back to `y`). -/
def IsWeaklyReversible {n : ℕ} (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  ∀ r ∈ R, ∃ (m : ℕ) (p : Fin (m + 1) → (Fin n → ℕ)),
    p ⟨0, Nat.zero_lt_succ m⟩ = r.2 ∧
    p ⟨m, Nat.lt_succ_self m⟩ = r.1 ∧
    ∀ j : Fin m, (p j.castSucc, p j.succ) ∈ R

/-- Boundedness Conjecture for weakly reversible mass-action systems: for every `n ≥ 1`, every
weakly reversible finite reaction network `R` (with `y ≠ y'` for all `(y, y') ∈ R`), every
positive rate function `k`, and every positive initial state `x₀ ∈ (0, ∞)^n`, the mass-action
trajectory starting at `x₀` exists for all `t ≥ 0`, remains positive, and is uniformly bounded
on `[0, ∞)`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))),
        (∀ r ∈ R, r.1 ≠ r.2) →
        IsWeaklyReversible R →
        ∀ (k : (Fin n → ℕ) × (Fin n → ℕ) → ℝ),
          (∀ r ∈ R, 0 < k r) →
          ∀ (x0 : Fin n → ℝ),
            (∀ i : Fin n, 0 < x0 i) →
            ∃ (x : ℝ → Fin n → ℝ) (M : ℝ),
              x 0 = x0 ∧
              (∀ t : ℝ, 0 ≤ t → ∀ i : Fin n, 0 < x t i) ∧
              (∀ t : ℝ, 0 ≤ t → HasDerivAt x (massActionRHS R k (x t)) t) ∧
              (∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ M) := by
  sorry

end OMA.S_crnt_boundedness_conjecture
