import Mathlib

/- Circle-method L^2 / Parseval exceptional-set framework for Goldbach exponential sums.
Given a finite exponential sum S(a, alpha) = sum_{n < N} a(n) * exp(2 * pi * I * n * alpha):
1. Exact orthogonality of exponentials on [0, 1].
2. Exact Parseval identity: integral over [0, 1] of ||S(a, alpha)||^2 equals sum_{n < N} ||a(n)||^2.
3. Minor-arc L^4 bound: on any measurable subset m of [0, 1] where ||S(a, alpha)|| <= M,
   the integral over m of ||S(a, alpha)||^4 is bounded by M^2 * sum_{n < N} ||a(n)||^2.
4. Exceptional-set cardinality bounds via Chebyshev/Markov inequality:
   - General bound: if every n in E has r_minor(n) >= c * X and sum_{n in E} r_minor(n)^2 <= M^2 * B * X * L,
     then |E| * (c * X)^2 <= M^2 * B * X * L.
   - Strong exponential-sum hypothesis M = C * sqrt(X) (bound (2) in the post):
     |E| <= (C^2 * B / c^2) * L (bounded up to logarithmic/epsilon factors).
   - GRH-style hypothesis M = C * sqrt(Q * X) with cutoff Q (bound (1) in the post):
     |E| <= (C^2 * B / c^2) * Q * L.
Scope note: this formalizes the exact Parseval and Markov circle-method mechanism linking
exponential-sum bounds to Goldbach exceptional-set estimates, not the conditional prime
exponential-sum bounds themselves or the major-arc singular-series lower bound. -/
namespace OMA.S_mo_501900

/-- Normalized additive character e(x) = exp(2 * pi * I * x). -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Finite exponential sum S(a, alpha) = sum_{n < N} a(n) * e(n * alpha). -/
noncomputable def expSum (a : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * eChar ((n : ℝ) * α)

theorem main :
    (∀ m n : ℕ,
      ∫ α in (0 : ℝ)..1, eChar ((m : ℝ) * α) * starRingEnd ℂ (eChar ((n : ℝ) * α)) =
        if m = n then (1 : ℂ) else 0) ∧
    (∀ (a : ℕ → ℂ) (N : ℕ),
      ∫ α in (0 : ℝ)..1, ‖expSum a N α‖ ^ 2 = ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) ∧
    (∀ (a : ℕ → ℂ) (N : ℕ) (m : Set ℝ) (M : ℝ),
      MeasurableSet m →
      m ⊆ Set.Icc (0 : ℝ) 1 →
      0 ≤ M →
      (∀ α ∈ m, ‖expSum a N α‖ ≤ M) →
      ∫ α in m, ‖expSum a N α‖ ^ 4 ≤ M ^ 2 * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) ∧
    (∀ (E : Finset ℕ) (rMinor : ℕ → ℝ) (c X M B L : ℝ),
      0 < c → 0 < X → 0 ≤ M → 0 ≤ B → 0 ≤ L →
      (∀ n ∈ E, c * X ≤ rMinor n) →
      (∑ n ∈ E, rMinor n ^ 2 ≤ M ^ 2 * B * X * L) →
      (E.card : ℝ) * (c * X) ^ 2 ≤ M ^ 2 * B * X * L) ∧
    (∀ (E : Finset ℕ) (rMinor : ℕ → ℝ) (c C X B L : ℝ),
      0 < c → 0 ≤ C → 0 < X → 0 ≤ B → 0 ≤ L →
      (∀ n ∈ E, c * X ≤ rMinor n) →
      (∑ n ∈ E, rMinor n ^ 2 ≤ (C * Real.sqrt X) ^ 2 * B * X * L) →
      (E.card : ℝ) ≤ (C ^ 2 * B / c ^ 2) * L) ∧
    (∀ (E : Finset ℕ) (rMinor : ℕ → ℝ) (c C Q X B L : ℝ),
      0 < c → 0 ≤ C → 0 ≤ Q → 0 < X → 0 ≤ B → 0 ≤ L →
      (∀ n ∈ E, c * X ≤ rMinor n) →
      (∑ n ∈ E, rMinor n ^ 2 ≤ (C * Real.sqrt (Q * X)) ^ 2 * B * X * L) →
      (E.card : ℝ) ≤ (C ^ 2 * B / c ^ 2) * Q * L) := by
  sorry

end OMA.S_mo_501900
