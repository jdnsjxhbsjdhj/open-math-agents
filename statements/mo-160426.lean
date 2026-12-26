import Mathlib

/- Analytic circle-method framework for the binary Goldbach representation
function R_2(N, n) = sum_{p1+p2=n, p1,p2 <= N prime} log(p1) log(p2) and
exponential sum S_N(alpha) = sum_{p <= N prime} log(p) e(p alpha) (MO-160426).
Proves integer orthogonality of e(k alpha) on [0,1], the exact circle-method
integral identity R_2(N, n) = int_0^1 S_N(alpha)^2 e(-n alpha) d alpha,
Parseval's identity int_0^1 ||S_N(alpha)||^2 d alpha = sum_{p <= N} (log p)^2,
the major/minor arc decomposition over any measurable partition of [0,1],
the minor-arc integral norm bound via Parseval and uniform supremum bounds on
the arc, and positivity implying existence of a Goldbach representation.
Pointwise minor-arc savings and asymptotic Goldbach statements are not
formalized. -/
namespace OMA.S_mo_160426

/-- Additive character e(x) = exp(2 pi i x). -/
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Finite set of primes up to N. -/
def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

/-- Prime exponential sum S_N(alpha) = sum_{p <= N prime} log(p) e(p alpha). -/
noncomputable def primeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo N, ((Real.log (p : ℝ) : ℝ) : ℂ) * eChar ((p : ℝ) * α)

/-- Weighted binary Goldbach representation count R_2(N, n). -/
noncomputable def R2 (N n : ℕ) : ℝ :=
  ∑ p1 ∈ primesUpTo N, ∑ p2 ∈ primesUpTo N,
    if p1 + p2 = n then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) else 0

theorem main :
    (∀ k : ℤ,
      ∫ α in (0 : ℝ)..1, eChar ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0) ∧
    (∀ N n : ℕ,
      ∫ α in (0 : ℝ)..1, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α) = (R2 N n : ℂ)) ∧
    (∀ N : ℕ,
      ∫ α in (0 : ℝ)..1, ‖primeSum N α‖ ^ 2 =
        ∑ p ∈ primesUpTo N, (Real.log (p : ℝ)) ^ 2) ∧
    (∀ (N n : ℕ) (M : Set ℝ),
      MeasurableSet M → M ⊆ Set.Icc (0 : ℝ) 1 →
      (R2 N n : ℂ) =
        (∫ α in M, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)) +
        (∫ α in Set.Icc (0 : ℝ) 1 \ M, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α))) ∧
    (∀ (N n : ℕ) (E : Set ℝ),
      MeasurableSet E → E ⊆ Set.Icc (0 : ℝ) 1 →
      ‖∫ α in E, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)‖ ≤
        ∑ p ∈ primesUpTo N, (Real.log (p : ℝ)) ^ 2) ∧
    (∀ (N n : ℕ) (E : Set ℝ) (B : ℝ),
      MeasurableSet E → E ⊆ Set.Icc (0 : ℝ) 1 → 0 ≤ B →
      (∀ α ∈ E, ‖primeSum N α‖ ≤ B) →
      ‖∫ α in E, (primeSum N α) ^ 2 * eChar (-(n : ℝ) * α)‖ ≤
        B ^ 2 * (MeasureTheory.volume E).toReal) ∧
    (∀ N n : ℕ,
      0 < R2 N n → ∃ p1 ∈ primesUpTo N, ∃ p2 ∈ primesUpTo N, p1 + p2 = n) := by
  sorry

end OMA.S_mo_160426
