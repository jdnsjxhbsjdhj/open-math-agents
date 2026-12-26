import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Approximating every derivative of −ζ′/ζ on the one-line
Source: H. A. Helfgott, https://mathoverflow.net/questions/461276
Half-period construction and proof by @siddsg7.

Write q = exp(π/t). Take a sharp sum through x, average its values at
x and qx, and repeat this averaging operation r+1 times. The theorem
gives error at most (2+‖s‖) B for s=1+it. The same estimate holds for
the continuous cutoff sum obtained by using the ramp eta instead of
each sharp cutoff. Its effective weight is the binomial average of
eta(v/q^j), j=0,...,r+1, at v=n/x. Thus for each t and r this weight
equals one on [0,1], is continuous, and vanishes for v ≥ 2q^(r+1).

The coefficient before the overall sign is Λ(n) times log(n)^r.
The hypothesis on B is a weighted prime number theorem bound for real
u ≥ x. It involves no estimates for zeta or its zeros at height t.
Lean proves the transfer for any such B and polynomial P. Here is a
concrete choice from the literature, supplied separately from that proof.

Take P_0=1, P_r(z)=z^r−r P_{r−1}(z) for r≥1. For log x ≥ 16(r+4)^2 use
  B = (16(1+2r)+r!) (1+log x)^(r+4) exp(−sqrt(log x)/2).
Indeed, by Johnston and Yang, https://arxiv.org/abs/2204.01980,
E(u)=ψ(u)−u satisfies |E(u)| ≤ 16 u (1+log u)^2 exp(−0.8 sqrt(log u))
for all u≥1 (use ψ(u)=0 below 2). For r>0, partial summation gives
  ψ_r(u)−uP_r(log u) = E(u) log^r u − P_r(0)
     − r ∫₁ᵘ E(v) log^(r−1) v dv/v.
For u≥x, splitting the integral at sqrt u bounds its absolute value,
before multiplying by r, by
  16 (1+log u)^(r+1) (sqrt u + u exp(−0.8 sqrt(log u/2))).
Both terms in parentheses are ≤ u exp(−sqrt(log u)/2). Now |P_r(0)|=r!,
and (1+L)^(r+4) exp(−sqrt L/2) decreases for L≥16(r+4)^2. This proves
the required hypothesis, also directly for r=0. Stronger prime number
theorem estimates can be used without changing the proof.
-/
namespace OMA.S_mo_461276
noncomputable section
open scoped ArithmeticFunction.vonMangoldt

def base (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n
def coeff (r : ℕ) : ℕ → ℂ := (LSeries.logMul^[r]) base
def psi (r : ℕ) (u : ℝ) : ℂ := ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, coeff r n
def weight (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (-s)
def poly (r : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, weight s n * coeff r n
def mean (q : ℝ) (h : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => h
  | n+1 => fun u => (mean q h n (q*u) + mean q h n u) / 2
def A (s : ℂ) : ℂ := -deriv riemannZeta s / riemannZeta s

def eta (v : ℝ) : ℝ := max (2 - max 1 |v|) 0

def ramp (r : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊x * 2⌋₊, eta (n / x) • (weight s n * coeff r n)

def Claim : Prop :=
  Continuous eta ∧ HasCompactSupport eta ∧
  ∀ (r : ℕ) (P : Polynomial ℂ), P.natDegree ≤ r →
  ∀ (x B t : ℝ), Real.exp 1 ≤ x → 0 ≤ B → 0 < t →
    (∀ u : ℝ, x ≤ u →
      ‖psi r u - u * P.eval ((Real.log u) : ℂ)‖ ≤ B * u / (Real.log u)^2) →
    let s := 1 + (t : ℂ) * Complex.I
    let q := Real.exp (Real.pi / t)
    ‖iteratedDeriv r A s - (-1 : ℂ)^r * mean q (poly r s) (r+1) x‖ ≤
      (2 + ‖s‖) * B ∧
    ‖iteratedDeriv r A s - (-1 : ℂ)^r * mean q (ramp r s) (r+1) x‖ ≤
      (2 + ‖s‖) * B

theorem main : Claim := by
  sorry
end
end OMA.S_mo_461276
