import Mathlib

/-!
# Fourier coefficients of a Hecke-Maass form on hyperbolic 3-space: the variance over |n|^2 = 25

Source: https://mathoverflow.net/questions/196060

The post takes a Maass form on hyperbolic space of dimension d with Laplace parameter t and Fourier coefficients ρ(n),
n in a lattice S of rank d - 1. For the random variable X_(t,N) that takes the values ρ(n) with |n|^2 = N it expects
Var(X_(t,N)) << t^c with some c < 0, uniformly in N: for high eigenstates the coefficients of a fixed norm should be
almost the same. It notes that Var(X_(t,1)) = 0.

This file treats d = 3 with S the Gaussian integers, the case of the group PSL_2 over the Gaussian integers, for a Hecke
eigenform. There the coefficients do not depend on t in any other way than through the Hecke eigenvalues, and
`IsHecke ρ` lists the properties of ρ that are used: ρ(1) = 1 (normalization), ρ(i n) = ρ(n) (this is what gives
Var(X_(t,1)) = 0), multiplicativity on coprime arguments, and ρ(q^2) = ρ(q)^2 - 1 for a prime q.

`main` states:
0. `sphere N` is the set of all Gaussian integers of norm N;
1. the variance for N = 1 is 0;
2. the variance for N = 25 is ((a b - a^2 + 1)^2 + (a b - b^2 + 1)^2 + (a^2 - b^2)^2) / 9, where a = ρ(2 + i) and
   b = ρ(2 - i) are the Hecke eigenvalues at the two primes above 5;
3. it vanishes only if a + b = 0 and 2 a^2 = 1;
4. if a = b (for example if the form is invariant under complex conjugation) the variance is 2/9.

So for N = 25 the variance is a fixed function of two Hecke eigenvalues, and for forms invariant under complex
conjugation it is the constant 2/9 for every t. In the normalization ρ(1) = 1 it does not tend to 0 with t.
-/

namespace OMA.S_mo_196060

/-- The pairs (x, y) of integers with x^2 + y^2 = N, that is the Gaussian integers x + y i of norm N. -/
noncomputable def sphere (N : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).filter fun v => v.1 ^ 2 + v.2 ^ 2 = N

/-- The mean of the coefficients ρ(n) over the n with |n|^2 = N. -/
noncomputable def mean (ρ : GaussianInt → ℝ) (N : ℤ) : ℝ :=
  (∑ v ∈ sphere N, ρ ⟨v.1, v.2⟩) / (sphere N).card

/-- The variance of the coefficients ρ(n) over the n with |n|^2 = N. -/
noncomputable def variance (ρ : GaussianInt → ℝ) (N : ℤ) : ℝ :=
  (∑ v ∈ sphere N, (ρ ⟨v.1, v.2⟩ - mean ρ N) ^ 2) / (sphere N).card

/-- The properties of the Fourier coefficients of a normalized Hecke eigenform that are used. -/
def IsHecke (ρ : GaussianInt → ℝ) : Prop :=
  ρ 1 = 1 ∧
  (∀ n : GaussianInt, ρ ((⟨0, 1⟩ : GaussianInt) * n) = ρ n) ∧
  (∀ m n : GaussianInt, IsCoprime m n → ρ (m * n) = ρ m * ρ n) ∧
  (∀ q : GaussianInt, Prime q → ρ (q ^ 2) = ρ q ^ 2 - 1)

theorem main :
    (∀ (N : ℤ) (n : GaussianInt), (n.re, n.im) ∈ sphere N ↔ Zsqrtd.norm n = N) ∧
    ∀ ρ : GaussianInt → ℝ, IsHecke ρ →
      variance ρ 1 = 0 ∧
      variance ρ 25 = ((ρ ⟨2, 1⟩ * ρ ⟨2, -1⟩ - ρ ⟨2, 1⟩ ^ 2 + 1) ^ 2 +
        (ρ ⟨2, 1⟩ * ρ ⟨2, -1⟩ - ρ ⟨2, -1⟩ ^ 2 + 1) ^ 2 + (ρ ⟨2, 1⟩ ^ 2 - ρ ⟨2, -1⟩ ^ 2) ^ 2) / 9 ∧
      (variance ρ 25 = 0 ↔ ρ ⟨2, 1⟩ + ρ ⟨2, -1⟩ = 0 ∧ 2 * ρ ⟨2, 1⟩ ^ 2 = 1) ∧
      (ρ ⟨2, 1⟩ = ρ ⟨2, -1⟩ → variance ρ 25 = 2 / 9) := by
  sorry

end OMA.S_mo_196060
