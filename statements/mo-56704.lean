import Mathlib

/-!
# Convergent isocrystals of rank one do not vary in an analytic family

Source: https://mathoverflow.net/questions/56704

The post asks whether the moduli functor of convergent isocrystals of rank n on a smooth projective curve X over a finite field is
reasonable, for example representable. This file computes an example in rank 1 which shows the obstruction.

The connections. K is a p-adic field, that is, an extension of Q_p with a compatible non-archimedean absolute value. For a in K
take the trivial line bundle with the connection d - a dT/T on the multiplicative group. It is a convergent isocrystal when its
horizontal section on each open residue disc of radius 1 converges on the whole disc. On the disc around c, with |c| = 1, put
T = c (1 + t). Then dT/T = dt/(1 + t), and the horizontal section is the power series f with f(0) = 1 and (1 + t) f' = a f, for
all c. `Convergent a` says that f converges on the disc |t| < 1. The same differential equation occurs on a projective curve: on
an ordinary elliptic curve the formal group is the multiplicative one over a large enough K, and the invariant differential is
a constant multiple of dt/(1 + t).

`main` states:

1. The connection is convergent if and only if a lies in Z_p, for every K. So the parameter space of convergent connections in
   the affine line of all connections is the profinite set Z_p, and it does not grow with K.
2. If K is not Q_p, this set is not a neighbourhood of any of its points in K. So it contains no disc and it is not an open
   analytic subspace of the line.
3. It is not a closed analytic subspace either, even locally: an analytic function that vanishes on the convergent parameters
   near one of them is zero near it.
4. Nevertheless every convergent connection has first order deformations in the direction of the line: for every b in K the
   connection with parameter a + ε b over the dual numbers has a horizontal section f + ε g that converges on the disc. So the
   tangent space of the deformation problem is that of a line, although by 2 there is no disc of convergent parameters.
-/

namespace OMA.S_mo_56704

open PowerSeries Filter Topology

/-- The power series converges on the open disc of radius one. -/
def ConvergesOnDisc {K : Type} [NontriviallyNormedField K] (f : PowerSeries K) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun n : ℕ => ‖coeff n f‖ * r ^ n) atTop (𝓝 0)

/-- `f` is the horizontal section with value 1 at the centre of the disc: (1 + t) f' = a f. -/
def IsHorizontal {K : Type} [NontriviallyNormedField K] (a : K) (f : PowerSeries K) : Prop :=
  constantCoeff f = 1 ∧ (1 + X) * derivative K f = C a * f

/-- The connection with parameter `a` is convergent. -/
def Convergent {K : Type} [NontriviallyNormedField K] (a : K) : Prop :=
  ∃ f : PowerSeries K, IsHorizontal a f ∧ ConvergesOnDisc f

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K],
      -- 1. the convergent parameters are the p-adic integers
      (∀ a : K, Convergent a ↔ ∃ x : ℤ_[p], a = algebraMap ℚ_[p] K x) ∧
      -- 2. they contain no disc
      (¬ Function.Surjective (algebraMap ℚ_[p] K) → ∀ a : K, Convergent a → ¬ {b : K | Convergent b} ∈ 𝓝 a) ∧
      -- 3. they are not cut out by analytic equations
      (∀ a : K, Convergent a → ∀ F : K → K, AnalyticAt K F a →
        (∀ᶠ b in 𝓝 a, Convergent b → F b = 0) → ∀ᶠ b in 𝓝 a, F b = 0) ∧
      -- 4. first order deformations exist in all directions
      (∀ (a : K) (f : PowerSeries K), IsHorizontal a f → ConvergesOnDisc f → ∀ b : K,
        ∃ g : PowerSeries K, constantCoeff g = 0 ∧ (1 + X) * derivative K g = C a * g + C b * f ∧
          ConvergesOnDisc g) := by
  sorry

end OMA.S_mo_56704
