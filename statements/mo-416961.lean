import Mathlib

/-!
# Arc spaces, path spaces and jet spaces

Source: https://mathoverflow.net/questions/416961
Credit: @Kay0k1

For every set S of equations in N+1 homogeneous coordinates the space of complex arcs of the
projective zero set X is homotopy equivalent to X, through constant arcs and evaluation at t = 0,
and hence to the path space of X.  In an affine chart the jet projections of positive order have
non-compact fibres over every point with a nonzero tangent vector.
-/

namespace OMA.S_mo_416961

open PowerSeries MvPolynomial
open scoped PowerSeries.WithPiTopology

/-- Nonzero homogeneous coordinate vectors satisfying the equations. -/
abbrev Cone {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Type :=
  {v : Fin (N + 1) → ℂ // v ≠ 0 ∧ ∀ f ∈ S, aeval v f = 0}

/-- Two coordinate vectors give the same point when they differ by a nonzero scalar. -/
def PointRel {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) (v w : Cone S) : Prop :=
  ∃ c : ℂˣ, ∀ i, w.1 i = c * v.1 i

/-- The complex points of the projective zero set, with the quotient of the analytic topology. -/
abbrev Points {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Type :=
  Quot (PointRel S)

/-- Primitive power series coordinate vectors satisfying the equations. -/
abbrev ArcCone {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Type :=
  {γ : Fin (N + 1) → PowerSeries ℂ //
    (fun i => PowerSeries.constantCoeff (γ i)) ≠ 0 ∧ ∀ f ∈ S, aeval γ f = 0}

def ArcRel {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) (γ δ : ArcCone S) : Prop :=
  ∃ u : (PowerSeries ℂ)ˣ, ∀ i, δ.1 i = u * γ.1 i

/-- The arc space: coefficientwise topology, then the quotient by invertible power series. -/
abbrev Arcs {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Type :=
  Quot (ArcRel S)

/-- The m-jets of the affine zero set of S: coefficient tables of truncated arcs. -/
abbrev Jets {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) (m : ℕ) : Type :=
  {c : Fin n → Fin (m + 1) → ℂ // ∀ f ∈ S, ∀ l ≤ m,
    PowerSeries.coeff l (aeval (fun i => ∑ j : Fin (m + 1),
      PowerSeries.C (c i j) * PowerSeries.X ^ (j : ℕ)) f) = 0}

theorem main :
    (∀ (N : ℕ) (S : Set (MvPolynomial (Fin (N + 1)) ℂ)),
      (∃ h : ContinuousMap.HomotopyEquiv (Arcs S) (Points S),
        (∀ (γ : ArcCone S) (v : Cone S), (∀ i, v.1 i = PowerSeries.constantCoeff (γ.1 i)) →
          h.toFun (Quot.mk _ γ) = Quot.mk _ v) ∧
        (∀ (v : Cone S) (γ : ArcCone S), (∀ i, γ.1 i = PowerSeries.C (v.1 i)) →
          h.invFun (Quot.mk _ v) = Quot.mk _ γ)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv C(unitInterval, Points S) (Points S)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Arcs S) C(unitInterval, Points S))) ∧
    (∀ (n m : ℕ) (S : Set (MvPolynomial (Fin n) ℂ)) (p w : Fin n → ℂ), 1 ≤ m →
      (∀ f ∈ S, aeval p f = 0) →
      (∀ f ∈ S, ∑ i, aeval p (pderiv i f) * w i = 0) → w ≠ 0 →
      ¬ IsCompact {c : Jets S m | ∀ i, c.1 i 0 = p i} ∧
      ¬ CompactSpace (Jets S m) ∧
      ∀ (π : Jets S m → {x : Fin n → ℂ // ∀ f ∈ S, aeval x f = 0}),
        (∀ c i, (π c).1 i = c.1 i 0) → ¬ IsProperMap π) := by
  sorry

end OMA.S_mo_416961
