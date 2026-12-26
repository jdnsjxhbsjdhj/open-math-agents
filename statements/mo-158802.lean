/-
Logarithmic connections with regular singularities: lattice shift, gauge covariance, and acyclicity

Source: https://mathoverflow.net/questions/158802
For a flat connection (E, ∇) on a smooth quasi-projective variety X over a
characteristic-0 field, the question discusses definitions of regular
singularities at infinity in terms of coherent vs locally free logarithmic
extensions (Ē, ∇̄) over a good compactification (X̄, D) (citing Katz).

We formalize the exact algebraic theorems governing local rank-r logarithmic
connections ∇_A(v) = t v' + A v on k[t]^r (residue matrix A ∈ M_r(k)):
1. Lattice twist / residue eigenvalue shift (Ē ↦ Ē(m D)):
   For ANY commutative ring k, r, m : ℕ, residue matrix A ∈ M_r(k), and
   vector of polynomials v : Fin r → k[t]:
   logConn (A - (m : k) • 1) (fun i => X^m * v i) = fun i => X^m * logConn A v i!
   (Shifting the lattice by t^m shifts the residue matrix by -m • I_r!)
2. Constant gauge covariance (change of trivialization g ∈ GL_r(k)):
   logConn (g * A * g⁻¹) (g.mulVec v) = g.mulVec (logConn A v), preserving
   both tr(A) and det(A) (the residue invariants!).
3. Residue characterization of zero-order pole / divisibility by t:
   For ANY v : Fin r → k[t], evaluating (logConn A v) at t = 0 gives
   (logConn A v i).eval 0 = (A.mulVec (fun j => (v j).eval 0)) i!
   Hence (∀ i, Polynomial.X ∣ logConn A v i) ↔ A.mulVec (fun j => (v j).eval 0) = 0!
4. Non-resonant Deligne lattice bijectivity:
   In characteristic 0, for ANY diagonal residue matrix A = Matrix.diagonal λ
   satisfying ∀ i d : ℕ, (d : k) + λ i ≠ 0 (no non-positive integer eigenvalues),
   logConn A is BIJECTIVE on Fin r → k[t]!

Not formalized: Katz's global regularity theorem comparing coherent and locally
free logarithmic extensions across arbitrary SNC compactifications.

Conventions: Explicit universe u; polynomial vectors Fin r → Polynomial k;
residue matrices Matrix (Fin r) (Fin r) k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_158802

universe u

/-- Local rank-r logarithmic connection ∇_A(v) = t v' + A v on k[t]^r. -/
noncomputable def logConn {k : Type u} [CommRing k] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) k) (v : Fin r → Polynomial k) : Fin r → Polynomial k :=
  fun i => Polynomial.X * Polynomial.derivative (v i) + ∑ j : Fin r, Polynomial.C (A i j) * v j

theorem main : (∀ (k : Type u) [CommRing k] (r m : ℕ) (A : Matrix (Fin r) (Fin r) k) (v : Fin r → Polynomial k), logConn (A - (m : k) • (1 : Matrix (Fin r) (Fin r) k)) (fun i => Polynomial.X ^ m * v i) = fun i => Polynomial.X ^ m * logConn A v i) ∧ (∀ (k : Type u) [CommRing k] (r : ℕ) (g : Matrix.GeneralLinearGroup (Fin r) k) (A : Matrix (Fin r) (Fin r) k) (v : Fin r → Polynomial k), logConn (g.val * A * g.inv) (fun i => ∑ j : Fin r, Polynomial.C (g.val i j) * v j) = (fun i => ∑ j : Fin r, Polynomial.C (g.val i j) * logConn A v j) ∧ (g.val * A * g.inv).trace = A.trace ∧ (g.val * A * g.inv).det = A.det) ∧ (∀ (k : Type u) [CommRing k] (r : ℕ) (A : Matrix (Fin r) (Fin r) k) (v : Fin r → Polynomial k), (∀ i : Fin r, (logConn A v i).eval 0 = (A.mulVec (fun j => (v j).eval 0)) i) ∧ ((∀ i : Fin r, Polynomial.X ∣ logConn A v i) ↔ A.mulVec (fun j => (v j).eval 0) = 0)) ∧ (∀ (k : Type u) [Field k] (r : ℕ) (lam : Fin r → k), (∀ i : Fin r, ∀ d : ℕ, (d : k) + lam i ≠ 0) → Function.Bijective (logConn (Matrix.diagonal lam))) := by sorry

end OMA.S_mo_158802
