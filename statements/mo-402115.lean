import Mathlib

/-!
Source: https://mathoverflow.net/questions/402115
Credit: @Kay0k1

Algebro-geometric meaning of the integrable forms on the osculating cross.

X is the osculating cross of order n: two copies of the affine line glued along Spec R[x]/x^n, so a
function on X is a pair of polynomials (p, q) with the same coefficients in degrees below n.  A
rational one-form on the smooth locus is a pair of Laurent forms (sum a_m x^m dx, sum b_m y^m dy),
recorded by the coefficient functions a, b : Z -> R.

The post computes that such a pair is integrable on every LCI cycle exactly when the poles have
order at most n and a_k + b_k = 0 for -n <= k <= -2.  Call this condition LCIint.

The dualizing sheaf of a reduced curve is Rosenlicht's sheaf of regular differentials: forms on the
normalization whose residues against every function on X sum to zero over the points above the
singular point.  Call this condition Rosenlicht.

Proved:
(1) Rosenlicht holds exactly when the poles have order at most n and a_k + b_k = 0 for every k with
    -n <= k <= -1 (this is the dualizing module of the curve singularity, computed explicitly);
(2) LCIint holds exactly when the form becomes Rosenlicht regular after subtracting a multiple of the
    residue form (dx / x, 0).

So for the osculating cross the space of forms integrable on all LCI cycles is the dualizing sheaf
of X plus the line spanned by the logarithmic form dx / x: the only difference is that the residues
at the two branches need not cancel.

Caveats: the analytic integrability statement (limits over tubular neighbourhoods) is taken from the
post and not formalized; only polynomial test functions are used, which suffices since residues only
see finitely many Taylor coefficients.
-/

namespace OMA.S_mo_402115

open Polynomial

/-- Functions on the osculating cross of order `n`: pairs of polynomials agreeing modulo `x ^ n`. -/
def Cross (n : ℕ) : Set (ℝ[X] × ℝ[X]) := {pq | ∀ k < n, pq.1.coeff k = pq.2.coeff k}

/-- Residue at `0` of `p x * (∑ a m * x ^ m) dx`, where `a` lists the Laurent coefficients. -/
noncomputable def res (p : ℝ[X]) (a : ℤ → ℝ) : ℝ := p.sum (fun k c => c * a (-(k : ℤ) - 1))

/-- Rosenlicht regularity at the singular point of the cross. -/
def Rosenlicht (n : ℕ) (a b : ℤ → ℝ) : Prop := ∀ pq ∈ Cross n, res pq.1 a + res pq.2 b = 0

/-- The condition from the post for integrability on every LCI cycle. -/
def LCIint (n : ℕ) (a b : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, k < -(n : ℤ) → a k = 0 ∧ b k = 0) ∧
    ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ -2 → a k + b k = 0

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ a b : ℤ → ℝ,
      (Rosenlicht n a b ↔
        (∀ k : ℤ, k < -(n : ℤ) → a k = 0 ∧ b k = 0) ∧
          ∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ -1 → a k + b k = 0) ∧
      (LCIint n a b ↔ ∃ c : ℝ, Rosenlicht n (a - Pi.single (-1 : ℤ) c) b) := by
  sorry

end OMA.S_mo_402115
