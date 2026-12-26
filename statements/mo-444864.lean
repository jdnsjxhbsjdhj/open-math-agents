import Mathlib

/-!
Source: https://mathoverflow.net/questions/444864
Credit: @Kay0k1

Lifting Poisson commuting polynomials to Moyal-Weyl commuting ones, with the Moyal product defined as the finite bidifferential series with parameter t = hbar/2. (1) In any number of degrees of freedom, if one of two polynomials has degree at most 2 then the Moyal commutator equals hbar times the Poisson bracket, so Poisson commutation lifts with no correction. (2) This fails in degree 3 already for one degree of freedom: for H = x^3 + p^3 the functions H and H^2 Poisson commute but their Moyal commutator is nonzero. (3) The obstruction there is removed by a quantum correction: H^2 + 9 hbar^2 x p (which equals H star H) Moyal commutes with H. Scope: polynomial symbols; no general existence or obstruction theorem for integrable systems with n degrees of freedom.
-/

namespace OMA.S_mo_444864

open MvPolynomial

/-- Canonical variables: (i, false) is x_i and (i, true) is p_i. -/
abbrev V (n : ℕ) := Fin n × Bool
abbrev A (n : ℕ) := MvPolynomial (V n) ℂ

/-- Iterated partial derivative. -/
noncomputable def D {n : ℕ} (l : List (V n)) (f : A n) : A n := l.foldl (fun g i => pderiv i g) f

/-- The k-th power of the Poisson bidifferential operator. -/
noncomputable def bi {n : ℕ} (k : ℕ) (f g : A n) : A n :=
  ∑ a : Fin k → V n, (∏ i, if (a i).2 then (-1 : ℂ) else 1) •
    (D (List.ofFn a) f * D (List.ofFn fun i => ((a i).1, !(a i).2)) g)

/-- Moyal-Weyl product with parameter t; the sum is finite for polynomials. -/
noncomputable def mstar {n : ℕ} (t : ℂ) (f g : A n) : A n :=
  ∑ k ∈ Finset.range (f.totalDegree + g.totalDegree + 1), (t ^ k / k.factorial) • bi k f g

noncomputable def mcomm {n : ℕ} (t : ℂ) (f g : A n) : A n := mstar t f g - mstar t g f

/-- H = x^3 + p^3 in one degree of freedom. -/
noncomputable def H : A 1 := X (0, false) ^ 3 + X (0, true) ^ 3

theorem main :
  (∀ (n : ℕ) (t : ℂ) (f g : A n), g.totalDegree ≤ 2 → mcomm t f g = (2 * t) • bi 1 f g) ∧
  bi 1 H (H ^ 2) = 0 ∧
  ∀ t : ℂ, t ≠ 0 →
    mcomm t H (H ^ 2) ≠ 0 ∧
    mstar t H H = H ^ 2 + C (36 * t ^ 2) * X (0, false) * X (0, true) ∧
    mcomm t H (H ^ 2 + C (36 * t ^ 2) * X (0, false) * X (0, true)) = 0 := by
  sorry

end OMA.S_mo_444864
