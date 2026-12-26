import Mathlib

/-!
# Intersection numbers on (P^1)^n as mixed volumes of Newton-Okounkov bodies

Source: https://mathoverflow.net/questions/408179

The question asks for an explicit formula expressing the (movable) intersection number of n line
bundles on an n-dimensional variety X through their Newton-Okounkov bodies. Main treats
X = (P^1)^n, every n, with the coordinate flag Y_k = {x_1 = ... = x_k = 0} and n arbitrary nef line
bundles O(a_1, ..., a_n). The Newton-Okounkov body is not postulated: it is the closed convex hull of
the normalised flag valuations of all nonzero sections of all powers of the line bundle.
Main computes the body, proves n! vol = (L^n), and proves the mixed volume formula
(L_1 ... L_n) = sum over S of (-1)^(n - |S|) vol (sum over i in S of the body of L_i).
Other varieties, other flags and non-nef classes are not covered.
-/

namespace OMA.S_mo_408179

open Pointwise

/-- Global sections of `O(a_1, ..., a_n)` on `(P^1)^n`, written in the affine chart `C^n`:
polynomials whose degree in the `i`-th variable is at most `a_i`. -/
def Sections {n : ℕ} (a : Fin n → ℕ) : Set (MvPolynomial (Fin n) ℂ) :=
  {s | ∀ i, s.degreeOf i ≤ a i}

/-- `α` is the valuation of `s` for the flag `Y_k = {x_1 = ... = x_k = 0}` based at the origin:
`α_1` is the order of vanishing of `s` along `x_1 = 0`, then `α_2` is the order of vanishing along
`x_2 = 0` of the restriction of `s / x_1 ^ α_1` to `Y_1`, and so on. Equivalently `α` is the
lexicographically least exponent occurring in `s`. It exists only for `s ≠ 0`. -/
def IsFlagValuation {n : ℕ} (s : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) : Prop :=
  α ∈ s.support ∧ ∀ β ∈ s.support, toLex α ≤ toLex β

/-- The Newton-Okounkov body of `L = O(a_1, ..., a_n)`: the closed convex hull of all points
`ν(s) / m` with `m ≥ 1` and `s` a nonzero section of the `m`-th power of `L`. -/
def okounkovBody {n : ℕ} (a : Fin n → ℕ) : Set (Fin n → ℝ) :=
  closedConvexHull ℝ {v | ∃ m : ℕ, 1 ≤ m ∧ ∃ s ∈ Sections (fun i => m * a i),
    ∃ α : Fin n →₀ ℕ, IsFlagValuation s α ∧ ∀ i, v i = (α i : ℝ) / (m : ℝ)}

/-- The intersection number of the line bundles `L_i = O(A i 1, ..., A i n)`. The Chow ring of
`(P^1)^n` is `ℤ[h_1, ..., h_n] / (h_1^2, ..., h_n^2)`, the class of `L_i` is `∑ j, A i j h_j`, and
the degree map reads off the coefficient of `h_1 ... h_n`. -/
noncomputable def intersectionNumber {n : ℕ} (A : Fin n → Fin n → ℕ) : ℤ :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 1))
    (∏ i, ∑ j, MvPolynomial.C (A i j : ℤ) * MvPolynomial.X j)

theorem main :
    ∀ n : ℕ,
      (∀ a : Fin n → ℕ, okounkovBody a = Set.Icc 0 (fun i => (a i : ℝ))) ∧
      (∀ a : Fin n → ℕ, (n.factorial : ℝ) * MeasureTheory.volume.real (okounkovBody a) =
        (intersectionNumber (fun _ : Fin n => a) : ℝ)) ∧
      (∀ A : Fin n → Fin n → ℕ, (intersectionNumber A : ℝ) =
        ∑ S : Finset (Fin n), (-1 : ℝ) ^ (n - S.card) *
          MeasureTheory.volume.real (∑ i ∈ S, okounkovBody (A i))) := by
  sorry

end OMA.S_mo_408179
