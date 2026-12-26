import Mathlib

/- The function D_lambda of the post for g = sl(n) and lambda = e_1 the highest weight of the
standard representation, and the conjecture Re D_lambda > 0 for sl(3).

A point of t tensor R^3 is a configuration x_0, ..., x_(n-1) in R^3, the root e_i - e_j sends it
to x_i - x_j, and it lies outside every root hyperplane exactly when the points are distinct.
psi i j is a Hopf lift of the direction of x_i - x_j. The weights in the orbit of lambda are the
e_i, and phi_i is the symmetric product of the psi i j over j different from i. The numerator
contracts, for every positive root e_i - e_j with i < j, one index of phi_i with one index of
phi_j by the symplectic form omega. The symmetric product is the average over all orders of the
factors, which is what the sum over the permutations s i of the partners of i expresses. The
denominator is the product of omega (psi i j) (psi j i) over i < j. -/
namespace OMA.S_mo_446171

open EuclideanGeometry

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Hopf map from C^2 to R^3; it maps the unit sphere onto the unit sphere. -/
noncomputable def hopf (u : ℂ × ℂ) : E3 :=
  !₂[2 * (u.1 * (starRingEnd ℂ) u.2).re, 2 * (u.1 * (starRingEnd ℂ) u.2).im,
    Complex.normSq u.1 - Complex.normSq u.2]

/-- u is a Hopf lift of the normalization of the nonzero vector v. -/
def IsHopfLift (u : ℂ × ℂ) (v : E3) : Prop :=
  Complex.normSq u.1 + Complex.normSq u.2 = 1 ∧ hopf u = (‖v‖⁻¹ : ℝ) • v

/-- The standard complex symplectic form on C^2. -/
def omega (u v : ℂ × ℂ) : ℂ := u.1 * v.2 - u.2 * v.1

/-- The full contraction of the tensor product of the phi_i. -/
noncomputable def numerator (n : ℕ) (psi : Fin n → Fin n → ℂ × ℂ) : ℂ :=
  (((n - 1).factorial : ℂ) ^ n)⁻¹ *
    ∑ s ∈ Finset.univ.filter (fun s : Fin n → Equiv.Perm (Fin n) => ∀ i, s i i = i),
      ∏ i, ∏ j, if i < j then omega (psi i (s i j)) (psi j (s j i)) else 1

/-- The product of omega (psi_alpha) (psi_(-alpha)) over the positive roots. -/
noncomputable def denominator (n : ℕ) (psi : Fin n → Fin n → ℂ × ℂ) : ℂ :=
  ∏ i, ∏ j, if i < j then omega (psi i j) (psi j i) else 1

/-- The function D_lambda, computed from a choice of Hopf lifts. -/
noncomputable def D (n : ℕ) (psi : Fin n → Fin n → ℂ × ℂ) : ℂ :=
  numerator n psi / denominator n psi

theorem main : ∀ (x : Fin 3 → E3), Function.Injective x →
    ∀ psi : Fin 3 → Fin 3 → ℂ × ℂ, (∀ i j, i ≠ j → IsHopfLift (psi i j) (x i - x j)) →
      denominator 3 psi ≠ 0 ∧
      D 3 psi = ((3 + Real.cos (∠ (x 1) (x 0) (x 2)) + Real.cos (∠ (x 0) (x 1) (x 2)) +
        Real.cos (∠ (x 0) (x 2) (x 1))) / 8 : ℝ) ∧
      0 < (D 3 psi).re ∧
      1 / 2 ≤ (D 3 psi).re ∧
      ((D 3 psi).re = 1 / 2 ↔ Collinear ℝ (Set.range x)) := by
  sorry

end OMA.S_mo_446171
