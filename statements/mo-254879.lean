import Mathlib

namespace OMA.S_mo_254879

open CategoryTheory MvPolynomial

/- Cohomology of the elementary abelian p-group of rank 3 (p odd): polynomial classes y_j in
   degree 2 tensored with an exterior algebra on classes x_j in degree 1. -/
abbrev R (p : ℕ) := MvPolynomial (Fin 3) (ZMod p)
abbrev H (p : ℕ) := ExteriorAlgebra (R p) (Fin 3 → R p)

noncomputable def x (p : ℕ) (j : Fin 3) : H p :=
  ExteriorAlgebra.ι (R p) (Pi.single j 1)

/- Milnor primitive Q_i: the odd derivation, linear over the polynomial part, with
   Q_i x_j = y_j ^ (p ^ i). -/
noncomputable def Q (p i : ℕ) : H p →ₗ[R p] H p :=
  CliffordAlgebra.contractLeft
    (∑ j : Fin 3, ((MvPolynomial.X j : R p) ^ (p ^ i)) •
      (LinearMap.proj j : (Fin 3 → R p) →ₗ[R p] R p))

/- The integral class Q_0 (x_1 x_2 x_3) of degree 4. -/
noncomputable def z (p : ℕ) : H p := Q p 0 (x p 0 * x p 1 * x p 2)

theorem main :
    (∀ (C : Type) [Category C] [Preadditive C] (MU E F : C) (mu : MU ⟶ E) (theta : E ⟶ F),
        (∀ f : MU ⟶ F, f = 0) → ∀ (X : C) (a : X ⟶ MU), (a ≫ mu) ≫ theta = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime],
        Q p 0 (z p) = 0 ∧ Q p 1 (z p) ≠ 0 ∧
        ∀ (N : Type) [AddCommGroup N] [Module (R p) N] (QN : N →ₗ[R p] N) (f : N →ₗ[R p] H p),
          QN = 0 → (∀ w, f (QN w) = Q p 1 (f w)) → ∀ w, f w ≠ z p) := by
  sorry

end OMA.S_mo_254879
