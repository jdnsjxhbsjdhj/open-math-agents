import Mathlib

/- Comparison of the two localisation behaviours for one variable tropical polynomials with coefficients in the idempotent semifield of two elements. A polynomial is a finite set of exponents and multiplication is the sumset. Two polynomials define the same max plus function (the Mikhalkin style regular function) exactly when they agree after multiplication by a power of x plus 0, that is, when they become equal in the algebraic fraction localisation at x plus 0 (the Durov style operation). The formal polynomials x^2+0 and x^2+x+0 are distinct but agree after one such multiplication. This does not formalise either theory of tropical schemes, several variables, or general tropical coefficients. -/
namespace OMA.S_mo_72613

open scoped Pointwise

theorem main :
    (∀ (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty),
      (∀ x : ℤ, A.sup' hA (fun a => (a : ℤ) * x) = B.sup' hB (fun b => (b : ℤ) * x)) ↔
        ∃ N : ℕ, A + N • ({0, 1} : Finset ℕ) = B + N • ({0, 1} : Finset ℕ)) ∧
    (({0, 2} : Finset ℕ) ≠ {0, 1, 2} ∧
      ({0, 2} : Finset ℕ) + {0, 1} = ({0, 1, 2} : Finset ℕ) + {0, 1}) := by
  sorry

end OMA.S_mo_72613
