import Mathlib

/-!
# Etale cohomology of a field does not determine its integral K_1

Source: https://mathoverflow.net/questions/193886
Credit: @Kay0k1

For a field F the group K_1(F) is the unit group of F. We compare the algebraic closure of the
rationals with the complex numbers. Both have trivial absolute Galois group, so all positive
degree Galois cohomology vanishes for both, and both have divisible unit groups, so K_1 modulo n
is trivial for both. Their unit groups are nevertheless not isomorphic.
Etale cohomology of a field is taken here as cohomology of its absolute Galois group.
-/

namespace OMA.S_mo_193886

theorem main :
    -- (1) both absolute Galois groups are trivial
    (Subsingleton (Field.absoluteGaloisGroup (AlgebraicClosure ℚ)) ∧
      Subsingleton (Field.absoluteGaloisGroup ℂ)) ∧
    -- (2) all positive degree Galois cohomology vanishes, for every coefficient module
    ((∀ (A : Rep ℤ (Field.absoluteGaloisGroup (AlgebraicClosure ℚ))) (n : ℕ),
        CategoryTheory.Limits.IsZero (groupCohomology A (n + 1))) ∧
      (∀ (A : Rep ℤ (Field.absoluteGaloisGroup ℂ)) (n : ℕ),
        CategoryTheory.Limits.IsZero (groupCohomology A (n + 1)))) ∧
    -- (3) every unit is an m-th power, so K_1 / m is trivial for both fields
    (∀ m : ℕ, m ≠ 0 →
      (∀ x : (AlgebraicClosure ℚ)ˣ, ∃ y : (AlgebraicClosure ℚ)ˣ, y ^ m = x) ∧
      (∀ x : ℂˣ, ∃ y : ℂˣ, y ^ m = x)) ∧
    -- (4) the integral K_1 groups differ
    ¬ Nonempty ((AlgebraicClosure ℚ)ˣ ≃* ℂˣ) := by
  sorry

end OMA.S_mo_193886
