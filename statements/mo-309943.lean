import Mathlib

/-!
# Computing products in lattice vertex algebras, the untwisted half of the Moonshine module

Source: https://mathoverflow.net/questions/309943

The post asks whether the Moonshine module has been studied from the algorithmic point of view, for instance whether one can
compute a specified number of coefficients of the product of two elements. The Moonshine module is built from the vertex
algebra of the Leech lattice Λ, whose fixed points under the lift of -1 form its untwisted half. This file treats the
products of the generators e^α of a lattice vertex algebra.

Setting. L is a lattice with an integral bilinear form B, and R is a commutative ring containing the rational numbers (the
Fock space, a polynomial ring in the creation operators α(-n)). `h n α` is the element α(-n) of R, additive in α. The vertex
operator of e^α applied to e^β is
  ε(α,β) z^B(α,β) exp(sum over n ≥ 1 of α(-n) z^n / n) e^(α+β),
and the n-th product `prod n α β` is its coefficient of z^(-n-1), an element of the free R-module on the symbols e^γ.

`schur x k` is defined by a recursion that uses k + 1 multiplications for the step from the first k + 1 values to the next
one, so the first N coefficients of a product need of the order of N^2 ring operations.

`main` states:
1. (Correctness.) The generating series F of `schur x` is the only power series with constant term 1 and
   F' = (x 1 + x 2 z + x 3 z^2 + ...) F. This is the characterization of exp(sum of x n z^n / n).
2. (Addition.) schur (x + y) is the convolution of schur x and schur y.
3. (Products of short vectors.) Let B be symmetric, even, positive definite and without vectors of norm 2 (as for the Leech
   lattice), and let α, β have norm 4. Then all n-th products of e^α and e^β with n ≥ 4 vanish. The products for n = 3 and
   n = 1 (the invariant form and the product of the Griess algebra) are given by a finite table, in terms of B(α,β) only.
-/

namespace OMA.S_mo_309943

/-- The Schur polynomials in x 1, x 2, ..., by recursion: (k+1) S (k+1) = sum over j ≤ k of x (j+1) S (k-j). -/
noncomputable def schur {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : ℕ → R
  | 0 => 1
  | k + 1 => ((k + 1 : ℚ)⁻¹) • ∑ j : Fin (k + 1), x (j + 1) * schur x (k - j)

/-- The n-th product of e^α and e^β in the vertex algebra of a lattice. -/
noncomputable def prod {L R : Type} [AddCommGroup L] [CommRing R] [Algebra ℚ R] (B : L →+ L →+ ℤ) (ε : L → L → ℤ)
    (h : ℕ → L →+ R) (n : ℤ) (α β : L) : L →₀ R :=
  if 0 ≤ -n - 1 - B α β then
    Finsupp.single (α + β) (ε α β • schur (fun m => h m α) (-n - 1 - B α β).toNat)
  else 0

theorem main :
    -- 1. correctness of the recursion
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] (x : ℕ → R) (F : PowerSeries R),
      (PowerSeries.constantCoeff F = 1 ∧ PowerSeries.derivative R F = PowerSeries.mk (fun n => x (n + 1)) * F) ↔
        F = PowerSeries.mk (schur x)) ∧
    -- 2. addition formula
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] (x y : ℕ → R) (k : ℕ),
      schur (fun n => x n + y n) k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, schur x p.1 * schur y p.2) ∧
    -- 3. products of vectors of norm 4 in an even lattice without roots
    (∀ (L R : Type) [AddCommGroup L] [CommRing R] [Algebra ℚ R] (B : L →+ L →+ ℤ) (ε : L → L → ℤ) (h : ℕ → L →+ R),
      (∀ a b, B a b = B b a) → (∀ a, Even (B a a)) → (∀ a, a ≠ 0 → 0 < B a a) → (∀ a, B a a ≠ 2) →
      ∀ α β : L, B α α = 4 → B β β = 4 →
        (∀ n : ℤ, 4 ≤ n → prod B ε h n α β = 0) ∧
        (β = -α → prod B ε h 3 α β = Finsupp.single 0 (ε α β • (1 : R)) ∧
          prod B ε h 1 α β = Finsupp.single 0 (ε α β • ((2 : ℚ)⁻¹ • (h 1 α * h 1 α + h 2 α)))) ∧
        (β ≠ -α → prod B ε h 3 α β = 0 ∧
          (B α β = -2 → B (α + β) (α + β) = 4 ∧ prod B ε h 1 α β = Finsupp.single (α + β) (ε α β • (1 : R))) ∧
          (B α β ≠ -2 → prod B ε h 1 α β = 0))) := by
  sorry

end OMA.S_mo_309943
