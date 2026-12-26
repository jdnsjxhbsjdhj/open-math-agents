import Mathlib

namespace OMA.S_mo_436902

open Polynomial

/- Algebraic core of the Katz style proof over the affine line. A finitely generated module over
   K[X], K of characteristic zero, carrying a connection D (a map satisfying the Leibniz rule
   D (p m) = p' m + p D m) is torsion free and hence free. Applied to the algebraic de Rham
   cohomology of a smooth proper family over the affine line with its Gauss-Manin connection,
   this gives freeness and therefore constant fibre dimension. The Gauss-Manin connection itself,
   coherence of the direct images and base change are not constructed here. -/
theorem main : ∀ (K : Type) [Field K] [CharZero K] (M : Type) [AddCommGroup M] [Module K[X] M]
    [Module.Finite K[X] M] (D : M → M),
    (∀ (p : K[X]) (m : M), D (p • m) = derivative p • m + p • D m) →
    (∀ (p : K[X]) (m : M), p ≠ 0 → p • m = 0 → m = 0) ∧ Module.Free K[X] M := by
  sorry

end OMA.S_mo_436902
