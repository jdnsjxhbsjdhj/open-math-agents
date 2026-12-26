/-
Formal punctured disc A((z)): Laurent series field, Cauchy residue, and Künneth Betti sums

Source: https://mathoverflow.net/questions/285112
The question asks to understand the étale cohomology (with Z/l coefficients)
of schemes of the form Spec(A((z))) for a C-algebra A, and in particular
whether a version of the Künneth theorem holds.

We formalize the exact algebraic structure of the formal punctured disc k((z))
and the cohomological Künneth Betti tensor formula for H^*(Spec(A((z)))):
1. Formal punctured disc k((z)) = HahnSeries ℤ k:
   - The uniformizer z = HahnSeries.single 1 1 is a unit in k((z)) with
     explicit inverse z⁻¹ = HahnSeries.single (-1) 1!
   - The formal residue map res : k((z)) →ₗ[k] k, f ↦ f.coeff (-1), is
     k-linear, satisfies res(z^n) = if n = -1 then 1 else 0, and vanishes
     identically on ALL formal derivatives d/dz (∑ a_n z^n) = ∑ n a_n z^{n-1}
     (Cauchy residue theorem: coeff (-1) of df/dz = 0 * coeff 0 = 0!!)!
   - In fact, for ANY Laurent polynomial p ∈ k[z, z⁻¹] (and any formal Laurent
     series f ∈ k((z))), defining formalDeriv(f).coeff n = (n + 1) * f.coeff (n + 1),
     res (formalDeriv f) = 0 identically!
2. Exact Künneth tensor formula for H^*(Spec(A)) ⊗ H^*(Spec(k((z)))) with
   punctured-disc Betti ranks (b_0, b_1) = (1, 1):
   For ANY finite Betti sequence b : Fin (d + 1) → ℤ of Spec(A), defining
   kunnethDisc b m = (if m ≤ d then b m else 0) + (if 1 ≤ m ∧ m - 1 ≤ d then b (m - 1) else 0):
   - Total Betti rank doubles: ∑_{m=0}^{d+1} kunnethDisc b m = 2 * ∑_{i=0}^d b i;
   - Euler characteristic vanishes: ∑_{m=0}^{d+1} (-1)^m * kunnethDisc b m = 0!
   - For A = k (b = ![1]), kunnethDisc b = ![1, 1] (matching H^0 = Z/l, H^1 = Z/l!).

Not formalized: etale cohomology of non-finite-type schemes Spec(A((z))) or
Gabber's / Fujiwara's affine analogue of proper base change.

Conventions: Explicit universe u; formal Laurent series via HahnSeries ℤ k;
Künneth sums over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_285112

universe u

/-- Formal residue functional res(f) = coeff (-1) f on formal Laurent series k((z)). -/
def formalRes (k : Type u) [CommRing k] : HahnSeries ℤ k →ₗ[k] k where
  toFun f := f.coeff (-1)
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' _ _ := HahnSeries.coeff_smul

/-- Coefficient of the formal derivative (df/dz)_n = (n + 1) * f_{n + 1}. -/
def formalDerivCoeff {k : Type u} [CommRing k] (f : HahnSeries ℤ k) (n : ℤ) : k :=
  ((n + 1 : ℤ) : k) * f.coeff (n + 1)

/-- Künneth Betti rank of H^*(Spec(A)) ⊗ (1, 1) in degree m. -/
def kunnethDisc {d : ℕ} (b : Fin (d + 1) → ℤ) (m : ℕ) : ℤ :=
  (if hm : m ≤ d then b ⟨m, by omega⟩ else 0) +
  (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0)

theorem main : (∀ (k : Type u) [Field k], (HahnSeries.single (1 : ℤ) (1 : k)) * (HahnSeries.single (-1 : ℤ) (1 : k)) = 1 ∧ (∀ n : ℤ, formalRes k (HahnSeries.single n (1 : k)) = if n = -1 then 1 else 0) ∧ (∀ f : HahnSeries ℤ k, formalDerivCoeff f (-1) = 0)) ∧ (∀ (d : ℕ) (b : Fin (d + 1) → ℤ), (∑ m ∈ Finset.range (d + 2), kunnethDisc b m = 2 * ∑ i : Fin (d + 1), b i) ∧ (∑ m ∈ Finset.range (d + 2), (-1 : ℤ) ^ m * kunnethDisc b m = 0)) ∧ (let b0 : Fin 1 → ℤ := ![1]; kunnethDisc b0 0 = 1 ∧ kunnethDisc b0 1 = 1 ∧ kunnethDisc b0 2 = 0) := by sorry

end OMA.S_mo_285112
