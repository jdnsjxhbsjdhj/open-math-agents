import Mathlib

/-!
# Field-Automorphism Invariance of Smoothness and Conjugate Real Points over `ℚ(√2)`

Source: https://mathoverflow.net/questions/256632 (question body asking about
topological invariants of complex projective varieties defined over `ℚ`).

1. For any commutative ring `R`, ring automorphism `σ : R ≃+* R`, and
   polynomial `f : MvPolynomial ι R`, `MvPolynomial.map σ.toRingHom` commutes
   with every partial derivative `pderiv j` and preserves evaluation under
   `σ`-conjugated points `x ↦ σ ∘ x`; consequently `σ` bijectively maps the
   Jacobian singular locus of `f` to that of `map σ f` (in particular
   preserving smoothness!).
2. Every field automorphism `σ : K ≃+* K` fixes rational polynomials
   `f ∈ MvPolynomial ι ℚ` pointwise (`map σ (map (algebraMap ℚ K) f) = map (algebraMap ℚ K) f`).
3. Galois-conjugate contrast over `ℚ(√2)`: for `s : ℝ` with `s² = 2` and
   `s > 0`, the conic `x² + y² = 1 - s` has NO real points, whereas its
   conjugate `x² + y² = 1 + s` has infinitely many (in particular `x = √(1 + s), y = 0`).

What is not formalized: Serre's example of Galois-conjugate complex projective
varieties with non-isomorphic fundamental groups.

Credit: @yhay81
-/

namespace OMA.S_mo_256632

theorem main : (∀ (R : Type) [CommRing R] (ι : Type) (σ : R ≃+* R) (f : MvPolynomial ι R) (j : ι) (x : ι → R), MvPolynomial.pderiv j (MvPolynomial.map σ.toRingHom f) = MvPolynomial.map σ.toRingHom (MvPolynomial.pderiv j f) ∧ (MvPolynomial.eval (fun i ↦ σ (x i)) (MvPolynomial.map σ.toRingHom f) = 0 ↔ MvPolynomial.eval x f = 0) ∧ ((∀ i : ι, MvPolynomial.eval (fun k ↦ σ (x k)) (MvPolynomial.pderiv i (MvPolynomial.map σ.toRingHom f)) = 0) ↔ (∀ i : ι, MvPolynomial.eval x (MvPolynomial.pderiv i f) = 0))) ∧ (∀ (K : Type) [Field K] [CharZero K] (ι : Type) (σ : K ≃+* K) (f : MvPolynomial ι ℚ), MvPolynomial.map σ.toRingHom (MvPolynomial.map (algebraMap ℚ K) f) = MvPolynomial.map (algebraMap ℚ K) f) ∧ (∀ s : ℝ, s ^ 2 = 2 → 0 < s → (¬ ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 - s) ∧ (∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 + s)) := by sorry

end OMA.S_mo_256632
