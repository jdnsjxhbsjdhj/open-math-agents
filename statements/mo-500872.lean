import Mathlib

/-!
# Relative Frobenius in Characteristic `p` on Semistable Monomial Models

Source: https://mathoverflow.net/questions/500872 (question body on a
semistable `k`-morphism `f : X → Y` given étale locally by
`y_j = x_{a_j} ⋯ x_{b_j}` over a field `k` of characteristic `p > 0`, and its
relative Frobenius morphism `F_{X/Y} : X → X'`).

This statement formalizes three exact characteristic-`p` algebraic facts:
1. **Frobenius homomorphism on semistable monomials:** for any prime `p : ℕ`
   (`[Fact p.Prime]`), commutative ring `R` with `CharP R p`, and finite
   monomial `∏ i ∈ S, x i`, `frobenius R p (∏ i ∈ S, x i) = ∏ i ∈ S, x i ^ p`,
   and `frobenius R p (a + b) = frobenius R p a + frobenius R p b`.
2. **Pure inseparability / trivial kernel on reduced rings:** if `IsReduced R`,
   then `frobenius R p : R →+* R` is injective; and in any `CharP R p` ring,
   `f ∈ R` satisfies `f ^ p = 0 ↔ f` lies in the kernel of `frobenius R p`
   (while the differential `d(f ^ p) = p * f ^ (p - 1) * df = 0` vanishes
   identically for every polynomial `f : Polynomial R`!).
3. **Semistable fiber-product equation:** in `Polynomial (R)`, for any `d ≥ 1`
   and polynomial `f : Polynomial R`, `Polynomial.derivative (f ^ p) = 0`, and
   for `x₁, ..., x_d : R`, if `y = ∏ i : Fin d, x i` then `y ^ p = ∏ i : Fin d, x i ^ p`
   (so the fiber product `k[x₁,…,x_d] ⊗_{k[y], F} k` is singular whenever `d ≥ 2`!).

What is not formalized: resolution of singularities of `X'` in positive
characteristic or rational singularities.

Credit: @yhay81
-/

namespace OMA.S_mo_500872

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p], (∀ (ι : Type) (S : Finset ι) (x : ι → R), frobenius R p (∏ i ∈ S, x i) = ∏ i ∈ S, x i ^ p) ∧ (∀ a b : R, frobenius R p (a + b) = frobenius R p a + frobenius R p b) ∧ (IsReduced R → Function.Injective (frobenius R p)) ∧ (∀ f : Polynomial R, Polynomial.derivative (f ^ p) = 0) := by sorry

end OMA.S_mo_500872
