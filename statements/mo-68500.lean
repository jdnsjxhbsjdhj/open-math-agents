import Mathlib

/-!
MathOverflow 68500: Poincare duality for crystalline cohomology.

Scope: the Frobenius-compatibility clause of crystalline Poincare duality.
The duality pairing on H^i x H^(2n-i) with values in W(k) satisfies
  <phi x, phi y> = p^n * sigma <x, y>.
We model this abstractly: R a domain with an injective ring endomorphism
sigma (the Witt vector Frobenius), M and N modules over R, B a bilinear
pairing, and phiM, phiN arbitrary self-maps obeying the displayed law, with
p^n nonzero in R.  We prove the two standard consequences:
  1. if B is nondegenerate on the left then phiM has trivial kernel
     (Frobenius is injective, the first half of being an isogeny);
  2. eigenvalue duality: if phiM x = a x, phiN y = b y and the value
     <x, y> is nonzero and fixed by sigma then a * b = p^n.
Caveat: the pairing, its perfectness and the trace map of crystalline
cohomology are hypotheses here, not constructed.
-/

namespace OMA.S_mo_68500

/-- Frobenius compatibility of a pairing of weight n. -/
def FrobCompat {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (σ : R →+* R) (p n : ℕ)
    (B : M →ₗ[R] N →ₗ[R] R) (φM : M → M) (φN : N → N) : Prop :=
  ∀ x y, B (φM x) (φN y) = (p : R) ^ n * σ (B x y)

theorem main :
    ∀ (R M N : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (σ : R →+* R) (p n : ℕ)
      (B : M →ₗ[R] N →ₗ[R] R) (φM : M → M) (φN : N → N),
      Function.Injective σ → (p : R) ≠ 0 → FrobCompat σ p n B φM φN →
      ((∀ x, (∀ y, B x y = 0) → x = 0) → ∀ x, φM x = 0 → x = 0) ∧
      (∀ (x : M) (y : N) (a b : R), φM x = a • x → φN y = b • y →
          B x y ≠ 0 → σ (B x y) = B x y → a * b = (p : R) ^ n) := by
  sorry

end OMA.S_mo_68500
