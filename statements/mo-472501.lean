import Mathlib

/- Algebraic core of the mod-p Riemann-Hilbert correspondence via Artin-Schreier theory and Frobenius modules, plus the l != p obstruction on G_a. For a prime p and a commutative ring R of characteristic p: (1) the Artin-Schreier map wp(x) = x^p - x is an additive group homomorphism (R,+) -> (R,+); (2) when R is an integral domain, ker(wp) is precisely the image of ZMod p (the p fixed points of Frobenius); (3) for any Frobenius-semilinear module (M, phi) over R (phi(r*m) = r^p * phi(m)), the fixed points {m | phi(m) = m} form a ZMod p-submodule of M; and (4) for any prime l != p, multiplication by l on any F_p-algebra R is bijective (so G_a(R)[l] = 0), whereas multiplication by p is identically zero. Caveat: this formalizes the algebraic Frobenius and Artin-Schreier core, without the perfect site, Ext computations, or full equivalence between etale F_p-sheaves and W(R)[F^{+-1}]-modules. -/
namespace OMA.S_mo_472501

theorem main : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p],
    (∀ x y : R, (x + y) ^ p - (x + y) = (x ^ p - x) + (y ^ p - y))
    ∧ (∀ [IsDomain R] (x : R), x ^ p - x = 0 ↔ ∃ a : ZMod p, (a.val : R) = x)
    ∧ (∀ (M : Type) [AddCommGroup M] [Module R M]
        (phi : M →+ M),
        (∀ (r : R) (m : M), phi (r • m) = r ^ p • phi m) →
        ∀ (m₁ m₂ : M) (a : ZMod p),
          phi m₁ = m₁ → phi m₂ = m₂ →
          phi (m₁ + m₂) = m₁ + m₂ ∧ phi ((a.val : R) • m₁) = (a.val : R) • m₁)
    ∧ (∀ (l : ℕ) [Fact l.Prime], l ≠ p →
        Function.Bijective (fun x : R => (l : R) * x) ∧ (∀ x : R, (p : R) * x = 0)) := by
  sorry

end OMA.S_mo_472501
