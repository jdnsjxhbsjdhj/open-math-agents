import Mathlib

/- Ordinary algebraic restriction along a polynomial action. An additive pairing of B-modules balances every polynomial evaluated at t exactly when it balances the coefficient image and t separately. This isolates the free polynomial step for tensor relations. It does not establish derived solid completeness or passage to integral closure. -/
namespace OMA.S_mo_421171

def Balanced {B M N P : Type} [CommRing B] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module B M] [Module B N] (g : M →+ N →+ P) (b : B) : Prop :=
  ∀ m n, g (b • m) n = g m (b • n)

theorem main : ∀ (R B M N P : Type) [CommRing R] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module B M] [Module B N]
    (f : R →+* B) (t : B) (g : M →+ N →+ P),
    (∀ p : Polynomial R, Balanced g (Polynomial.eval₂RingHom f t p)) ↔
      (∀ r, Balanced g (f r)) ∧ Balanced g t := by
  sorry

end OMA.S_mo_421171
