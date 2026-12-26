import Mathlib

/-!
# Irreducibility and normality of a moduli space from connectedness and local rings

Source: https://mathoverflow.net/questions/373086

The post asks how one shows in practice that a moduli space is connected, irreducible, normal or reduced,
and recalls that smoothness is checked by deformation theory and that Deligne and Mumford prove the
irreducibility of the moduli of stable curves. `main` is the commutative algebra behind the standard route:
local information (from deformation theory) plus connectedness gives irreducibility, and normality and
reducedness are local.

For a Noetherian ring R (an affine chart of the moduli space):
1. R is a domain if and only if R is not zero, has no idempotents besides 0 and 1 (that is, Spec R is
   connected) and all local rings at maximal ideals are domains.
2. Under these conditions Spec R is irreducible, and R is integrally closed as soon as all local rings at
   maximal ideals are integrally closed.
3. A ring (Noetherian or not) is reduced if all its local rings at maximal ideals are reduced.
-/

namespace OMA.S_mo_373086

theorem main :
    -- 1. connected and locally integral is the same as integral
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
      IsDomain R ↔ (Nontrivial R ∧ (∀ e : R, e * e = e → e = 0 ∨ e = 1) ∧
        ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m))) ∧
    -- 2. irreducibility and normality
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Nontrivial R],
      (∀ e : R, e * e = e → e = 0 ∨ e = 1) →
      (∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m)) →
      IrreducibleSpace (PrimeSpectrum R) ∧
      ((∀ (m : Ideal R) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m)) →
        IsIntegrallyClosed R)) ∧
    -- 3. reducedness is local
    (∀ (R : Type) [CommRing R],
      (∀ (m : Ideal R) [m.IsMaximal], IsReduced (Localization.AtPrime m)) → IsReduced R) := by
  sorry

end OMA.S_mo_373086
