import Mathlib

/-!
Source: https://mathoverflow.net/questions/238499
Credit: @Kay0k1

Exact algebraic splitting of the blow-up sequence in K_0 and the projective
bundle fiber decomposition K_0(P^{r-1}) = Z[h]/(h^r):
1. Blow-up splitting theorem: given additive groups K_Z, K_X, K_E, K_Xt, K_E'
   fitting into the blow-up Mayer-Vietoris exact sequence
     0 -> K_Z -> K_X + K_E -> K_Xt -> 0
   with alpha(z) = (j_* z, -q* z) and beta(x, e) = p* x + i_* e, together with
   a projective bundle splitting K_E = K_Z + K_E' compatible with q* and q_*,
   the exact sequence splits explicitly giving an additive equivalence
   K_Xt ≃+ K_X × K_E'.
2. Projective bundle fiber ring K_0(P^{r-1}) modeled as truncated polynomials
   Fin r -> Z with h = 1 - [O(-1)]: for every r >= 1, the augmentation
   (virtual rank) map is a surjective ring homomorphism onto Z whose kernel
   is canonically isomorphic as a Z-module to Fin (r - 1) -> Z, giving the
   exact direct sum splitting K_0(P^{r-1}) ≃+ Z × (Fin (r - 1) -> Z).
-/

namespace OMA.S_mo_238499

def truncMul (r : ℕ) (f g : Fin r → ℤ) : Fin r → ℤ :=
  fun k => ∑ i : Fin r, ∑ j : Fin r, if i.val + j.val = k.val then f i * g j else 0

def aug (r : ℕ) (hr : 0 < r) (f : Fin r → ℤ) : ℤ :=
  f ⟨0, hr⟩

theorem main :
  (∀ {KZ KX KE KXt KE' : Type*}
    [AddCommGroup KZ] [AddCommGroup KX] [AddCommGroup KE]
    [AddCommGroup KXt] [AddCommGroup KE']
    (pStar : KX →+ KXt) (jLower : KZ →+ KX)
    (qStar : KZ →+ KE) (iLower : KE →+ KXt) (eSplit : KE ≃+ KZ × KE')
    (hq_sec : ∀ z, eSplit (qStar z) = (z, 0))
    (hsurj : ∀ y : KXt, ∃ x e, pStar x + iLower e = y)
    (hexact : ∀ x e, pStar x + iLower e = 0 ↔ ∃ z : KZ, jLower z = x ∧ -qStar z = e),
    Nonempty (KXt ≃+ KX × KE')) ∧
  (∀ (r : ℕ) (hr : 0 < r),
    (∀ f g : Fin r → ℤ, aug r hr (truncMul r f g) = aug r hr f * aug r hr g) ∧
    Nonempty ((Fin r → ℤ) ≃+ ℤ × (Fin (r - 1) → ℤ))) := by
  sorry

end OMA.S_mo_238499
