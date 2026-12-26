import Mathlib

/-!
# Injectivity of Localization and `𝔪`-Adic Completion (`R ↪ R_𝔭 ↪ R̂_𝔭`)

Source: https://mathoverflow.net/questions/90837 (question body and comments
explaining that for an integral domain `R` with prime ideal `𝔭`, both the
localization `R → R_𝔭` and the `𝔪`-adic completion `R_𝔭 → R̂_𝔭` are injective).

This statement formalizes:
1. For any integral domain `R` and any prime ideal `𝔭 : Ideal R` (`𝔭.IsPrime`),
   the localization map `algebraMap R (Localization.AtPrime 𝔭)` is injective.
2. For any Noetherian local commutative ring `S` (`IsNoetherianRing S`,
   `IsLocalRing S`), Krull's intersection theorem implies that `S` is
   `𝔪`-adically Hausdorff (`IsHausdorff (IsLocalRing.maximalIdeal S) S`), hence
   the completion map `AdicCompletion.of (IsLocalRing.maximalIdeal S) S` is
   injective.
3. Consequently, for any Noetherian integral domain `R` and prime ideal `𝔭`,
   the composite `R → R_𝔭 → R̂_𝔭` is injective.

What is not formalized: Batyrev's `p`-adic integration on birational
Calabi–Yau varieties or whether `Frac(R̂_𝔭)` is algebraic over `ℚ_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_90837

theorem main : (∀ (R : Type) [CommRing R] [IsDomain R] (p : Ideal R) [p.IsPrime], Function.Injective (algebraMap R (Localization.AtPrime p))) ∧ (∀ (S : Type) [CommRing S] [IsNoetherianRing S] [IsLocalRing S], IsHausdorff (IsLocalRing.maximalIdeal S) S ∧ Function.Injective (AdicCompletion.of (IsLocalRing.maximalIdeal S) S)) ∧ (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime], Function.Injective ((AdicCompletion.of (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)).toAddMonoidHom.comp (algebraMap R (Localization.AtPrime p)).toAddMonoidHom)) := by sorry

end OMA.S_mo_90837
