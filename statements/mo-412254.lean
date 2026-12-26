import Mathlib

/-!
# Unique Specialization-Compatible Isomorphism When Cycle-Class Maps Are Injective

Source: https://mathoverflow.net/questions/412254 (question body and comment
[0] explaining that for two smooth projective models `𝒳, 𝒳'` over a DVR with
surjective specialization maps `ρ, ρ'`, injectivity of the cycle-class maps
plus smooth-and-proper base change forces `CH^*(X_0) ≃ CH^*(X_0')` compatibly
with specialization, so any counterexample arises from `ker cl`).

Given commutative rings `A, C₀, C₀', H, H'` (modeling `CH^*(𝒳)`, `CH^*(X_0)`,
`CH^*(X_0')`, and étale cohomology rings), surjective ring homomorphisms
`ρ : A →+* C₀` and `ρ' : A →+* C₀'`, injective cycle-class maps
`cl : C₀ →+* H` and `cl' : C₀' →+* H'`, and a base-change ring isomorphism
`e : H ≃+* H'` satisfying `e (cl (ρ a)) = cl' (ρ' a)` for all `a : A`:
1. `RingHom.ker ρ = RingHom.ker ρ'`.
2. There exists a unique ring isomorphism `φ : C₀ ≃+* C₀'` compatible with
   specialization (`∀ a, φ (ρ a) = ρ' a`) and with the cycle-class maps
   (`∀ x, cl' (φ x) = e (cl x)`).

What is not formalized: Chow rings of models over DVRs, étale cycle-class
maps, or smooth-and-proper base change.

Credit: @yhay81
-/

namespace OMA.S_mo_412254

theorem main : ∀ (A C₀ C₀' H H' : Type) [CommRing A] [CommRing C₀] [CommRing C₀'] [CommRing H] [CommRing H'] (ρ : A →+* C₀) (ρ' : A →+* C₀') (cl : C₀ →+* H) (cl' : C₀' →+* H') (e : H ≃+* H'), Function.Surjective ρ → Function.Surjective ρ' → Function.Injective cl → Function.Injective cl' → (∀ a : A, e (cl (ρ a)) = cl' (ρ' a)) → RingHom.ker ρ = RingHom.ker ρ' ∧ ∃! φ : C₀ ≃+* C₀', (∀ a : A, φ (ρ a) = ρ' a) ∧ (∀ x : C₀, cl' (φ x) = e (cl x)) := by sorry

end OMA.S_mo_412254
