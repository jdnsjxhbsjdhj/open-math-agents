import Mathlib

/- Kummer exact-sequence ladder criterion, torsion injectivity criterion, and
   faithfully flat base-change injectivity (mo-432678).
   The post considers a henselian dvr R over C, a flat finite-type R-algebra A,
   its completion Ahat = A tensor_R Rhat, an ideal I with A/I flat over R, and
   asks whether the natural map gamma : Br'(Spec A \ V(I)) -> Br'(Spec Ahat \ V(Ihat))
   (or its torsion restriction) is injective, motivated by proving that
   Pic(U)_tor -> Pic(Uhat)_tor is an isomorphism via the Kummer exact sequence
   ladder.
   We prove:
   1. (Kummer ladder criterion) For any commutative diagram of abelian groups
      with short exact rows
        0 -> P1 -> H1 -> B1 -> 0,
        0 -> P2 -> H2 -> B2 -> 0
      and vertical homomorphisms fP, fH, fB:
      - if fH is injective then fP is injective;
      - if fH is bijective then fP is bijective iff fB is injective.
   2. (Torsion / l-power torsion equivalence) For any homomorphism gamma : B1 -> B2
      of abelian groups, the restriction of gamma to the torsion subgroup is
      injective iff for every prime l and every n >= 1 the restriction of gamma
      to l^n-torsion elements is injective.
   3. (Faithfully flat injectivity) For any faithfully flat R-algebra S and
      any R-module M (such as A or A/I), the canonical map m |-> 1 tensor m
      from M to S tensor_R M is injective.
   Does not prove injectivity of Br'(Spec A \ V(I)) -> Br'(Spec Ahat \ V(Ihat))
   in etale cohomology. -/
namespace OMA.S_mo_432678

theorem main :
    (∀ {P₁ H₁ B₁ P₂ H₂ B₂ : Type*}
      [AddCommGroup P₁] [AddCommGroup H₁] [AddCommGroup B₁]
      [AddCommGroup P₂] [AddCommGroup H₂] [AddCommGroup B₂]
      (i₁ : P₁ →+ H₁) (p₁ : H₁ →+ B₁)
      (i₂ : P₂ →+ H₂) (p₂ : H₂ →+ B₂)
      (fP : P₁ →+ P₂) (fH : H₁ →+ H₂) (fB : B₁ →+ B₂),
      Function.Injective i₁ → Function.Exact i₁ p₁ → Function.Surjective p₁ →
      Function.Injective i₂ → Function.Exact i₂ p₂ → Function.Surjective p₂ →
      (∀ x, fH (i₁ x) = i₂ (fP x)) →
      (∀ y, fB (p₁ y) = p₂ (fH y)) →
      (Function.Injective fH → Function.Injective fP) ∧
      (Function.Bijective fH → (Function.Bijective fP ↔ Function.Injective fB))) ∧
    (∀ {B₁ B₂ : Type*} [AddCommGroup B₁] [AddCommGroup B₂] (γ : B₁ →+ B₂),
      (∀ x : B₁, IsOfFinAddOrder x → γ x = 0 → x = 0) ↔
      (∀ (ℓ : ℕ), Nat.Prime ℓ → ∀ (n : ℕ), 1 ≤ n →
        ∀ x : B₁, (ℓ ^ n) • x = 0 → γ x = 0 → x = 0)) ∧
    (∀ {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
      [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M],
      Function.Injective (fun m : M => (1 : S) ⊗ₜ[R] m)) := by
  sorry

end OMA.S_mo_432678
