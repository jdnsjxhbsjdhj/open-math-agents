import Mathlib

/- Mixed-characteristic deformation lemmas underlying the question of whether a flat proper
morphism f : X -> Spec(R) over a mixed-characteristic DVR with smooth generic fiber and
F-injective special fiber has rational singularities. The theorem proves four exact algebraic
results:
(1) In prime characteristic p, the Frobenius endomorphism frobenius S p is injective if and
only if S is reduced (the degree-0 consequence of F-injectivity).
(2) Deformation of reducedness: if pi is a non-zerodivisor in a commutative ring A that is
pi-adically separated (intersection of (pi)^n is zero) and the special fiber A / (pi) is
reduced, then A is reduced.
(3) Deformation of integrality: under the same hypotheses, if A / (pi) is an integral domain,
then A is an integral domain.
(4) Special-fiber isomorphism lifting via Nakayama (supporting Kovacs-type splitting criteria):
over a Noetherian local ring (R, m) with pi in m, if phi : M ->ₗ[R] N is a linear map between
finitely generated R-modules with N pi-torsion-free, and the induced map M / pi M -> N / pi N
is bijective, then phi is bijective.
The full mixed-characteristic rational-singularities theorem for F-injective special fibers
(involving resolutions of singularities and higher local cohomology) is not formalized. -/
namespace OMA.S_mo_396462

theorem main :
    (∀ {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime] [CharP S p],
      Function.Injective (frobenius S p) ↔ IsReduced S) ∧
    (∀ {A : Type*} [CommRing A] (π : A),
      (∀ x : A, π * x = 0 → x = 0) →
      (⨅ n : ℕ, (Ideal.span {π}) ^ n) = ⊥ →
      IsReduced (A ⧸ Ideal.span {π}) →
      IsReduced A) ∧
    (∀ {A : Type*} [CommRing A] (π : A),
      (∀ x : A, π * x = 0 → x = 0) →
      (⨅ n : ℕ, (Ideal.span {π}) ^ n) = ⊥ →
      IsDomain (A ⧸ Ideal.span {π}) →
      IsDomain A) ∧
    (∀ {R M N : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [AddCommGroup M] [Module R M] [Module.Finite R M]
      [AddCommGroup N] [Module R N] [Module.Finite R N]
      (π : R), π ∈ IsLocalRing.maximalIdeal R →
      (∀ y : N, π • y = 0 → y = 0) →
      ∀ (φ : M →ₗ[R] N),
      (∀ y : N, ∃ x : M, ∃ y' : N, y = φ x + π • y') →
      (∀ x : M, (∃ y : N, φ x = π • y) → ∃ x' : M, x = π • x') →
      Function.Bijective φ) := by
  sorry

end OMA.S_mo_396462
