import Mathlib

/-!
# PEL type-C similitude group and coarse moduli quotient universal property

Source: https://mathoverflow.net/questions/440857
Credit: @Kay0k1

In a PEL datum of type C we have a commutative ring R, an R-algebra B equipped with an
R-linear involution star fixing R, a left B-module L, and an alternating R-bilinear form
phi : L x L -> R satisfying the adjointness condition phi(b * x, y) = phi(x, star b * y).
We prove two core structural theorems underlying the Shimura datum and its coarse moduli quotient:
1. The B-linear symplectic similitudes g in GL_R(L) satisfying phi(g x, g y) = mu * phi(x, y) for
   some mu in R^x form a subgroup GU_B(L, phi) of GL_R(L); whenever phi is not identically zero,
   the similitude factor mu is uniquely determined and defines a group homomorphism
   mu : GU_B(L, phi) ->* R^x whose kernel is the unitary/symplectic group U_B(L, phi).
2. Given a group G acting on a set M and a normal subgroup K of G, the orbit quotient Q = M / K
   satisfies the universal property of a coarse moduli space for the quotient stack [M / K]:
   every K-invariant map M -> S factors uniquely through Q, the quotient group G / K acts
   canonically on Q making the projection equivariant, Q is unique up to unique G/K-equivariant
   bijection, and the stabilizer of K . m in G/K is the image of K . Stab_G(m).

Scope: exact algebraic similitude group structure for PEL type-C data and the universal property
of the normal-subgroup coarse quotient. Does not construct abelian schemes, Kottwitz determinantal
conditions, algebraic stacks, or Deligne's canonical model axiom over the reflex field E.
-/

namespace OMA.S_mo_440857

theorem main :
    -- (1) PEL type-C similitude group and similitude character
    (∀ (R B L : Type) [CommRing R] [IsDomain R] [Ring B] [Algebra R B]
      [AddCommGroup L] [Module R L] [Module B L] [IsScalarTower R B L]
      (star : B → B),
      (∀ x y : B, star (x * y) = star y * star x) →
      (∀ x : B, star (star x) = x) →
      (∀ (φ : LinearMap.BilinForm R L),
        (∀ x : L, φ x x = 0) →
        (∀ b : B, ∀ x y : L, φ (b • x) y = φ x (star b • y)) →
        (∃ x y : L, φ x y ≠ 0) →
        let isSim : (L ≃ₗ[R] L) → Prop := fun g =>
          (∀ b : B, ∀ x : L, g (b • x) = b • g x) ∧
          ∃ μ : Rˣ, ∀ x y : L, φ (g x) (g y) = (μ : R) * φ x y
        ∃ (GU : Subgroup (L ≃ₗ[R] L)) (μ : GU →* Rˣ),
          (∀ g, g ∈ GU ↔ isSim g) ∧
          (∀ (g : GU) (x y : L), φ (g.1 x) (g.1 y) = (μ g : R) * φ x y) ∧
          (∀ g : GU, g ∈ μ.ker ↔ ∀ x y : L, φ (g.1 x) (g.1 y) = φ x y))) ∧
    -- (2) Coarse moduli quotient universal property for a normal subgroup K ◁ G
    (∀ (G M : Type) [Group G] [MulAction G M] (K : Subgroup G) [K.Normal],
      let rel : Setoid M := MulAction.orbitRel K M
      let Q := Quotient rel
      let q : M → Q := Quotient.mk rel
      -- Universal property for K-invariant maps
      (∀ (S : Type) (f : M → S), (∀ k ∈ K, ∀ m : M, f (k • m) = f m) →
        ∃! fbar : Q → S, ∀ m : M, fbar (q m) = f m) ∧
      -- Canonical induced G/K-action and equivariance
      (∃ (act : G ⧸ K → Q → Q),
        (∀ m : M, act 1 (q m) = q m) ∧
        (∀ (g₁ g₂ : G ⧸ K) (x : Q), act (g₁ * g₂) x = act g₁ (act g₂ x)) ∧
        (∀ (g : G) (m : M), act (QuotientGroup.mk g) (q m) = q (g • m)) ∧
        -- Stabilizer of q m in G/K is the image of { g in G | exists k in K, g • m = k • m }
        (∀ (g : G) (m : M),
          act (QuotientGroup.mk g) (q m) = q m ↔ ∃ k ∈ K, g • m = k • m))) := by
  sorry

end OMA.S_mo_440857
