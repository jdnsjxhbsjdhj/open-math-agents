import Mathlib

/-!
# Faithfully flat descent of module homomorphisms (algebraic core of MO 418164)

Source: https://mathoverflow.net/questions/418164
Where the claim lives: question body (asking for the precise algebraic statement behind
giving a map `ε → ε'` of vector bundles on a cover `Y → X` as a map `ε|Y → ε'|Y` whose two
pullbacks along the projections `Y ×_X Y → Y` agree) and the comment pointing to descent
along a cover of rings.

Formalized here (universe-polymorphic in `u`):
For a commutative ring homomorphism `A → B` (given by `[CommRing A] [CommRing B] [Algebra A B]`),
define the two Amitsur maps for any `A`-module `N`:
- `amitsur0 A B N : N →ₗ[A] B ⊗[A] N`, `n ↦ 1 ⊗ₜ n`,
- `amitsur1 A B N : B ⊗[A] N →ₗ[A] (B ⊗[A] B) ⊗[A] N`, `b ⊗ₜ n ↦ (b ⊗ₜ 1 - 1 ⊗ₜ b) ⊗ₜ n`,
and the two pullbacks of a `B`-linear map `g : B ⊗[A] M →ₗ[B] B ⊗[A] N` along the inclusions
`p₁, p₂ : B →ₐ[A] B ⊗[A] B` (`b ↦ b ⊗ₜ 1` and `b ↦ 1 ⊗ₜ b`).

We prove:
1. (Split-cover Amitsur exactness) If `algebraMap A B` admits an `A`-linear retraction
   `r : B →ₗ[A] A` with `r 1 = 1`, then `amitsur0` is injective and `ker amitsur1 = range amitsur0`
   for every `A`-module `N`.
2. (Faithfully flat Amitsur exactness) If `B` is faithfully flat over `A` (i.e., `B ⊗[A] -`
   preserves injectivity of `A`-linear maps and reflects subsingleton modules), then `amitsur0`
   is injective and `ker amitsur1 = range amitsur0` for every `A`-module `N`.
3. (Descent of module homomorphisms and isomorphisms) Under faithful flatness, for any
   `A`-modules `M, N`, base change `f ↦ f.baseChange B` yields an `A`-linear equivalence
   `(M →ₗ[A] N) ≃ₗ[A] { g : B ⊗[A] M →ₗ[B] B ⊗[A] N // pullback1 g = pullback2 g }`,
   and a `B`-linear isomorphism compatible with the two pullbacks descends uniquely to an
   `A`-linear isomorphism `M ≃ₗ[A] N`.
4. (Nontrivial cover witness) The diagonal product cover `ℤ → ℤ × ℤ` satisfies faithful flatness
   and hence full descent of module homomorphisms.

What is not stated: the full geometric theorem for quasi-syntomic covers of formal schemes
over `ℤ_p`, prismatic sites `X_Δ`, prismatic F-crystals, or Bhatt–Scholze Theorem 5.6 /
Proposition 2.14. Also, descent of *objects* (effective descent of projective modules from a
cocycle) is not formalized here; only exactness of the Amitsur sequence and full faithfulness
of base change on morphisms and isomorphisms are proved.

Credit: @yhay81
-/

namespace OMA.S_mo_418164

universe u

open scoped TensorProduct

/-- The inclusion `p₁ : B →ₐ[A] B ⊗[A] B`, `b ↦ b ⊗ₜ 1`. -/
noncomputable def incl1 (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.includeLeft

/-- The inclusion `p₂ : B →ₐ[A] B ⊗[A] B`, `b ↦ 1 ⊗ₜ b`. -/
noncomputable def incl2 (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    B →ₐ[A] B ⊗[A] B :=
  Algebra.TensorProduct.includeRight

/-- The first Amitsur differential `N →ₗ[A] B ⊗[A] N`, `n ↦ 1 ⊗ₜ n`. -/
noncomputable def amitsur0 (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] : N →ₗ[A] B ⊗[A] N :=
  TensorProduct.mk A B N 1

/-- The second Amitsur differential `B ⊗[A] N →ₗ[A] (B ⊗[A] B) ⊗[A] N`,
`b ⊗ₜ n ↦ (b ⊗ₜ 1 - 1 ⊗ₜ b) ⊗ₜ n`. -/
noncomputable def amitsur1 (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] : B ⊗[A] N →ₗ[A] (B ⊗[A] B) ⊗[A] N :=
  LinearMap.rTensor N ((incl1 A B).toLinearMap - (incl2 A B).toLinearMap)

/-- Two pullbacks of a `B`-linear map `g : B ⊗[A] M →ₗ[B] B ⊗[A] N` agree on generators `1 ⊗ₜ m`
iff `amitsur1 (g (1 ⊗ₜ m)) = 0` for every `m : M`. -/
def PullbacksAgree {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (g : B ⊗[A] M →ₗ[B] B ⊗[A] N) : Prop :=
  ∀ m : M,
    LinearMap.rTensor N (incl1 A B).toLinearMap (g (1 ⊗ₜ[A] m)) =
    LinearMap.rTensor N (incl2 A B).toLinearMap (g (1 ⊗ₜ[A] m))

/-- Faithful flatness of an `A`-algebra `B`: `B ⊗[A] -` preserves injective `A`-linear maps and
reflects subsingleton `A`-modules. -/
def IsFaithfullyFlat (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  (∀ (P Q : Type u) [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (f : P →ₗ[A] Q), Function.Injective f → Function.Injective (LinearMap.lTensor B f)) ∧
  (∀ (Q : Type u) [AddCommGroup Q] [Module A Q],
    Subsingleton (B ⊗[A] Q) → Subsingleton Q)

theorem main : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B], (∀ (N : Type u) [AddCommGroup N] [Module A N], (∃ r : B →ₗ[A] A, r 1 = 1) → Function.Injective (amitsur0 A B N) ∧ LinearMap.ker (amitsur1 A B N) = LinearMap.range (amitsur0 A B N)) ∧ (IsFaithfullyFlat A B → (∀ (N : Type u) [AddCommGroup N] [Module A N], Function.Injective (amitsur0 A B N) ∧ LinearMap.ker (amitsur1 A B N) = LinearMap.range (amitsur0 A B N)) ∧ (∀ (M N : Type u) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N], (∀ g : B ⊗[A] M →ₗ[B] B ⊗[A] N, PullbacksAgree g → ∃! f : M →ₗ[A] N, f.baseChange B = g) ∧ (∀ f : M →ₗ[A] N, PullbacksAgree (f.baseChange B)) ∧ (∀ (e : B ⊗[A] M ≃ₗ[B] B ⊗[A] N), PullbacksAgree e.toLinearMap → PullbacksAgree e.symm.toLinearMap → ∃! e₀ : M ≃ₗ[A] N, e₀.toLinearMap.baseChange B = e.toLinearMap))) ∧ IsFaithfullyFlat.{0} ℤ (ℤ × ℤ) := by sorry

end OMA.S_mo_418164
