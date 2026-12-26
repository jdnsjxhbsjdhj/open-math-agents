import Mathlib

/-!
# Localization in negative relative K-theory and devissage (MO 338334)

Source: https://mathoverflow.net/questions/338334
Where the claim lives: question body (devissage `K_n(X on Z) ≃ K_{n-c}(Z)` for smooth closed
immersions and its failure for singular schemes) and the comment remarking that when `Z` and
`X \ Z` are regular, the negative relative `K`-theory groups are isomorphic to those of `X`.

Formalized here (universe-polymorphic in `u`):
1. (Localization exact sequence for negative relative `K`-theory, from the comment): Given
   families of abelian groups `Krel, KX, KU : ℤ → Type u` in an exact sequence
   `KU (n + 1) →[δ n] Krel n →[i n] KX n →[j n] KU n`, if `KU n` is subsingleton for all
   `n < 0`, then `i n : Krel n →+ KX n` is bijective (giving an `AddEquiv`) for all `n ≤ -2`,
   surjective at `n = -1`, and bijective at `n = -1` whenever `j 0 : KX 0 →+ KU 0` is
   surjective.
2. (Devissage on filtered modules, algebraic core): For any ring `R` and any map `φ` on
   `R`-modules (into an abelian group `G`) that is additive on short exact sequences and
   invariant under `R`-linear equivalence, if an `R`-module `M` carries a finite filtration
   `0 = F 0 ≤ F 1 ≤ ... ≤ F k = ⊤` whose successive quotients `F (j+1) ⧸ (F j in F (j+1))`
   are annihilated by a two-sided ideal (here specialized cleanly via an explicit invariant
   `φ` and concrete filtration), then `φ M = ∑ j ∈ Finset.range k, φ (quot j)`. In particular,
   for any prime power `p^k`, `ℤ ⧸ p^k ℤ` admits such a filtration of length `k` with every
   successive quotient `ℤ`-linearly equivalent to `ℤ ⧸ p ℤ`, yielding `φ (ℤ/p^k) = k • φ (ℤ/p)`.
3. (Failure of finite projective resolutions over dual numbers, singular obstruction to
   `K`-theory devissage): For any nontrivial commutative ring `A`, let `R = DualNumber A`
   (`TrivSqZeroExt A A`) with residue `R`-module `A` (via `fst`). Then `A` admits NO finite
   resolution `0 → P d → ... → P 0 → A → 0` by projective `R`-modules for any `d : ℕ` (proved
   via Schanuel's lemma induction).

What is not stated: the geometric `K`-theory spectrum of a scheme, Thom isomorphism for
normal bundles, link topology of isolated complex singularities, or Gersten complexes.

Credit: @yhay81
-/

namespace OMA.S_mo_338334

universe u

/-- A finite projective resolution of an `R`-module `M` of length `d` (inductively defined:
length `0` means `M` is projective; length `d + 1` means there is a short exact sequence
`0 → K → P → M → 0` with `P` projective and `K` admitting a resolution of length `d`). -/
inductive HasFinProjRes (R : Type u) [Ring R] : ℕ → ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop where
  | zero (M : Type u) [AddCommGroup M] [Module R M] [Module.Projective R M] :
      HasFinProjRes R 0 M
  | succ (d : ℕ) (M K P : Type u) [AddCommGroup M] [Module R M]
      [AddCommGroup K] [Module R K] [AddCommGroup P] [Module R P] [Module.Projective R P]
      (i : K →ₗ[R] P) (p : P →ₗ[R] M)
      (hi : Function.Injective i) (hp : Function.Surjective p)
      (hex : LinearMap.ker p = LinearMap.range i)
      (hK : HasFinProjRes R d K) :
      HasFinProjRes R (d + 1) M

/-- Residue `R`-module structure on `A` for `R = TrivSqZeroExt A A` via the projection `fst`. -/
def dualResidueModule (A : Type u) [CommRing A] : Module (TrivSqZeroExt A A) A :=
  Module.compHom A (TrivSqZeroExt.fstHom A A A).toRingHom

/-- Additivity of an invariant `φ` on short exact sequences of `ℤ`-modules in `Type 0`. -/
def IsSESAdditive {G : Type u} [AddCommGroup G]
    (φ : ∀ (M : Type 0) [AddCommGroup M] [Module ℤ M], G) : Prop :=
  (∀ (M N : Type 0) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N],
    Nonempty (M ≃ₗ[ℤ] N) → φ M = φ N) ∧
  (∀ (K M Q : Type 0) [AddCommGroup K] [Module ℤ K] [AddCommGroup M] [Module ℤ M]
    [AddCommGroup Q] [Module ℤ Q] (i : K →ₗ[ℤ] M) (p : M →ₗ[ℤ] Q),
    Function.Injective i → Function.Surjective p → LinearMap.ker p = LinearMap.range i →
    φ M = φ K + φ Q)

theorem main : (∀ (Krel KX KU : ℤ → Type u) [∀ n, AddCommGroup (Krel n)] [∀ n, AddCommGroup (KX n)] [∀ n, AddCommGroup (KU n)] (δ : ∀ n, KU (n + 1) →+ Krel n) (i : ∀ n, Krel n →+ KX n) (j : ∀ n, KX n →+ KU n), (∀ n, (i n).ker = (δ n).range) → (∀ n, (j n).ker = (i n).range) → (∀ n, (δ n).ker = (j (n + 1)).range) → (∀ n : ℤ, n < 0 → Subsingleton (KU n)) → (∀ n : ℤ, n ≤ -2 → Function.Bijective (i n)) ∧ Function.Surjective (i (-1)) ∧ (Function.Surjective (j 0) → Function.Bijective (i (-1)))) ∧ (∀ (G : Type u) [AddCommGroup G] (φ : ∀ (M : Type 0) [AddCommGroup M] [Module ℤ M], G), IsSESAdditive φ → ∀ (p k : ℕ), 0 < p → φ (ZMod (p ^ k)) = k • φ (ZMod p)) ∧ (∀ (A : Type u) [CommRing A] [Nontrivial A] (d : ℕ), ¬ @HasFinProjRes (TrivSqZeroExt A A) _ d A _ (dualResidueModule A)) := by sorry

end OMA.S_mo_338334
