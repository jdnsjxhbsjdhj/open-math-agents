/-
Strata of snc divisors and compatibility conditions for local toroidalization

Source: https://mathoverflow.net/questions/354144
Let f : X -> Y be a surjective morphism of smooth projective varieties, D an
snc divisor on X, and U_Y subset Y an open subset over which (X, D) is log
smooth (f restricted to every stratum is smooth over U_Y), with U = f^{-1}(U_Y).
The question asks for modifications pi : X' -> X, phi : Y' -> Y, and
f' : (U' subset X') -> (U_{Y'} subset Y') such that (1) f' is toroidal,
(2) pi^{-1}(D) subset X' \ U', and (3) phi : U_{Y'} -> U_Y and
pi : f'^{-1}(U_{Y'}) -> U are isomorphisms.

We formalize the exact combinatorial, set-theoretic, and toric-monoid core:
1. Strata of a divisor D = union_{i : Fin m} D_i indexed by I : Finset (Fin m),
   S_I = inter_{i in I} D_i (with S_empty = univ):
   - inclusion reversal: I subseteq J -> S_J subseteq S_I;
   - intersection closure: S_I inter S_J = S_{I union J};
   - preimage functoriality: pi^{-1}(S_I) = inter_{i in I} pi^{-1}(D_i);
   - union decomposition: (bigcup i, D_i) = bigcup_{I nonempty} S_I.
2. Compatibility of conditions (2) and (3) with phi . f' = f . pi:
   - condition (2) is equivalent to Disjoint U' (pi^{-1}(D)), and implies
     Disjoint U' (pi^{-1}(S_I)) for every nonempty index set I;
   - if phi maps U_{Y'} onto U_Y and pi maps f'^{-1}(U_{Y'}) onto U = f^{-1}(U_Y),
     then f'(f'^{-1}(U_{Y'})) = U_{Y'} whenever f' is surjective;
   - moreover, if f'^{-1}(U_{Y'}) subseteq U' and pi^{-1}(D) subseteq X' \ U'
     with pi(f'^{-1}(U_{Y'})) = U, then necessarily Disjoint U D (highlighting
     that condition (2) together with f'^{-1}(U_{Y'}) subseteq U' forces D to be
     disjoint from U = f^{-1}(U_Y)).
3. Local toric-monoid pullback models: any b x a matrix M over Nat induces an
   additive monoid homomorphism (Fin a -> Nat) ->+ (Fin b -> Nat) by
   matrix-vector multiplication M.mulVec, and composition of such monomial
   morphisms corresponds to matrix multiplication (M2 * M1).mulVec.

Not formalized: weak toroidalization / semistable reduction existence
theorems for general morphisms of smooth projective varieties.

Conventions: Ambient spaces X, X', Y, Y' are Types in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_354144

/-- Closed stratum S_I = ⋂ i ∈ I, D i associated to a finite family of components. -/
def stratum {X : Type u} {m : ℕ} (D : Fin m → Set X) (I : Finset (Fin m)) : Set X :=
  ⋂ i ∈ I, D i

/-- Monoid homomorphism induced by a nonnegative integer exponent matrix. -/
def monoidMap {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℕ) :
    (Fin a → ℕ) →+ (Fin b → ℕ) where
  toFun v := M.mulVec v
  map_zero' := Matrix.mulVec_zero M
  map_add' u v := Matrix.mulVec_add M u v

theorem main : (∀ (X X' : Type u) (m : ℕ) (D : Fin m → Set X) (pi : X' → X), (∀ I J : Finset (Fin m), I ⊆ J → stratum D J ⊆ stratum D I) ∧ (∀ I J : Finset (Fin m), stratum D I ∩ stratum D J = stratum D (I ∪ J)) ∧ (∀ I : Finset (Fin m), pi ⁻¹' stratum D I = stratum (fun i => pi ⁻¹' D i) I) ∧ ((⋃ i : Fin m, D i) = ⋃ I ∈ (Finset.univ.filter fun I : Finset (Fin m) => I.Nonempty), stratum D I)) ∧ (∀ (X X' Y Y' : Type u) (f : X → Y) (f' : X' → Y') (pi : X' → X) (phi : Y' → Y) (D U' : Set X') (D0 : Set X) (UY : Set Y) (UY' : Set Y'), D = pi ⁻¹' D0 → phi ∘ f' = f ∘ pi → ((D ⊆ U'ᶜ ↔ Disjoint U' D) ∧ (∀ (m : ℕ) (Dc : Fin m → Set X), D0 = (⋃ i, Dc i) → D ⊆ U'ᶜ → ∀ I : Finset (Fin m), I.Nonempty → Disjoint U' (pi ⁻¹' stratum Dc I)) ∧ (Function.Surjective f' → f' '' (f' ⁻¹' UY') = UY') ∧ (f' ⁻¹' UY' ⊆ U' → D ⊆ U'ᶜ → pi '' (f' ⁻¹' UY') = f ⁻¹' UY → Disjoint (f ⁻¹' UY) D0))) ∧ (∀ (a b c : ℕ) (M1 : Matrix (Fin b) (Fin a) ℕ) (M2 : Matrix (Fin c) (Fin b) ℕ), (monoidMap M2).comp (monoidMap M1) = monoidMap (M2 * M1) ∧ monoidMap (1 : Matrix (Fin a) (Fin a) ℕ) = AddMonoidHom.id (Fin a → ℕ)) := by sorry

end OMA.S_mo_354144
