/-
Combining Nagata compactification and Hironaka resolution for snc boundaries

Source: https://mathoverflow.net/questions/483237
To embed a smooth variety U over a characteristic-0 field as an open subset of
a proper smooth variety X_tilde with normal-crossing boundary, one combines
Nagata compactification (an open dense embedding j : U -> X_bar into a proper
variety X_bar) with Hironaka resolution of singularities (a proper birational
morphism f : X_tilde -> X_bar from a smooth variety X_tilde that is an
isomorphism over the smooth open locus j(U), turning the boundary into a
simple normal crossings divisor D). The question asks how these two theorems
combine to yield the open embedding of U into X_tilde and closed boundary D.

We formalize the exact topological lifting, density, nowhere-density, and
boundary inclusion-exclusion core:
1. Lifting an open embedding along a resolution that is a homeomorphism over
   the smooth open locus: given topological spaces U, X_bar, X_tilde, an open
   embedding j : U -> X_bar, and a continuous map f : X_tilde -> X_bar whose
   restriction to f^{-1}(range j) is bijective onto range j with continuous
   inverse (i.e., a homeomorphism f^{-1}(range j) ~= range j), there exists a
   unique lift j_tilde : U -> X_tilde such that:
   - f . j_tilde = j;
   - j_tilde is an open embedding (IsOpenEmbedding j_tilde);
   - range j_tilde = f^{-1}(range j);
   - the boundary D = (range j_tilde)^c = f^{-1}((range j)^c) is closed;
   - if range j_tilde is dense in X_tilde, then D has empty interior
     (interior D = empty).
2. If X_tilde is compact and f is surjective onto X_bar, then X_bar is compact
   and every boundary divisor complement satisfies (bigcup i, D_i)^c = bigcap i, D_i^c.
3. Additive Euler-characteristic formula for a boundary D = D_1 union D_2:
   for any additive function chi : Set X_tilde -> Z satisfying inclusion-exclusion
   chi (A union B) + chi (A inter B) = chi A + chi B and chi empty = 0,
     chi (D_1 union D_2)^c = chi univ - chi D_1 - chi D_2 + chi (D_1 inter D_2).

Not formalized: existence of Nagata compactifications and Hironaka's
embedded resolution of singularities turning a closed boundary into an snc
divisor (Hironaka Annals 1964, Ch. I, Cor. 3 of sec. 5).

Conventions: Spaces U, X_bar, X_tilde live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_483237

theorem main : (∀ (U Xbar Xtil : Type u) [TopologicalSpace U] [TopologicalSpace Xbar] [TopologicalSpace Xtil] (j : U → Xbar) (f : Xtil → Xbar), Topology.IsOpenEmbedding j → Continuous f → (∃ g : Set.range j → f ⁻¹' Set.range j, Continuous g ∧ (∀ y : Set.range j, f (g y).1 = y.1) ∧ (∀ x : f ⁻¹' Set.range j, g ⟨f x.1, x.2⟩ = x)) → (∃! jtil : U → Xtil, f ∘ jtil = j ∧ Set.range jtil = f ⁻¹' Set.range j) ∧ (∀ jtil : U → Xtil, f ∘ jtil = j → Set.range jtil = f ⁻¹' Set.range j → Topology.IsOpenEmbedding jtil ∧ IsClosed (Set.range jtil)ᶜ ∧ (Set.range jtil)ᶜ = f ⁻¹' (Set.range j)ᶜ ∧ (Dense (Set.range jtil) → interior (Set.range jtil)ᶜ = ∅))) ∧ (∀ (Xbar Xtil : Type u) [TopologicalSpace Xbar] [TopologicalSpace Xtil] (f : Xtil → Xbar), CompactSpace Xtil → Continuous f → Function.Surjective f → CompactSpace Xbar) ∧ (∀ (X : Type u) (m : ℕ) (D : Fin m → Set X), (⋃ i : Fin m, D i)ᶜ = ⋂ i : Fin m, (D i)ᶜ) ∧ (∀ (X : Type u) (chi : Set X → ℤ) (D1 D2 : Set X), (∀ A B : Set X, chi (A ∪ B) + chi (A ∩ B) = chi A + chi B) → chi ∅ = 0 → chi (D1 ∪ D2)ᶜ = chi Set.univ - chi D1 - chi D2 + chi (D1 ∩ D2)) := by sorry

end OMA.S_mo_483237
