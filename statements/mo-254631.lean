import Mathlib

/-!
# Composition of Proper Maps, Relative Compactness, and Weak vs. Strong Locality (MO 254631)

Source: https://mathoverflow.net/q/254631
Claims live in Question body and Comments C[0], C[2]:
- Question asks why proving that the composite `g ∘ f` of two proper morphisms `f : X → Y` and
  `g : Y → Z` of rigid analytic varieties is proper is difficult, proposing an argument that picks
  nested covers `U_i ⋐_{Sp A} U'_i` of `Y` for `g` and then tries to pick `V_{ij} ⋐_{U'_i} V'_{ij}`
  covering `f⁻¹(U'_i)` for `f`.
- Comments C[0] and C[2] pinpoint the gap: in Kiehl's definition, one has no control over the exact
  affinoids in the base over which the nested pair of covers is found, so Kiehl's condition is
  "local on the base" in only a weak sense (it does not let one prescribe `{U'_i}` beforehand).

Conventions mapped to Mathlib:
1. For topological spaces `X : Type u`, `Y : Type v`, `Z : Type w` and continuous maps `f : X → Y`,
   `g : Y → Z`:
   - `IsProperMap f → IsProperMap g → IsProperMap (g ∘ f)` (composition);
   - `IsProperMap g → ∀ S : Set Z, IsProperMap (S.restrictPreimage g)` (pullback stability);
   - strong locality on open covers: if `{U_i}` is an open cover of `Z` and each
     `(U_i).restrictPreimage g` is proper, then `IsProperMap g`.
2. For the relative compactness relation `closure U ⊆ interior V`:
   - pullback stability along any continuous map `f : X → Y`;
   - intersection stability (`f⁻¹(U) ∩ V ⋐ f⁻¹(U') ∩ V'` whenever `U ⋐ U'` and `V ⋐ V'`).
3. Weak vs. strong locality on open covers (formalizing C[0] and C[2]):
   - If a property `Q : Set Z → Prop` is weakly local (holds on some open cover of `Z`) and stable
     under shrinking (`V ⊆ U → Q U → Q V`), then for every open cover `{W_j}` of `Z` there exists a
     common open refinement covering `Z` on which `Q` holds.
   - Without shrinking/gluing stability, weak locality does NOT imply strong locality: on `ℝ`, the
     geometric precompactness property `fun U : Set ℝ => IsCompact (closure U)` holds on an open
     cover (`Set.Ioo (n - 1) (n + 1)` for `n : ℤ`), is stable under shrinking, yet fails on the
     trivial open cover `{Set.univ}` (and for `fun U : Set ℝ => ∃ a b : ℝ, U = Set.Ioo a b`, it even
     fails to be stable under arbitrary intersections unless we refine properly — here we state the
     sharp witness `fun U => IsCompact (closure U)`).
   - Moreover, strict unit-ball contraction (`∀ i, ‖φ (b i)‖ < 1`) in seminormed commutative rings is
     preserved under composing with any norm-nonincreasing ring homomorphism `ψ : C →+* D`.

What is not stated: the full category of rigid analytic spaces, Tate algebras, or Kiehl's theorem
that properness of morphisms of rigid analytic spaces is closed under composition.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_254631

/-- Composition, pullback stability, and strong locality of `IsProperMap`; pullback and intersection
stability of relative compactness `closure U ⊆ interior V`; weak-to-strong locality refinement vs.
failure of prescribing covers for precompact open covers of `ℝ`; and stability of strict unit-ball
bounds under norm-nonincreasing homomorphisms. -/
theorem main : (∀ (X : Type u) (Y : Type v) (Z : Type w) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y) (g : Y → Z), (IsProperMap f → IsProperMap g → IsProperMap (g ∘ f)) ∧ (IsProperMap g → ∀ S : Set Z, IsProperMap (S.restrictPreimage g)) ∧ (Continuous g → ∀ {ι : Type u} (U : ι → Set Z), (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ → (∀ i, IsProperMap ((U i).restrictPreimage g)) → IsProperMap g) ∧ (Continuous f → ∀ U U' : Set Y, ∀ V V' : Set X, closure U ⊆ interior U' → closure V ⊆ interior V' → closure (f ⁻¹' U) ⊆ interior (f ⁻¹' U') ∧ closure (f ⁻¹' U ∩ V) ⊆ interior (f ⁻¹' U' ∩ V'))) ∧ (∀ (Z : Type w) [TopologicalSpace Z] (Q : Set Z → Prop), (∀ U V : Set Z, V ⊆ U → Q U → Q V) → (∃ (ι : Type w) (U : ι → Set Z), (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧ ∀ i, Q (U i)) → ∀ {κ : Type w} (W : κ → Set Z), (∀ j, IsOpen (W j)) → (⋃ j, W j) = Set.univ → ∃ (R : Set Z → Prop), (∀ S, R S → IsOpen S ∧ Q S) ∧ (⋃ (p : {S // R S} × κ), (p.1.1 ∩ W p.2)) = Set.univ ∧ ∀ p : {S // R S} × κ, IsOpen (p.1.1 ∩ W p.2) ∧ Q (p.1.1 ∩ W p.2)) ∧ ((∃ U : ℤ → Set ℝ, (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = Set.univ ∧ ∀ n, IsCompact (closure (U n))) ∧ ¬ IsCompact (closure (Set.univ : Set ℝ))) ∧ (∀ (C : Type u) (D : Type v) [SeminormedCommRing C] [SeminormedCommRing D] (ψ : C →+* D), (∀ c : C, ‖ψ c‖ ≤ ‖c‖) → ∀ {ι : Type w} (c : ι → C), (∀ i, ‖c i‖ < 1) → ∀ i, ‖ψ (c i)‖ < 1) := by sorry

end OMA.S_mo_254631
