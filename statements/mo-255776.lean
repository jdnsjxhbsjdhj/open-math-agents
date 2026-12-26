import Mathlib

namespace OMA.S_mo_255776

/-!
# Ehresmann / Verdier local triviality, proper maps, and generic surjectivity

Source: https://mathoverflow.net/q/255776 (question body recalls Ehresmann's theorem for proper
submersions and asks about removing properness after excising closed subsets; comment [C0] notes
Verdier's use of the open complement Y \ f_bar(X_bar) of a proper map's image).

Formalized here in full general topology for a continuous map f : X -> Y and model fiber F:
(1) for any locally trivial fibration (covered by open sets U_i in Y with homeomorphisms
    phi_i : f^{-1}(U_i) ≃ₜ U_i x F commuting with the projection to U_i):
    - every fiber f^{-1}({y}) is homeomorphic to F;
    - f is an open map;
    - if F is nonempty, f is surjective;
    - restricting f to any open base subset W subseteq Y (e.g. removing a closed discriminant
      locus) yields a locally trivial fibration over W with the same fiber F;
(2) for any proper continuous map f : X -> Y (Mathlib's IsProperMap):
    - f is a closed map, so the empty-fiber complement Y \ range(f) is open in Y (Verdier's
      step in comment [C0]!);
    - on a connected base Y, if X is nonempty and f is both proper and locally trivial with
      nonempty fiber (hence clopen image!), then f is surjective (even over any open subset W
      with f^{-1}(W) nonempty!).

Not formalized: Ehresmann's differential-geometric proof from proper submersions, Nagata
compactification, or Thom's first isotopy lemma for Whitney stratifications.

Credit: @yhay81
-/

universe u v w

structure LocallyTrivial {X : Type u} {Y : Type v} (F : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F] (f : X → Y) : Prop where
  triv : ∀ y : Y, ∃ (U : Set Y) (_ : IsOpen U) (_ : y ∈ U)
    (φ : { x : X // f x ∈ U } ≃ₜ U × F), ∀ x : { x : X // f x ∈ U }, (φ x).1.val = f x.val

theorem main : (∀ (X : Type u) (Y : Type v) (F : Type w) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F] (f : X → Y), Continuous f → LocallyTrivial F f → (∀ y : Y, Nonempty ({ x : X // f x = y } ≃ₜ F)) ∧ IsOpenMap f ∧ (Nonempty F → Function.Surjective f) ∧ ∀ (W : Set Y), IsOpen W → LocallyTrivial F (fun x : { x : X // f x ∈ W } => (⟨f x.val, x.property⟩ : W))) ∧ (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y), IsProperMap f → IsClosed (Set.range f) ∧ IsOpen (Set.range f)ᶜ) ∧ (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y] [Nonempty X] (f : X → Y), IsProperMap f → IsOpenMap f → Function.Surjective f) := by sorry

end OMA.S_mo_255776
