import Mathlib

/-!
# The fundamental group of an action groupoid

Source: https://mathoverflow.net/questions/339185

The question asks where the fundamental group of a topological groupoid was introduced. The
basic example of a topological groupoid beyond spaces and groups is the action groupoid of a
group of homeomorphisms H of a space X; the definition recalled in the paper the question cites
(G-paths up to homotopy) gives for it the loops at x: pairs of an element h of H and a homotopy
class of paths from x to h x, composed by (h, a)(k, b) = (h k, a followed by h(b)). main
proves that this composition is a group law (associative, unit (1, constant path), inverses),
that the fundamental group of X embeds as the loops over h = 1, that the projection to H is a
homomorphism whose kernel is exactly this image and which is surjective when X is path
connected, giving the exact sequence 1 to pi_1(X, x) to pi_1(H acting on X, x) to H to 1, and
that the projection is bijective when X is simply connected.
-/

namespace OMA.S_mo_339185

/-- Loops at x in the action groupoid of a group H of homeomorphisms of X. -/
abbrev Loop {X : Type} [TopologicalSpace X] (H : Subgroup (X ≃ₜ X)) (x : X) : Type :=
  Σ h : H, Path.Homotopic.Quotient x ((h : X ≃ₜ X) x)

/-- Composition of loops: (h, a) then (k, b) is (h k, a followed by the image of b under h). -/
noncomputable def lmul {X : Type} [TopologicalSpace X] {H : Subgroup (X ≃ₜ X)} {x : X}
    (g g' : Loop H x) : Loop H x :=
  ⟨g.1 * g'.1, g.2.trans (g'.2.map ((g.1 : X ≃ₜ X) : C(X, X)))⟩

/-- The unit loop: the identity with the constant path. -/
noncomputable def lone {X : Type} [TopologicalSpace X] (H : Subgroup (X ≃ₜ X)) (x : X) : Loop H x :=
  ⟨1, Path.Homotopic.Quotient.refl x⟩

/-- The fundamental group of X at x, as loops over the identity. -/
def incl {X : Type} [TopologicalSpace X] (H : Subgroup (X ≃ₜ X)) (x : X)
    (γ : Path.Homotopic.Quotient x x) : Loop H x :=
  ⟨1, γ⟩

theorem main : ∀ (X : Type) [TopologicalSpace X] (H : Subgroup (X ≃ₜ X)) (x : X),
    (∀ a b c : Loop H x, lmul (lmul a b) c = lmul a (lmul b c)) ∧
    (∀ a : Loop H x, lmul (lone H x) a = a ∧ lmul a (lone H x) = a) ∧
    (∀ a : Loop H x, ∃ b : Loop H x, lmul b a = lone H x ∧ lmul a b = lone H x) ∧
    (∀ a b : Loop H x, (lmul a b).1 = a.1 * b.1) ∧
    (∀ γ δ : Path.Homotopic.Quotient x x,
      lmul (incl H x γ) (incl H x δ) = incl H x (γ.trans δ)) ∧
    Function.Injective (incl H x) ∧
    (∀ a : Loop H x, a.1 = 1 ↔ ∃ γ, incl H x γ = a) ∧
    (PathConnectedSpace X → Function.Surjective (fun a : Loop H x => a.1)) ∧
    (SimplyConnectedSpace X → Function.Bijective (fun a : Loop H x => a.1)) := by
  sorry

end OMA.S_mo_339185
