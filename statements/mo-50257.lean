import Mathlib

/-!
# Promoting a homotopy domination with a free group action

Source: https://mathoverflow.net/questions/50257

Let (f : B \to G) be a surjective group homomorphism with no group homomorphism
section. Let the discrete groups (B) and (G) act freely by homeomorphisms
on spaces (X) and (Y), respectively. Suppose that continuous maps
(u : X \to Y) and (d : Y \to X) satisfy (u(bx) = f(b)u(x)) and
(d \circ u \simeq \mathrm{id}_X). Must there exist a space (Y') with a
free (G)-action and continuous maps (u' : X \to Y') and (d' : Y' \to X)
such that (u'(bx) = f(b)u'(x)), (d' \circ u' \simeq \mathrm{id}_X),
and (u' \circ d' \simeq \mathrm{id}_{Y'})?

This is the question for topological spaces in the post. The comment asks
separately about an extra equivariant domination condition on (Y').
-/

namespace OMA.S_mo_50257

def Free {G X : Type} [Group G] [TopologicalSpace X]
    (a : G →* (X ≃ₜ X)) : Prop :=
  ∀ g x, a g x = x → g = 1

theorem main :
    ∀ (B G : Type) [Group B] [Group G] (f : B →* G),
      Function.Surjective f →
      (¬ ∃ s : G →* B, f.comp s = MonoidHom.id G) →
      ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        (a : B →* (X ≃ₜ X)) (b : G →* (Y ≃ₜ Y)),
        Free a → Free b →
        ∀ (u : C(X, Y)) (d : C(Y, X)),
          (∀ g x, u (a g x) = b (f g) (u x)) →
          (d.comp u).Homotopic (ContinuousMap.id X) →
          ∃ (Y' : Type) (t : TopologicalSpace Y'),
            letI := t
            ∃ (b' : G →* (Y' ≃ₜ Y')) (u' : C(X, Y')) (d' : C(Y', X)),
              Free b' ∧
              (∀ g x, u' (a g x) = b' (f g) (u' x)) ∧
              (d'.comp u').Homotopic (ContinuousMap.id X) ∧
              (u'.comp d').Homotopic (ContinuousMap.id Y') := by
  sorry

end OMA.S_mo_50257
