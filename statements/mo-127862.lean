import Mathlib

/-!
# The fibre of the map from a space to its James construction

Source: https://mathoverflow.net/questions/127862
Credit: @Kay0k1

For a pointed connected space `X` the post asks for a description of the homotopy fibre of the unit
`η : X → J(X) ≃ Ω Σ X` in terms of `X`, similar to the fibre `ΩX * ΩX` of `Σ Ω X → X`.

The theorem gives the algebraic core of the answer for `X` with the homotopy type of a loop space:
the fibre is `Ω (Ω Σ (X ∧ X))`, that is `Ω² (X * X)`.  It uses Milnor's model `F[K]` of `Ω Σ K`: for a
pointed simplicial set `K` it is, in each degree, the free group on `K_n` with the base point set
equal to `1`, and `η` is the inclusion of the generators.
* `Fr X A` is the free group on the pointed set `X / A`: generators `x ∈ X`, relations `a = 1`, `a ∈ A`.
* For a group `G` pointed by `1`, `Fr G {1}` is Milnor's group `F[G]`, `gen` is `η`, and `counit` is the
  homomorphism `F[G] → G` that is the identity on generators.  It is a retraction of `η`.
* `Fr (G × G) (wedge G)` is `F[G ∧ G]`.

The theorem: there are homomorphisms `Φ_G : F[G ∧ G] → F[G]`, `g ∧ h ↦ [g] [h] [g h]⁻¹`, which are
natural in the group `G`, injective, with image the kernel of the counit, and such that
`(g, k) ↦ Φ_G(k) [g]` is a bijection `G × F[G ∧ G] → F[G]`.  This bijection maps `(g, 1)` to `η(g)`.

By naturality this holds degreewise for a simplicial group `G`.  So `F[G]` is isomorphic to
`G × F[G ∧ G]` as a simplicial set, `η` is the inclusion of the first factor, and its homotopy fibre is
`Ω F[G ∧ G] ≃ Ω² Σ (G ∧ G)`.

Caveats: the passage from simplicial groups to spaces (Milnor, Kan) is cited and not formalized.
Spaces `X` that are not loop spaces are not covered.
-/

namespace OMA.S_mo_127862

universe u

/-- The free group on the pointed set `X / A`. -/
abbrev Fr (X : Type u) (A : Set X) : Type u :=
  FreeGroup X ⧸ Subgroup.normalClosure (FreeGroup.of '' A)

/-- The generator of `Fr X A` given by `x`. -/
def gen {X : Type u} (A : Set X) (x : X) : Fr X A := QuotientGroup.mk (FreeGroup.of x)

/-- The points of `G × G` which become the base point of the smash product `G ∧ G`. -/
def wedge (G : Type u) [Group G] : Set (G × G) := {p | p.1 = 1 ∨ p.2 = 1}

theorem main :
    -- the counit, characterized by its values on generators
    ∃ counit : ∀ (G : Type u) [Group G], Fr G {1} →* G,
    ∃ Φ : ∀ (G : Type u) [Group G], Fr (G × G) (wedge G) →* Fr G {1},
      (∀ (G : Type u) [Group G] (g : G), counit G (gen {1} g) = g) ∧
      (∀ (G : Type u) [Group G] (g h : G),
        Φ G (gen (wedge G) (g, h)) = gen {1} g * gen {1} h * (gen {1} (g * h))⁻¹) ∧
      -- `F[G ∧ G]` is the kernel of the counit
      (∀ (G : Type u) [Group G], Function.Injective (Φ G) ∧ (Φ G).range = (counit G).ker) ∧
      -- the product decomposition, in which `η` is the inclusion of the first factor
      (∀ (G : Type u) [Group G],
        Function.Bijective (fun p : G × Fr (G × G) (wedge G) => Φ G p.2 * gen {1} p.1)) ∧
      -- naturality in `G`
      (∀ (G H : Type u) [Group G] [Group H] (f : G →* H),
        ∃ (F₁ : Fr G {1} →* Fr H {1}) (F₂ : Fr (G × G) (wedge G) →* Fr (H × H) (wedge H)),
          (∀ g, F₁ (gen {1} g) = gen {1} (f g)) ∧
          (∀ g h, F₂ (gen (wedge G) (g, h)) = gen (wedge H) (f g, f h)) ∧
          (∀ g, f (counit G g) = counit H (F₁ g)) ∧
          ∀ k, F₁ (Φ G k) = Φ H (F₂ k)) := by
  sorry

end OMA.S_mo_127862
