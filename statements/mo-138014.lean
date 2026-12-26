import Mathlib

/-!
# Nonabelian First Group Cohomology H^1(G, H) and Automorphism Groups in Groupoids

Source: https://mathoverflow.net/q/138014 (question body).

The question asks for Albrecht Fröhlich's unpublished 1965 text defining
nonabelian cohomology of a group with coefficients in a groupoid.

We formalize the exact nonabelian 1-cocycle / cohomology-set theory for a group
`G` acting by group automorphisms on a (possibly nonabelian) group `H`, and
the vertex automorphism group of any groupoid:
1. Nonabelian 1-cocycle condition `IsOneCocycle act f ↔ ∀ g h, f (g * h) = f g * act g (f h)`:
   every 1-cocycle automatically satisfies `f 1 = 1` and
   `f g⁻¹ = (act g⁻¹ (f g))⁻¹`.
2. Cohomologous equivalence relation `cohom act f₁ f₂ ↔ ∃ a : H, ∀ g, f₂ g = a⁻¹ * f₁ g * act g a`:
   is an `Equivalence` on `G → H`, preserves `IsOneCocycle act`, and when the
   action is trivial (`act g = MulEquiv.refl H`), 1-cocycles coincide with
   group homomorphisms `G →* H` and `cohom` is pointwise conjugation in `H`.
3. In any groupoid `𝒞` (category where every morphism is an isomorphism), for
   every object `X : 𝒞`, the endomorphisms `X ⟶ X` carry a group structure
   (`CategoryTheory.Aut X`), and conjugation by any morphism `e : X ⟶ Y`
   induces a group isomorphism `Aut X ≃* Aut Y`.

Not stated: Fröhlich's full unpublished manuscript on cohomology of a group
with coefficients in a general (non-connected) groupoid and Ronald Brown's
generalization.

Credit: @yhay81
-/

namespace OMA.S_mo_138014

open CategoryTheory

universe u v w

/-- Nonabelian 1-cocycle (crossed homomorphism) condition for `G` acting on `H`. -/
def IsOneCocycle {G : Type u} {H : Type v} [Group G] [Group H]
    (act : G →* MulAut H) (f : G → H) : Prop :=
  ∀ g h : G, f (g * h) = f g * act g (f h)

/-- Cohomologous relation `f₂(g) = a⁻¹ * f₁(g) * (g · a)` in nonabelian `H¹(G, H)`. -/
def cohom {G : Type u} {H : Type v} [Group G] [Group H]
    (act : G →* MulAut H) (f₁ f₂ : G → H) : Prop :=
  ∃ a : H, ∀ g : G, f₂ g = a⁻¹ * f₁ g * act g a

theorem main : (∀ (G : Type u) (H : Type v) [Group G] [Group H] (act : G →* MulAut H) (f : G → H), IsOneCocycle act f → f 1 = 1 ∧ ∀ g : G, f g⁻¹ = (act g⁻¹ (f g))⁻¹) ∧ (∀ (G : Type u) (H : Type v) [Group G] [Group H] (act : G →* MulAut H), Equivalence (cohom act) ∧ ∀ f₁ f₂ : G → H, cohom act f₁ f₂ → (IsOneCocycle act f₁ ↔ IsOneCocycle act f₂)) ∧ (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G → H), IsOneCocycle (1 : G →* MulAut H) f ↔ ∀ g h : G, f (g * h) = f g * f h) ∧ (∀ (𝒞 : Type u) [Groupoid.{v} 𝒞] (X Y : 𝒞) (e : X ⟶ Y), ∃ φ : Aut X ≃* Aut Y, ∀ α : Aut X, (φ α).hom = Groupoid.inv e ≫ α.hom ≫ e) := by sorry

end OMA.S_mo_138014
