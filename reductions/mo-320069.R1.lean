import OMAStatements.S_mo_320069
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_320069 RealInnerProductSpace

namespace OMA.R_mo_320069_R1

/-- Every vertex-transitive finite set in Euclidean space is in convex position. -/
def H1 : Prop :=
  ∀ (d : ℕ) (V : Finset (E d)),
    (∀ u ∈ V, ∀ v ∈ V, ∃ g, IsSym V g ∧ g u = v) →
    (∀ v ∈ V, ∃ c : E d, ∀ w ∈ V, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)

/-- Local base-edge transitivity and edge irreversibility on a vertex-transitive finite set
imply global edge-transitivity and failure of arc-transitivity. -/
def H2 : Prop :=
  ∀ (d : ℕ) (V : Finset (E d)) (v₀ v₁ : E d),
    (∀ u ∈ V, ∀ v ∈ V, ∃ g, IsSym V g ∧ g u = v) →
    IsEdge V v₀ v₁ →
    (∀ w, IsEdge V v₀ w →
      ∃ g, IsSym V g ∧ ((g v₀ = v₀ ∧ g v₁ = w) ∨ (g v₀ = w ∧ g v₁ = v₀))) →
    (∀ g, IsSym V g → ¬ (g v₀ = v₁ ∧ g v₁ = v₀)) →
    (∀ u v x y, IsEdge V u v → IsEdge V x y →
      ∃ g, IsSym V g ∧ ((g u = x ∧ g v = y) ∨ (g u = y ∧ g v = x))) ∧
    (∃ u v x y, IsEdge V u v ∧ IsEdge V x y ∧ ∀ g, IsSym V g → ¬ (g u = x ∧ g v = y))

/-- Existence of a centered vertex-transitive finite set with a base-transitive irreversible edge. -/
def H3 : Prop :=
  ∃ (d : ℕ) (V : Finset (E d)) (v₀ v₁ : E d),
    ∑ v ∈ V, v = 0 ∧
    (∀ u ∈ V, ∀ v ∈ V, ∃ g, IsSym V g ∧ g u = v) ∧
    IsEdge V v₀ v₁ ∧
    (∀ w, IsEdge V v₀ w →
      ∃ g, IsSym V g ∧ ((g v₀ = v₀ ∧ g v₁ = w) ∨ (g v₀ = w ∧ g v₁ = v₀))) ∧
    (∀ g, IsSym V g → ¬ (g v₀ = v₁ ∧ g v₁ = v₀))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_320069.main := by
  intro h1 h2 h3
  rcases h3 with ⟨d, V, v₀, v₁, hsum, hvtrans, hedge, hbase, hirrev⟩
  have hconv := h1 d V hvtrans
  have ⟨hetrans, hnonarc⟩ := h2 d V v₀ v₁ hvtrans hedge hbase hirrev
  exact ⟨d, V, hsum, hconv, hvtrans, hetrans, hnonarc⟩

end OMA.R_mo_320069_R1
