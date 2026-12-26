import Mathlib

/-!
MathOverflow 306597: Classification of combinatorial model categories presentable by
simplicial presheaves on a Reedy category.

Formalizes the defining structural and obstruction properties of classical Reedy categories
(as opposed to generalized Reedy categories, which permit non-trivial automorphisms):
1. Intersection triviality: every morphism lying in both the inverse subcategory R_- and
   the direct subcategory R_+ is an identity morphism (and hence an endomorphism).
2. No non-trivial isomorphisms (rigidity / skeletality): every isomorphism in a classical
   Reedy category has equal domain and codomain and equals the identity morphism.
3. Orthogonal factorization / unique diagonal lifting: every commutative square with a
   left map in R_- and a right map in R_+ admits a unique diagonal filler.
4. Obstruction for groups: the delooping (one-object category) of a group G admits a
   classical Reedy structure if and only if G is trivial (Subsingleton G).

Scope note: formalizes the intrinsic categorical structure and rigidity obstruction of
classical Reedy categories, not Dugger's classification theorem for combinatorial model
categories.
-/

namespace OMA.S_mo_306597

open CategoryTheory

universe u v w

/-- A classical Reedy structure on a category C with degree function into N. -/
structure ReedyStructure (C : Type*) [Category C] where
  deg : C → ℕ
  /-- Direct (degree-raising) morphisms. -/
  dir : ∀ {x y : C}, (x ⟶ y) → Prop
  /-- Inverse (degree-lowering) morphisms. -/
  inv : ∀ {x y : C}, (x ⟶ y) → Prop
  dir_id : ∀ x : C, dir (𝟙 x)
  inv_id : ∀ x : C, inv (𝟙 x)
  dir_comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z}, dir f → dir g → dir (f ≫ g)
  inv_comp : ∀ {x y z : C} {f : x ⟶ y} {g : y ⟶ z}, inv f → inv g → inv (f ≫ g)
  dir_deg_le : ∀ {x y : C} {f : x ⟶ y}, dir f → deg x ≤ deg y
  inv_deg_le : ∀ {x y : C} {f : x ⟶ y}, inv f → deg y ≤ deg x
  dir_deg_eq_id : ∀ {x y : C} {f : x ⟶ y}, dir f → deg x = deg y →
    ∃ h : x = y, HEq f (𝟙 x)
  inv_deg_eq_id : ∀ {x y : C} {f : x ⟶ y}, inv f → deg y = deg x →
    ∃ h : x = y, HEq f (𝟙 x)
  /-- Unique factorization f = m ≫ e with m in inv (R_-) and e in dir (R_+). -/
  factor_exists : ∀ {x y : C} (f : x ⟶ y),
    ∃ (z : C) (m : x ⟶ z) (e : z ⟶ y), inv m ∧ dir e ∧ m ≫ e = f
  factor_unique : ∀ {x y z₁ z₂ : C}
    {m₁ : x ⟶ z₁} {e₁ : z₁ ⟶ y} {m₂ : x ⟶ z₂} {e₂ : z₂ ⟶ y},
    inv m₁ → dir e₁ → inv m₂ → dir e₂ →
    m₁ ≫ e₁ = m₂ ≫ e₂ →
    ∃ h : z₁ = z₂, HEq m₁ m₂ ∧ HEq e₁ e₂

/-- Structural rigidity, unique diagonal lifting, and trivial-group obstruction for Reedy categories. -/
theorem main :
    (∀ {C : Type u} [Category.{v} C] (R : ReedyStructure C),
      -- (1) Every morphism in both R_- and R_+ is an identity
      (∀ {x y : C} {f : x ⟶ y}, R.inv f → R.dir f →
        ∃ h : x = y, HEq f (𝟙 x)) ∧
      -- (2) Every isomorphism in a classical Reedy category is an identity
      (∀ {x y : C} (e : x ≅ y),
        ∃ h : x = y, HEq e.hom (𝟙 x)) ∧
      -- (3) Unique diagonal lifting for (R_-, R_+) squares
      (∀ {a b c d : C} {l : a ⟶ b} {r : c ⟶ d} {u : a ⟶ c} {v : b ⟶ d},
        R.inv l → R.dir r → l ≫ v = u ≫ r →
        ∃! t : b ⟶ c, l ≫ t = u ∧ t ≫ r = v)) ∧
    -- (4) A group G admits a classical Reedy structure on its delooping iff G is trivial
    (∀ (G : Type w) [Group G],
      Nonempty (ReedyStructure (SingleObj G)) ↔ Subsingleton G) := by
  sorry

end OMA.S_mo_306597
