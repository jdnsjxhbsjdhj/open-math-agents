import Mathlib

/-!
# Representability of `[X/G] → BG` via Pullback Along the Universal `G`-Torsor (MO 416141)

Source: https://mathoverflow.net/q/416141
Claim lives in Comment C[0]:
- Question asks whether, for a group `G` acting on `X`, the quotient `X/G` exists as a derived
  Artin stack.
- Comment C[0] replies: "The case where `G` acts trivially on the base is clear. To see that
  `X/G` is an Artin stack, one observes that the induced map `X/G → BG = */G` is representable
  (if we pullback along the universal `G`-torsor we get back `X`)."

Conventions mapped to Mathlib:
- Given any group `G : Type u` and `G`-space/set `X : Type u` (`[MulAction G X]`):
  1. We define the action groupoid `ActionGpd G X` (objects `X`, morphisms `x ⟶ y` given by
     `{g : G // g • x = y}`), with its canonical functor `toBG G X : ActionGpd G X ⥤ SingleObj G`
     modeling `[X/G] → BG`, and its 2-fiber product `TwoFiber G X` over `SingleObj.star G`
     (objects `X × G`, morphisms `(x, g) ⟶ (x', g')` given by `{h : G // h • x = x' ∧ h * g = g'}`).
     We prove `TwoFiber G X` is a groupoid equivalent to `Discrete X`
     (`Nonempty (TwoFiber G X ≌ Discrete X)`), recovering `X` as the homotopy pullback of
     `[X/G] → BG` along `* → BG`.
  2. For any `G`-torsor `P : Type u` (nonempty with free transitive `G`-action
     `∀ p q : P, ∃! g : G, g • p = q`), we form the associated bundle `AssocBundle G X P`
     (quotient of `X × P` by the diagonal action `g • (x, p) = (g • x, g • p)`).
     We prove the pullback along `P → P/G` is canonically `G`-equivariantly equivalent to
     `X × P` over `P` (`(x, p) ↦ (⟦(x, p)⟧, p)`), and that `AssocBundle G X P ≃ X` whenever `P`
     is trivialized (in particular for the universal torsor `P = G` with left translation).
  3. When `G` acts trivially on a base `B : Type u`, any `G`-equivariant map `f : X → B` descends
     uniquely to `Quotient (MulAction.orbitRel G X) → B`, and `X → B` is equivariant iff `f` is
     constant on `G`-orbits (C[0] remark on trivial base action).

What is not stated: the derived Artin stack smoothness/local-presentation conditions, nor
reductivity of `G` (the pullback equivalence holds for every group `G`).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_416141

/-- Action groupoid `[X/G]` for a left `G`-action on `X`. -/
structure ActionGpd (G : Type u) (X : Type u) where
  pt : X

/-- Morphisms in `ActionGpd G X`. -/
structure ActionHom (G : Type u) (X : Type u) [Group G] [MulAction G X] (x y : ActionGpd G X) where
  g : G
  eq : g • x.pt = y.pt

instance instGroupoidActionGpd (G : Type u) (X : Type u) [Group G] [MulAction G X] :
    CategoryTheory.Groupoid (ActionGpd G X) where
  Hom x y := ActionHom G X x y
  id x := ⟨1, one_smul G x.pt⟩
  comp f₁ f₂ := ⟨f₂.g * f₁.g, by rw [mul_smul, f₁.eq, f₂.eq]⟩
  id_comp f := by cases f; simp [mul_one]
  comp_id f := by cases f; simp [one_mul]
  assoc f₁ f₂ f₃ := by cases f₁; cases f₂; cases f₃; simp [mul_assoc]
  inv f := ⟨f.g⁻¹, by rw [← f.eq, inv_smul_smul]⟩
  inv_comp f := by cases f; simp [mul_inv_cancel]
  comp_inv f := by cases f; simp [inv_mul_cancel]

/-- Homotopy pullback (2-fiber product) `[X/G] ×_{BG} *` along the universal `G`-torsor. -/
structure TwoFiber (G : Type u) (X : Type u) where
  pt : X
  g : G

/-- Morphisms in `TwoFiber G X`. -/
structure TwoFiberHom (G : Type u) (X : Type u) [Group G] [MulAction G X]
    (a b : TwoFiber G X) where
  h : G
  eq_pt : h • a.pt = b.pt
  eq_g : h * a.g = b.g

instance instGroupoidTwoFiber (G : Type u) (X : Type u) [Group G] [MulAction G X] :
    CategoryTheory.Groupoid (TwoFiber G X) where
  Hom a b := TwoFiberHom G X a b
  id a := ⟨1, one_smul G a.pt, one_mul a.g⟩
  comp f₁ f₂ := ⟨f₂.h * f₁.h, by rw [mul_smul, f₁.eq_pt, f₂.eq_pt], by rw [mul_assoc, f₁.eq_g, f₂.eq_g]⟩
  id_comp f := by cases f; simp [mul_one]
  comp_id f := by cases f; simp [one_mul]
  assoc f₁ f₂ f₃ := by cases f₁; cases f₂; cases f₃; simp [mul_assoc]
  inv f := ⟨f.h⁻¹, by rw [← f.eq_pt, inv_smul_smul], by rw [← f.eq_g, inv_mul_cancel_left]⟩
  inv_comp f := by cases f; simp [mul_inv_cancel]
  comp_inv f := by cases f; simp [inv_mul_cancel]

/-- Diagonal `G`-orbit setoid defining the associated bundle `X ×^G P`. -/
def assocSetoid (G : Type u) (X : Type u) (P : Type u) [Group G] [MulAction G X] [MulAction G P] :
    Setoid (X × P) where
  r a b := ∃ g : G, g • a.1 = b.1 ∧ g • a.2 = b.2
  iseqv :=
    ⟨fun a => ⟨1, one_smul G a.1, one_smul G a.2⟩,
     fun ⟨g, hx, hp⟩ => ⟨g⁻¹, by rw [← hx, inv_smul_smul], by rw [← hp, inv_smul_smul]⟩,
     fun ⟨g₁, hx₁, hp₁⟩ ⟨g₂, hx₂, hp₂⟩ =>
       ⟨g₂ * g₁, by rw [mul_smul, hx₁, hx₂], by rw [mul_smul, hp₁, hp₂]⟩⟩

/-- Associated bundle `X ×^G P`. -/
abbrev AssocBundle (G : Type u) (X : Type u) (P : Type u)
    [Group G] [MulAction G X] [MulAction G P] : Type u :=
  Quotient (assocSetoid G X P)

/-- Pullback of `[X/G] → BG` along `* → BG` is equivalent to `X`, associated-bundle pullback
along any `G`-torsor `P` is `G`-equivariantly isomorphic to `X × P` over `P`, and equivariant
maps to a trivial-action base `B` descend uniquely to `X/G`. -/
theorem main : ∀ (G : Type u) (X : Type u) [Group G] [MulAction G X], Nonempty (CategoryTheory.Equivalence (TwoFiber G X) (CategoryTheory.Discrete X)) ∧ (∀ (P : Type u) [MulAction G P], Nonempty P → (∀ p q : P, ∃! g : G, g • p = q) → (∃ e : (X × P) ≃ (AssocBundle G X P × P), (∀ (x : X) (p : P), e (x, p) = (Quotient.mk (assocSetoid G X P) (x, p), p)) ∧ (∀ (g : G) (x : X) (p : P), e (g • x, g • p) = ((e (x, p)).1, g • (e (x, p)).2))) ∧ Nonempty (AssocBundle G X P ≃ X)) ∧ (Nonempty (AssocBundle G X G ≃ X)) ∧ (∀ (B : Type u) (f : X → B), (∀ g : G, ∀ x : X, f (g • x) = f x) → ∃! fbar : Quotient (MulAction.orbitRel G X) → B, ∀ x : X, fbar (Quotient.mk _ x) = f x) := by sorry

end OMA.S_mo_416141
