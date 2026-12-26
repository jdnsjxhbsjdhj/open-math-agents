import Mathlib

/-!
# Homotopy Quotient (Action Groupoid) of Principal `G`-Bundles and `Out(Γ)` Action

Source: https://mathoverflow.net/questions/333395

In MathOverflow question 333395, the author considers the groupoid `PBun_G(M)` of
principal `G`-bundles over a manifold `M` with discrete group `G`, together with
the action of the mapping class group of `M`, and asks about its homotopy
quotient.

This statement formalizes the exact groupoid model for `PBun_G(K(Γ, 1))` and its
mapping-class-group (`Out(Γ)`) action for arbitrary groups `Γ, G` and `G`-sets `X`:
1. The action groupoid (homotopy quotient) `ActionGpd G X` has objects `X` and
   morphisms `x ⟶ y` given by `{ g : G // g • x = y }`, forming a strict
   groupoid whose `π₀` (isomorphism classes) bijects with the orbit space
   `MulAction.orbitRel.Quotient G X` and whose vertex group `Aut(x)` is
   canonically isomorphic to the stabilizer subgroup `MulAction.stabilizer G x`.
2. Specializing to the conjugation action of `G` on `Γ →* G` defines the
   groupoid `PBunGpd Γ G` of flat principal `G`-bundles over `K(Γ, 1)`:
   - For every `φ : Γ →* G`, `Aut(φ)` is canonically isomorphic to the
     centralizer `{ g : G // ∀ γ, g * φ γ = φ γ * g }`.
   - `MulAut Γ` acts on `PBunGpd Γ G` by strict groupoid automorphisms via
     precomposition `φ ↦ φ.comp α⁻¹`.
   - Every inner automorphism `MulAut.conj γ₀ ∈ Inn(Γ)` induces an automorphism
     of `PBunGpd Γ G` naturally isomorphic to the identity functor (via the
     natural isomorphism `η_φ = φ γ₀`).
   - Consequently the `MulAut Γ`-action on `π₀(PBunGpd Γ G)` descends to a
     well-defined group action of `Out(Γ) = MulAut Γ ⧸ Inn(Γ)` on conjugacy
     classes of homomorphisms `Γ →* G`.

What is not stated: the full geometric identification of `PBun_G(M)` for a
non-aspherical manifold `M`, and the homotopy quotient space `PBun_G(M) // MCG(M)`.

Credit: @yhay81
-/

namespace OMA.S_mo_333395

open CategoryTheory

universe u v

/-- Objects of the action groupoid (homotopy quotient) `X // G`. -/
def ActionGpd (_G : Type u) (X : Type v) : Type v := X

/-- Wrap an element of `X` as an object of `ActionGpd G X`. -/
def ActionGpd.mk {G : Type u} {X : Type v} (x : X) : ActionGpd G X := x

/-- Unwrap an object of `ActionGpd G X`. -/
def ActionGpd.val {G : Type u} {X : Type v} (x : ActionGpd G X) : X := x

instance actionGpdGroupoid (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    Groupoid.{u} (ActionGpd G X) where
  Hom x y := { g : G // g • ActionGpd.val x = ActionGpd.val y }
  id x := ⟨1, one_smul G (ActionGpd.val x)⟩
  comp f g := ⟨g.1 * f.1, by rw [mul_smul, f.2, g.2]⟩
  inv f := ⟨f.1⁻¹, by
    calc f.1⁻¹ • ActionGpd.val _ = f.1⁻¹ • (f.1 • ActionGpd.val _) := by rw [f.2]
      _ = ActionGpd.val _ := inv_smul_smul f.1 _⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f g h := Subtype.ext (mul_assoc h.1 g.1 f.1).symm
  inv_comp f := Subtype.ext (mul_inv_cancel f.1)
  comp_inv f := Subtype.ext (inv_mul_cancel f.1)

/-- Isomorphism-class setoid `π₀` on a groupoid. -/
def pi0Setoid (C : Type v) [Groupoid.{u} C] : Setoid C where
  r x y := Nonempty (x ⟶ y)
  iseqv :=
    { refl := fun x => ⟨𝟙 x⟩
      symm := fun ⟨f⟩ => ⟨Groupoid.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩ }

/-- Conjugation action of `G` on `Γ →* G`. -/
def conjAction (Γ : Type u) (G : Type u) [Group Γ] [Group G] :
    MulAction G (Γ →* G) where
  smul g φ := (MulAut.conj g).toMonoidHom.comp φ
  one_smul φ := by ext γ; change (1 : G) * φ γ * (1 : G)⁻¹ = φ γ; simp
  mul_smul g₁ g₂ φ := by
    ext γ
    change (g₁ * g₂) * φ γ * (g₁ * g₂)⁻¹ = g₁ * (g₂ * φ γ * g₂⁻¹) * g₁⁻¹
    simp [mul_assoc]

/-- Groupoid of flat principal `G`-bundles `Hom(Γ, G) // G`. -/
abbrev PBunObj (Γ G : Type u) [Group Γ] [Group G] : Type u :=
  letI : MulAction G (Γ →* G) := conjAction Γ G
  ActionGpd G (Γ →* G)

/-- Precomposition functor `PBun(Γ, G) ⥤ PBun(Γ, G)` induced by `α : MulAut Γ`. -/
def precompFunctor {Γ G : Type u} [Group Γ] [Group G] (α : MulAut Γ) :
    letI : MulAction G (Γ →* G) := conjAction Γ G
    ActionGpd G (Γ →* G) ⥤ ActionGpd G (Γ →* G) :=
  letI : MulAction G (Γ →* G) := conjAction Γ G
  { obj := fun φ => ActionGpd.mk ((ActionGpd.val φ).comp α⁻¹.toMonoidHom)
    map := fun {φ ψ} f => ⟨f.1, by
      ext γ
      have h := congrArg (fun k : Γ →* G => k (α⁻¹ γ)) f.2
      exact h⟩
    map_id := fun _ => Subtype.ext rfl
    map_comp := fun _ _ => Subtype.ext rfl }

/-- Inner automorphism subgroup `Inn(Γ)`. -/
def innerSubgroup (Γ : Type u) [Group Γ] : Subgroup (MulAut Γ) :=
  (MulAut.conj : Γ →* MulAut Γ).range

instance innerNormal (Γ : Type u) [Group Γ] : (innerSubgroup Γ).Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ α
    refine ⟨α g, ?_⟩
    ext x
    change α g * x * (α g)⁻¹ = α (g * α.symm x * g⁻¹)
    simp [map_mul, map_inv]

/-- Outer automorphism group `Out(Γ) = MulAut Γ ⧸ Inn(Γ)`. -/
abbrev OutGrp (Γ : Type u) [Group Γ] : Type u := MulAut Γ ⧸ innerSubgroup Γ

theorem main : (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X], Nonempty (Quotient (pi0Setoid (ActionGpd G X)) ≃ MulAction.orbitRel.Quotient G X) ∧ ∀ x : X, Nonempty (Aut (ActionGpd.mk (G := G) x) ≃* MulAction.stabilizer G x)) ∧ (∀ (Γ G : Type u) [Group Γ] [Group G], letI : MulAction G (Γ →* G) := conjAction Γ G; (∀ φ : Γ →* G, Nonempty (Aut (ActionGpd.mk (G := G) φ) ≃* Subgroup.centralizer (Set.range φ))) ∧ (precompFunctor (G := G) (1 : MulAut Γ) = 𝟭 (ActionGpd G (Γ →* G))) ∧ (∀ α β : MulAut Γ, precompFunctor (G := G) (α * β) = precompFunctor (G := G) β ⋙ precompFunctor (G := G) α) ∧ (∀ γ₀ : Γ, Nonempty (precompFunctor (G := G) (MulAut.conj γ₀) ≅ 𝟭 (ActionGpd G (Γ →* G)))) ∧ (∃ act : OutGrp Γ → Quotient (pi0Setoid (ActionGpd G (Γ →* G))) → Quotient (pi0Setoid (ActionGpd G (Γ →* G))), (∀ α : MulAut Γ, ∀ φ : Γ →* G, act (QuotientGroup.mk α) (Quotient.mk _ (ActionGpd.mk φ)) = Quotient.mk _ ((precompFunctor (G := G) α).obj (ActionGpd.mk φ))) ∧ (∀ q, act 1 q = q) ∧ (∀ a b q, act (a * b) q = act a (act b q)))) := by sorry

end OMA.S_mo_333395
