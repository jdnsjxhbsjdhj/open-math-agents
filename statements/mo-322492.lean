import Mathlib

/-!
# Homotopy Classes of Maps Between `K(G, 1)` Groupoids and `Out(G)`

Source: https://mathoverflow.net/questions/322492

In MathOverflow question 322492, the author discusses the Kan–Thurston theorem
and asks whether homotopic maps induce homotopic maps between the resulting
`K(G, 1)` spaces `TX`.

This statement formalizes the foundational classification of maps and
self-equivalences of one-object classifying groupoids `BG = SingleObj G` (whose
nerves are the combinatorial `K(G, 1)` complexes):
1. Functors `SingleObj G ⥤ SingleObj H` correspond bijectively to group
   homomorphisms `G →* H` (respecting identity and composition).
2. Two functors `F₁, F₂ : SingleObj G ⥤ SingleObj H` are naturally isomorphic
   (i.e., freely homotopic as maps `BG → BH`) if and only if their induced
   homomorphisms `φ₁, φ₂ : G →* H` are conjugate by some `h : H`
   (`∀ g, φ₂ g = h * φ₁ g * h⁻¹`).
3. Free homotopy (natural isomorphism) is preserved by left and right
   composition, yielding a canonical bijection between natural-isomorphism
   classes of functors `SingleObj G ⥤ SingleObj H` and `Inn(H)`-conjugacy
   classes of homomorphisms `G →* H`.
4. The group of natural-isomorphism classes of self-equivalences
   `SingleObj G ≌ SingleObj G` (equivalently, `MulAut G` modulo natural
   isomorphism of induced functors) is canonically isomorphic to the outer
   automorphism group `Out(G) = MulAut G ⧸ (MulAut.conj : G →* MulAut G).range`.
5. When `H` is commutative, natural isomorphism coincides with strict equality
   of homomorphisms: `Nonempty (F₁ ≅ F₂) ↔ F₁ = F₂`.

What is not stated: the Kan–Thurston functor `X ↦ TX` itself, its homology
equivalence with `X`, and whether the Kan–Thurston construction specifically
preserves homotopies.

Credit: @yhay81
-/

namespace OMA.S_mo_322492

open CategoryTheory

universe u

/-- Convert a group homomorphism `G →* H` to a functor `SingleObj G ⥤ SingleObj H`. -/
def homToFunctor {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    SingleObj G ⥤ SingleObj H where
  obj _ := SingleObj.star H
  map g := φ g
  map_id _ := φ.map_one
  map_comp f g := by
    change φ (g * f) = φ g * φ f
    exact φ.map_mul g f

/-- Convert a functor `SingleObj G ⥤ SingleObj H` to a group homomorphism `G →* H`. -/
def functorToHom {G H : Type u} [Group G] [Group H]
    (F : SingleObj G ⥤ SingleObj H) : G →* H where
  toFun g := F.map g
  map_one' := F.map_id (SingleObj.star G)
  map_mul' g f := by
    change F.map (@CategoryStruct.comp (SingleObj G) _
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) f g) = F.map g * F.map f
    rw [F.map_comp]; rfl

/-- Conjugacy relation on group homomorphisms `G →* H`. -/
def ConjHom {G H : Type u} [Group G] [Group H] (φ ψ : G →* H) : Prop :=
  ∃ h : H, ∀ g : G, ψ g = h * φ g * h⁻¹

/-- Setoid of group homomorphisms modulo `H`-conjugation. -/
def conjHomSetoid (G H : Type u) [Group G] [Group H] : Setoid (G →* H) where
  r := ConjHom
  iseqv :=
    { refl := fun φ => ⟨1, fun g => by simp⟩
      symm := fun {φ ψ} ⟨h, hh⟩ => ⟨h⁻¹, fun g => by
        rw [hh g]; simp [mul_assoc]⟩
      trans := fun {φ ψ χ} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₂ * h₁, fun g => by
        rw [hh₂ g, hh₁ g]; simp [mul_assoc]⟩ }

/-- Setoid of functors `SingleObj G ⥤ SingleObj H` modulo natural isomorphism. -/
def natIsoSetoid (G H : Type u) [Group G] [Group H] :
    Setoid (SingleObj G ⥤ SingleObj H) where
  r F₁ F₂ := Nonempty (F₁ ≅ F₂)
  iseqv :=
    { refl := fun F => ⟨Iso.refl F⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁ ≪≫ e₂⟩ }

/-- Inner automorphism subgroup `Inn(G) = range(MulAut.conj)`. -/
def innerSubgroup (G : Type u) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

instance innerNormal (G : Type u) [Group G] : (innerSubgroup G).Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ α
    refine ⟨α g, ?_⟩
    ext x
    change α g * x * (α g)⁻¹ = α (g * α.symm x * g⁻¹)
    simp [map_mul, map_inv]

/-- Quotient group `Out(G) = MulAut G ⧸ Inn(G)`. -/
abbrev OutGrp (G : Type u) [Group G] : Type u := MulAut G ⧸ innerSubgroup G

theorem main : (∀ {G H : Type u} [Group G] [Group H], (∀ φ : G →* H, functorToHom (homToFunctor φ) = φ) ∧ (∀ F : SingleObj G ⥤ SingleObj H, homToFunctor (functorToHom F) = F) ∧ (homToFunctor (MonoidHom.id G) = 𝟭 (SingleObj G))) ∧ (∀ {G H K : Type u} [Group G] [Group H] [Group K] (φ : G →* H) (ψ : H →* K), homToFunctor (ψ.comp φ) = homToFunctor φ ⋙ homToFunctor ψ) ∧ (∀ {G H : Type u} [Group G] [Group H] (F₁ F₂ : SingleObj G ⥤ SingleObj H), Nonempty (F₁ ≅ F₂) ↔ ConjHom (functorToHom F₁) (functorToHom F₂)) ∧ (∀ {G H K : Type u} [Group G] [Group H] [Group K] (F₁ F₂ : SingleObj G ⥤ SingleObj H) (E₁ E₂ : SingleObj H ⥤ SingleObj K), Nonempty (F₁ ≅ F₂) → Nonempty (E₁ ≅ E₂) → Nonempty ((F₁ ⋙ E₁) ≅ (F₂ ⋙ E₂))) ∧ (∀ (G H : Type u) [Group G] [Group H], Nonempty (Quotient (natIsoSetoid G H) ≃ Quotient (conjHomSetoid G H))) ∧ (∀ (G : Type u) [Group G] (α β : MulAut G), Nonempty (homToFunctor α.toMonoidHom ≅ homToFunctor β.toMonoidHom) ↔ (QuotientGroup.mk α : OutGrp G) = QuotientGroup.mk β) ∧ (∀ (G H : Type u) [Group G] [CommGroup H] (F₁ F₂ : SingleObj G ⥤ SingleObj H), Nonempty (F₁ ≅ F₂) ↔ F₁ = F₂) := by sorry

end OMA.S_mo_322492
