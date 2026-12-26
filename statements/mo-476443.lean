import Mathlib

/-!
# Compactly Supported Sections, Flasque Exactness, and Proper Functoriality (MO 476443)

Source: https://mathoverflow.net/q/476443
Claim lives in the question body (OP's edit):
- "If `X` is locally compact Hausdorff in addition to being cohomologically locally contractible
  with coefficients in `A` - eg it is a manifold or an open subset of some locally finite CW
  complex - then, functorially in proper continuous maps between such spaces, compactly supported
  singular and sheaf cohomology coincide with coefficients in the Abelian group `A`. It requires
  only a minor addition to Sella's argument (you can use the same flasque resolution they use)."

Conventions mapped to Mathlib:
- Let `X : TopCat.{u}` be a topological space and `F : TopCat.Sheaf AddCommGrpCat.{u} X` a sheaf
  of abelian groups on `X`.
- `isFlasque F` states that for all opens `U ≤ V`, the restriction map `F(V) → F(U)` is
  surjective.
- `compactSupp F` is the additive subgroup of global sections `s : F(⊤)` vanishing on the
  complement of some compact closed subset `K : Set X` (on Hausdorff spaces, `IsCompact K`
  automatically implies `IsClosed K`).
- A morphism `π : F ⟶ F''` is locally surjective if for every open `U`, section `s : F''(U)`,
  and point `x ∈ U`, there exist an open neighborhood `V ≤ U` of `x` and `t : F(V)` mapping to
  `s|_V`.
- We formalize the core flasque-resolution and proper-functoriality engine behind Sella's
  compactly supported sheaf cohomology argument:
  1. **Left exactness of `Γ_c`:** For any short exact sequence of sheaves `0 → F' →[ι] F →[π] F''`
     (with `ι` sectionwise injective and `ker π_U = range ι_U` for every open `U`),
     `ι_⊤` restricts to an injective homomorphism `Γ_c(F') →+ Γ_c(F)` whose image is the kernel
     of `π_⊤ : Γ_c(F) →+ Γ_c(F'')`.
  2. **Flasque surjectivity (support-preserving) and flasqueness of quotients:** If in addition
     `F'` is flasque and `π` is locally surjective, then every global section of `F''` vanishing
     outside a compact closed `K` lifts to a global section of `F` vanishing outside `K` (in
     particular `π_⊤ : Γ_c(F) →+ Γ_c(F'')` is surjective), and if `F` is also flasque then `F''`
     is flasque.
  3. **Canonical flasque Godement degree-0 embedding:** For every space `X : TopCat.{u}` and
     abelian group `A : Type u`, there exist a sheaf `C : TopCat.Sheaf AddCommGrpCat.{u} X` of
     locally constant `A`-valued functions, a flasque sheaf `G : TopCat.Sheaf AddCommGrpCat.{u} X`
     of all `A`-valued functions (with `G(U) ≃+ (U → A)` and `C(U) ≃+ { f : U → A // IsLocallyConstant f }`
     compatibly with restriction), and a sectionwise injective morphism `C ⟶ G`.
  4. **Proper-map functoriality and necessity of properness:** Pullback along proper continuous
     maps `f : C(X, Y)` preserves compactly supported locally constant functions and compactly
     supported functions `Y → A`, and properness is necessary (`ℝ → PUnit` fails to preserve
     `compactSuppLocConst` with `ℤ` coefficients).

What is not stated: the full degree `n ≥ 1` comparison isomorphism
`H^n_{sing,c}(X; A) ≅ H^n_c(X; A_X)` on clc locally compact Hausdorff spaces (Sella's 19-page
argument).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_476443

open CategoryTheory TopologicalSpace

/-- A sheaf of abelian groups on `X` is flasque if every restriction map `F(V) → F(U)` is
surjective. -/
def isFlasque {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) : Prop :=
  ∀ ⦃U V : Opens X⦄ (h : U ≤ V), Function.Surjective (F.obj.map (homOfLE h).op)

/-- The additive subgroup `Γ_c(X, F)` of global sections vanishing outside some compact closed
subset `K ⊆ X`. -/
def compactSupp {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    AddSubgroup (F.obj.obj (Opposite.op ⊤)) where
  carrier := { s | ∃ (K : Set X) (_ : IsCompact K) (hKc : IsClosed K),
    F.obj.map (homOfLE (le_top : (⟨Kᶜ, hKc.isOpen_compl⟩ : Opens X) ≤ ⊤)).op s = 0 }
  zero_mem' := ⟨∅, isCompact_empty, isClosed_empty, map_zero _⟩
  add_mem' := by
    rintro s t ⟨K₁, hK₁, hK₁c, hs⟩ ⟨K₂, hK₂, hK₂c, ht⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, hK₁c.union hK₂c, ?_⟩
    have h1 : (⟨(K₁ ∪ K₂)ᶜ, (hK₁c.union hK₂c).isOpen_compl⟩ : Opens X) ≤ ⟨K₁ᶜ, hK₁c.isOpen_compl⟩ :=
      fun _ hx h => hx (Or.inl h)
    have h2 : (⟨(K₁ ∪ K₂)ᶜ, (hK₁c.union hK₂c).isOpen_compl⟩ : Opens X) ≤ ⟨K₂ᶜ, hK₂c.isOpen_compl⟩ :=
      fun _ hx h => hx (Or.inr h)
    have hs' : F.obj.map (homOfLE (le_top : (⟨(K₁ ∪ K₂)ᶜ, (hK₁c.union hK₂c).isOpen_compl⟩ : Opens X) ≤ ⊤)).op s = 0 := by
      have hc : (homOfLE (le_top : (⟨(K₁ ∪ K₂)ᶜ, (hK₁c.union hK₂c).isOpen_compl⟩ : Opens X) ≤ ⊤)).op =
          (homOfLE (le_top : (⟨K₁ᶜ, hK₁c.isOpen_compl⟩ : Opens X) ≤ ⊤)).op ≫ (homOfLE h1).op :=
        Subsingleton.elim _ _
      rw [hc, F.obj.map_comp]; simp [hs]
    have ht' : F.obj.map (homOfLE (le_top : (⟨(K₁ ∪ K₂)ᶜ, (hK₁c.union hK₂c).isOpen_compl⟩ : Opens X) ≤ ⊤)).op t = 0 := by
      have hc : (homOfLE (le_top : (⟨(K₁ ∪ K₂)ᶜ, (hK₁c.union hK₂c).isOpen_compl⟩ : Opens X) ≤ ⊤)).op =
          (homOfLE (le_top : (⟨K₂ᶜ, hK₂c.isOpen_compl⟩ : Opens X) ≤ ⊤)).op ≫ (homOfLE h2).op :=
        Subsingleton.elim _ _
      rw [hc, F.obj.map_comp]; simp [ht]
    rw [map_add, hs', ht', add_zero]
  neg_mem' := by
    rintro s ⟨K, hK, hKc, hs⟩
    exact ⟨K, hK, hKc, by rw [map_neg, hs, neg_zero]⟩

/-- Local surjectivity of a morphism of sheaves of abelian groups. -/
def isLocallySurjective {X : TopCat.{u}} {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (π : F ⟶ G) : Prop :=
  ∀ (U : Opens X) (s : G.obj.obj (Opposite.op U)) (x : X), x ∈ U →
    ∃ (V : Opens X) (hV : V ≤ U) (_ : x ∈ V) (t : F.obj.obj (Opposite.op V)),
      π.hom.app (Opposite.op V) t = G.obj.map (homOfLE hV).op s

/-- Compactly supported locally constant functions `X → A`. -/
def compactSuppLocConst (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    AddSubgroup (X → A) where
  carrier := { f | IsLocallyConstant f ∧ ∃ K : Set X, IsCompact K ∧ IsClosed K ∧ ∀ x ∉ K, f x = 0 }
  zero_mem' := ⟨IsLocallyConstant.const 0, ∅, isCompact_empty, isClosed_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, K₁, hK₁, hK₁c, h1⟩ ⟨hg, K₂, hK₂, hK₂c, h2⟩
    refine ⟨hf.add hg, K₁ ∪ K₂, hK₁.union hK₂, hK₁c.union hK₂c, fun x hx => ?_⟩
    simp [h1 x fun h => hx (Or.inl h), h2 x fun h => hx (Or.inr h)]
  neg_mem' := by
    rintro f ⟨hf, K, hK, hKc, h1⟩
    exact ⟨hf.neg, K, hK, hKc, fun x hx => by simp [h1 x hx]⟩

/-- Compactly supported (arbitrary) functions `X → A`. -/
def compactSuppFun (X : TopCat.{u}) (A : Type u) [AddCommGroup A] :
    AddSubgroup (X → A) where
  carrier := { f | ∃ K : Set X, IsCompact K ∧ IsClosed K ∧ ∀ x ∉ K, f x = 0 }
  zero_mem' := ⟨∅, isCompact_empty, isClosed_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨K₁, hK₁, hK₁c, h1⟩ ⟨K₂, hK₂, hK₂c, h2⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, hK₁c.union hK₂c, fun x hx => ?_⟩
    simp [h1 x fun h => hx (Or.inl h), h2 x fun h => hx (Or.inr h)]
  neg_mem' := by
    rintro f ⟨K, hK, hKc, h1⟩
    exact ⟨K, hK, hKc, fun x hx => by simp [h1 x hx]⟩

/-- Locally constant functions `U → A` on an open set `U`, as an additive subgroup of `U → A`. -/
def locConstSubgroup {X : TopCat.{u}} (U : Opens X) (A : Type u) [AddCommGroup A] :
    AddSubgroup (U → A) where
  carrier := { f | IsLocallyConstant f }
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg

/-- Left exactness of `Γ_c`, support-preserving surjectivity of `Γ_c` and flasqueness of
quotients for short exact sequences with flasque kernel, existence of the canonical flasque
Godement degree-0 embedding `A_X ↪ G⁰(A)`, contravariant functoriality of `Γ_c` along proper
continuous maps, and necessity of properness (`ℝ → PUnit`). -/
theorem main : (∀ {X : TopCat.{u}} {F' F F'' : TopCat.Sheaf AddCommGrpCat.{u} X} (ι : F' ⟶ F) (π : F ⟶ F''), (∀ U : Opens X, Function.Injective (ι.hom.app (Opposite.op U))) → (∀ (U : Opens X) (x : F.obj.obj (Opposite.op U)), π.hom.app (Opposite.op U) x = 0 ↔ ∃ y : F'.obj.obj (Opposite.op U), ι.hom.app (Opposite.op U) y = x) → (∀ s : F'.obj.obj (Opposite.op ⊤), s ∈ compactSupp F' ↔ ι.hom.app (Opposite.op ⊤) s ∈ compactSupp F) ∧ (∀ s : F.obj.obj (Opposite.op ⊤), s ∈ compactSupp F → π.hom.app (Opposite.op ⊤) s ∈ compactSupp F'') ∧ (∀ s : F.obj.obj (Opposite.op ⊤), s ∈ compactSupp F → (π.hom.app (Opposite.op ⊤) s = 0 ↔ ∃ r ∈ compactSupp F', ι.hom.app (Opposite.op ⊤) r = s))) ∧ (∀ {X : TopCat.{u}} {F' F F'' : TopCat.Sheaf AddCommGrpCat.{u} X} (ι : F' ⟶ F) (π : F ⟶ F''), (∀ U : Opens X, Function.Injective (ι.hom.app (Opposite.op U))) → (∀ (U : Opens X) (x : F.obj.obj (Opposite.op U)), π.hom.app (Opposite.op U) x = 0 ↔ ∃ y : F'.obj.obj (Opposite.op U), ι.hom.app (Opposite.op U) y = x) → isFlasque F' → isLocallySurjective π → (∀ (s : F''.obj.obj (Opposite.op ⊤)) (K : Set X) (hK : IsCompact K) (hKc : IsClosed K), F''.obj.map (homOfLE (le_top : (⟨Kᶜ, hKc.isOpen_compl⟩ : Opens X) ≤ ⊤)).op s = 0 → ∃ t : F.obj.obj (Opposite.op ⊤), π.hom.app (Opposite.op ⊤) t = s ∧ F.obj.map (homOfLE (le_top : (⟨Kᶜ, hKc.isOpen_compl⟩ : Opens X) ≤ ⊤)).op t = 0) ∧ (isFlasque F → isFlasque F'')) ∧ (∀ (A : Type u) [AddCommGroup A] (X : TopCat.{u}), ∃ (C G : TopCat.Sheaf AddCommGrpCat.{u} X) (ι : C ⟶ G), isFlasque G ∧ (∀ U : Opens X, Function.Injective (ι.hom.app (Opposite.op U))) ∧ (∃ eG : ∀ U : Opens X, G.obj.obj (Opposite.op U) ≃+ (U → A), ∀ {U V : Opens X} (h : U ≤ V) (s : G.obj.obj (Opposite.op V)) (x : U), eG U (G.obj.map (homOfLE h).op s) x = eG V s ⟨x.1, h x.2⟩) ∧ (∃ eC : ∀ U : Opens X, C.obj.obj (Opposite.op U) ≃+ locConstSubgroup U A, ∀ {U V : Opens X} (h : U ≤ V) (s : C.obj.obj (Opposite.op V)) (x : U), (eC U (C.obj.map (homOfLE h).op s)).1 x = (eC V s).1 ⟨x.1, h x.2⟩)) ∧ (∀ (A : Type u) [AddCommGroup A] (X Y : TopCat.{u}) (f : C(X, Y)), IsProperMap f → (∀ s ∈ compactSuppLocConst Y A, (fun x => s (f x)) ∈ compactSuppLocConst X A) ∧ (∀ s ∈ compactSuppFun Y A, (fun x => s (f x)) ∈ compactSuppFun X A)) ∧ (∃ (f : C(ℝ, PUnit.{1})) (s : PUnit.{1} → ℤ), s ∈ compactSuppLocConst (TopCat.of PUnit.{1}) ℤ ∧ (fun x => s (f x)) ∉ compactSuppLocConst (TopCat.of ℝ) ℤ) := by sorry

end OMA.S_mo_476443
