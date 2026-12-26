import Mathlib

/-!
# Abstract Bousfield Localization and the Nilpotent Completion Tower of a Group

Source: https://mathoverflow.net/questions/333255

In MathOverflow question 333255, the author recalls Bousfield's theorem (Ann. of
Math. / Topology 1979, Corollary 6.13) comparing `E`-localization `L_E X` with
nilpotent completion `X_E^∧` (the homotopy limit of the nilpotent tower).

This statement formalizes the two exact foundational structures:
1. **Abstract Bousfield localization**: in any category `C` with a class of
   `E`-equivalences `W`, define `IsLocal W Z` (`f^* : (Y ⟶ Z) → (X ⟶ Z)` is
   bijective for all `f ∈ W`) and a localization assignment `(L, η)` with
   `IsLocal W (L X)` and `W (η X)`. Then:
   - Universal property: for every `E`-local `Z` and `f : X ⟶ Z`, there exists
     a unique `f̄ : L X ⟶ Z` with `η X ≫ f̄ = f`.
   - Uniqueness: any two `E`-localizations of `X` are connected by a unique
     isomorphism under `X`.
   - `X` is `E`-local iff `η X : X ⟶ L X` is an isomorphism.
   - Idempotence: `η (L X)` is an isomorphism.
   - Functoriality & detection: `L` extends to a functor `C ⥤ C` making `η`
     natural, and `W f ↔ IsIso (L.map f)` (whenever `W` satisfies 2-of-3 and
     contains isomorphisms).
2. **Nilpotent completion tower of a group `G`**: defining the lower central
   series `lcs G 0 = ⊤`, `lcs G (s + 1) = ⁅lcs G s, ⊤⁆`, each `lcs G s` is a
   normal antitone subgroup, `G ⧸ lcs G s` is nilpotent (`lcs (G ⧸ lcs G s) s = ⊥`),
   and for the inverse limit `nilpComp G = lim_s (G ⧸ lcs G s)`:
   - The canonical homomorphism `ι : G →* nilpComp G` has kernel `⨅ s, lcs G s`.
   - If `lcs G c = ⊥` (i.e., `G` is nilpotent of class `≤ c`), then `ι` is a
     group isomorphism `G ≃* nilpComp G`.

What is not stated: the chromatic/Adams spectral sequence vanishing hypotheses
of Bousfield's Corollary 6.13 and an updated list of ring spectra `E`.

Credit: @yhay81
-/

namespace OMA.S_mo_333255

open CategoryTheory

universe u v

/-- An object `Z` is `W`-local if precomposition by every morphism in `W` is bijective. -/
def IsLocal {C : Type u} [Category.{v} C]
    (W : ∀ {X Y : C}, (X ⟶ Y) → Prop) (Z : C) : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), W f → Function.Bijective (fun g : Y ⟶ Z => f ≫ g)

/-- A `W`-localization assignment `(L, η)` on `C`. -/
structure IsLocalization {C : Type u} [Category.{v} C]
    (W : ∀ {X Y : C}, (X ⟶ Y) → Prop) (L : C → C) (η : ∀ X : C, X ⟶ L X) : Prop where
  isLocal : ∀ X : C, IsLocal W (L X)
  isEquiv : ∀ X : C, W (η X)

/-- Lower central series `Γ_0(G) = ⊤`, `Γ_{s+1}(G) = ⁅Γ_s(G), ⊤⁆`. -/
def lcs (G : Type u) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | s + 1 => ⁅lcs G s, (⊤ : Subgroup G)⁆

instance lcsNormal (G : Type u) [Group G] : ∀ s : ℕ, (lcs G s).Normal
  | 0 => Subgroup.normal_top
  | s + 1 => by
    let : (lcs G s).Normal := lcsNormal G s
    exact Subgroup.commutator_normal (lcs G s) (⊤ : Subgroup G)

/-- Transition homomorphism `G ⧸ Γ_{s+1}(G) →* G ⧸ Γ_s(G)`. -/
def lcsProj (G : Type u) [Group G] (s : ℕ) : (G ⧸ lcs G (s + 1)) →* (G ⧸ lcs G s) :=
  QuotientGroup.map (lcs G (s + 1)) (lcs G s) (MonoidHom.id G) (by
    intro x hx
    change x ∈ ⁅lcs G s, (⊤ : Subgroup G)⁆ at hx
    have hle : ⁅lcs G s, (⊤ : Subgroup G)⁆ ≤ lcs G s := by
      rw [Subgroup.commutator_le]
      intro a ha b _
      haveI : (lcs G s).Normal := lcsNormal G s
      have hb : b * a⁻¹ * b⁻¹ ∈ lcs G s :=
        Subgroup.Normal.conj_mem inferInstance a⁻¹ ((lcs G s).inv_mem ha) b
      simpa [commutatorElement_def, mul_assoc] using (lcs G s).mul_mem ha hb
    exact hle hx)

/-- The nilpotent completion `lim_s (G ⧸ Γ_s(G))` of a group `G`. -/
def NilpComp (G : Type u) [Group G] : Type u :=
  { x : ∀ s : ℕ, G ⧸ lcs G s // ∀ s : ℕ, lcsProj G s (x (s + 1)) = x s }

instance nilpCompGroup (G : Type u) [Group G] : Group (NilpComp G) where
  mul x y := ⟨fun s => x.1 s * y.1 s, fun s => by rw [map_mul, x.2 s, y.2 s]⟩
  one := ⟨fun _ => 1, fun s => map_one _⟩
  inv x := ⟨fun s => (x.1 s)⁻¹, fun s => by rw [map_inv, x.2 s]⟩
  mul_assoc _ _ _ := Subtype.ext (funext fun _ => mul_assoc _ _ _)
  one_mul _ := Subtype.ext (funext fun _ => one_mul _)
  mul_one _ := Subtype.ext (funext fun _ => mul_one _)
  inv_mul_cancel _ := Subtype.ext (funext fun _ => inv_mul_cancel _)

/-- Canonical homomorphism `G →* NilpComp G`. -/
def toNilpComp (G : Type u) [Group G] : G →* NilpComp G where
  toFun g := ⟨fun s => QuotientGroup.mk g, fun _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ => rfl)

theorem main : (∀ {C : Type u} [Category.{v} C] (W : ∀ {X Y : C}, (X ⟶ Y) → Prop) (L : C → C) (η : ∀ X : C, X ⟶ L X), IsLocalization W L η → (∀ {X Z : C}, IsLocal W Z → ∀ f : X ⟶ Z, ∃! fbar : L X ⟶ Z, η X ≫ fbar = f) ∧ (∀ (X Z : C) (ζ : X ⟶ Z), IsLocal W Z → W ζ → ∃! e : L X ⟶ Z, IsIso e ∧ η X ≫ e = ζ) ∧ (∀ X : C, IsLocal W X ↔ IsIso (η X)) ∧ (∀ X : C, IsIso (η (L X))) ∧ (∀ (ht3 : (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g)) ∧ (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W (f ≫ g) → W g) ∧ (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W g → W (f ≫ g) → W f) ∧ (∀ {X Y : C} (f : X ⟶ Y), IsIso f → W f)), ∃ (F : C ⥤ C) (hobj : ∀ X, F.obj X = L X), (∀ {X Y} (f : X ⟶ Y), η X ≫ eqToHom (hobj X).symm ≫ F.map f ≫ eqToHom (hobj Y) = f ≫ η Y) ∧ (∀ {X Y} (f : X ⟶ Y), W f ↔ IsIso (F.map f)))) ∧ (∀ (G : Type u) [Group G], (∀ s : ℕ, lcs G (s + 1) ≤ lcs G s) ∧ (∀ s : ℕ, lcs (G ⧸ lcs G s) s = ⊥) ∧ (toNilpComp G).ker = ⨅ s : ℕ, lcs G s ∧ (∀ c : ℕ, lcs G c = ⊥ → Function.Bijective (toNilpComp G))) := by sorry

end OMA.S_mo_333255
