import Mathlib

/-!
# Chern characters and Hodge pieces under homological mirror symmetry

Source: https://mathoverflow.net/questions/341747

Question 2 asks whether the square of Chern characters attached to an equivalence D Fuk(X) ≃ D^b Coh(Y) commutes,
and a last question whether the isomorphism on HH_0 can respect the Hodge decompositions.

For a ℂ-linear triangulated category D, K₀ D is the Grothendieck group of distinguished triangles, and Tr D is the
universal receptacle of ℂ-linear traces that are additive on triangles: the sum of all End(E) modulo
fg = gf and id_B = id_A + id_C for distinguished triangles A → B → C. The Chern character sends [E] to the class
of id_E. Every theory with these properties, HH_0 of an enhancement in particular, receives a map from Tr D.

main: (1) the Chern character square of every ℂ-linear triangulated functor commutes, and for an equivalence both
horizontal maps are isomorphisms.
(2) Let HX = ⨁ H^{p,3-p}(X), p = 0..3, with the complex conjugation c exchanging the pieces p and 3 - p, and let
HY = ⨁ H^{q,q}(Y). Let rX, rY realize traces in HX, HY, and let Φ : HX ≃ HY be compatible with the equivalence F.
If the Chern characters of the objects of D Fuk(X) are real (Question 1: they are classes of Lagrangian cycles),
and some object of D^b Coh(Y), such as a skyscraper sheaf, has nonzero Chern character in a single H^{q,q}(Y),
then no Hodge piece of X contains the preimage of that H^{q,q}(Y); in particular Φ does not carry the Hodge
pieces of X onto Hodge pieces of Y.
-/

namespace OMA.S_mo_341747

open CategoryTheory Pretriangulated DirectSum

universe v u

section
variable (D : Type u) [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The relations of the Grothendieck group. -/
noncomputable def k0Rel : AddSubgroup (D →₀ ℤ) :=
  AddSubgroup.closure {x | ∃ T ∈ distTriang D,
    x = Finsupp.single T.obj₂ 1 - Finsupp.single T.obj₁ 1 - Finsupp.single T.obj₃ 1}

/-- The Grothendieck group of a triangulated category. -/
abbrev K₀ : Type u := (D →₀ ℤ) ⧸ k0Rel D

variable [Linear ℂ D]

open Classical in
/-- The relations of the universal additive trace. -/
noncomputable def trRel : Submodule ℂ (⨁ E : D, (E ⟶ E)) :=
  Submodule.span ℂ
    ({x | ∃ (A B : D) (f : A ⟶ B) (g : B ⟶ A),
        x = lof ℂ D (fun E => (E ⟶ E)) A (f ≫ g) - lof ℂ D (fun E => (E ⟶ E)) B (g ≫ f)} ∪
     {x | ∃ T ∈ distTriang D, x = lof ℂ D (fun E => (E ⟶ E)) T.obj₂ (𝟙 _) -
        lof ℂ D (fun E => (E ⟶ E)) T.obj₁ (𝟙 _) - lof ℂ D (fun E => (E ⟶ E)) T.obj₃ (𝟙 _)})

/-- The universal additive trace space. -/
abbrev Tr : Type (max u v) := (⨁ E : D, (E ⟶ E)) ⧸ trRel D

variable {D}

open Classical in
/-- The trace class of an endomorphism. -/
noncomputable def tr {E : D} (f : E ⟶ E) : Tr D := Submodule.Quotient.mk (lof ℂ D (fun E => (E ⟶ E)) E f)

/-- The class of an object in the Grothendieck group. -/
noncomputable def cls (E : D) : K₀ D := QuotientAddGroup.mk (Finsupp.single E 1)
end

/-- ch is a Chern character: additive on K₀ with ch [E] = tr (id_E). -/
def IsChern {D : Type u} [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear ℂ D] (ch : K₀ D →+ Tr D) : Prop :=
  ∀ E : D, ch (cls E) = tr (𝟙 E)

theorem main :
    -- the Chern character exists and is unique
    (∀ (D : Type u) [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear ℂ D],
      ∃! ch : K₀ D →+ Tr D, IsChern ch) ∧
    ∀ (D D' : Type u) [Category.{v} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear ℂ D]
      [Category.{v} D'] [Preadditive D'] [Limits.HasZeroObject D'] [HasShift D' ℤ]
      [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [Linear ℂ D']
      (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated] [F.Additive] [F.Linear ℂ],
      -- (1) the induced maps and the commutative square
      ∃ (F₀ : K₀ D →+ K₀ D') (FT : Tr D →ₗ[ℂ] Tr D'),
        (∀ E, F₀ (cls E) = cls (F.obj E)) ∧ (∀ (E : D) (f : E ⟶ E), FT (tr f) = tr (F.map f)) ∧
        (∀ (ch : K₀ D →+ Tr D) (ch' : K₀ D' →+ Tr D'), IsChern ch → IsChern ch' →
          ∀ x, FT (ch x) = ch' (F₀ x)) ∧
        (F.IsEquivalence → Function.Bijective F₀ ∧ Function.Bijective FT) ∧
        -- (2) the Hodge decompositions are not respected
        ∀ (HX HY : Type) [AddCommGroup HX] [Module ℂ HX] [AddCommGroup HY] [Module ℂ HY]
          (P : Fin 4 → Submodule ℂ HX) (Q : Fin 4 → Submodule ℂ HY)
          (c : HX →ₛₗ[starRingEnd ℂ] HX) (rX : Tr D →ₗ[ℂ] HX) (rY : Tr D' →ₗ[ℂ] HY) (Φ : HX ≃ₗ[ℂ] HY),
          DirectSum.IsInternal P → DirectSum.IsInternal Q → (∀ p, ∀ x ∈ P p, c x ∈ P (Fin.rev p)) →
          (∀ x, Φ (rX x) = rY (FT x)) → F.IsEquivalence →
          (∀ L : D, c (rX (tr (𝟙 L))) = rX (tr (𝟙 L))) →
          ∀ (O : D') (q : Fin 4), rY (tr (𝟙 O)) ∈ Q q → rY (tr (𝟙 O)) ≠ 0 →
          (∀ p, ¬ (Q q).comap (Φ : HX →ₗ[ℂ] HY) ≤ P p) ∧
          ¬ ∀ p, ∃ q', (P p).map (Φ : HX →ₗ[ℂ] HY) = Q q' := by
  sorry

end OMA.S_mo_341747
