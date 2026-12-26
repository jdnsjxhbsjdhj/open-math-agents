import Mathlib

/-!
# A smooth topos containing complex analytic domains

Source: https://mathoverflow.net/questions/228977
Credit: @Kay0k1

The post asks about models of synthetic differential geometry that contain complex analytic
geometry. This file writes down one concrete model and states its basic properties.

The site. Its objects are pairs of an open subset U of some complex affine space of dimension n
and a number k. The pair stands for the product of U with k copies of the first order
infinitesimal line D. Its algebra of functions is obtained from the algebra of holomorphic
functions on U by adjoining k times an element of square zero. A morphism from X to Y is an
algebra homomorphism from functions on Y to functions on X which carries each point of X to a
point of Y. The topos is the category of presheaves of sets on this small category.

The line is the presheaf of all functions, and D is the subpresheaf of functions of square zero.

The theorem states:
1. Open subsets of complex affine spaces, of all dimensions, with holomorphic maps, embed fully
   faithfully in the topos.
2. The line is the image of the complex plane under this embedding.
3. Raising k by one is the same as taking the product with D.
4. The Kock-Lawvere axiom holds: every map from D to the line, in any stage X of the topos,
   has the form d ↦ a + b d for unique functions a and b on X.

Scope: affine charts and first order infinitesimals. Complex manifolds that are not open subsets
of affine space, the sheaf condition for open covers, and infinitesimals of higher order are not
treated.
-/

namespace OMA.S_mo_228977

open CategoryTheory Opposite TopologicalSpace

noncomputable section

/-- An open subset of a complex affine space. -/
structure Dom where
  n : ℕ
  U : Opens (Fin n → ℂ)

/-- The algebra of holomorphic functions on `M`. -/
def Hol (M : Dom) : Subalgebra ℂ (M.U → ℂ) where
  carrier := {g | ∃ G : (Fin M.n → ℂ) → ℂ, DifferentiableOn ℂ G M.U ∧ ∀ u : M.U, G u = g u}
  mul_mem' := by
    rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
    exact ⟨fun z => A z * B z, hA.mul hB, fun u => congrArg₂ (· * ·) (ha u) (hb u)⟩
  add_mem' := by
    rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩
    exact ⟨fun z => A z + B z, hA.add hB, fun u => congrArg₂ (· + ·) (ha u) (hb u)⟩
  algebraMap_mem' r := ⟨fun _ => r, differentiableOn_const r, fun _ => rfl⟩

/-- The coordinate functions on `M`. -/
def coord (M : Dom) (i : Fin M.n) : Hol M :=
  ⟨fun u => (u : Fin M.n → ℂ) i, fun z => z i, (differentiable_apply i).differentiableOn,
    fun _ => rfl⟩

/-- Holomorphic maps: all components are holomorphic functions. -/
def HolMap (M N : Dom) : Type :=
  {f : M.U → N.U // ∀ i, (fun u => (f u : Fin N.n → ℂ) i) ∈ Hol M}

/-- Composition of holomorphic functions on `N` with a holomorphic map from `M` to `N`. -/
def pull {M N : Dom} (f : HolMap M N) : Hol N →ₐ[ℂ] Hol M where
  toFun h := ⟨fun u => h.1 (f.1 u), by
    obtain ⟨G, hG, hg⟩ := h.2
    choose F hF hf using f.2
    have key : ∀ u : M.U, (fun i => F i u) = (f.1 u : Fin N.n → ℂ) :=
      fun u => funext fun i => hf i u
    refine ⟨fun z => G (fun i => F i z), hG.comp (differentiableOn_pi.2 hF) ?_, fun u => ?_⟩
    · intro z hz
      show (fun i => F i z) ∈ (N.U : Set (Fin N.n → ℂ))
      rw [key ⟨z, hz⟩]
      exact (f.1 ⟨z, hz⟩).2
    · show G (fun i => F i u) = h.1 (f.1 u)
      rw [key u, hg]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The category of open subsets of complex affine spaces and holomorphic maps. -/
instance : Category Dom where
  Hom := HolMap
  id M := ⟨id, fun i => (coord M i).2⟩
  comp f g := ⟨g.1 ∘ f.1, fun i => (pull f ⟨_, g.2 i⟩).2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A commutative complex algebra with a family of points indexed by `I`. -/
structure PointedAlg (I : Type) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra ℂ carrier]
  ev : I → carrier →ₐ[ℂ] ℂ

instance {I : Type} (P : PointedAlg I) : CommRing P.carrier := P.ring

instance {I : Type} (P : PointedAlg I) : Algebra ℂ P.carrier := P.alg

/-- Adjoin an element of square zero, keeping the points. -/
def PointedAlg.thicken {I : Type} (P : PointedAlg I) : PointedAlg I where
  carrier := DualNumber P.carrier
  ev u := (P.ev u).comp (TrivSqZeroExt.fstHom ℂ P.carrier P.carrier)

/-- Holomorphic functions on `M` with `k` additional variables of square zero. -/
def functions (M : Dom) : ℕ → PointedAlg M.U
  | 0 => { carrier := Hol M, ev := fun u => (Pi.evalAlgHom ℂ (fun _ => ℂ) u).comp (Hol M).val }
  | k + 1 => (functions M k).thicken

/-- The object `base × D^order` of the site. -/
structure Thick where
  base : Dom
  order : ℕ

/-- The algebra of functions on an object of the site. -/
abbrev Thick.fn (X : Thick) : PointedAlg X.base.U := functions X.base X.order

/-- The site: morphisms are algebra homomorphisms carrying points to points. -/
instance : Category Thick where
  Hom X Y := {φ : Y.fn.carrier →ₐ[ℂ] X.fn.carrier //
    ∀ u : X.base.U, ∃ v : Y.base.U, (X.fn.ev u).comp φ = Y.fn.ev v}
  id X := ⟨AlgHom.id ℂ _, fun u => ⟨u, rfl⟩⟩
  comp f g := ⟨f.1.comp g.1, fun u => by
    obtain ⟨v, hv⟩ := f.2 u
    obtain ⟨w, hw⟩ := g.2 v
    exact ⟨w, by rw [← AlgHom.comp_assoc, hv, hw]⟩⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The inclusion of ordinary domains in the site. -/
def embed : Dom ⥤ Thick where
  obj M := ⟨M, 0⟩
  map f := ⟨pull f, fun u => ⟨f.1 u, rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The line: the presheaf of all functions. -/
def line : Thickᵒᵖ ⥤ Type where
  obj X := X.unop.fn.carrier
  map f := TypeCat.ofHom fun a => f.unop.1 a
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The infinitesimal line `D`: the presheaf of functions of square zero. -/
def infinitesimals : Thickᵒᵖ ⥤ Type where
  obj X := {d : X.unop.fn.carrier // d * d = 0}
  map f := TypeCat.ofHom fun d => ⟨f.unop.1 d.1, by rw [← map_mul, d.2, map_zero]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The complex plane as an object of `Dom`. -/
def plane : Dom := ⟨1, ⊤⟩

theorem main :
    (embed ⋙ yoneda).Full ∧ (embed ⋙ yoneda).Faithful ∧
    Nonempty ((embed ⋙ yoneda).obj plane ≅ line) ∧
    (∀ (M : Dom) (k : ℕ), Nonempty (yoneda.obj (⟨M, k + 1⟩ : Thick) ≅
      FunctorToTypes.prod (yoneda.obj (⟨M, k⟩ : Thick)) infinitesimals)) ∧
    (∀ (X : Thick) (τ : FunctorToTypes.prod (yoneda.obj X) infinitesimals ⟶ line),
      ∃! p : X.fn.carrier × X.fn.carrier,
        ∀ (Y : Thick) (f : Y ⟶ X) (d : infinitesimals.obj (op Y)),
          τ.app (op Y) (f, d) = f.1 p.1 + f.1 p.2 * d.1) := by
  sorry

end

end OMA.S_mo_228977
