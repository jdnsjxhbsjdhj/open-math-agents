import Mathlib.Init

namespace OMA.S_mo_442101

/-- A category structure, modeling ambient categories of framed 1D bordisms / target objects. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom A B → Hom B C → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id A) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {A B : C.Obj}, C.Hom A B → D.Hom (obj A) (obj B)
  map_id : ∀ A : C.Obj, map (C.id A) = D.id (obj A)
  map_comp : ∀ {A B X : C.Obj} (f : C.Hom A B) (g : C.Hom B X),
    map (C.comp f g) = D.comp (map f) (map g)

/-- A dual/right-adjoint datum `(R, coev, ev)` for `L` satisfying the two
    1D cobordism zig-zag (triangle) identities. -/
structure DualAdj {C D : Cat} (L : Functor C D) where
  R : Functor D C
  coev : ∀ A : C.Obj, C.Hom A (R.obj (L.obj A))
  ev : ∀ B : D.Obj, D.Hom (L.obj (R.obj B)) B
  coev_nat : ∀ {A₁ A₂ : C.Obj} (f : C.Hom A₁ A₂),
    C.comp f (coev A₂) = C.comp (coev A₁) (R.map (L.map f))
  ev_nat : ∀ {B₁ B₂ : D.Obj} (g : D.Hom B₁ B₂),
    D.comp (L.map (R.map g)) (ev B₂) = D.comp (ev B₁) g
  zig_left : ∀ A : C.Obj,
    D.comp (L.map (coev A)) (ev (L.obj A)) = D.id (L.obj A)
  zig_right : ∀ B : D.Obj,
    C.comp (coev (R.obj B)) (R.map (ev B)) = C.id (R.obj B)

/-- Uniqueness of duals/adjoints up to unique isomorphism (the algebraic core of the
    1-dimensional Cobordism Hypothesis): any two dual data `d₁, d₂` for `L` are
    connected by a unique family of mutually inverse isomorphisms preserving `ev` and `coev`. -/
theorem main :
    ∀ {C D : Cat} (L : Functor C D) (d₁ d₂ : DualAdj L),
    ∃ (φ : ∀ B : D.Obj, C.Hom (d₁.R.obj B) (d₂.R.obj B))
      (ψ : ∀ B : D.Obj, C.Hom (d₂.R.obj B) (d₁.R.obj B)),
      (∀ B, C.comp (φ B) (ψ B) = C.id (d₁.R.obj B)) ∧
      (∀ B, C.comp (ψ B) (φ B) = C.id (d₂.R.obj B)) ∧
      (∀ B, D.comp (L.map (φ B)) (d₂.ev B) = d₁.ev B) ∧
      (∀ A, C.comp (d₁.coev A) (φ (L.obj A)) = d₂.coev A) ∧
      (∀ (B : D.Obj) (θ : C.Hom (d₁.R.obj B) (d₂.R.obj B)),
        D.comp (L.map θ) (d₂.ev B) = d₁.ev B → θ = φ B) := by
  sorry

end OMA.S_mo_442101
