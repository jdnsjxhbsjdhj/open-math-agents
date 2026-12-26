import Mathlib

/-!
# Beilinson's Lemma 1.9 and the `RHom` formula for mixed Hodge complexes (Lemma 1.7)

Source: https://mathoverflow.net/questions/497354
Reference: A. A. Beilinson, *Notes on absolute Hodge cohomology*, Contemp. Math. 55.1 (1986),
Lemmas 1.7 and 1.9.

Let `F` (bounded below) and `G` (bounded) be complexes of mixed Hodge structures. Over the
filtered category `I` of quasi-isomorphisms `F → F'` under `F`, one has two diagrams
`A, B` of `ℤ`-graded cochain complexes of abelian groups representing
`A(F') = Γ̃_H^0 Hom(G, F')` and `B(F') = Γ̃_H^1 Hom(G, F')`,
together with a natural cochain map `φ : A → B` representing `φ₁ - φ₂`.
Then:
* `Hom(G, F')` is modeled by the degreewise kernel complex `kerComplex (φ_i)` of `φ_i`,
* `Γ̃_H Hom(G, F')` is modeled by the shifted mapping cone `coneShiftComplex (φ_i) = Cone(φ_i)[-1]`,
  with degree `n` equal to `A_i^n × B_i^{n-1}` and differential `d(a, b) = (d a, φ_i(a) - d b)`.

Beilinson's Lemma 1.9 states that for every index `i : I`, every degree `j : ℤ`, and every
`x ∈ B_i^j`, there exist an index `i' : I`, a morphism `α : i ⟶ i'`, and `y ∈ A_{i'}^j`
such that `φ_{i'}(y) = α(x)`.

This theorem formalizes the filtered-colimit deduction of Lemma 1.7 from Lemma 1.9:
1. Under Lemma 1.9, the induced map `colim φ : colim A → colim B` is degreewise surjective,
   so the canonical map `colim ker(φ_i) → colim Cone(φ_i)[-1]` is a quasi-isomorphism.
2. If in addition all transition maps on `Cone(φ_i)[-1]` are quasi-isomorphisms (reflecting
   the fact that `Γ̃_H Hom(G, -)` preserves quasi-isomorphisms), then for every `i₀ : I`
   (representing `id_F : F → F`), the canonical map `Cone(φ_{i₀})[-1] → colim Cone(φ_i)[-1]`
   is a quasi-isomorphism, yielding an additive isomorphism
   `H^n(Cone(φ_{i₀})[-1]) ≃+ H^n(colim ker(φ_i))` in every degree `n : ℤ`.
-/

namespace OMA.S_mo_497354

universe u

open CategoryTheory CategoryTheory.Limits

/-- Transport an element of a `ℤ`-graded family of abelian groups along an equality of degrees. -/
def castAddEquiv {α : ℤ → Type u} [∀ n, AddCommGroup (α n)] {i j : ℤ} (h : i = j) :
    α i ≃+ α j :=
  h ▸ AddEquiv.refl (α i)

/-- A `ℤ`-graded cochain complex of abelian groups. -/
structure ZComplex where
  /-- The abelian group in degree `n`. -/
  X : ℤ → Type u
  /-- Each degree carries an `AddCommGroup` structure. -/
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  /-- The differential `d^n : X^n → X^{n+1}`. -/
  d : ∀ n, X n →+ X (n + 1)
  /-- `d^{n+1} ∘ d^n = 0`. -/
  d_sq : ∀ n x, d (n + 1) (d n x) = 0

instance (C : ZComplex.{u}) (n : ℤ) : AddCommGroup (C.X n) := C.addCommGroup n

/-- The differential arriving in degree `n`, i.e., `d^{n-1} : X^{n-1} → X^n`. -/
def ZComplex.dPrev (C : ZComplex.{u}) (n : ℤ) : C.X (n - 1) →+ C.X n :=
  (castAddEquiv (α := C.X) (sub_add_cancel n 1)).toAddMonoidHom.comp (C.d (n - 1))

/-- A morphism (cochain map) between `ℤ`-graded cochain complexes. -/
structure ZComplexHom (C D : ZComplex.{u}) where
  /-- The degreewise group homomorphism. -/
  map : ∀ n, C.X n →+ D.X n
  /-- Commutativity with the differentials. -/
  comm : ∀ n x, map (n + 1) (C.d n x) = D.d n (map n x)

/-- The subgroup of `n`-cocycles `ker(d^n)`. -/
def ZComplex.cocycles (C : ZComplex.{u}) (n : ℤ) : AddSubgroup (C.X n) :=
  (C.d n).ker

/-- The subgroup of `n`-coboundaries inside the `n`-cocycles. -/
def ZComplex.coboundaries (C : ZComplex.{u}) (n : ℤ) : AddSubgroup (C.cocycles n) where
  carrier := { z | ∃ y : C.X (n - 1), C.dPrev n y = z.1 }
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]; rfl⟩
  neg_mem' := by
    rintro _ ⟨y, hy⟩
    exact ⟨-y, by rw [map_neg, hy]; rfl⟩

/-- The `n`-th cohomology group `H^n(C) = ker(d^n) / im(d^{n-1})`. -/
abbrev ZComplex.Cohomology (C : ZComplex.{u}) (n : ℤ) : Type u :=
  C.cocycles n ⧸ C.coboundaries n

/-- A cochain map induces a homomorphism on `n`-th cohomology. -/
def ZComplexHom.cohomologyMap {C D : ZComplex.{u}} (f : ZComplexHom C D) (n : ℤ) :
    C.Cohomology n →+ D.Cohomology n :=
  QuotientAddGroup.map (C.coboundaries n) (D.coboundaries n)
    { toFun := fun z => ⟨f.map n z.1, by
        change D.d n (f.map n z.1) = 0
        rw [← f.comm, z.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
    (by
      rintro z ⟨y, hy⟩
      refine ⟨f.map (n - 1) y, ?_⟩
      change D.dPrev n (f.map (n - 1) y) = f.map n z.1
      rw [← hy]
      change castAddEquiv (α := D.X) (sub_add_cancel n 1) (D.d (n - 1) (f.map (n - 1) y)) =
        f.map n (castAddEquiv (α := C.X) (sub_add_cancel n 1) (C.d (n - 1) y))
      have hc : ∀ (k : ℤ) (hk : n - 1 + 1 = k) (w : C.X (n - 1 + 1)),
          f.map k (castAddEquiv (α := C.X) hk w) =
            castAddEquiv (α := D.X) hk (f.map (n - 1 + 1) w) := by
        rintro _ rfl w; rfl
      rw [hc n (sub_add_cancel n 1) (C.d (n - 1) y), f.comm (n - 1) y])

/-- A cochain map is a quasi-isomorphism if it induces a bijection on cohomology in every degree. -/
def IsQuasiIso {C D : ZComplex.{u}} (f : ZComplexHom C D) : Prop :=
  ∀ n : ℤ, Function.Bijective (f.cohomologyMap n)

/-- The degreewise kernel complex `ker(f)` of a cochain map `f : A → B`. -/
def kerComplex {A B : ZComplex.{u}} (f : ZComplexHom A B) : ZComplex.{u} where
  X n := (f.map n).ker
  d n := {
    toFun := fun x => ⟨A.d n x.1, by
      change f.map (n + 1) (A.d n x.1) = 0
      rw [f.comm n x.1, x.2, map_zero]⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
  }
  d_sq n x := Subtype.ext (A.d_sq n x.1)

/-- The shifted mapping cone `Cone(f)[-1]` of a cochain map `f : A → B`,
with degree `n` given by `A^n × B^{n-1}` and differential `d(a, b) = (d a, f(a) - d b)`. -/
def coneShiftComplex {A B : ZComplex.{u}} (f : ZComplexHom A B) : ZComplex.{u} where
  X n := A.X n × B.X (n - 1)
  d n := {
    toFun := fun p => (A.d n p.1,
      castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm (f.map n p.1 - B.dPrev n p.2))
    map_zero' := Prod.ext (map_zero _) (by simp)
    map_add' := fun p q => Prod.ext (map_add _ p.1 q.1) (by
      change castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm
          (f.map n (p.1 + q.1) - B.dPrev n (p.2 + q.2)) =
        castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm (f.map n p.1 - B.dPrev n p.2) +
          castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm (f.map n q.1 - B.dPrev n q.2)
      rw [← map_add, map_add, map_add, sub_add_sub_comm])
  }
  d_sq n p := by
    apply Prod.ext
    · exact A.d_sq n p.1
    · have hcomm : f.map (n + 1) (A.d n p.1) = B.d n (f.map n p.1) := f.comm n p.1
      have hprev : B.dPrev (n + 1)
          (castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm (f.map n p.1 - B.dPrev n p.2)) =
          B.d n (f.map n p.1 - B.dPrev n p.2) := by
        change castAddEquiv (α := B.X) (sub_add_cancel (n + 1) 1)
          (B.d (n + 1 - 1) (castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm
            (f.map n p.1 - B.dPrev n p.2))) = _
        have hc : ∀ (k : ℤ) (hk : n = k) (y : B.X n),
            castAddEquiv (α := B.X) (by omega : k + 1 = n + 1)
              (B.d k (castAddEquiv (α := B.X) hk y)) = B.d n y := by
          rintro _ rfl y; rfl
        exact hc (n + 1 - 1) (add_sub_cancel_right n 1).symm (f.map n p.1 - B.dPrev n p.2)
      have hdsq : B.d n (B.dPrev n p.2) = 0 := by
        change B.d n (castAddEquiv (α := B.X) (sub_add_cancel n 1) (B.d (n - 1) p.2)) = 0
        have hc : ∀ (k : ℤ) (hk : n - 1 + 1 = k) (y : B.X (n - 1 + 1)),
            B.d k (castAddEquiv (α := B.X) hk y) =
              castAddEquiv (α := B.X) (congrArg (· + 1) hk) (B.d (n - 1 + 1) y) := by
          rintro _ rfl y; rfl
        rw [hc n (sub_add_cancel n 1) (B.d (n - 1) p.2), B.d_sq (n - 1) p.2, map_zero]
      change castAddEquiv (α := B.X) (add_sub_cancel_right (n + 1) 1).symm
          (f.map (n + 1) (A.d n p.1) - B.dPrev (n + 1)
            (castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm
              (f.map n p.1 - B.dPrev n p.2))) = 0
      rw [hcomm, hprev, map_sub (B.d n), hdsq, sub_zero, sub_self, map_zero]

/-- The canonical cochain map `ker(f) → Cone(f)[-1]` given by `a ↦ (a, 0)`. -/
def kerToConeShift {A B : ZComplex.{u}} (f : ZComplexHom A B) :
    ZComplexHom (kerComplex f) (coneShiftComplex f) where
  map n := {
    toFun := fun x => (x.1, 0)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
  }
  comm n x := by
    apply Prod.ext
    · rfl
    · change 0 = castAddEquiv (α := B.X) (add_sub_cancel_right n 1).symm (f.map n x.1 - B.dPrev n 0)
      have hx : f.map n x.1 = 0 := x.2
      simp [hx]

/-- A diagram of `ℤ`-graded cochain complexes indexed by a small category `I`. -/
structure ComplexDiagram (I : Type u) [SmallCategory I] where
  /-- The complex at index `i`. -/
  obj : I → ZComplex.{u}
  /-- The transition cochain map for a morphism `α : i ⟶ j`. -/
  map : ∀ {i j : I}, (i ⟶ j) → ZComplexHom (obj i) (obj j)
  /-- Functoriality on identity morphisms. -/
  map_id : ∀ (i : I) (n : ℤ) (x : (obj i).X n), (map (𝟙 i)).map n x = x
  /-- Functoriality on composition. -/
  map_comp : ∀ {i j k : I} (α : i ⟶ j) (β : j ⟶ k) (n : ℤ) (x : (obj i).X n),
    (map (α ≫ β)).map n x = (map β).map n ((map α).map n x)

/-- A natural transformation between diagrams of `ℤ`-graded cochain complexes. -/
structure DiagramHom {I : Type u} [SmallCategory I] (A B : ComplexDiagram.{u} I) where
  /-- The component cochain map at index `i`. -/
  app : ∀ i : I, ZComplexHom (A.obj i) (B.obj i)
  /-- Naturality with respect to morphisms in `I`. -/
  naturality : ∀ {i j : I} (α : i ⟶ j) (n : ℤ) (x : (A.obj i).X n),
    (app j).map n ((A.map α).map n x) = (B.map α).map n ((app i).map n x)

/-- The functor `I ⥤ AddCommGrpCat` given by degree `n` of a `ComplexDiagram`. -/
abbrev ComplexDiagram.degreeFunctor {I : Type u} [SmallCategory I]
    (D : ComplexDiagram.{u} I) (n : ℤ) : I ⥤ AddCommGrpCat.{u} where
  obj i := AddCommGrpCat.of ((D.obj i).X n)
  map α := AddCommGrpCat.ofHom ((D.map α).map n)
  map_id i := by ext x; exact D.map_id i n x
  map_comp α β := by ext x; exact D.map_comp α β n x

/-- The filtered colimit cocone in degree `n` of a `ComplexDiagram`. -/
noncomputable abbrev ComplexDiagram.colimCocone {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) (n : ℤ) : Cocone (D.degreeFunctor n) :=
  AddCommGrpCat.FilteredColimits.colimitCocone.{u, u} (D.degreeFunctor n)

/-- Universal property lift between degreewise filtered colimits of `ComplexDiagram`s. -/
noncomputable def colimLift {I : Type u} [SmallCategory I] [IsFiltered I]
    (D E : ComplexDiagram.{u} I) (m n : ℤ)
    (g : ∀ i : I, (D.obj i).X m →+ (E.obj i).X n)
    (hg : ∀ {i j : I} (α : i ⟶ j) (x : (D.obj i).X m),
      g j ((D.map α).map m x) = (E.map α).map n (g i x)) :
    (D.colimCocone m).pt ⟶ (E.colimCocone n).pt :=
  (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} (D.degreeFunctor m)).desc
    { pt := (E.colimCocone n).pt
      ι := {
        app := fun i => AddCommGrpCat.ofHom (g i) ≫ (E.colimCocone n).ι.app i
        naturality := fun i j α => by
          dsimp
          have hnat := (E.colimCocone n).ι.naturality α
          ext x
          change (E.colimCocone n).ι.app j (g j ((D.map α).map m x)) =
            (E.colimCocone n).ι.app i (g i x)
          rw [hg α x]
          exact ConcreteCategory.congr_hom hnat (g i x)
      } }

/-- The filtered colimit of a `ComplexDiagram` using Mathlib's `AddCommGrpCat.FilteredColimits`. -/
noncomputable def colimComplex {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : ComplexDiagram.{u} I) : ZComplex.{u} where
  X n := ((D.colimCocone n).pt : Type u)
  d n := (colimLift D D n (n + 1) (fun i => (D.obj i).d n)
    (fun α x => ((D.map α).comm n x).symm)).hom
  d_sq n x := by
    have hcomp :
        colimLift D D n (n + 1) (fun i => (D.obj i).d n) (fun α y => ((D.map α).comm n y).symm) ≫
        colimLift D D (n + 1) (n + 1 + 1) (fun i => (D.obj i).d (n + 1))
          (fun α y => ((D.map α).comm (n + 1) y).symm) = 0 := by
      apply (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} (D.degreeFunctor n)).hom_ext
      intro i
      dsimp only [colimLift]
      rw [IsColimit.fac_assoc]
      dsimp only
      rw [Category.assoc, IsColimit.fac, Limits.comp_zero]
      ext y
      change ((D.colimCocone (n + 1 + 1)).ι.app i) ((D.obj i).d (n + 1) ((D.obj i).d n y)) = 0
      rw [(D.obj i).d_sq n y, map_zero]
    exact ConcreteCategory.congr_hom hcomp x

/-- The diagram of kernel complexes `i ↦ ker(φ_i)`. -/
def kerDiagram {I : Type u} [SmallCategory I] {A B : ComplexDiagram.{u} I}
    (φ : DiagramHom A B) : ComplexDiagram.{u} I where
  obj i := kerComplex (φ.app i)
  map α := {
    map := fun n => {
      toFun := fun x => ⟨(A.map α).map n x.1, by
        change (φ.app _).map n ((A.map α).map n x.1) = 0
        rw [φ.naturality, x.2, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
    }
    comm := fun n x => Subtype.ext ((A.map α).comm n x.1)
  }
  map_id i n x := Subtype.ext (A.map_id i n x.1)
  map_comp α β n x := Subtype.ext (A.map_comp α β n x.1)

/-- The diagram of shifted mapping cones `i ↦ Cone(φ_i)[-1]`. -/
def coneShiftDiagram {I : Type u} [SmallCategory I] {A B : ComplexDiagram.{u} I}
    (φ : DiagramHom A B) : ComplexDiagram.{u} I where
  obj i := coneShiftComplex (φ.app i)
  map α := {
    map := fun n => {
      toFun := fun p => ((A.map α).map n p.1, (B.map α).map (n - 1) p.2)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun p q => Prod.ext (map_add _ p.1 q.1) (map_add _ p.2 q.2)
    }
    comm := fun n p => by
      apply Prod.ext
      · exact (A.map α).comm n p.1
      · change (B.map α).map (n + 1 - 1)
            (castAddEquiv (α := (B.obj _).X) (add_sub_cancel_right n 1).symm
              ((φ.app _).map n p.1 - (B.obj _).dPrev n p.2)) =
          castAddEquiv (α := (B.obj _).X) (add_sub_cancel_right n 1).symm
            ((φ.app _).map n ((A.map α).map n p.1) - (B.obj _).dPrev n ((B.map α).map (n - 1) p.2))
        have hc : ∀ (k : ℤ) (hk : n = k) (y : (B.obj _).X n),
            (B.map α).map k (castAddEquiv (α := (B.obj _).X) hk y) =
              castAddEquiv (α := (B.obj _).X) hk ((B.map α).map n y) := by
          rintro _ rfl y; rfl
        have hprev : (B.map α).map n ((B.obj _).dPrev n p.2) =
            (B.obj _).dPrev n ((B.map α).map (n - 1) p.2) := by
          change (B.map α).map n
              (castAddEquiv (α := (B.obj _).X) (sub_add_cancel n 1) ((B.obj _).d (n - 1) p.2)) =
            castAddEquiv (α := (B.obj _).X) (sub_add_cancel n 1)
              ((B.obj _).d (n - 1) ((B.map α).map (n - 1) p.2))
          have hcp : ∀ (k : ℤ) (hk : n - 1 + 1 = k) (w : (B.obj _).X (n - 1 + 1)),
              (B.map α).map k (castAddEquiv (α := (B.obj _).X) hk w) =
                castAddEquiv (α := (B.obj _).X) hk ((B.map α).map (n - 1 + 1) w) := by
            rintro _ rfl w; rfl
          rw [hcp n (sub_add_cancel n 1) ((B.obj _).d (n - 1) p.2), (B.map α).comm (n - 1) p.2]
        rw [hc (n + 1 - 1) (add_sub_cancel_right n 1).symm, map_sub,
          φ.naturality α n p.1, hprev]
  }
  map_id i n p := Prod.ext (A.map_id i n p.1) (B.map_id i (n - 1) p.2)
  map_comp α β n p := Prod.ext (A.map_comp α β n p.1) (B.map_comp α β (n - 1) p.2)

/-- The canonical natural transformation `kerDiagram φ → coneShiftDiagram φ`. -/
def kerToConeShiftDiagram {I : Type u} [SmallCategory I] {A B : ComplexDiagram.{u} I}
    (φ : DiagramHom A B) : DiagramHom (kerDiagram φ) (coneShiftDiagram φ) where
  app i := kerToConeShift (φ.app i)
  naturality _ _ _ := Prod.ext rfl (map_zero _).symm

/-- The induced cochain map `colim_I A → colim_I B` from a natural transformation `φ : A → B`. -/
noncomputable def colimMap {I : Type u} [SmallCategory I] [IsFiltered I]
    {A B : ComplexDiagram.{u} I} (φ : DiagramHom A B) :
    ZComplexHom (colimComplex A) (colimComplex B) where
  map n := (colimLift A B n n (fun i => (φ.app i).map n) (fun α x => φ.naturality α n x)).hom
  comm n x := by
    have hcomp :
        colimLift A A n (n + 1) (fun i => (A.obj i).d n) (fun α y => ((A.map α).comm n y).symm) ≫
        colimLift A B (n + 1) (n + 1) (fun i => (φ.app i).map (n + 1))
          (fun α y => φ.naturality α (n + 1) y) =
        colimLift A B n n (fun i => (φ.app i).map n) (fun α y => φ.naturality α n y) ≫
        colimLift B B n (n + 1) (fun i => (B.obj i).d n) (fun α y => ((B.map α).comm n y).symm) := by
      apply (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} (A.degreeFunctor n)).hom_ext
      intro i
      dsimp only [colimLift]
      rw [IsColimit.fac_assoc]
      dsimp only
      rw [Category.assoc, IsColimit.fac, IsColimit.fac_assoc]
      dsimp only
      rw [Category.assoc, IsColimit.fac]
      ext y
      change ((B.colimCocone (n + 1)).ι.app i) ((φ.app i).map (n + 1) ((A.obj i).d n y)) =
        ((B.colimCocone (n + 1)).ι.app i) ((B.obj i).d n ((φ.app i).map n y))
      rw [(φ.app i).comm n y]
    exact ConcreteCategory.congr_hom hcomp x

/-- Beilinson's Lemma 1.9 implies the `RHom` formula of Lemma 1.7:
if for every index `i`, degree `j`, and element `x ∈ B_i^j`, there exist a transition morphism
`α : i ⟶ i'` in the filtered category `I` and `y ∈ A_{i'}^j` with `φ_{i'}(y) = α(x)`, then the
canonical map `colim_I ker(φ_i) → colim_I Cone(φ_i)[-1]` is a quasi-isomorphism. Moreover, if all
transition maps on `Cone(φ_i)[-1]` are quasi-isomorphisms, then for every `i₀ : I` there is an
additive isomorphism `H^n(Cone(φ_{i₀})[-1]) ≃+ H^n(colim_I ker(φ_i))` in every degree `n : ℤ`. -/
theorem main :
    ∀ {I : Type u} [SmallCategory I] [IsFiltered I]
      (A B : ComplexDiagram.{u} I)
      (φ : DiagramHom A B),
      (∀ (i : I) (j : ℤ) (x : (B.obj i).X j),
        ∃ (i' : I) (α : i ⟶ i') (y : (A.obj i').X j),
          (φ.app i').map j y = (B.map α).map j x) →
      (∀ {i j : I} (α : i ⟶ j),
        IsQuasiIso ((coneShiftDiagram φ).map α)) →
      ∀ (i₀ : I),
      IsQuasiIso (colimMap (kerToConeShiftDiagram φ)) ∧
        ∀ n : ℤ, Nonempty ((coneShiftComplex (φ.app i₀)).Cohomology n ≃+
          (colimComplex (kerDiagram φ)).Cohomology n) := by
  sorry

end OMA.S_mo_497354
