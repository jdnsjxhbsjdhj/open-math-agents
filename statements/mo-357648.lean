import Mathlib

/-!
# Bousfield-Kan and Generalized Eilenberg-Moore `E^2` Pages via `sSet ⇄ sAb`

Source: https://mathoverflow.net/questions/357648

MathOverflow question 357648 compares the Bousfield-Kan spectral sequence (BKSS)
and the generalized Eilenberg-Moore spectral sequence (GEMSS) for a cosimplicial
simplicial set `X`:
- There is an adjunction `FreeAb ⊣ U` between simplicial sets and simplicial
  abelian groups, where `FreeAb` is levelwise the free abelian group functor
  `ℤ[-]` and `U` is the forgetful functor.
- For a simplicial set `Y`, the homology `H_t(Y; ℤ)` is computed as the homology
  of the alternating-face chain complex of `FreeAb(Y)` (identified with
  `π_t(U FreeAb(Y))` in the algebraic/Moore model).
- Given any cosimplicial simplicial set `X`, applying `U ∘ FreeAb` degreewise
  produces a cosimplicial simplicial set `U(FreeAb(X))`, and taking cosimplicial
  cohomology `π^s` yields an objectwise isomorphism of `E^2` pages
  `π^s(H_t(X)) ≅ π^s(π_t(U FreeAb(X)))`.

This statement formalizes:
1. The exact adjunction `freeSimpAb ⊣ forgetSimpAb` between
   `SimplicialObject (Type u)` and `SimplicialObject (AddCommGrpCat.{u})`
   obtained by postcomposition with the free/forgetful adjunction
   `freeAb ⊣ forget AddCommGrpCat`.
2. The alternating-face boundary map `simpDiff A n : A_{n+1} →+ A_n` of a simplicial
   abelian group `A` (`d_n = ∑_{i=0}^{n+1} (-1)^i δ_i`), proving `d_n ∘ d_{n+1} = 0`
   from the simplicial identities.
3. For any cosimplicial abelian group `B : CosimplicialObject AddCommGrpCat.{u}`,
   the alternating-coface coboundary map `cosimpDiff B s : B^s →+ B^{s+1}`
   (`δ^s = ∑_{i=0}^{s+1} (-1)^i d^i`), proving `δ^{s+1} ∘ δ^s = 0` from the
   cosimplicial identities, and its cohomology `cosimpCohomObj B s`.
4. Any natural isomorphism `e : F ≅ G` between functors
   `F, G : SimplicialObject (Type u) ⥤ AddCommGrpCat.{u}` induces an additive
   isomorphism `cosimpCohomObj (X ⋙ F) s ≃+ cosimpCohomObj (X ⋙ G) s` for every
   cosimplicial simplicial set `X` and every degree `s : ℕ` (applying directly to
   the objectwise `E^2`-page comparison when `F` computes `H_t` and `G` computes
   `π_t ∘ U ∘ FreeAb`).

What is not stated: the spectral sequence differentials `d_r` for `r ≥ 2`,
convergence to `H_*(Tot X)` or `π_*(Tot U FreeAb X)`, the Dold-Kan theorem
identifying `π_t(U A)` with `H_t(N(A))`, naturality of `simpHomolObj`, or
topological realization.

Credit: @yhay81
-/

namespace OMA.S_mo_357648

open CategoryTheory Simplicial Opposite BigOperators

universe u v

/-- Free abelian group object on a type `X`, using `X →₀ ℤ`. -/
noncomputable def freeAbObj (X : Type u) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (X →₀ ℤ)

/-- Free abelian group functor `Type u ⥤ AddCommGrpCat.{u}`. -/
noncomputable def freeAb : Type u ⥤ AddCommGrpCat.{u} where
  obj := freeAbObj
  map f := AddCommGrpCat.ofHom (Finsupp.lmapDomain ℤ ℤ f).toAddMonoidHom
  map_id X := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro x z
    change Finsupp.mapDomain id (Finsupp.single x z) = Finsupp.single x z
    simp
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro x z
    change Finsupp.mapDomain (g ∘ f) (Finsupp.single x z) =
      Finsupp.mapDomain g (Finsupp.mapDomain f (Finsupp.single x z))
    simp

/-- The free-forgetful adjunction `freeAb ⊣ forget AddCommGrpCat.{u}`. -/
noncomputable def freeForgetAdj : freeAb.{u} ⊣ forget AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A =>
        { toFun := fun φ => TypeCat.ofHom fun x => φ.hom (Finsupp.single x 1)
          invFun := fun f => AddCommGrpCat.ofHom (Finsupp.liftAddHom fun x => zmultiplesHom A (f x))
          left_inv := fun φ => by
            apply AddCommGrpCat.hom_ext
            apply Finsupp.addHom_ext
            intro x z
            change (Finsupp.liftAddHom fun y => zmultiplesHom A (φ.hom (Finsupp.single y 1))) (Finsupp.single x z) =
              φ.hom (Finsupp.single x z)
            rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
            have h := (map_zsmul φ.hom z (Finsupp.single x 1 : X →₀ ℤ)).symm
            rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h
            exact h
          right_inv := fun f => by
            ext x
            change (Finsupp.liftAddHom fun y => zmultiplesHom A (f y)) (Finsupp.single x 1) = f x
            simp }
      homEquiv_naturality_left_symm := fun f φ => by
        apply AddCommGrpCat.hom_ext
        apply Finsupp.addHom_ext
        intro x z
        change (Finsupp.liftAddHom fun y => zmultiplesHom _ (φ (f y))) (Finsupp.single x z) =
          (Finsupp.liftAddHom fun y => zmultiplesHom _ (φ y)) (Finsupp.mapDomain f (Finsupp.single x z))
        simp
      homEquiv_naturality_right := fun φ g => by
        ext x; rfl }

/-- Levelwise free abelian group functor on simplicial sets. -/
noncomputable def freeSimpAb : SimplicialObject (Type u) ⥤ SimplicialObject AddCommGrpCat.{u} :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) AddCommGrpCat.{u}).obj freeAb.{u}

/-- Levelwise forgetful functor from simplicial abelian groups to simplicial sets. -/
noncomputable def forgetSimpAb : SimplicialObject AddCommGrpCat.{u} ⥤ SimplicialObject (Type u) :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})

/-- Alternating-face boundary map `d_n : A_{n+1} →+ A_n` on a simplicial abelian group. -/
def simpDiff (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    A.obj (op (SimplexCategory.mk (n + 1))) →+ A.obj (op (SimplexCategory.mk n)) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (A.δ i).hom

/-- Homology `H_t(A)` of the alternating-face chain complex of a simplicial abelian group. -/
def simpHomolObj (A : SimplicialObject AddCommGrpCat.{u}) (t : ℕ) : AddCommGrpCat.{u} :=
  match t with
  | 0 => AddCommGrpCat.of (A.obj (op (SimplexCategory.mk 0)) ⧸ (simpDiff A 0).range)
  | k + 1 => AddCommGrpCat.of ((simpDiff A k).ker ⧸ ((simpDiff A (k + 1)).range.comap (simpDiff A k).ker.subtype))

/-- Alternating-coface coboundary map `δ^s : B^s →+ B^{s+1}` on a cosimplicial abelian group. -/
def cosimpDiff (B : CosimplicialObject AddCommGrpCat.{u}) (s : ℕ) :
    B.obj (SimplexCategory.mk s) →+ B.obj (SimplexCategory.mk (s + 1)) :=
  ∑ i : Fin (s + 2), (-1 : ℤ) ^ i.val • (B.δ i).hom

/-- Cohomology `π^s(B)` of the alternating-coface cochain complex of a cosimplicial abelian group. -/
def cosimpCohomObj (B : CosimplicialObject AddCommGrpCat.{u}) (s : ℕ) : AddCommGrpCat.{u} :=
  match s with
  | 0 => AddCommGrpCat.of (cosimpDiff B 0).ker
  | k + 1 => AddCommGrpCat.of ((cosimpDiff B (k + 1)).ker ⧸ ((cosimpDiff B k).range.comap (cosimpDiff B (k + 1)).ker.subtype))

/-- Induced functor on cosimplicial objects from a functor `F : C ⥤ D`. -/
def mapCosimp {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    (X : CosimplicialObject C) : CosimplicialObject D :=
  X ⋙ F

theorem main : Nonempty (freeSimpAb.{u} ⊣ forgetSimpAb.{u}) ∧ (∀ (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (x : A.obj (op (SimplexCategory.mk (n + 2)))), simpDiff A n (simpDiff A (n + 1) x) = 0) ∧ (∀ (B : CosimplicialObject AddCommGrpCat.{u}) (s : ℕ) (x : B.obj (SimplexCategory.mk s)), cosimpDiff B (s + 1) (cosimpDiff B s x) = 0) ∧ (∀ (X : CosimplicialObject (SimplicialObject (Type u))) (F G : SimplicialObject (Type u) ⥤ AddCommGrpCat.{u}) (e : F ≅ G) (s : ℕ), Nonempty (cosimpCohomObj (mapCosimp F X) s ≃+ cosimpCohomObj (mapCosimp G X) s)) := by sorry

end OMA.S_mo_357648
