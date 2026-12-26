import Mathlib

/-!
# Left-Exact Comonads from Geometric Surjections of Sheaf Categories (MO 128505)

Source: https://mathoverflow.net/q/128505
Claims live in the question body ("In the case of sheaves, the geometric morphism induces a
left-exact comonad on `ℰ` and `ℱ` is the category of coalgebras for this comonad.") and
comment [0] on the question ("suppose `ℰ` has enough points, so there is a surjection from
`Set/pt(ℰ)` to `ℰ`. Then, `ℰ` is equivalent to the category of coalgebras over a Cartesian
comonad on a slice of `Set`.").

Conventions mapped to Mathlib:
- Grothendieck 1-toposes are `Sheaf J (Type u)` for a `SmallCategory.{u} C` and a
  `GrothendieckTopology C`, and the slice of `Set` over a set of points `P : Type u` is
  `Over P` (in `Type u`).
- Part 1: For any geometric surjection between sheaf categories, modeled by an adjunction
  `adj : fStar ⊣ fPush` with `fStar : Sheaf K (Type u) ⥤ Sheaf J (Type u)`,
  `PreservesFiniteLimits fStar`, and `fStar.ReflectsIsomorphisms`, the induced comonad
  `adj.toComonad` on `Sheaf J (Type u)` preserves finite limits (is left-exact / Cartesian),
  the comparison functor `Comonad.comparison adj : Sheaf K (Type u) ⥤ adj.toComonad.Coalgebra`
  is an equivalence of categories, and `Comonad.comparison adj ⋙ adj.toComonad.forget ≅ fStar`.
- Part 2: For any `P : Type u`, the slice category `Over P` in `Type u` is equivalent to
  `Discrete P ⥤ Type u` via taking fibers over points of `P` and forming the disjoint union
  `Σ p : P, F.obj ⟨p⟩ → P`.
- Part 3 (enough points): If a sheaf topos `Sheaf J (Type u)` admits a family of points
  `pt : P → (Sheaf J (Type u) ⥤ Type u)` (each preserving finite limits and having a right
  adjoint) that is jointly conservative, then there exist a left-exact comonad
  `T : Comonad (Over P)` (preserving all finite limits, and in particular pullbacks) and an
  equivalence `e : Sheaf J (Type u) ≌ T.Coalgebra` over `Over P`.

What is not stated: the open-ended question about generalizing geometric surjections and
left-exact comonads to 2-toposes of stacks.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_128505

open CategoryTheory CategoryTheory.Limits

/-- Evaluation of a family of `Type u`-valued functors indexed by `P : Type u` into `Over P`. -/
def evalToOver {C : Type (u + 1)} [Category.{u} C] {P : Type u}
    (pt : P → (C ⥤ Type u)) : C ⥤ Over P where
  obj X := Over.mk (TypeCat.ofHom fun z : Σ p : P, (pt p).obj X => z.1)
  map f := Over.homMk (TypeCat.ofHom fun z => ⟨z.1, (pt z.1).map f z.2⟩) (by
    ext z; rfl)
  map_id X := by
    apply Over.OverMorphism.ext; ext z
    cases z with | mk p x =>
      change (⟨p, (pt p).map (𝟙 X) x⟩ : Σ p : P, (pt p).obj X) = ⟨p, x⟩
      simp
  map_comp f g := by
    apply Over.OverMorphism.ext; ext z
    cases z with | mk p x =>
      change (⟨p, (pt p).map (f ≫ g) x⟩ : Σ p : P, (pt p).obj _) =
        ⟨p, (pt p).map g ((pt p).map f x)⟩
      simp

/-- (1) Any geometric surjection `f* ⊣ f_* : Sheaf J (Type u) ⇄ Sheaf K (Type u)` induces a
left-exact comonad on `Sheaf J (Type u)` whose coalgebras are equivalent to `Sheaf K (Type u)`.
(2) `Over P ≌ (Discrete P ⥤ Type u)` for every `P : Type u`.
(3) If `Sheaf J (Type u)` has enough points indexed by `P : Type u`, it is equivalent to the
category of coalgebras over a left-exact (finite-limit-preserving) comonad on `Over P`. -/
theorem main : (∀ {C D : Type u} [SmallCategory C] [SmallCategory D] (J : GrothendieckTopology C) (K : GrothendieckTopology D) (fStar : Sheaf K (Type u) ⥤ Sheaf J (Type u)) (fPush : Sheaf J (Type u) ⥤ Sheaf K (Type u)) (adj : fStar ⊣ fPush) [PreservesFiniteLimits fStar] [fStar.ReflectsIsomorphisms], PreservesFiniteLimits adj.toComonad.toFunctor ∧ (Comonad.comparison adj).IsEquivalence ∧ Nonempty (Comonad.comparison adj ⋙ adj.toComonad.forget ≅ fStar)) ∧ (∀ (P : Type u), Nonempty ((Discrete P ⥤ Type u) ≌ Over P)) ∧ (∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (P : Type u) (pt : P → (Sheaf J (Type u) ⥤ Type u)) (R : P → (Type u ⥤ Sheaf J (Type u))), (∀ p : P, Nonempty (pt p ⊣ R p)) → (∀ p : P, PreservesFiniteLimits (pt p)) → (∀ ⦃X Y : Sheaf J (Type u)⦄ (f : X ⟶ Y), (∀ p : P, IsIso ((pt p).map f)) → IsIso f) → ∃ (T : Comonad (Over P)), PreservesFiniteLimits T.toFunctor ∧ ∃ (e : Sheaf J (Type u) ≌ T.Coalgebra), Nonempty (e.functor ⋙ T.forget ≅ evalToOver pt)) := by sorry

end OMA.S_mo_128505
