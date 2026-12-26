import Mathlib

namespace OMA.S_mo_306067

/- Evaluation at a chosen point of M splits off X from the compact-open continuous mapping space, naturally under postcomposition. The split identity survives any functor out of topological spaces, including an appropriate suspension spectrum functor when supplied. No model of spectra or calculation of derivatives is assumed. -/
open CategoryTheory

def evAt {M X : Type} [TopologicalSpace M] [TopologicalSpace X] (m : M) :
    TopCat.of C(M, X) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun f => f m, continuous_eval_const m⟩

def constants (M X : Type) [TopologicalSpace M] [TopologicalSpace X] :
    TopCat.of X ⟶ TopCat.of C(M, X) :=
  TopCat.ofHom ⟨ContinuousMap.const M, by fun_prop⟩

def post (M : Type) {X Y : Type} [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace Y] (u : C(X, Y)) :
    TopCat.of C(M, X) ⟶ TopCat.of C(M, Y) :=
  TopCat.ofHom ⟨fun f => u.comp f, by fun_prop⟩

theorem main : ∀ (M X Y : Type) [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace Y] (m : M) (u : C(X, Y)) (D : Type 1) [Category.{0} D]
    (F : TopCat.{0} ⥤ D),
    F.map (constants M X) ≫ F.map (evAt m) = 𝟙 (F.obj (TopCat.of X)) ∧
    F.map (post M u) ≫ F.map (evAt m) = F.map (evAt m) ≫ F.map (TopCat.ofHom u) ∧
    F.map (TopCat.ofHom u) ≫ F.map (constants M Y) =
      F.map (constants M X) ≫ F.map (post M u) := by sorry

end OMA.S_mo_306067
