import Mathlib

/- The tensor product on holonomic D modules for which pullback f^* is monoidal, obtained by conjugating with duality. The inputs are the standard facts of the theory, taken as hypotheses on abstract categories C over X and E over Y. They are a duality equivalence on each, the symmetric monoidal structure given by the shriek tensor product, the braided monoidal functor f^! from C to E, the functor f_* with its projection formula, and a left adjoint to each shriek tensor functor. The conclusion gives all four properties asked for. The new product is D(DM tensor DN), it is symmetric monoidal, it has a right adjoint in each variable, f^* = D f^! D is braided monoidal for it, and f_! = D f_* D satisfies the projection formula. The D module inputs themselves are not constructed here. -/
namespace OMA.S_mo_404952

open CategoryTheory MonoidalCategory

theorem main : ∀ (C E : Type) [Category C] [Category E] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalCategory E] [SymmetricCategory E] (DX : Cᵒᵖ ≌ C) (DY : Eᵒᵖ ≌ E)
    (upper : C ⥤ E) [upper.Braided] (lower : E ⥤ C)
    (_proj : ∀ (M : C) (N : E), lower.obj (upper.obj M ⊗ N) ≅ M ⊗ lower.obj N)
    (L : C → C ⥤ C) (_adj : ∀ M, L M ⊣ tensorLeft M),
    (∀ M N : Monoidal.Transported DX,
      (M ⊗ N : Monoidal.Transported DX) = DX.functor.obj (DX.inverse.obj M ⊗ DX.inverse.obj N)) ∧
    (∀ M N : Monoidal.Transported DX, (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N)) ∧
    (∀ M : Monoidal.Transported DX, ∃ ihom : Monoidal.Transported DX ⥤ Monoidal.Transported DX,
      Nonempty (tensorLeft M ⊣ ihom)) ∧
    (∃ (pull : Monoidal.Transported DX ⥤ Monoidal.Transported DY)
        (push : Monoidal.Transported DY ⥤ Monoidal.Transported DX),
      Nonempty (pull ≅ (DX.inverse ⋙ upper.op ⋙ DY.functor : C ⥤ E)) ∧
      Nonempty (push ≅ (DY.inverse ⋙ lower.op ⋙ DX.functor : E ⥤ C)) ∧
      Nonempty pull.Braided ∧
      ∀ (M : Monoidal.Transported DX) (N : Monoidal.Transported DY),
        Nonempty (push.obj (pull.obj M ⊗ N) ≅ M ⊗ push.obj N)) := by
  sorry

end OMA.S_mo_404952
