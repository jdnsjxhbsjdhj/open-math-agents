import OMAStatements.S_mo_497797
import Mathlib

open TensorProduct CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_497797.main := by
  refine ⟨?_, ?_⟩
  · intro R S T R' S' T' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M N _ _ _ _
    refine ⟨(AlgebraTensorModule.distribBaseChange T T' (T ⊗[R] M) (T ⊗[S] N)).trans
      (TensorProduct.congr
        ((AlgebraTensorModule.cancelBaseChange R T T' T' M).trans
          (AlgebraTensorModule.cancelBaseChange R R' T' T' M).symm)
        ((AlgebraTensorModule.cancelBaseChange S T T' T' N).trans
          (AlgebraTensorModule.cancelBaseChange S S' T' T' N).symm)), ?_⟩
    intro m n
    simp
  · intro B _ C _ _ pull _ c X W Y Z XW YZ p1 p2 q1 q2 f g h h1 h2 F G
    have a : (pull h).obj ((pull p1).obj F) ≅ (pull q1).obj ((pull f).obj F) :=
      (c h p1).symm.app F ≪≫ eqToIso (by rw [h1]) ≪≫ (c q1 f).app F
    have b : (pull h).obj ((pull p2).obj G) ≅ (pull q2).obj ((pull g).obj G) :=
      (c h p2).symm.app G ≪≫ eqToIso (by rw [h2]) ≪≫ (c q2 g).app G
    exact ⟨(Functor.Monoidal.μIso (pull h) _ _).symm ≪≫ (a ⊗ᵢ b)⟩
