import OMAStatements.S_mo_179068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179068.main := by
  intro U I S R
  constructor
  · intro H L T _ _
    obtain ⟨h, hh⟩ := H (L ×ₗ (WithBot T ×ₗ ℤ))
    have na : ∀ u, Acc R u → ∀ (l : L) (b : WithBot T) (n : ℤ),
        h (toLex (l, toLex (b, n))) = u → False := by
      intro u hu
      induction hu with
      | intro u _ ih =>
        intro l b n e
        refine ih (h (toLex (l, toLex (b, n - 1)))) ?_ l b (n - 1) rfl
        rw [← e]
        exact (hh _ _).mpr (by simp [Prod.Lex.toLex_lt_toLex])
    refine ⟨fun x => h (toLex (x, toLex (⊥, 0))),
      fun x t => h (toLex (x, toLex ((t : WithBot T), 0))), ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact (hh _ _).trans (by simp [Prod.Lex.toLex_lt_toLex])
    · exact fun x hx => na _ hx _ _ _ rfl
    · intro x s t
      exact (hh _ _).trans (by simp [Prod.Lex.toLex_lt_toLex])
    · exact fun x t hx => na _ hx _ _ _ rfl
    · intro x y hxy t
      exact ⟨(hh _ _).mpr (by simp [Prod.Lex.toLex_lt_toLex]),
        (hh _ _).mpr (by simp [Prod.Lex.toLex_lt_toLex, hxy])⟩
  · intro H L _
    obtain ⟨f, _, hf, _⟩ := H L ℕ
    exact ⟨f, hf⟩
