import OMAStatements.S_mo_280643

/-!
# Zariski decomposition on the blown up plane and restriction to ample curves

Source: https://mathoverflow.net/questions/280643
Credit: @Kay0k1

Proof by unfolding the intersection form and linear arithmetic. Scope: intersection numbers only,
the metric interpretation is not formalized. Partial fit.
-/

open OMA.S_mo_280643

theorem OMA.solution : type_of% @OMA.S_mo_280643.main := by
  refine ⟨fun c => ?_, by norm_num [q], by norm_num [q], fun a b hb hab => ?_⟩
  · simp only [q]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  · simp only [q]
    constructor <;> linarith
