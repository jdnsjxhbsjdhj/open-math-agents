import OMAStatements.S_mo_491436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491436.main := by
  intro A _ d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x
    funext n
    rcases n with _ | _ | n
    · rfl
    · exact map_zero d
    · exact hd (x n)
  · intro x
    constructor
    · intro h n
      exact congrFun h (n + 1)
    · intro h
      funext n
      rcases n with _ | n
      · rfl
      · exact h n
  · intro x y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨sub_eq_zero.mp (congrFun hz 0), fun n => ⟨z n, congrFun hz (n + 1)⟩⟩
    · rintro ⟨h0, h⟩
      choose z hz using h
      refine ⟨z, ?_⟩
      funext n
      rcases n with _ | n
      · exact sub_eq_zero.mpr h0
      · exact hz n
