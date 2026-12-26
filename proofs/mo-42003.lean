import OMAStatements.S_mo_42003
import Mathlib

open OMA.S_mo_42003

theorem OMA.solution : type_of% @OMA.S_mo_42003.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Formal Chern class identity mod h^5
    intro h; ring
  · -- (2) Euler characteristic chi = 3 * c_4 = 27 = sum of Betti numbers
    refine ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_five]
    simp [hodge4]
  · -- (3) Pontryagin classes and Hirzebruch signature 19
    norm_num
  · -- (4) b_4, primitive signature (20, 2), and local Torelli dimension 20
    norm_num [Nat.choose]
