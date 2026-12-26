import OMAStatements.S_mo_374886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374886.main := by
  intro w r d u g p q b
  have h1 : (d + 2 - u) / 2 = (d - u) / 2 + 1 := by omega
  have h2 : (d - (u + 2)) / 2 = (d - u) / 2 - 1 := by omega
  simp only [OMA.S_mo_374886.BennequinOK, OMA.S_mo_374886.tbFront,
    OMA.S_mo_374886.rotFront, h1, h2]
  generalize (d - u) / 2 = x
  refine ⟨⟨by ring, by trivial⟩, ⟨by omega, by omega⟩, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by ring, by ring, ?_⟩
  · intro h
    have h3 : |x + 1| ≤ |x| + 1 := by
      simpa using abs_add_le x 1
    have h4 : |x - 1| ≤ |x| + 1 := by
      simpa [sub_eq_add_neg] using abs_add_le x (-1)
    constructor <;> linarith
  · intro h
    have := abs_nonneg x
    linarith
  · intro h
    subst h
    ring
