import OMAStatements.S_arxiv_2607_05592

open OMA.S_arxiv_2607_05592

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_05592.main := by
  have aug (p : ℤ × ℤ) : augmentation p = p.1 + p.2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    exact congrArg Prod.snd h
  · rintro ⟨a, b⟩
    rw [aug]
    constructor
    · intro h
      have hab : -b = a := by omega
      exact ⟨b, by change (-b, b) = (a, b); rw [hab]⟩
    · rintro ⟨n, h⟩
      change (-n, n) = (a, b) at h
      cases h
      exact neg_add_cancel _
  · intro n
    exact ⟨(0, n), by rw [aug, zero_add]⟩
