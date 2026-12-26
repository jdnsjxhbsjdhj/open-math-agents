import OMAStatements.S_mo_513907

open OMA.S_mo_513907

theorem OMA.solution : type_of% @OMA.S_mo_513907.main := by
  have flip : ∀ l : List Bool, (l.map Bool.not).count true = l.count false ∧
      (l.map Bool.not).count false = l.count true := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      cases b <;> simp [List.count_cons, ih.1, ih.2]
  have counts : ∀ g : ℕ, (arf g).count false + (arf g).count true = 4 ^ g ∧
      (arf g).count false = (arf g).count true + 2 ^ g := by
    intro g
    induction g with
    | zero => simp [arf]
    | succ g ih =>
      simp only [arf, List.count_append, (flip (arf g)).1, (flip (arf g)).2, pow_succ]
      omega
  intro g
  refine ⟨(counts g).1, (counts g).2, ?_⟩
  rintro rfl
  have h := counts 10
  norm_num only [Nat.reducePow] at h
  omega
