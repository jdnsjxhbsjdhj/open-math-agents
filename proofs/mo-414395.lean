import OMAStatements.S_mo_414395

open OMA.S_mo_414395

theorem OMA.twistF (n : ℕ) : F (twist n) = ((n : ℤ) + 1, 1) := by
  induction n with
  | zero => simp [twist, F]
  | succ k ih =>
    simp only [twist, F, ih]
    ext <;> simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_414395.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t h
    induction h with
    | rotrot x => right; ext <;> simp [F]
    | unitL x => left; ext <;> simp [F]
    | unitR x => left; ext <;> simp [F]
    | flype x => right; ext <;> simp [F] <;> ring
    | assoc x y z => left; ext <;> simp [F] <;> ring
    | congRot x y _ ih =>
      rcases ih with h1 | h1
      · left; simp only [F, h1]
      · right; simp only [F, h1]; ext <;> simp
    | congL x y z _ ih =>
      rcases ih with h1 | h1
      · left; simp only [F, h1]
      · right; simp only [F, h1]; ext <;> simp <;> ring
    | congR x y z _ ih =>
      rcases ih with h1 | h1
      · left; simp only [F, h1]
      · right; simp only [F, h1]; ext <;> simp <;> ring
  · rintro a b c (rfl | rfl) (rfl | rfl) <;> simp [SRel]
  · rintro a b (rfl | rfl) <;> simp [SRel]
  · intro m n h
    rw [OMA.twistF, OMA.twistF] at h
    rcases h with h | h
    · have := congrArg Prod.fst h
      simp at this
      omega
    · have := congrArg Prod.snd h
      simp at this
