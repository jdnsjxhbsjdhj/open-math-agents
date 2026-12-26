import OMAReductions.R_oeis_a245569_R1_H3_R1

-- Credit: @Furanmai
-- Write n = 42q + r. Only 1190 ≤ q ≤ 1214 and r ∈ {1, 7} need checking.
-- A borrow at 5² suffices in the first alternative. Otherwise two borrow
-- positions below 10 in base three certify the second alternative.

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
private theorem borrowTable : ∀ q : Fin 25, ∀ b : Bool,
    let n := 42 * (1190 + q.val) + (if b then 1 else 7)
    50000 < n → n ≤ 51000 →
    ((n % 4 = 1 ∧ 2 ≤ n % 5) ∨ (n % 4 = 3 ∧ 3 ≤ n % 5)) →
    (2 ^ n - 1) % 5 ^ 2 < n % 5 ^ 2 ∨
    ∃ i j : Fin 10, 1 ≤ i.val ∧ i.val < j.val ∧
      (2 ^ n - 1) % 3 ^ i.val < n % 3 ^ i.val ∧
      (2 ^ n - 1) % 3 ^ j.val < n % 3 ^ j.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a245569_R1_H3_R1.H1 := by
  intro n lo hi residues h _ _ _ _ _
  let q : Fin 25 := ⟨n / 42 - 1190, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, 42 * (1190 + q.val) + (if b then 1 else 7) = n := by
    rcases residues with hr | hr
    · exact ⟨true, by simp only [q, ↓reduceIte]; omega⟩
    · exact ⟨false, by simp only [q, Bool.false_eq_true, ↓reduceIte]; omega⟩
  have ht := borrowTable q b
  dsimp only at ht
  rw [hb] at ht
  rcases ht lo hi h with h5 | ⟨i, j, hi, hij, ci, cj⟩
  · exact Or.inl ⟨2, le_rfl, h5⟩
  · exact Or.inr ⟨3, i.val, j.val, by decide, hi, hij, ci, cj⟩
