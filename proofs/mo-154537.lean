import OMAStatements.S_mo_154537

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04f5cdc38599c451399bdb5f5804de27da52ff11/proofs/mo-154537.lean
-- Adapted from @AndrewG179 and @scsa007316.

open OMA.S_mo_154537

theorem OMA.solution : type_of% @OMA.S_mo_154537.main := by
  intro r hr a bs
  induction bs generalizing a with
  | nil => exact ⟨a, rfl, by simp⟩
  | cons b bs ih =>
    -- Add the partitions row by row. The sum is still weakly decreasing.
    let t : Shape r := ⟨a.1 + b.1, a.2.add b.2⟩
    obtain ⟨d, hd, h⟩ := ih t
    refine ⟨d, ⟨t, ?_, hd⟩, by simpa [t, add_assoc] using h⟩
    -- Send copy k of letter i to the kth new box in row i.
    let e : Copies b ≃ Boxes a t := {
      toFun := fun ⟨i, k⟩ => ⟨(i, a.1 i + k.1), by simp [t, k.isLt]⟩
      invFun := fun ⟨⟨i, c⟩, hc⟩ =>
        ⟨i, ⟨c - a.1 i, by change a.1 i ≤ c ∧ c < a.1 i + b.1 i at hc; omega⟩⟩
      left_inv := by rintro ⟨i, k⟩; simp
      right_inv := by rintro ⟨⟨i, c⟩, hc⟩; apply Subtype.ext; simp [Nat.add_sub_of_le hc.1] }
    -- The letter is the row index. Each predecessor is in an earlier row.
    refine ⟨fun _ => Nat.le_add_right _ _, e, ?_, ?_, ?_⟩
    · exact fun _ _ h _ => le_of_eq h
    · exact fun _ _ h _ => h
    · intro i j hij k
      left
      change i < j
      omega
