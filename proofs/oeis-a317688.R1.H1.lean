import OMAReductions.R_oeis_a317688_R1

-- Step oeis-a317688.R1.H1: hypothesis H1 of reduction oeis-a317688.R1
-- Credit: @ToshikiShimizu
-- 991 の桁 [1, 9, 9] の並べ替えは 199, 919, 991 で、すべて素数。桁 9 があるので repunit ではない。

theorem OMA.solution : OMA.R_oeis_a317688_R1.H1 := by
  have hd : Nat.digits 10 991 = [1, 9, 9] := by norm_num
  have hp : ([1, 9, 9] : List ℕ).permutations' =
      [[1, 9, 9], [9, 1, 9], [9, 9, 1], [1, 9, 9], [9, 1, 9], [9, 9, 1]] := by decide
  refine ⟨?_, ?_⟩
  · intro l hl
    have hl' := List.mem_permutations'.2 (hd ▸ hl)
    rw [hp] at hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.ofDigits]
  · intro h
    have := h 9 (by rw [hd]; simp)
    omega
