import OMAStatements.S_mo_315488

open OMA.S_mo_315488

theorem OMA.solution : type_of% @OMA.S_mo_315488.main := by
  intro A _ h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext <;> dsimp [swMul] <;> ring
    · ext <;> dsimp [swMul] <;> ring
    · ext <;> dsimp [swMul] <;> ring
    · ext
      · dsimp [swMul]; exact h2 x.1
      · dsimp [swMul]; linear_combination h2 x.2 + h2 (x.1 ^ 2)
  · intro x
    have hmul : swMul x (swDet x) = (0, x.2 + x.1 ^ 2) := by
      ext
      · dsimp [swMul, swDet]; exact h2 x.1
      · dsimp [swMul, swDet]; ring
    exact ⟨hmul, by rw [hmul, Prod.mk.injEq]; simp⟩
  · intro x
    have hmul : swMul x (swMul (swDet x) (swMul (swDet x) (swDet x))) = (0, x.2) := by
      ext
      · dsimp [swMul, swDet]; linear_combination 2 * h2 x.1
      · dsimp [swMul, swDet]; linear_combination 3 * h2 (x.1 ^ 2)
    exact ⟨hmul, by rw [hmul, Prod.mk.injEq]; simp⟩
  · intro x wL h
    rw [swMul, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2'⟩
    have hw : wL = x.1 := by linear_combination h1 - h2 x.1
    have hsq : x.2 + x.1 ^ 2 = 0 := by rw [hw] at h2'; linear_combination h2'
    refine ⟨hw, hsq, fun hx1 => ?_⟩
    rw [hx1] at hsq
    simpa using hsq
  · intro x c hx1
    refine ⟨?_, fun hx2 hc => ?_⟩
    · ext <;> simp [swMul, hx1]
    · ext <;> simp [swMul, hx1, hx2, hc]
