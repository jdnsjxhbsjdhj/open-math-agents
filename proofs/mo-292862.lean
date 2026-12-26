import OMAStatements.S_mo_292862

open OMA.S_mo_292862

theorem OMA.solution : type_of% @OMA.S_mo_292862.main := by
  intro K _ _
  constructor
  · intro f hf
    funext n
    match n with
    | 0 =>
      have h := hf 0 0
      simp at h
      simpa [linearSeries] using h.symm
    | 1 => simp [linearSeries]
    | n + 2 =>
      have h := hf 1 (n + 1)
      rw [show 1 + (n + 1) = n + 2 by omega] at h
      have hn : ((n + 2 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      simp at h
      push_cast at hn
      replace h := h.resolve_left hn
      simp [linearSeries, h]
  · intro a
    refine ⟨?_, by simp [linearSeries]⟩
    intro i j
    cases i <;> cases j <;> simp [linearSeries, Nat.succ_add]
