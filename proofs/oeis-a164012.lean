import OMAStatements.S_oeis_a164012

open OMA.S_oeis_a164012 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164012.main := by
  intro n _
  have M j : lowerDiv j ∈ {d | d = 0 ∨ d ∣ j ∧ d * d ≤ j} := by
    apply sup_mem
    · simp
    · intro a _ b _
      cases max_choice a b <;> simp_all
    · simp +contextual
  simp at M
  have L r (_ : r < 12) : lowerDiv (n * (n + r)) = n := by
    have : n ≤ lowerDiv (n * (n + r)) := le_sup (f := id) (by simp; grind)
    obtain _ | ⟨⟨e, _⟩, _⟩ := M (n * (n + r))
    · omega
    generalize lowerDiv _ = d at *
    by_contra
    have : n < d := by omega
    have : d ≤ e := by nlinarith
    have : d + e < 2 * n + r := by nlinarith
    nlinarith
  have := Nat.nth_count (p := (lowerDiv · = n)) (L 11 (by simp))
  rw [Nat.count_eq_card_filter_range, card_eq_of_bijective (n := 11) fun r _ => n * (n + r)] at this
  · grind [a, T]
  · intro j h
    simp at h
    obtain _ | ⟨⟨m, rfl⟩, _⟩ := h.2 ▸ M j
    · omega
    have : n ≤ m := by nlinarith
    have : m < n + 11 := by nlinarith
    exact ⟨m - n, by omega, by simp [*]⟩
  · intro r _
    simp [L r (by omega)]
    nlinarith
  · simp
    grind
