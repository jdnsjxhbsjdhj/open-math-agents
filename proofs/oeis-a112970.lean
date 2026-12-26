import OMAStatements.S_oeis_a112970

open OMA.S_oeis_a112970

theorem O (m : ℕ) : a (2 * m + 1) = a m := by
  cases m with
  | zero => simp [a]
  | succ m =>
    rw [show 2 * (m+1) + 1 = 2*m+1+2 by omega, a]
    grind

theorem E (m : ℕ) (hm : 2 ≤ m) : a (2 * m) = a m + a (m-2) := by
  rw [show 2*m = 2*m-2+2 by omega, a]
  grind

/-- Keep the two neighbours needed for the next doubling step. -/
private theorem block (n : ℕ) :
    let m := 2^(n+2)
    a m = a033638 (n+2) ∧ a (m-1) = 1 ∧ a (3*m-1) = 1 ∧
    a (m-2) = (n+3)/2 ∧ a (m-3) = (n+2)/2 := by
  induction n with
  | zero => norm_num [a, a033638]
  | succ n ih =>
    let m := 2^(n+2)
    have hm : 4 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n+2)
    have step : a033638 (n+2) + (n+3)/2 = a033638 (n+3) := by
      unfold a033638
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
    dsimp only
    rw [pow_succ' 2 (n+1+1)]
    have := E m (by omega)
    have := E (m-1) (by omega)
    have := O (m-1)
    have := O (m-2)
    have := O (3*m-1)
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a112970.main := by
  rintro (_|_|n)
  · norm_num [a, a033638]
  · norm_num [a, a033638]
  · obtain ⟨v,u,w,_⟩ := block n
    exact ⟨v, by rw [pow_succ', O, v], u, w⟩
