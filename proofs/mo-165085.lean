import OMAStatements.S_mo_165085

theorem OMA.solution : type_of% @OMA.S_mo_165085.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    constructor
    · intro x y h
      apply Subtype.ext
      funext n
      induction n with
      | zero => exact h
      | succ n ih =>
        apply mul_left_cancel₀ (hd n)
        rw [x.property n, y.property n]
        exact ih
    · intro a
      let s : ℕ → ℝ := Nat.rec a (fun n b => b / d n)
      refine ⟨⟨s, ?_⟩, rfl⟩
      intro n
      change d n * (s n / d n) = s n
      rw [mul_comm, div_mul_cancel₀ _ (hd n)]
  · constructor
    · intro x y h
      apply Subtype.ext
      funext n
      induction n with
      | zero => exact h
      | succ n ih =>
        change x.val (n + 1) = y.val (n + 1)
        rw [x.property n, y.property n]
        exact ih
    · intro a
      exact ⟨⟨fun _ => a, fun _ => rfl⟩, rfl⟩
  · intro x hx
    have habs (n : ℕ) : (x n).natAbs = 2 * (x (n + 1)).natAbs := by
      rw [← hx n, Int.natAbs_mul]
      rfl
    have hz (k : ℕ) : ∀ n : ℕ, (x n).natAbs = k → x n = 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro n hn
        by_contra hnz
        have hpos : 0 < (x n).natAbs := by
          exact Nat.pos_of_ne_zero (fun hz => hnz (Int.natAbs_eq_zero.mp hz))
        have hlt : (x (n + 1)).natAbs < k := by
          have he := habs n
          omega
        have he := ih _ hlt (n + 1) rfl
        apply hnz
        rw [← hx n, he, mul_zero]
    funext n
    exact hz _ n rfl
