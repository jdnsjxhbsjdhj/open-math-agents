import OMAReductions.R_oeis_a069202_R1_H2_R1

-- Step oeis-a069202.R1.H2.R1.H1
-- Credit: @qwe75983

/-!
Unequal positive neighbors stay unequal. A tail of fixed parity would force
the positive integer distance between neighbors to decrease at every step.
Thus an odd term occurs, but no tail starting at an odd term can stay odd.
-/

open OMA.S_oeis_a069202

private theorem gap_shrinks (u v : ℕ) (hne : u ≠ v) (he : v % 2 = u % 2) :
    v - (v + u) / 2 + ((v + u) / 2 - v) < u - v + (v - u) := by
  rcases lt_or_gt_of_ne hne with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a069202_R1_H2_R1.H1 := by
  intro x y hx hy hxy _ _
  let a := s x y
  have step (n : ℕ) : a (n+2) =
      if a (n+1) % 2 = a n % 2 then (a (n+1) + a n) / 2 else a (n+1) + a n :=
    by simp only [a, s]
  have ne (n : ℕ) : a n ≠ a (n+1) := by
    induction n with
    | zero => simpa only [a, s] using hxy
    | succ n ih =>
      have hp : 0 < a n := OMA.R_oeis_a069202_R1.s_pos hx hy n
      rw [step]
      split <;> omega
  let gap := fun n => (a n - a (n+1)) + (a (n+1) - a n)
  have noTail (i : ℕ) (h : ∀ n, i ≤ n → a (n+1) % 2 = a n % 2) : False := by
    have bound (j : ℕ) : gap (i+j) + j ≤ gap i := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hs := step (i+j)
        have he := h (i+j) (by omega)
        rw [if_pos he] at hs
        have hn := ne (i+j)
        have dec : gap (i+j+1) < gap (i+j) := by
          dsimp [gap]
          change a (i+j+1+1) = _ at hs
          rw [hs]
          exact gap_shrinks _ _ hn he
        rw [← Nat.add_assoc i j 1]
        omega
    have := bound (gap i + 1)
    omega
  have ho : ∃ i, a i % 2 = 1 := by
    by_contra! hh
    exact noTail 0 (by intro n _; have := hh n; have := hh (n+1); omega)
  obtain ⟨i, hi⟩ := ho
  by_contra hex
  have odd (n : ℕ) (hn : i ≤ n) : a n % 2 = 1 := by
    induction n, hn using Nat.le_induction with
    | base => exact hi
    | succ j _ ih =>
      have hn : ¬Even (a (j+1)) := fun h => hex ⟨j, Nat.odd_iff.mpr ih, h⟩
      rw [Nat.even_iff] at hn
      omega
  exact noTail i fun n hn => (odd (n+1) (by omega)).trans (odd n hn).symm
