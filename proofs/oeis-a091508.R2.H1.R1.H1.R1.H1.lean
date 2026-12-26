import OMAReductions.R_oeis_a091508_R2_H1_R1_H1_R1

-- Step oeis-a091508.R2.H1.R1.H1.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A091508 (corrected recurrence, offset 1)
-- Related work: @MMace31 checked first hits for n ≤ 300 on branch R1.
-- https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a091508.R1.H1.lean
-- The parent reduction's positivity and two-step return lemmas are by @William7743.

namespace OMA.A091508Prefix

open OMA.S_oeis_a091508 OMA.R_oeis_a091508_R2_H1_R1

private def update (i x : ℕ) : ℕ :=
  let d := (i + 2).gcd x
  if d = 1 then x + (i + 2) else x / d

/-- Move an initial value to the common checkpoint. -/
private def advance (i x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => advance (i + 1) (update i x) t

private lemma advance_eq (n i t : ℕ) : advance i (b n i) t = b n (i + t) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change advance (i + 1) (b n (i + 1)) t = _
    rw [ih, show i + 1 + t = i + (t + 1) by omega]

/-- Test the closed interval of times from i to i+t. -/
private def visit (i x : ℕ) : ℕ → Bool
  | 0 => x == 1
  | t + 1 => if x = 1 then true else visit (i + 1) (update i x) t

private lemma visit_iff (n i t : ℕ) :
    visit i (b n i) t = true ↔ ∃ j, i ≤ j ∧ j ≤ i+t ∧ b n j = 1 := by
  induction t generalizing i with
  | zero =>
    simp only [visit, beq_iff_eq, Nat.add_zero]
    constructor
    · exact fun h => ⟨i, le_rfl, le_rfl, h⟩
    · rintro ⟨j, lo, hi, hj⟩
      rwa [le_antisymm lo hi]
  | succ t ih =>
    by_cases h : b n i = 1
    · exact iff_of_true (by rw [visit, if_pos h]) ⟨i, le_rfl, by omega, h⟩
    rw [visit, if_neg h]
    change visit (i+1) (b n (i+1)) t = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨j, lo, hi, hj⟩
      exact ⟨j, by omega, by omega, hj⟩
    · rintro ⟨j, lo, hi, hj⟩
      have ne : i ≠ j := fun e => h (e.symm ▸ hj)
      exact ⟨j, by omega, by omega, hj⟩

/-- At time 9, all initial values in the prefix lie in a much shorter interval.
The two indices keep the depth of each bounded quantifier small. -/
private lemma checkpoint :
    ∀ q, q < 96 → ∀ r, r < 125 → 125*q+r < 11943 →
      advance 0 (125*q+r+1) 9 ≤ 1507 := by
  decide +kernel

private lemma after_checkpoint :
    ∀ x, x < 1507 → visit 9 (x+1) 126 = true := by
  decide +kernel

/-- The largest prefix guaranteed to hit one by OEIS index 136 ends at 11943.
The endpoint 135 below uses the zero-based index of b. -/
theorem sharpPrefix (N : ℕ) :
    (∀ n, 0 < n → n ≤ N → ∃ j ≤ 135, b n j = 1) ↔ N ≤ 11943 := by
  constructor
  · intro h
    by_contra too_large
    obtain ⟨j, hj, one⟩ := h 11944 (by decide) (by omega)
    have yes := (visit_iff 11944 0 135).mpr ⟨j, Nat.zero_le j, hj, one⟩
    exact (show visit 0 11944 135 ≠ true by decide +kernel) yes
  · intro h n positive_n hn
    have bound : b n 9 ≤ 1507 := by
      have check := checkpoint ((n-1)/125) (by omega) ((n-1)%125) (by omega) (by omega)
      rw [show 125*((n-1)/125)+(n-1)%125+1 = b n 0 by rw [b]; omega,
        advance_eq] at check
      exact check
    have pos := positive positive_n 9
    have check := after_checkpoint (b n 9 - 1) (by omega)
    rw [Nat.sub_add_cancel pos] at check
    obtain ⟨j, _, hj, one⟩ := (visit_iff n 9 126).mp check
    exact ⟨j, hj, one⟩

end OMA.A091508Prefix

theorem OMA.solution : OMA.R_oeis_a091508_R2_H1_R1_H1_R1.H1 := by
  intro n hn bound _
  obtain ⟨j, _, one⟩ := (OMA.A091508Prefix.sharpPrefix 300).mpr (by decide) n hn bound
  exact ⟨1, by decide, fun N =>
    ⟨j + 2*N, by omega, OMA.R_oeis_a091508_R2_H1_R1.even_returns one N⟩⟩
