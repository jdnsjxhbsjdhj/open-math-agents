import OMAReductions.R_oeis_a007374_R1_H1_R2_H1_R1_H1_R1

/- In the branch 16 ∤ x of the split in https://lefttosolve.com/r/135821,
the simple bound x ≥ 1806² suffices for this interval. Combining the
explicit divisors gives a stronger lower bound that holds for the
unbounded part of this same branch as well.
The complementary 16 ∣ x branch is a different target, addressed at
https://github.com/lefttosolve2/open-math-agents/pull/367015. -/

/-- The least common multiple of all the explicit divisors in this branch. -/
private def forcedDivisor : ℕ :=
  40826925460046495354686837308027600734980983144118543961461920271101472200

private theorem required_factor {x : ℕ} (ha : 1806 ^ 2 ∣ x) (hb : 8 ∣ x)
    (hs : 5 ^ 2 ∣ x ∧ 11 ^ 2 ∣ x ∧ 13 ^ 2 ∣ x ∧ 29 ^ 2 ∣ x ∧ 31 ^ 2 ∣ x ∧
      53 ^ 2 ∣ x ∧ 59 ^ 2 ∣ x ∧ 71 ^ 2 ∣ x ∧ 79 ^ 2 ∣ x ∧ 131 ^ 2 ∣ x ∧
      157 ^ 2 ∣ x ∧ 173 ^ 2 ∣ x ∧ 211 ^ 2 ∣ x ∧ 347 ^ 2 ∣ x ∧ 431 ^ 2 ∣ x ∧
      547 ^ 2 ∣ x ∧ 3613 ^ 2 ∣ x) :
    forcedDivisor ∣ x := by
  obtain ⟨h5, h11, h13, h29, h31, h53, h59, h71, h79, h131, h157, h173, h211, h347,
      h431, h547, h3613⟩ := hs
  have a := Nat.lcm_dvd (Nat.lcm_dvd ha hb) (Nat.lcm_dvd h5 h11)
  have b := Nat.lcm_dvd (Nat.lcm_dvd h13 h29) (Nat.lcm_dvd h31 h53)
  have c := Nat.lcm_dvd (Nat.lcm_dvd h59 h71) (Nat.lcm_dvd h79 h131)
  have d := Nat.lcm_dvd (Nat.lcm_dvd h157 h173) (Nat.lcm_dvd h211 h347)
  have e := Nat.lcm_dvd h431 (Nat.lcm_dvd h547 h3613)
  have h := Nat.lcm_dvd (Nat.lcm_dvd a b) (Nat.lcm_dvd c (Nat.lcm_dvd d e))
  exact h

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro x hx hbound ha hb _ _ _ hs
  have hle := Nat.le_of_dvd hx (required_factor ha hb hs)
  exact False.elim ((by decide : ¬ forcedDivisor ≤ 300)
    (hle.trans hbound))
