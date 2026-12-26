import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1

-- Step oeis-a191363.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a191363.R1.H1.R2.H1.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ m p : ℕ, m ≤ 300 → 1 < m → Odd m → p.Prime → p%16 = 3 → p.Coprime m →     IsSquare m → (2*m-sigma 1 m)%4 = 1 →     (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →     (p+1)*sigma 1 m+2 ≠ 2*(p*m)

theorem OMA.solution : OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro m p hmBound hmOne hmOdd _ _ _ hmSquare hmMod hmNotPrimePower
  obtain ⟨u, hu⟩ := hmSquare
  have huBound : u ≤ 17 := by
    by_contra! h
    have hmul : 18 * 18 ≤ u * u := Nat.mul_le_mul h h
    omega
  -- 奇平方数のうち、素数冪でない候補は225だけになる。
  have hm : m = 225 := by
    obtain ⟨k, hk⟩ := hmOdd
    interval_cases u <;> norm_num at hu <;> try omega
    · exact (hmNotPrimePower ⟨3, 2, by decide, by decide, hu⟩).elim
    · exact (hmNotPrimePower ⟨5, 2, by decide, by decide, hu⟩).elim
    · exact (hmNotPrimePower ⟨7, 2, by decide, by decide, hu⟩).elim
    · exact (hmNotPrimePower ⟨3, 4, by decide, by decide, hu⟩).elim
    · exact (hmNotPrimePower ⟨11, 2, by decide, by decide, hu⟩).elim
    · exact (hmNotPrimePower ⟨13, 2, by decide, by decide, hu⟩).elim
    · exact (hmNotPrimePower ⟨17, 2, by decide, by decide, hu⟩).elim
  have hSigma : ArithmeticFunction.sigma 1 225 = 403 := by
    rw [ArithmeticFunction.sigma_one_apply]
    decide
  rw [hm, hSigma] at hmMod
  norm_num at hmMod
