import OMAReductions.R_oeis_a037069_R1_H1_R1

-- Step oeis-a037069.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

open OMA.S_oeis_a037069 (countDigit)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bdfb55849e64969d7a57f5d206e4ff505192ff83/proofs/oeis-a037069.R2.H2.lean
-- Credit: @cenyejinxi, following @xor2k. Strengthened to two equivalences.
/-- Below or at the cutoff consisting of k eights, classify the two
highest counts. In the second case we give the amount subtracted
from one digit, including the possibility of a leading zero. -/
private lemma classify_eights : ∀ k r : ℕ, r ≤ 8 * (10 ^ k / 9) →
    countDigit 8 r ≤ k ∧ (countDigit 8 r = k ↔ r = 8 * (10 ^ k / 9)) ∧
      (countDigit 8 r + 1 = k ↔
        ∃ i d : ℕ, i < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ r + d * 10 ^ i = 8 * (10 ^ k / 9))
  | 0, r, h => by simp_all [countDigit]
  | k + 1, r, h => by
    have rem : 10 ^ k % 9 = 1 := by simp [Nat.pow_mod]
    have exp := pow_succ 10 k
    obtain ⟨bound, full, short⟩ := classify_eights k (r / 10) (by omega)
    have step : countDigit 8 r = countDigit 8 (r / 10) + if r % 10 = 8 then 1 else 0 := by
      cases r <;> simp [countDigit, List.count_cons]
    refine ⟨by split_ifs at step <;> omega, by split_ifs at step <;> omega, ?_, ?_⟩
    · intro hc
      split_ifs at step
      · obtain ⟨i,d,hi,h1,h8,eq⟩ := short.mp (by omega)
        exact ⟨i+1,d,by omega,h1,h8,by rw [pow_succ, ← mul_assoc]; omega⟩
      · have := full.mp (by omega)
        exact ⟨0,8 - r % 10,by omega,by omega,by omega,by simp only [pow_zero,mul_one]; omega⟩
    · rintro ⟨i,d,hi,h1,h8,eq⟩
      cases i with
      | zero =>
        simp only [pow_zero, mul_one] at eq
        have := full.mpr (by omega)
        rw [if_neg (by omega : r % 10 ≠ 8)] at step
        omega
      | succ i =>
        rw [pow_succ, ← mul_assoc] at eq
        have := short.mpr ⟨i,d,by omega,h1,h8,by omega⟩
        rw [if_pos (by omega : r % 10 = 8)] at step
        omega

theorem OMA.solution : OMA.R_oeis_a037069_R1_H1_R1.H2 := by
  intro n r h
  have hshort := (classify_eights (n+1) r h).2.2
  constructor
  · intro count
    obtain ⟨i,d,hi,h1,h8,eq⟩ := hshort.mp (by omega)
    exact ⟨i,d,by omega,h1,h8,by omega,by omega⟩
  · rintro ⟨i,d,hi,h1,h8,eq,le⟩
    exact Nat.succ.inj (hshort.mpr ⟨i,d,by omega,h1,h8,by omega⟩)
