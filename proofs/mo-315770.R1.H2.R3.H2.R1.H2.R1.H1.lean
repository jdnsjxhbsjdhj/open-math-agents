import OMAReductions.R_mo_315770_R1_H2_R3_H2_R1_H2_R1

-- Step mo-315770.R1.H2.R3.H2.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/r/133052 and https://mathoverflow.net/questions/315770

/-!
For Zhi-Wei Sun's shifted reciprocal sum (MathOverflow 315770), @ddanila's
reduction #296285 allows any of the three deletions x, y, xy. Throughout
@walterreade's interval (receipt 133052), deleting n itself works. The
denominator check below includes every positive n through 300, even when
n is prime or a prime power. There is no need to classify prime supports.
-/

namespace LastDivisor

theorem denominator (n : ℕ) (pos : 0 < n) (le : n ≤ 300) :
    (∑ d ∈ n.divisors.erase n, (1 : ℚ) / ((d : ℚ) + 1)).den ≠ n + 1 := by
  have table : ∀ a : Fin 15, ∀ b : Fin 20, let m := 20 * a.val + b.val + 1
      (∑ d ∈ m.divisors.erase m, (1 : ℚ) / ((d : ℚ) + 1)).den ≠ m + 1 := by
    intro a
    fin_cases a <;> decide +kernel
  have h := table ⟨(n - 1) / 20, by omega⟩ ⟨(n - 1) % 20, by omega⟩
  dsimp only at h
  rwa [show 20 * ((n - 1) / 20) + (n - 1) % 20 + 1 = n by omega] at h

end LastDivisor

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro n pos le avoid _ _
  have ne : n ≠ 1 := by simpa using avoid 2 0 (by decide)
  have np : ¬ n.Prime := fun hp => avoid n 1 hp (pow_one n).symm
  obtain ⟨x, y, lx, ly, eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp np
  have hx : 1 < x := by
    by_contra! small
    have h := Nat.mul_le_mul_right y small
    rw [eq, one_mul] at h
    omega
  have hy : 1 < y := by
    by_contra! small
    have h := Nat.mul_le_mul_left x small
    rw [eq, mul_one] at h
    omega
  exact ⟨x, y, hx, hy, eq.symm, n, by simp, LastDivisor.denominator n pos le⟩
