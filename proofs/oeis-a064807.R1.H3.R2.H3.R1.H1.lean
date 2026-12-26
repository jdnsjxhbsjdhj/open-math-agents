import OMAReductions.R_oeis_a064807_R1_H3_R2_H3_R1

-- Credit: @remuonageru

open ArithmeticFunction Finset

/-- Sum the positive divisors of n up to and including a moving cutoff. -/
private def sumTo (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun d s => s + if n % (d+1) = 0 then d+1 else 0)

private lemma sumTo_eq (n m : ℕ) :
    sumTo n m = ∑ d ∈ Ico 1 (m+1), if d ∣ n then d else 0 := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ m+1), ← ih]
    simp only [Nat.dvd_iff_mod_eq_zero]
    rfl

private lemma sumTo_self (n : ℕ) : sumTo n n = sigma 1 n := by
  rw [sumTo_eq, sigma_one_apply, Nat.divisors, sum_filter]

/- None of the 33 candidates in the residue class is multiply perfect. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private lemma check_sevens : ∀ t : Fin 33,
    let n := 9 * t.val + 7
    sumTo n n % n ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R2_H3_R1.H1 := by
  intro n k hb _ hr _ _ _ _ h
  have hrem : sumTo n n % n ≠ 0 := by
    have htest := check_sevens ⟨n / 9, by omega⟩
    change sumTo (9 * (n/9) + 7) (9 * (n/9) + 7) % (9 * (n/9) + 7) ≠ 0 at htest
    rwa [show 9 * (n/9) + 7 = n by omega] at htest
  rw [sumTo_self, h] at hrem
  exact (hrem (Nat.mul_mod_right n k)).elim
