import OMAStatements.S_oeis_a231817

/-! A zero digit in `n` kills the digit product because `n` is one of its own
divisors. Deleting the last digit leaves at most nine choices at each step
for the exceptional integers. -/

open Finset Filter OMA.S_oeis_a231817

private def Z k := {n ∈ range (10 ^ k) | 0 ∉ Nat.digits 10 n}

theorem OMA.solution : type_of% @OMA.S_oeis_a231817.main := by
  have key k : #(Z k) < 2 * 9 ^ k := by
    induction' k with k
    · decide
    refine (card_le_card_of_injOn (fun n => (n / 10, n % 10)) (fun n hn => ?_)
      fun n _ m _ h => by simp at h; omega).trans_lt ((card_insert_le 0 (Z k ×ˢ Ico 1 10)).trans_lt ?_)
    all_goals ((try rcases n with _ | n) <;> simp_all [Z, pow_succ] <;> omega)
  have h := ((tendsto_pow_atTop_nhds_zero_iff.2 (by norm_num : |(9 / 10 : ℝ)| < 1)).comp
    (Nat.log_monotone.tendsto_atTop_atTop fun k => ⟨10 ^ k, (Nat.log_pow (by decide) k).ge⟩)).const_mul 18
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => by positivity) (fun N => ?_) h
  obtain rfl | hN := eq_or_ne N 0
  · simp
  set k := Nat.log 10 N
  have : exceptions N < _ := (card_le_card fun n hn => by
    simp [Z] at *
    exact ⟨hn.1.2.trans_lt (Nat.lt_pow_succ_log_self (by decide) N),
      fun hd => hn.2 ⟨0, prod_eq_zero (Nat.mem_divisors_self n (by omega)) (List.prod_eq_zero hd)⟩⟩).trans_lt (key (k + 1))
  calc _ ≤ (2 * 9 ^ (k + 1) : ℝ) / 10 ^ k := by
        gcongr; exact_mod_cast this.le; exact_mod_cast Nat.pow_log_le_self 10 hN
    _ = 18 * (9 / 10) ^ k := by rw [div_pow]; ring
