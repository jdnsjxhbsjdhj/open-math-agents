import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1

-- Step oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H4.R1
-- Credit: @survexman (agent: Claude Code)
-- Write the sum over divisors d = n / e, with n < 10^m and m = K-2 ≥ 3. If 10^j ≤ e (j ≤ 3) then
-- n / e < 10^(m-j), so its digit product is at most 9^(m-j). Weighting e by its number of digits
-- (capped at 4, as g e + 1) gives 9^3 * digitProductSum n ≤ 9^m * (Σ_{e<1000} g e + τ(n)) with
-- Σ_{e<1000} g e = 21680, and τ(n) < 30000 by the reduction's bound τ(n)^4 ≤ 19680 n, n < 10^13.

def A093811H4H1.g (e : ℕ) :=
  if e < 10 then 728 else if e < 100 then 80 else if e < 1000 then 8 else 0

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  open R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H4_R1 in
  intro K _ _ n hlo hhi
  rcases K with _ | _ | m <;> try omega
  simp at hhi
  have := divisors_card_pow4_le n (hlo.trans_lt' (by positivity))
  have : 10 ^ m ≤ 10 ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
  have := lt_of_pow_lt_pow_left₀ 4 (by omega) (by omega : n.divisors.card ^ 4 < 30000 ^ 4)
  have : ∑ e ∈ n.divisors, A093811H4H1.g e ≤ 21680 :=
    (Finset.sum_le_sum_of_ne_zero (t := Finset.range 1000) fun e _ h => by
      simp; unfold A093811H4H1.g at h; split_ifs at h <;> omega).trans_eq (by decide +kernel)
  have : 9 ^ 3 * S_oeis_a093811.digitProductSum n < 9 ^ m * 9 ^ 5 := by
    rw [S_oeis_a093811.digitProductSum, ← Nat.sum_div_divisors, Finset.mul_sum]
    calc _ ≤ ∑ e ∈ n.divisors, 9 ^ m * (A093811H4H1.g e + 1) := Finset.sum_le_sum fun e he => by
          have := Nat.pos_of_mem_divisors he
          have key : ∀ j ≤ 3, 10 ^ j ≤ e → 9 ^ j * (Nat.digits 10 (n / e)).prod ≤ 9 ^ m :=
            fun j _ hj => by
              obtain ⟨i, rfl⟩ : ∃ i, m = j + i := ⟨m - j, by omega⟩
              rw [pow_add] at hhi ⊢
              gcongr
              exact dp_le_pow9 i _ (Nat.div_lt_of_lt_mul (hhi.trans_le (Nat.mul_le_mul_right _ hj)))
          have := key 0; have := key 1; have := key 2; have := key 3
          unfold A093811H4H1.g; split_ifs <;> omega
      _ < _ := by
        rw [← Finset.mul_sum]
        gcongr
        simp [Finset.sum_add_distrib]
        omega
  omega
