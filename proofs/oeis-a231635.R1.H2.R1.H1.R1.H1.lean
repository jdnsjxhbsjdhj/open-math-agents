import OMAReductions.R_oeis_a231635_R1_H2_R1_H1_R1

/-!
# Coprime splits for the even inputs 102 through 700

For each half-input n we can take m = n / q with one of the pairs (q,k)
below. This covers even those n for which the simpler divisor test works.
-/
-- Step oeis-a231635.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY
-- Zhi-Wei Sun, OEIS A231635. Reductions by @yuka30240, @pRizz and @walterreade.

/-- Every composite below 137² has a prime divisor at most 137. -/
lemma OMA.prime_of_small_sieve {p : ℕ} (lo : 137 < p) (hi : p < 137^2)
    (hc : p.Coprime (Nat.factorial 137)) : Nat.Prime p := by
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hmin := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H1_R1.H1 := by
  have table : ∀ i : Fin 300,
      let n := i.val + 51
      ([(1,3),(1,7),(3,5),(1,5),(3,13),(1,9),(3,11),(1,15),(5,7),
        (2,13),(3,3),(9,5),(1,27),(3,4),(11,5),(2,8),(1,65)] : List (ℕ × ℕ)).any
        (fun t =>
          let m := n / t.1
          let k := t.2
          let p := 2 * (n / m * k * (m - k)) - 1
          decide (m ∣ n ∧ 2 ≤ k ∧ 2*k ≤ m ∧ k.Coprime m ∧
            137 < p ∧ p < 137^2 ∧ p.Coprime (Nat.factorial 137))) = true := by
    decide +kernel
  intro n hlo hhi _
  obtain ⟨i, rfl⟩ : ∃ i : Fin 300, n = i.val + 51 :=
    ⟨⟨n-51, by omega⟩, (Nat.sub_add_cancel (by omega : 51 ≤ n)).symm⟩
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp (table i)
  obtain ⟨hm, hk, hle, hc, lo, hi, hg⟩ := of_decide_eq_true ht
  exact ⟨_, hm, t.2, hk, hle, hc, OMA.prime_of_small_sieve lo hi hg⟩
