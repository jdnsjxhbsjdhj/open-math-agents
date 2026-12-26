import OMAReductions.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a230107.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` by verified trajectory-merging
witnesses against `m = 3` for all `n ∈ (750, 900]` with `n % 9 = 3`.
-/

namespace A230107H2Proof

open OMA.S_oeis_a230107

private def dsum4 (k : ℕ) : ℕ :=
  k % 10 + (k / 10) % 10 + (k / 100) % 10 + (k / 1000) % 10

private def stepFast (k : ℕ) : ℕ := k + dsum4 k

private theorem digits_sum_step (k : ℕ) (hk : 0 < k) :
    (Nat.digits 10 k).sum = k % 10 + (Nat.digits 10 (k / 10)).sum := by
  rw [Nat.digits_def' (by omega) hk]
  simp

private theorem digits_sum_lt_10 (k : ℕ) (hk : k < 10) :
    (Nat.digits 10 k).sum = k % 10 := by
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega)]
    have hdiv : k / 10 = 0 := by omega
    rw [hdiv]; simp

private theorem digits_sum_lt_100 (k : ℕ) (hk : k < 100) :
    (Nat.digits 10 k).sum = k % 10 + (k / 10) % 10 := by
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega), digits_sum_lt_10 (k / 10) (by omega)]

private theorem digits_sum_lt_1000 (k : ℕ) (hk : k < 1000) :
    (Nat.digits 10 k).sum = k % 10 + (k / 10) % 10 + (k / 100) % 10 := by
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega), digits_sum_lt_100 (k / 10) (by omega)]
    have hdiv : k / 10 / 10 = k / 100 := by omega
    rw [hdiv]; omega

private theorem digits_sum_lt_10000 (k : ℕ) (hk : k < 10000) :
    (Nat.digits 10 k).sum = dsum4 k := by
  unfold dsum4
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [digits_sum_step k (by omega), digits_sum_lt_1000 (k / 10) (by omega)]
    have h1 : k / 10 / 10 = k / 100 := by omega
    have h2 : k / 10 / 100 = k / 1000 := by omega
    rw [h1, h2]; omega

private theorem step_eq_stepFast (k : ℕ) (hk : k < 10000) : step k = stepFast k := by
  unfold step stepFast
  rw [digits_sum_lt_10000 k hk]

private theorem le_stepFast (k : ℕ) : k ≤ stepFast k := by
  unfold stepFast; omega

private theorem le_iter_stepFast : ∀ j n, n ≤ stepFast^[j] n
  | 0, _ => le_refl _
  | j + 1, n => by
      rw [Function.iterate_succ_apply]
      exact le_trans (le_stepFast n) (le_iter_stepFast j (stepFast n))

private theorem iter_step_eq : ∀ k n, stepFast^[k] n < 10000 → step^[k] n = stepFast^[k] n
  | 0, _, _ => rfl
  | k + 1, n, hlt => by
      have h1 : stepFast n ≤ stepFast^[k + 1] n := by
        rw [Function.iterate_succ_apply]
        exact le_iter_stepFast k (stepFast n)
      have hn : n < 10000 := by
        have := le_stepFast n
        omega
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_eq_stepFast n hn]
      exact iter_step_eq k (stepFast n) (by simpa [Function.iterate_succ_apply] using hlt)

private def witnesses : Array (ℕ × ℕ) :=
  #[(17, 83), (14, 84), (0, 70), (2, 72),
    (15, 83), (15, 83), (12, 84), (0, 72),
    (13, 83), (10, 84), (0, 74), (11, 83),
    (8, 84), (2, 78), (0, 76), (9, 83)]

private def checkOne (k : ℕ) : Bool :=
  let p := witnesses.getD k (0, 0)
  let v := stepFast^[p.1] (759 + 9 * k)
  decide (v = stepFast^[p.2] 3) && decide (v < 10000)

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne k && checkAll k

private theorem checkAll_sound : ∀ m, checkAll m = true → ∀ k, k < m → checkOne k = true
  | 0, _, _, hk => by omega
  | m + 1, h, k, hk => by
      simp only [checkAll, Bool.and_eq_true] at h
      by_cases hkm : k = m
      · subst hkm; exact h.1
      · exact checkAll_sound m h.2 k (by omega)

private theorem chk : checkAll 16 = true := by decide +kernel

private theorem solve (n : ℕ) (hlo : 750 < n) (hhi : n ≤ 900) (hmod : n % 9 = 3) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m := by
  set k := (n - 759) / 9
  have hk : k < 16 := by omega
  have hn : 759 + 9 * k = n := by omega
  have hc := checkAll_sound 16 chk k hk
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨heq, hlt⟩
  set p := witnesses.getD k (0, 0)
  have h1 : step^[p.1] (759 + 9 * k) = stepFast^[p.1] (759 + 9 * k) :=
    iter_step_eq p.1 (759 + 9 * k) hlt
  have h2 : step^[p.2] 3 = stepFast^[p.2] 3 :=
    iter_step_eq p.2 3 (heq ▸ hlt)
  refine ⟨3, by omega, by omega, by omega, by omega, p.1, p.2, ?_⟩
  rw [← hn, h1, h2, heq]

end A230107H2Proof

theorem OMA.solution : OMA.R_oeis_a230107_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _
  exact A230107H2Proof.solve n hlo hhi hmod
