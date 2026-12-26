import OMAReductions.R_oeis_a007917_R2_H2_R1

/- The interval in https://lefttosolve.com/r/133431 uses the logarithmic criterion
from https://github.com/lefttosolve2/open-math-agents/pull/145074.
An integer certificate verifies ∑ 2^(φ(k)+1) < 2^(p+1) for a prime p ≤ n
throughout the interval except at 4, 9, 10, each excluded by a prime square.
Multiplying each summand by (exp(1)/2)^(φ(k)+1) then gives the needed bound. -/

open Finset OMA.S_oeis_a007917 OMA.R_oeis_a007917_R2

private def coprimeCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => coprimeCount n i + if n.gcd i = 1 then 1 else 0

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | t+1, n, p, w =>
    let q := if n.Prime then n else p
    let v := w + 2 ^ (coprimeCount n n + 1)
    decide (n = 4 ∨ n = 9 ∨ n = 10 ∨ v < 2 ^ (q+1)) && scan t (n+1) q v

set_option maxRecDepth 4096 in
private theorem checked : scan 301 2 0 0 = true := by decide +kernel

private lemma coprimeCount_eq (n : ℕ) : coprimeCount n n = n.totient := by
  have h (i : ℕ) :
      coprimeCount n i = ∑ k ∈ range i, if n.gcd k = 1 then 1 else 0 := by
    induction i with
    | zero => simp [coprimeCount]
    | succ i ih => rw [coprimeCount, ih, sum_range_succ]
  rw [h, Nat.totient_eq_card_coprime, card_eq_sum_ones, sum_filter]

private lemma scan_bound (m : ℕ) (h4 : m ≠ 4) (h9 : m ≠ 9) (h10 : m ≠ 10)
    (t n p w : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) (hmt : m < n + t) (hp : p ≤ a m)
    (hw : w = ∑ k ∈ Ico 2 n, 2 ^ (k.totient + 1))
    (hs : scan t n p w = true) :
    (∑ k ∈ Icc 2 m, 2 ^ (k.totient + 1) : ℕ) < 2 ^ (a m + 1) := by
  induction t generalizing n p w with
  | zero => omega
  | succ t ih =>
    rw [scan, Bool.and_eq_true, decide_eq_true_eq] at hs
    let q := if n.Prime then n else p
    let v := w + 2 ^ (coprimeCount n n + 1)
    have hq : q ≤ a m := by
      unfold q
      split
      · exact le_previousPrime_of_prime (by assumption) hnm
      · exact hp
    have hv : v = ∑ k ∈ Ico 2 (n + 1), 2 ^ (k.totient + 1) := by
      unfold v
      rw [sum_Ico_succ_top hn, hw, coprimeCount_eq]
    by_cases he : n = m
    · subst n
      have hb : v < 2 ^ (q + 1) := hs.1.resolve_left h4 |>.resolve_left h9 |>.resolve_left h10
      rw [Ico_add_one_right_eq_Icc] at hv
      rw [← hv]
      exact hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hq 1))
    · exact ih (n + 1) q v (by omega) (by omega) (by omega) hq hv hs.2

private lemma exp_bound (n p : ℕ)
    (hw : (∑ k ∈ Icc 2 n, 2 ^ (k.totient + 1) : ℕ) < 2 ^ (p + 1)) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((p : ℝ) + 1) := by
  let r := Real.exp 1 / 2
  have hr : 1 ≤ r := by
    apply (one_le_div (by norm_num : (0 : ℝ) < 2)).mpr
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have he (j : ℕ) : Real.exp ((j : ℝ) + 1) = 2 ^ (j + 1) * r ^ (j + 1) := by
    rw [← mul_pow, show 2 * r = Real.exp 1 from mul_div_cancel₀ _ (by norm_num),
      ← Real.exp_nat_mul, mul_one, Nat.cast_succ]
  have hwr : (∑ k ∈ Icc 2 n, (2 : ℝ) ^ (k.totient + 1)) < (2 : ℝ) ^ (p + 1) := by
    exact_mod_cast hw
  calc
    _ ≤ ∑ k ∈ Icc 2 n, (2 : ℝ) ^ (k.totient + 1) * r ^ (p + 1) := by
      apply sum_le_sum
      intro k hk
      have hk' : 2 ^ (k.totient + 1) < (2 : ℕ) ^ (p + 1) := by
        refine lt_of_le_of_lt ?_ hw
        exact single_le_sum (f := fun i : ℕ => 2 ^ (i.totient + 1)) (fun i _ => Nat.zero_le _) hk
      have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk'
      rw [he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hle.le) (by positivity)
    _ < (2 : ℝ) ^ (p + 1) * r ^ (p + 1) := by
      rw [← sum_mul]
      exact mul_lt_mul_of_pos_right hwr (pow_pos (zero_lt_one.trans_le hr) _)
    _ = _ := (he p).symm

theorem OMA.solution : OMA.R_oeis_a007917_R2_H2_R1.H1 := by
  intro n lo hi _ noSquare
  obtain ⟨hp, hpn⟩ := previousPrime_mem n lo
  have small : n ≠ 4 := by
    intro h
    apply noSquare
    refine ⟨2, Nat.prime_two, ?_, by omega⟩
    have hne : a n ≠ 4 := by
      intro he
      rw [he] at hp
      exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have next : n ≠ 9 ∧ n ≠ 10 := by
    have hn : ¬ (9 ≤ n ∧ n ≤ 10) := by
      intro h
      apply noSquare
      refine ⟨3, Nat.prime_three, ?_, by omega⟩
      have h9 : a n ≠ 9 := by
        intro he
        rw [he] at hp
        exact (by decide : ¬ Nat.Prime 9) hp
      have h10 : a n ≠ 10 := by
        intro he
        rw [he] at hp
        exact (by decide : ¬ Nat.Prime 10) hp
      omega
    omega
  apply (floor_eq_iff_upper n lo).mpr
  apply exp_bound
  exact scan_bound n small next.1 next.2 301 2 0 0 (by decide) lo (by omega)
    (Nat.zero_le _) (by simp) checked
