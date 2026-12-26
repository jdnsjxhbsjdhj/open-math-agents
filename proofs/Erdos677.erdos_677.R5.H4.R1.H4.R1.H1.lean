import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1_H4_R1

/-!
# Proof of `Erdos677.erdos_677.R5.H4.R1.H4.R1.H1` (single-prime cubic corridor)

From `Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)` with `p` prime, `p ≤ k`,
`m ≥ n + k`, `m + k < 3 * (n + k)`, and `n + k ≤ k ^ 3`:
1. `0 < p * (m - n) < k * (2 * (n + k)) ≤ 2 * k ^ 4`, so
   `Finset.lcmInterval 0 (k - 1) < 2 * k ^ 4`.
2. By the elementary beta-sum identity
   `∑ j ∈ Finset.range (a + 1), (-1)^j * C(a, j) / (b + 1 + j) = a! * b! / (a + b + 1)!`,
   taking `a = b = r` gives `(2 * r + 1) * C(2 * r, r) ≤ Finset.lcmInterval 0 (2 * r + 1)`.
3. Since `4 ^ r = ∑ i ≤ 2 * r, C(2 * r, i) ≤ (2 * r + 1) * C(2 * r, r)`, taking
   `r = (k - 2) / 2` gives `2 ^ (k - 3) ≤ 4 ^ r ≤ Finset.lcmInterval 0 (k - 1)`.
4. By induction, `2 * k ^ 4 ≤ 2 ^ (k - 3)` for all `k ≥ 26`. Contradiction.
-/

private lemma lcmInterval_ne_zero (m k : ℕ) : Finset.lcmInterval m k ≠ 0 := by
  unfold Finset.lcmInterval
  exact Finset.lcm_ne_zero_iff.mpr fun x hx => by
    have := (Finset.mem_Ioc.mp hx).1
    dsimp [id]
    omega

private lemma lcmInterval_pos (m k : ℕ) : 0 < Finset.lcmInterval m k :=
  Nat.pos_of_ne_zero (lcmInterval_ne_zero m k)

private lemma lcmInterval_zero_mono {a b : ℕ} (h : a ≤ b) :
    Finset.lcmInterval 0 a ≤ Finset.lcmInterval 0 b := by
  apply Nat.le_of_dvd (lcmInterval_pos 0 b)
  unfold Finset.lcmInterval
  apply Finset.lcm_dvd
  intro x hx
  have hx' : x ∈ Finset.Ioc 0 (0 + b) := by
    have := Finset.mem_Ioc.mp hx
    exact Finset.mem_Ioc.mpr ⟨this.1, by omega⟩
  exact Finset.dvd_lcm hx'

private lemma beta_sum (a b : ℕ) :
    ∑ j ∈ Finset.range (a + 1),
      ((-1 : ℚ) ^ j * (a.choose j : ℚ) / (b + 1 + j : ℚ)) =
    (a.factorial * b.factorial : ℚ) / (a + b + 1).factorial := by
  induction a generalizing b with
  | zero =>
    simp [Nat.factorial_succ]
    field_simp
  | succ a ih =>
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * ((a + 1).choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ) =
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ)) -
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ k * (a.choose k : ℚ) / (b + 1 + 1 + k : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ]
      push_cast
      have hden : (b + 1 + (k + 1) : ℚ) = (b + 1 + 1 + k : ℚ) := by ring
      rw [hden, pow_succ]
      ring
    have hcast :
        ∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * ((a + 1).choose (k + 1) : ℚ) / (b + 1 + ↑(k + 1) : ℚ) =
        ∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * ((a + 1).choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ) := by
      apply Finset.sum_congr rfl; intro k _; push_cast; rfl
    rw [hcast, hsplit]
    have hfirst :
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ)) +
        (-1 : ℚ) ^ 0 * ((a + 1).choose 0 : ℚ) / (b + 1 + 0 : ℚ) =
        ∑ j ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ j * (a.choose j : ℚ) / (b + 1 + j : ℚ) := by
      have hzero :
          ∑ k ∈ Finset.range (a + 1),
            (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ) =
          ∑ k ∈ Finset.range a,
            (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ) := by
        rw [Finset.sum_range_succ]
        simp
      rw [hzero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp
    have hrew :
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ)) -
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ k * (a.choose k : ℚ) / (b + 1 + 1 + k : ℚ)) +
        (-1 : ℚ) ^ 0 * ((a + 1).choose 0 : ℚ) / (b + 1 + 0 : ℚ) =
        ((∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ (k + 1) * (a.choose (k + 1) : ℚ) / (b + 1 + (k + 1) : ℚ)) +
        (-1 : ℚ) ^ 0 * ((a + 1).choose 0 : ℚ) / (b + 1 + 0 : ℚ)) -
        (∑ k ∈ Finset.range (a + 1),
          (-1 : ℚ) ^ k * (a.choose k : ℚ) / ((b + 1 : ℕ) + 1 + k : ℚ)) := by
      push_cast; ring
    rw [Nat.cast_zero, hrew, hfirst, ih b, ih (b + 1)]
    have hidx : a + (b + 1) + 1 = a + b + 2 := by omega
    have hidx2 : a + 1 + b + 1 = a + b + 2 := by omega
    rw [hidx, hidx2]
    have hfac1 : ((a + b + 2).factorial : ℚ) =
        ((a + b + 2 : ℕ) : ℚ) * ((a + b + 1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (a + b + 1)
    have hfac2 : ((b + 1).factorial : ℚ) = ((b + 1 : ℕ) : ℚ) * (b.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ b
    have hfac3 : ((a + 1).factorial : ℚ) = ((a + 1 : ℕ) : ℚ) * (a.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ a
    have hne1 : ((a + b + 1).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : ((a + b + 2).factorial : ℚ) ≠ 0 := by positivity
    rw [hfac1, hfac2, hfac3]
    field_simp [hne1]
    push_cast
    ring

private lemma center_binomial_le_lcmInterval (r : ℕ) :
    (2 * r + 1) * (2 * r).choose r ≤ Finset.lcmInterval 0 (2 * r + 1) := by
  set L := Finset.lcmInterval 0 (2 * r + 1)
  have hL_pos : 0 < L := lcmInterval_pos 0 (2 * r + 1)
  set S : ℤ :=
    ∑ j ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ j * (r.choose j : ℤ) * ((L / (r + 1 + j) : ℕ) : ℤ)
  have hdiv_cast : ∀ j ∈ Finset.range (r + 1),
      ((L / (r + 1 + j) : ℕ) : ℚ) = (L : ℚ) / (r + 1 + j : ℚ) := by
    intro j hj
    have hjlt : j < r + 1 := Finset.mem_range.mp hj
    have hmem : r + 1 + j ∈ Finset.Ioc 0 (0 + (2 * r + 1)) := by
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hdvd : r + 1 + j ∣ L := by
      simpa [L, Finset.lcmInterval] using Finset.dvd_lcm (f := id) hmem
    have hne : (r + 1 + j : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hSQ : (S : ℚ) = (L : ℚ) * ((r.factorial * r.factorial : ℚ) / (2 * r + 1).factorial) := by
    have h2r : r + r + 1 = 2 * r + 1 := by omega
    rw [← h2r, ← beta_sum r r]
    simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hdiv_cast j hj]
    ring
  have hchoose_eq : (2 * r).choose r * (r.factorial * r.factorial) = (2 * r).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
    have hsub : 2 * r - r = r := by omega
    rw [hsub] at h
    linarith
  have hfac_eq : (2 * r + 1).factorial = (2 * r + 1) * (2 * r).factorial :=
    Nat.factorial_succ (2 * r)
  have hmulQ :
      (S : ℚ) * (((2 * r + 1) * (2 * r).choose r : ℕ) : ℚ) = (L : ℚ) := by
    rw [hSQ]
    have hne_f : ((2 * r + 1).factorial : ℚ) ≠ 0 := by positivity
    have hprod_eq :
        (((2 * r + 1) * (2 * r).choose r : ℕ) : ℚ) * (r.factorial * r.factorial : ℚ) =
        ((2 * r + 1).factorial : ℚ) := by
      have hn : (2 * r + 1) * (2 * r).choose r * (r.factorial * r.factorial) =
          (2 * r + 1).factorial := by
        rw [mul_assoc, hchoose_eq, ← hfac_eq]
      exact_mod_cast hn
    field_simp [hne_f]
    linarith [hprod_eq]
  have hmulZ : S * (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ) = (L : ℤ) := by
    exact_mod_cast hmulQ
  have hS_pos : 0 < S := by
    by_contra h
    push Not at h
    have hc_pos : (0 : ℤ) ≤ (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ) := by positivity
    have : S * (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hc_pos
    omega
  have hleZ : (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ) ≤ (L : ℤ) := by
    calc (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ)
        = 1 * (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ) := by ring
      _ ≤ S * (((2 * r + 1) * (2 * r).choose r : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = (L : ℤ) := hmulZ
  exact_mod_cast hleZ

private lemma four_pow_le_center_binomial_mul (r : ℕ) :
    4 ^ r ≤ (2 * r + 1) * (2 * r).choose r := by
  have h4 : (4 : ℕ) ^ r = 2 ^ (2 * r) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← Nat.sum_range_choose (2 * r)]
  calc ∑ i ∈ Finset.range (2 * r + 1), (2 * r).choose i
      ≤ ∑ _i ∈ Finset.range (2 * r + 1), (2 * r).choose r := by
        apply Finset.sum_le_sum
        intro i _
        simpa [show 2 * r / 2 = r by omega] using Nat.choose_le_middle i (2 * r)
    _ = (2 * r + 1) * (2 * r).choose r := by
        simp

private lemma two_mul_pow_four_le_two_pow : ∀ k : ℕ, 26 ≤ k → 2 * k ^ 4 ≤ 2 ^ (k - 3) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
      have : k + 1 - 3 = (k - 3) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h1 : 4 * k ^ 3 ≤ k ^ 4 := by
        calc 4 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 4 := by ring
      have h2 : 6 * k ^ 2 ≤ k ^ 3 := by
        calc 6 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 3 := by ring
      have h3 : 4 * k + 1 ≤ k ^ 2 := by nlinarith
      nlinarith
    linarith

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1.H1 := by
  intro m n k _hk hmn _hm5 _hn5 hr3 _hcrt _hc2 _hc3 _hc4 hk26 hnk ⟨p, hp, hpk, hdvd⟩ _heq
  have hsub_pos : 0 < m - n := by omega
  have hsub_lt : m - n < 2 * (n + k) := by omega
  have hprod_pos : 0 < p * (m - n) := Nat.mul_pos hp.pos hsub_pos
  have hupper : Finset.lcmInterval 0 (k - 1) < 2 * k ^ 4 := by
    have hle : Finset.lcmInterval 0 (k - 1) ≤ p * (m - n) := Nat.le_of_dvd hprod_pos hdvd
    have hlt : p * (m - n) < 2 * k ^ 4 := by
      calc p * (m - n)
          ≤ k * (m - n) := Nat.mul_le_mul_right (m - n) hpk
        _ < k * (2 * (n + k)) := Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
        _ ≤ k * (2 * k ^ 3) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 hnk)
        _ = 2 * k ^ 4 := by ring
    exact lt_of_le_of_lt hle hlt
  set r := (k - 2) / 2
  have hlower : 2 * k ^ 4 ≤ Finset.lcmInterval 0 (k - 1) := by
    calc 2 * k ^ 4
        ≤ 2 ^ (k - 3) := two_mul_pow_four_le_two_pow k hk26
      _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ r := by rw [pow_mul]; norm_num
      _ ≤ (2 * r + 1) * (2 * r).choose r := four_pow_le_center_binomial_mul r
      _ ≤ Finset.lcmInterval 0 (2 * r + 1) := center_binomial_le_lcmInterval r
      _ ≤ Finset.lcmInterval 0 (k - 1) := lcmInterval_zero_mono (by omega)
  omega
