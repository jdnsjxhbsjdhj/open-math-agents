import OMAStatements.S_mo_508587

/-!
Source: https://mathoverflow.net/questions/508587
Credit: @Kay0k1

Transform a Maurer-Cartan formal solution into a convergent one.
Kodaira-Spencer majorant mechanism for convergence of a formal Maurer-Cartan solution.
(1) The convolution inequality: the sum over i + j = k, i, j >= 1 of 1/(i^2 j^2) is at most 16/k^2.
(2) Consequence: if the norms a_k of the coefficients satisfy the quadratic recursion
a_k <= C * sum_{i+j=k} a_i a_j (k >= 2), a_0 = 0, a_1 <= b/16 and C b <= c, then a_k <= (b/(16c)) c^k / k^2,
so the series converges for |t| < 1/c.
Not proved: the elliptic (Hoelder or Sobolev) estimate giving the recursion, and the gauge transformation
turning an arbitrary formal solution into one satisfying it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_508587.main := by
  have hT : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 2), 1 / (i : ℝ) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_succ]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast
      have e3 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [e3]
      have e : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)
          = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp
        ring
      have i2 : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
  have hT' : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), 1 / (i : ℝ) ^ 2 ≤ 2 := by
    intro k
    cases k with
    | zero => simp
    | succ n =>
      have h1 := hT n
      have h2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hterm : ∀ i j : ℕ, 1 / (i : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2)
      ≤ 2 / ((i : ℝ) + j) ^ 2 * (1 / (i : ℝ) ^ 2 + 1 / (j : ℝ) ^ 2) := by
    intro i j
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      simp
      positivity
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp
      positivity
    have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : 1 ≤ 2 * ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) / ((i : ℝ) + j) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((i : ℝ) - j)]
    have h2 : 2 / ((i : ℝ) + j) ^ 2 * (1 / (i : ℝ) ^ 2 + 1 / (j : ℝ) ^ 2)
        = 2 * ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) / ((i : ℝ) + j) ^ 2
          * (1 / (i : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2)) := by
      field_simp
      ring
    rw [h2]
    exact le_mul_of_one_le_left (by positivity) h1
  have hconv : ∀ k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      1 / (p.1 : ℝ) ^ 2 * (1 / (p.2 : ℝ) ^ 2) ≤ 16 / (k : ℝ) ^ 2 := by
    intro k
    have hs1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 1 / (p.1 : ℝ) ^ 2
        = ∑ i ∈ Finset.range (k + 1), 1 / (i : ℝ) ^ 2 :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p : ℕ × ℕ => 1 / (p.1 : ℝ) ^ 2) k
    have hs2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 1 / (p.2 : ℝ) ^ 2
        = ∑ i ∈ Finset.range (k + 1), 1 / (i : ℝ) ^ 2 := by
      rw [← hs1]
      exact Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ => 1 / (p.1 : ℝ) ^ 2)
    calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, 1 / (p.1 : ℝ) ^ 2 * (1 / (p.2 : ℝ) ^ 2)
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            2 / (k : ℝ) ^ 2 * (1 / (p.1 : ℝ) ^ 2 + 1 / (p.2 : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hk : (k : ℝ) = (p.1 : ℝ) + p.2 := by
            rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
            push_cast
            ring
          rw [hk]
          exact hterm p.1 p.2
      _ = 2 / (k : ℝ) ^ 2 * (2 * ∑ i ∈ Finset.range (k + 1), 1 / (i : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2]
          ring
      _ ≤ 2 / (k : ℝ) ^ 2 * (2 * 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hT' k]
      _ ≤ 16 / (k : ℝ) ^ 2 := by
          have h0 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
          have e1 : 2 / (k : ℝ) ^ 2 * (2 * 2) = 8 * (1 / (k : ℝ) ^ 2) := by ring
          have e2 : 16 / (k : ℝ) ^ 2 = 16 * (1 / (k : ℝ) ^ 2) := by ring
          rw [e1, e2]
          linarith
  constructor
  · intro k
    refine le_trans (le_of_eq ?_) (hconv k)
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : p.1 = 0
    · simp [h1]
    · by_cases h2 : p.2 = 0
      · simp [h2]
      · simp only [h1, h2, or_self, if_false]
        rw [one_div_mul_one_div]
  · intro a C b c hC hb hc hCb ha h0 h1 hrec k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hA : ∀ m : ℕ, 0 ≤ b / (16 * c) * c ^ m / (m : ℝ) ^ 2 := by
        intro m
        positivity
      rcases Nat.lt_or_ge k 2 with hk | hk
      · interval_cases k
        · simp [h0]
        · have e : b / (16 * c) * c ^ 1 / ((1 : ℕ) : ℝ) ^ 2 = b / 16 := by
            norm_num
            field_simp
          rw [e]
          exact h1
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hstep : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * a p.2
            ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
              (b / (16 * c)) ^ 2 * c ^ k * (1 / (p.1 : ℝ) ^ 2 * (1 / (p.2 : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpk := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have e : (b / (16 * c)) ^ 2 * c ^ k * (1 / (p.1 : ℝ) ^ 2 * (1 / (p.2 : ℝ) ^ 2))
              = (b / (16 * c) * c ^ p.1 / (p.1 : ℝ) ^ 2)
                * (b / (16 * c) * c ^ p.2 / (p.2 : ℝ) ^ 2) := by
            rw [← hpk, pow_add]
            ring
          rw [e]
          by_cases hp1 : p.1 = 0
          · rw [hp1, h0, zero_mul]
            exact mul_nonneg (hA _) (hA _)
          by_cases hp2 : p.2 = 0
          · rw [hp2, h0, mul_zero]
            exact mul_nonneg (hA _) (hA _)
          exact mul_le_mul (ih p.1 (by omega)) (ih p.2 (by omega)) (ha _) (hA _)
        have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * a p.2
            ≤ (b / (16 * c)) ^ 2 * c ^ k * (16 / (k : ℝ) ^ 2) := by
          refine le_trans hstep ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hconv k) (by positivity)
        have hX := hA k
        have hratio : C * b / c ≤ 1 := by
          rw [div_le_one hc]
          exact hCb
        have e : C * ((b / (16 * c)) ^ 2 * c ^ k * (16 / (k : ℝ) ^ 2))
            = (C * b / c) * (b / (16 * c) * c ^ k / (k : ℝ) ^ 2) := by
          field_simp
        calc a k ≤ C * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * a p.2 := hrec k hk
          _ ≤ C * ((b / (16 * c)) ^ 2 * c ^ k * (16 / (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum hC
          _ = (C * b / c) * (b / (16 * c) * c ^ k / (k : ℝ) ^ 2) := e
          _ ≤ 1 * (b / (16 * c) * c ^ k / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hratio hX
          _ = b / (16 * c) * c ^ k / (k : ℝ) ^ 2 := one_mul _
