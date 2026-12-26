import OMAReductions.R_Erdos820_erdos_820_variants_log_log_exponent_R1

/-! Prachar's averaging argument, as in Fan and Pollack, "The maximal order
of the shifted-prime divisor function". We sacrifice constants by multiplying
the final integer by X, so that its double logarithm is easy to bound. -/

open Filter Finset

namespace OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R2

private theorem average (D M : Finset ℕ) (L T : ℝ) (hL : 0 < L)
    (hD : T * L < (D.card : ℝ)) (hM : 0 < (M.card : ℝ))
    (h : ∀ d ∈ D, (M.card : ℝ) ≤
      ((M.filter (fun m => (d*m+1).Prime)).card : ℝ) * L) :
    ∃ m ∈ M, T < ((D.filter (fun d => (d*m+1).Prime)).card : ℝ) := by
  by_contra! hn
  have swap : (∑ d ∈ D, ((M.filter (fun m => (d*m+1).Prime)).card : ℝ)) =
      ∑ m ∈ M, ((D.filter (fun d => (d*m+1).Prime)).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    rw [Finset.sum_comm]
  have hs := Finset.sum_le_sum h
  rw [← Finset.sum_mul, swap] at hs
  have hu := mul_le_mul_of_nonneg_right (Finset.sum_le_sum hn) hL.le
  have hc := hs.trans hu
  simp only [sum_const, nsmul_eq_mul] at hc
  exact (not_lt_of_ge hc) (by
    rw [mul_assoc, mul_comm (D.card : ℝ)]
    exact mul_lt_mul_of_pos_left hD hM)

/-- A primorial with one prime removed per forbidden modulus should suffice.
The logarithmic loss pays for the density of primes in each progression. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ᶠ X : ℕ in atTop,
    ∀ E : Finset ℕ, E.card ≤ B → (∀ e ∈ E, 1 < e) →
    ∃ k : ℕ, 0 < k ∧ k ≤ X ∧ (∀ e ∈ E, ¬ e ∣ k) ∧
      4 * ((X : ℝ) ^ 12) ^ (a / Real.log (Real.log X)) * (Real.log X)^2 <
        (k.divisors.card : ℝ)

/-- A weak Alford–Granville–Pomerance type estimate for progressions
with a bounded list of exceptional divisors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ᶠ X : ℕ in atTop,
    ∃ E : Finset ℕ, E.card ≤ B ∧ (∀ e ∈ E, 1 < e) ∧
      ∀ d : ℕ, 0 < d → d ≤ X → (∀ e ∈ E, ¬ e ∣ d) →
        ((X^10 : ℕ) : ℝ) ≤
          (((Icc 1 (X^10)).filter (fun m => (d*m+1).Prime)).card : ℝ) *
            (Real.log X)^2

theorem main : H1 → H2 → OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1.H1 := by
  rintro h₁ ⟨B, h₂⟩
  obtain ⟨a, ha, hf⟩ := h₁ B
  refine ⟨a, ha, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨X, hX, hdiv, E, hB, he, hp⟩ :=
    frequently_atTop.mp (hf.and_eventually h₂) (max N 4)
  have hx : 4 ≤ X := (le_max_right _ _).trans hX
  have hx' : (4 : ℝ) ≤ X := by exact_mod_cast hx
  have hl : 1 < Real.log X := by
    apply (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < X)).mpr
    linarith [Real.exp_one_lt_three]
  obtain ⟨k, hk, hkX, havoid, hc⟩ := hdiv E hB he
  have hmcard : (Icc 1 (X^10)).card = X^10 := by simp
  obtain ⟨m, hm, ht⟩ := average k.divisors (Icc 1 (X^10)) _ _
    (sq_pos_of_pos (by linarith : 0 < Real.log X)) hc
    (by rw [hmcard]; positivity) (by
      intro d hd
      rw [hmcard]
      have hdv := (Nat.mem_divisors.mp hd).1
      exact hp d (Nat.pos_of_mem_divisors hd) ((Nat.le_of_dvd hk hdv).trans hkX)
        (fun e he' hed => havoid e he' (dvd_trans hed hdv)))
  obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
  let n := k*m*X
  have hxn : X ≤ n := Nat.le_mul_of_pos_left X (Nat.mul_pos hk hm1)
  have hn : n ≤ X^12 := by
    calc
      n ≤ X * X^10 * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul hkX hmX)
      _ = X^12 := by ring
  refine ⟨n, (le_max_left _ _).trans (hX.trans hxn), ?_⟩
  have hxr : (X : ℝ) ≤ n := by exact_mod_cast hxn
  have hlog := Real.log_le_log (by positivity) hxr
  have hll := Real.log_le_log (by linarith : 0 < Real.log X) hlog
  have hpos := Real.log_pos hl
  have hpow : (n : ℝ) ^ (a / Real.log (Real.log n)) ≤
      ((X : ℝ)^12) ^ (a / Real.log (Real.log X)) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n)
      (div_le_div_of_nonneg_left ha.le hpos hll))
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by positivity)
  refine lt_of_lt_of_le ((mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)).trans_lt ht) ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun d => d*m+1)
  · intro d hd
    obtain ⟨hd', hp'⟩ := mem_filter.mp hd
    have hdv : d*m ∣ n := dvd_mul_of_dvd_left
      (Nat.mul_dvd_mul (Nat.mem_divisors.mp hd').1 (dvd_refl m)) X
    have hle := Nat.le_of_dvd (by omega : 0 < n) hdv
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), hp', by simpa using hdv⟩
  · intro d _ e _ h
    exact Nat.eq_of_mul_eq_mul_right hm1 (Nat.add_right_cancel h)

end OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R2
