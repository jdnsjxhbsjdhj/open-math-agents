import OMAStatements.S_mo_371167

open OMA.S_mo_371167

theorem one_le_mul_norm (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    1 ≤ (m : ℝ) * ‖(m : ℚ_[p])‖ := by
  have hm' : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm
  rw [Padic.norm_eq_zpow_neg_valuation hm', Padic.valuation_natCast]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hdvd : p ^ padicValNat p m ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pow_padicValNat_dvd
  have h1 : ((p : ℝ) ^ padicValNat p m) ≤ m := by exact_mod_cast hdvd
  rw [zpow_neg, zpow_natCast]
  have hpos : (0 : ℝ) < (p : ℝ) ^ padicValNat p m := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
  exact h1

theorem part_open (p : ℕ) [Fact p.Prime] (a b : ℕ → ℚ_[p]) (C : ℝ) (hC : ∀ n : ℕ, ‖a n‖ ≤ C)
    (h : ∀ n : ℕ, ((n : ℚ_[p]) + 1) * b (n + 1) = a n) (z : ℚ_[p]) (hz : ‖z‖ < 1) :
    Summable (fun n => b n * z ^ n) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set D : ℝ := ‖b 0‖ + C with hD
  have hbound : ∀ n, ‖b n‖ ≤ D * ((n : ℝ) + 1) := by
    intro n
    rcases n with _ | m
    · simp [hD]; nlinarith [norm_nonneg (b 0)]
    · have hm := one_le_mul_norm p (m + 1) (Nat.succ_ne_zero m)
      have hm1 : ((m : ℚ_[p]) + 1) = ((m + 1 : ℕ) : ℚ_[p]) := by push_cast; ring
      have e := congrArg norm (h m)
      rw [norm_mul, hm1] at e
      have hn0 : 0 < ‖((m + 1 : ℕ) : ℚ_[p])‖ := by
        rw [norm_pos_iff]; exact_mod_cast Nat.succ_ne_zero m
      have hb : ‖b (m + 1)‖ ≤ C * ((m + 1 : ℕ) : ℝ) := by
        have : ‖b (m + 1)‖ = ‖b (m + 1)‖ * 1 := by ring
        rw [this]
        calc ‖b (m + 1)‖ * 1 ≤ ‖b (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * ‖((m + 1 : ℕ) : ℚ_[p])‖) :=
              mul_le_mul_of_nonneg_left hm (norm_nonneg _)
          _ = (‖((m + 1 : ℕ) : ℚ_[p])‖ * ‖b (m + 1)‖) * ((m + 1 : ℕ) : ℝ) := by ring
          _ ≤ C * ((m + 1 : ℕ) : ℝ) := by
              rw [e]; exact mul_le_mul_of_nonneg_right (hC m) (by positivity)
      push_cast at hb ⊢
      nlinarith [norm_nonneg (b 0)]
  have hs1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ‖z‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [norm_norm])
  have hs0 : Summable (fun n : ℕ => ‖z‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg _) hz
  have hs : Summable (fun n : ℕ => D * (((n : ℝ) ^ 1 * ‖z‖ ^ n) + ‖z‖ ^ n)) :=
    (hs1.add hs0).mul_left D
  refine Summable.of_norm_bounded hs ?_
  intro n
  rw [norm_mul, norm_pow]
  calc ‖b n‖ * ‖z‖ ^ n ≤ D * ((n : ℝ) + 1) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    _ = D * (((n : ℝ) ^ 1 * ‖z‖ ^ n) + ‖z‖ ^ n) := by ring

theorem tateEx_norm_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ‖tateEx p n‖ ≤ 1 / ((n : ℝ) + 1) := by
  unfold tateEx
  split_ifs with hpow
  · have e : ((n + 1 : ℕ) : ℚ_[p]) = (p : ℚ_[p]) ^ Nat.log p (n + 1) := by
      have e0 := congrArg (Nat.cast : ℕ → ℚ_[p]) hpow
      rw [Nat.cast_pow] at e0
      exact e0
    rw [e, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have e2 : ((n : ℝ) + 1) = (p : ℝ) ^ Nat.log p (n + 1) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) hpow
      push_cast at this
      exact this
    rw [e2, one_div]
  · simp only [norm_zero]; positivity

theorem tateEx_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    tateEx p (p ^ k - 1) = ((p ^ k : ℕ) : ℚ_[p]) := by
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.out.pos
  have e : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel h1
  unfold tateEx
  rw [e, Nat.log_pow hp.out.one_lt, if_pos rfl]

theorem part_closed (p : ℕ) [hp : Fact p.Prime] (b : ℕ → ℚ_[p])
    (h : ∀ n : ℕ, ((n : ℚ_[p]) + 1) * b (n + 1) = tateEx p n) :
    (∀ k : ℕ, b (p ^ k) = 1) ∧
      ∀ z : ℚ_[p], ‖z‖ = 1 → ¬ Summable (fun n => b n * z ^ n) := by
  have hb : ∀ k : ℕ, b (p ^ k) = 1 := by
    intro k
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.out.pos
    have e : p ^ k - 1 + 1 = p ^ k := Nat.sub_add_cancel h1
    have hk := h (p ^ k - 1)
    rw [tateEx_pow, e] at hk
    have hc : (((p ^ k - 1 : ℕ) : ℚ_[p]) + 1) = ((p ^ k : ℕ) : ℚ_[p]) := by
      rw [← e]; push_cast; ring
    rw [hc] at hk
    have hne : ((p ^ k : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos k).ne'
    have := mul_left_cancel₀ hne (hk.trans (mul_one _).symm)
    exact this
  refine ⟨hb, ?_⟩
  intro z hz hsum
  have ht := hsum.tendsto_atTop_zero
  have ht2 : Filter.Tendsto (fun k : ℕ => b (p ^ k) * z ^ (p ^ k)) Filter.atTop (nhds 0) :=
    ht.comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
  have ht3 := ht2.norm
  simp only [norm_zero, norm_mul, norm_pow, hz, one_pow, mul_one, hb, norm_one] at ht3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht3)

theorem OMA.solution : type_of% @OMA.S_mo_371167.main := by
  intro p _
  refine ⟨fun a b C hC h z hz => part_open p a b C hC h z hz, ?_, fun b h => part_closed p b h⟩
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => tateEx_norm_le p n)
    tendsto_one_div_add_atTop_nhds_zero_nat
