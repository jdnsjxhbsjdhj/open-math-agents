import OMAStatements.S_arxiv_1804_09702

open OMA.S_arxiv_1804_09702
open scoped Topology Interval
open Filter

namespace OMA.P_arxiv_1804_09702

/-! ### Abel summation and Rankin-Selberg bounds -/

lemma abel_summation_Icc (f w : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, f m * w m =
      (∑ k ∈ Finset.Icc 1 N, f k) * w N +
        ∑ m ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 m, f k) * (w m - w (m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · have hIcc1 : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hIcc2 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hn1 : N + 2 ∉ Finset.Icc 1 (N + 1) := by simp [Finset.mem_Icc]
      have hn2 : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
      rw [hIcc1, Finset.sum_insert hn1, Finset.sum_insert hn1, ih]
      have hsub1 : N + 1 - 1 = N := by omega
      have hsub2 : N + 1 + 1 - 1 = N + 1 := by omega
      have hadd : N + 1 + 1 = N + 2 := by omega
      rw [hsub1, hsub2, hadd]
      simp only [hIcc2, Finset.sum_insert hn2]
      ring

lemma sum_Icc_sq_mul_antitone_le (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 ≤ C * (M : ℝ))
    (w : ℕ → ℝ) (hw_nonneg : ∀ m, 1 ≤ m → 0 ≤ w m)
    (hw_anti : ∀ m, 1 ≤ m → w (m + 1) ≤ w m) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 * w m ≤ C * ∑ m ∈ Finset.Icc 1 N, w m := by
  rcases N with _ | N
  · simp
  · rw [abel_summation_Icc (fun m => ‖a m‖ ^ 2) w (N + 1)]
    have h1 : (∑ k ∈ Finset.Icc 1 (N + 1), ‖a k‖ ^ 2) * w (N + 1) ≤
        (C * ((N + 1 : ℕ) : ℝ)) * w (N + 1) :=
      mul_le_mul_of_nonneg_right (ha (N + 1)) (hw_nonneg (N + 1) (by omega))
    have h2 : ∑ m ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 m, ‖a k‖ ^ 2) * (w m - w (m + 1)) ≤
        ∑ m ∈ Finset.Icc 1 N, (C * (m : ℝ)) * (w m - w (m + 1)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      exact mul_le_mul_of_nonneg_right (ha m) (sub_nonneg.mpr (hw_anti m hm.1))
    have hsum_one : ∀ M : ℕ, ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) = (M : ℝ) := by
      intro M
      simp
    have h3 : ∑ m ∈ Finset.Icc 1 (N + 1), w m =
        ∑ m ∈ Finset.Icc 1 (N + 1), (1 : ℝ) * w m := by simp
    rw [h3, abel_summation_Icc (fun _ => (1 : ℝ)) w (N + 1)]
    simp only [Nat.add_one_sub_one, hsum_one]
    calc
      (∑ k ∈ Finset.Icc 1 (N + 1), ‖a k‖ ^ 2) * w (N + 1) +
          ∑ m ∈ Finset.Icc 1 N, (∑ k ∈ Finset.Icc 1 m, ‖a k‖ ^ 2) * (w m - w (m + 1))
        ≤ (C * ((N + 1 : ℕ) : ℝ)) * w (N + 1) +
            ∑ m ∈ Finset.Icc 1 N, (C * (m : ℝ)) * (w m - w (m + 1)) := add_le_add h1 h2
      _ = C * (((N + 1 : ℕ) : ℝ) * w (N + 1) +
            ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (w m - w (m + 1))) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun m _ => by ring

lemma sum_Icc_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, f m = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), Finset.sum_range_succ, ih, add_comm]

lemma summable_rpow_inv_succ (p : ℝ) (hp : 1 < p) :
    Summable (fun m : ℕ => ((m + 1 : ℝ) ^ p)⁻¹) := by
  have h : Summable (fun m : ℕ => ((m : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  simpa using (summable_nat_add_iff 1).mpr h

lemma summable_rankin_selberg (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 ≤ C * (M : ℝ)) :
    Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp : 1 < (1 : ℝ) + 1 / (n : ℝ) := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hw_sum : Summable (fun m : ℕ => ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⁻¹) :=
    summable_rpow_inv_succ _ hp
  refine summable_of_sum_range_le (c := C * ∑' m : ℕ, ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⁻¹)
    (fun m => by positivity) fun N => ?_
  let w : ℕ → ℝ := fun m => ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⁻¹
  have hw_nonneg : ∀ m, 1 ≤ m → 0 ≤ w m := fun m _ => by positivity
  have hw_anti : ∀ m, 1 ≤ m → w (m + 1) ≤ w m := by
    intro m hm
    dsimp [w]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ m) (by linarith)
  calc
    ∑ m ∈ Finset.range N, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
      = ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 * w m := by
        rw [sum_Icc_eq_sum_range (fun m => ‖a m‖ ^ 2 * w m) N]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp [w]; push_cast; rw [div_eq_mul_inv]
    _ ≤ C * ∑ m ∈ Finset.Icc 1 N, w m :=
        sum_Icc_sq_mul_antitone_le a C hC ha w hw_nonneg hw_anti N
    _ = C * ∑ m ∈ Finset.range N, ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⁻¹ := by
        rw [sum_Icc_eq_sum_range]
        refine congr_arg _ (Finset.sum_congr rfl fun m _ => by dsimp [w]; push_cast; rfl)
    _ ≤ C * ∑' m : ℕ, ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact hw_sum.sum_le_tsum (Finset.range N) (fun k _ => by positivity)

lemma sum_Icc_sq_div_le_tsum (n : ℕ) (a : ℕ → ℂ)
    (hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))))
    (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))) ≤
      ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))) := by
  rw [sum_Icc_eq_sum_range]
  have hcast : ∑ m ∈ Finset.range M, ‖a (m + 1)‖ ^ 2 / (((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))) =
      ∑ m ∈ Finset.range M, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))) := by
    refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
  rw [hcast]
  exact hsum.sum_le_tsum (Finset.range M) (fun k _ => by positivity)

lemma sum_Icc_norm_div_le (n : ℕ) (a : ℕ → ℂ)
    (hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))))
    (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ‖a m‖ / ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ)))) ≤
      Real.sqrt ((∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * (M : ℝ)) := by
  set C₀ := ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
    (fun m => ‖a m‖ / ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))))) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hcs
  have hsq : ∑ m ∈ Finset.Icc 1 M, (‖a m‖ / ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))))) ^ 2 =
      ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
    rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm0.le]
    congr 2
    ring
  rw [hsq] at hcs
  have hle : (∑ m ∈ Finset.Icc 1 M, ‖a m‖ / ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))))) ^ 2 ≤
      C₀ * (M : ℝ) := by
    calc
      (∑ m ∈ Finset.Icc 1 M, ‖a m‖ / ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))))) ^ 2
        ≤ (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * (M : ℝ) := hcs
      _ ≤ C₀ * (M : ℝ) := mul_le_mul_of_nonneg_right (sum_Icc_sq_div_le_tsum n a hsum M) (by positivity)
  exact Real.le_sqrt_of_sq_le hle

/-! ### Elementary power and Bernoulli inequalities -/

lemma one_sub_mul_le_pow_nat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    calc
      1 - ((n : ℝ) + 1) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
        nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (n + 1) := by rw [pow_succ]

lemma one_sub_rpow_inv_le (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ ((1 : ℝ) / (n : ℝ)) ≤ 1 - t / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h0_lhs : 0 ≤ (1 - t) ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht1) _
  have h0_rhs : 0 ≤ 1 - t / (n : ℝ) := by
    have : t / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      exact ht1.trans (by exact_mod_cast hn)
    linarith
  rw [← pow_le_pow_iff_left₀ h0_lhs h0_rhs (by omega : n ≠ 0)]
  rw [← Real.rpow_natCast ((1 - t) ^ _), ← Real.rpow_mul (sub_nonneg.mpr ht1)]
  have hpow : ((1 : ℝ) / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
  rw [hpow, Real.rpow_one]
  have h := one_sub_mul_le_pow_nat (x := t / (n : ℝ)) (by positivity)
    ((div_le_one hn_pos).mpr (ht1.trans (by exact_mod_cast hn))) n
  have hmul : (n : ℝ) * (t / (n : ℝ)) = t := by field_simp
  rwa [hmul] at h

lemma rpow_sub_rpow_ge (n : ℕ) (hn : 3 ≤ n) {m k M : ℕ} (hm : 1 ≤ m) (hmk : m < k) (hkM : k ≤ M) :
    (1 : ℝ) / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))) ≤
      (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) - (m : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk.le
  have hdiv : (m : ℝ) / (k : ℝ) = 1 - ((k - m : ℕ) : ℝ) / (k : ℝ) := by
    have hkm : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub hmk.le]
    rw [hkm]; field_simp; ring
  have ht0 : 0 ≤ ((k - m : ℕ) : ℝ) / (k : ℝ) := by positivity
  have ht1 : ((k - m : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]
    exact_mod_cast Nat.sub_le k m
  have hber := one_sub_rpow_inv_le n (by omega) ht0 ht1
  rw [← hdiv] at hber
  have hmk_rpow : (m : ℝ) ^ ((1 : ℝ) / (n : ℝ)) =
      (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  have h1km : (1 : ℝ) ≤ ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - m)
  have hstep1 : (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) / ((n : ℝ) * (k : ℝ)) ≤
      (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) - (m : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [hmk_rpow]
    have hk_rpow_nonneg : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by positivity
    calc
      (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) / ((n : ℝ) * (k : ℝ))
        = (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) * (k : ℝ))) := by ring
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((((k - m : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hk_rpow_nonneg
        rw [div_div, mul_comm (k : ℝ) (n : ℝ)]
        exact div_le_div_of_nonneg_right h1km (by positivity)
      _ ≤ (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (1 - ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hk_rpow_nonneg
        linarith
      _ = (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) -
          (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((m : ℝ) / (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by ring
  have hstep2 : (1 : ℝ) / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))) ≤
      (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) / ((n : ℝ) * (k : ℝ)) := by
    have hkeq : (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) / ((n : ℝ) * (k : ℝ)) =
        (1 : ℝ) / ((n : ℝ) * (k : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))) := by
      have h_kpow : (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (k : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos, show (1 : ℝ) / (n : ℝ) + ((1 : ℝ) - 1 / (n : ℝ)) = 1 by ring, Real.rpow_one]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc
        (k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * (k : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))
          = (n : ℝ) * ((k : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (k : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))) := by ring
        _ = (n : ℝ) * (k : ℝ) := by rw [h_kpow]
        _ = 1 * ((n : ℝ) * (k : ℝ)) := by ring
    rw [hkeq]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkM) (by
      have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
      linarith)
  exact hstep2.trans hstep1

lemma one_add_rpow_neg_ge {u p : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    1 - 2 * u ≤ (1 + u) ^ (-p) := by
  by_cases h12 : 1 - 2 * u ≤ 0
  · exact h12.trans (Real.rpow_nonneg (by linarith) _)
  · push_neg at h12
    have h1u : 1 ≤ 1 + u := by linarith
    have hp_le : (1 + u) ^ (-(2 : ℝ)) ≤ (1 + u) ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le h1u (by linarith)
    have hsq : 1 - 2 * u ≤ (1 + u) ^ (-(2 : ℝ)) := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
        Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg u]
    exact hsq.trans hp_le

lemma one_add_rpow_sub_one_le {u α : ℝ} (hu : 0 ≤ u) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + u) ^ α - 1 ≤ u := by
  have h : (1 + u) ^ α ≤ (1 + u) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hα1
  rw [Real.rpow_one] at h
  linarith

lemma one_add_rpow_sub_one_ge {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr : 1 / 2 ≤ r) :
    u / 3 ≤ (1 + u) ^ r - 1 := by
  have h1u : 1 ≤ 1 + u := by linarith
  have hpow : (1 + u) ^ ((1 : ℝ) / 2) ≤ (1 + u) ^ r :=
    Real.rpow_le_rpow_of_exponent_le h1u hr
  have hhalf : 1 + u / 3 ≤ (1 + u) ^ ((1 : ℝ) / 2) := by
    rw [← pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num : 2 ≠ 0)]
    rw [← Real.rpow_natCast ((1 + u) ^ _), ← Real.rpow_mul (by linarith)]
    norm_num
    nlinarith [sq_nonneg u]
  linarith

/-! ### Oscillatory integral bound (first derivative test via integration by parts) -/

lemma abs_sub_le_max_of_same_sign {x y L : ℝ} (hL : 0 < L)
    (hx : |x| ≤ 1 / L) (hy : |y| ≤ 1 / L) (hsgn : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    |x - y| ≤ 1 / L := by
  rcases hsgn with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
  · rw [abs_of_nonneg hx0] at hx
    rw [abs_of_nonneg hy0] at hy
    rw [abs_sub_le_iff]
    constructor <;> linarith
  · rw [abs_of_nonpos hx0] at hx
    rw [abs_of_nonpos hy0] at hy
    rw [abs_sub_le_iff]
    constructor <;> linarith

lemma oscillatory_integral_bound {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (g g' φ φ' φ'' : ℝ → ℝ)
    (hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hg_le : ∀ x ∈ Set.Icc a b, g x ≤ g b)
    (hg' : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g' x)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ'_lb : (∀ x ∈ Set.Icc a b, L ≤ φ' x) ∨ (∀ x ∈ Set.Icc a b, φ' x ≤ -L))
    (hφ''_sign : (∀ x ∈ Set.Icc a b, 0 ≤ φ'' x) ∨ (∀ x ∈ Set.Icc a b, φ'' x ≤ 0)) :
    |∫ x in a..b, g x * Real.cos (φ x)| ≤ 4 * g b / L := by
  have hφ'_ne : ∀ x ∈ Set.Icc a b, φ' x ≠ 0 := by
    intro x hx
    rcases hφ'_lb with hpos | hneg
    · linarith [hpos x hx]
    · linarith [hneg x hx]
  have hφ'_abs : ∀ x ∈ Set.Icc a b, L ≤ |φ' x| := by
    intro x hx
    rcases hφ'_lb with hpos | hneg
    · exact (hpos x hx).trans (le_abs_self _)
    · exact le_trans (by linarith [hneg x hx]) (neg_le_abs _)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun x hx => (hg' x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) :=
    fun x hx => (hφ' x hx).continuousAt.continuousWithinAt
  let u : ℝ → ℝ := fun x => g x / φ' x
  let u' : ℝ → ℝ := fun x => (g' x * φ' x - g x * φ'' x) / φ' x ^ 2
  let v : ℝ → ℝ := fun x => Real.sin (φ x)
  let v' : ℝ → ℝ := fun x => Real.cos (φ x) * φ' x
  have hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (hg' x hx).div (hφ' x hx) (hφ'_ne x hx)
  have hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (Real.hasDerivAt_sin (φ x)).comp x (hφ x hx)
  have hu'_cont : ContinuousOn u' (Set.Icc a b) := by
    refine ContinuousOn.div ?_ (hφ'_cont.pow 2) (fun x hx => pow_ne_zero 2 (hφ'_ne x hx))
    exact (hg'_cont.mul hφ'_cont).sub (hg_cont.mul hφ''_cont)
  have hv'_cont : ContinuousOn v' (Set.Icc a b) :=
    (Real.continuous_cos.comp_continuousOn hφ_cont).mul hφ'_cont
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume a b :=
    hu'_cont.intervalIntegrable_of_Icc hab
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume a b :=
    hv'_cont.intervalIntegrable_of_Icc hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have huv'_eq : ∫ x in a..b, g x * Real.cos (φ x) = ∫ x in a..b, u x * v' x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hab] at hx
    dsimp [u, v']
    have hne := hφ'_ne x hx
    field_simp
  rw [huv'_eq, hibp]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hgb_nonneg : 0 ≤ g b := hg_nonneg b hb_mem
  have hbd_b : |u b * v b| ≤ g b / L := by
    rw [abs_mul]
    have h1 : |u b| ≤ g b / L := by
      dsimp [u]
      rw [abs_div, abs_of_nonneg hgb_nonneg]
      exact div_le_div_of_nonneg_left hgb_nonneg hL (hφ'_abs b hb_mem)
    have h2 : |v b| ≤ 1 := Real.abs_sin_le_one _
    calc
      |u b| * |v b| ≤ (g b / L) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = g b / L := mul_one _
  have hbd_a : |u a * v a| ≤ g b / L := by
    rw [abs_mul]
    have h1 : |u a| ≤ g b / L := by
      dsimp [u]
      rw [abs_div, abs_of_nonneg (hg_nonneg a ha_mem)]
      calc
        g a / |φ' a| ≤ g b / |φ' a| := div_le_div_of_nonneg_right (hg_le a ha_mem) (by positivity)
        _ ≤ g b / L := div_le_div_of_nonneg_left hgb_nonneg hL (hφ'_abs a ha_mem)
    have h2 : |v a| ≤ 1 := Real.abs_sin_le_one _
    calc
      |u a| * |v a| ≤ (g b / L) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = g b / L := mul_one _
  have h_inv_int : ∫ x in a..b, |φ'' x| / φ' x ^ 2 ≤ 1 / L := by
    have h_abs_inv : ∫ x in a..b, |φ'' x| / φ' x ^ 2 =
        |1 / φ' b - 1 / φ' a| := by
      have hderiv_inv : ∀ x ∈ [[a, b]],
          HasDerivAt (fun t => 1 / φ' t) (-φ'' x / φ' x ^ 2) x := by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        exact ((hasDerivAt_const x (1 : ℝ)).div (hφ' x hx) (hφ'_ne x hx)).congr_deriv (by ring)
      have hcont_inv : ContinuousOn (fun x => -φ'' x / φ' x ^ 2) (Set.Icc a b) :=
        (hφ''_cont.neg).div (hφ'_cont.pow 2) (fun x hx => pow_ne_zero 2 (hφ'_ne x hx))
      have hint_inv : IntervalIntegrable (fun x => -φ'' x / φ' x ^ 2) MeasureTheory.volume a b :=
        hcont_inv.intervalIntegrable_of_Icc hab
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hint_inv
      have hint_nn : 0 ≤ ∫ x in a..b, |φ'' x| / φ' x ^ 2 :=
        intervalIntegral.integral_nonneg hab fun x _ => by positivity
      rcases hφ''_sign with hpos | hneg
      · have heq : ∫ x in a..b, |φ'' x| / φ' x ^ 2 =
            -(∫ x in a..b, -φ'' x / φ' x ^ 2) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hab] at hx
          rw [abs_of_nonneg (hpos x hx)]
          ring
        rw [heq, hftc, ← abs_neg]
        have hnonneg : 0 ≤ -(1 / φ' b - 1 / φ' a) := by
          linarith only [hint_nn, heq, hftc]
        rw [abs_of_nonneg hnonneg]
      · have heq : ∫ x in a..b, |φ'' x| / φ' x ^ 2 =
            ∫ x in a..b, -φ'' x / φ' x ^ 2 := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hab] at hx
          rw [abs_of_nonpos (hneg x hx)]
        rw [heq, hftc]
        have hnonneg : 0 ≤ 1 / φ' b - 1 / φ' a := by
          linarith only [hint_nn, heq, hftc]
        rw [abs_of_nonneg hnonneg]
    rw [h_abs_inv]
    refine abs_sub_le_max_of_same_sign hL ?_ ?_ ?_
    · rw [abs_div, abs_one]
      exact div_le_div_of_nonneg_left zero_le_one hL (hφ'_abs b hb_mem)
    · rw [abs_div, abs_one]
      exact div_le_div_of_nonneg_left zero_le_one hL (hφ'_abs a ha_mem)
    · rcases hφ'_lb with hpos | hneg
      · left; exact ⟨div_nonneg zero_le_one (by linarith [hpos b hb_mem]),
          div_nonneg zero_le_one (by linarith [hpos a ha_mem])⟩
      · right; exact ⟨div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith [hneg b hb_mem]),
          div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith [hneg a ha_mem])⟩
  have h_g'_int : ∫ x in a..b, g' x / L ≤ g b / L := by
    have hint_g' : IntervalIntegrable (fun x => g' x / L) MeasureTheory.volume a b :=
      (hg'_cont.div_const L).intervalIntegrable_of_Icc hab
    have hderiv_gL : ∀ x ∈ [[a, b]], HasDerivAt (fun t => g t / L) (g' x / L) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (hg' x hx).div_const L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_gL hint_g']
    have ha0 : 0 ≤ g a / L := div_nonneg (hg_nonneg a ha_mem) hL.le
    linarith
  have hint_norm : |∫ x in a..b, u' x * v x| ≤ 2 * g b / L := by
    calc
      |∫ x in a..b, u' x * v x|
        ≤ ∫ x in a..b, |u' x * v x| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun x => u' x * v x) hab
      _ ≤ ∫ x in a..b, (g' x / L + g b * (|φ'' x| / φ' x ^ 2)) := by
          refine intervalIntegral.integral_mono_on hab ?_ ?_ fun x hx => ?_
          · exact ((hu'_cont.mul (Real.continuous_sin.comp_continuousOn hφ_cont)).abs).intervalIntegrable_of_Icc hab
          · refine ((hg'_cont.div_const L).add (ContinuousOn.const_mul ?_ (g b))).intervalIntegrable_of_Icc hab
            exact (hφ''_cont.abs).div (hφ'_cont.pow 2) (fun y hy => pow_ne_zero 2 (hφ'_ne y hy))
          · rw [abs_mul]
            have hvn : |v x| ≤ 1 := Real.abs_sin_le_one _
            have h1 : |u' x| * |v x| ≤ |u' x| := mul_le_of_le_one_right (abs_nonneg _) hvn
            have h2 : |u' x| ≤ g' x / L + g b * (|φ'' x| / φ' x ^ 2) := by
              dsimp [u']
              rw [abs_div, abs_sq]
              have htri : |g' x * φ' x - g x * φ'' x| ≤ g' x * |φ' x| + g x * |φ'' x| := by
                calc
                  |g' x * φ' x - g x * φ'' x| ≤ |g' x * φ' x| + |g x * φ'' x| := abs_sub _ _
                  _ = g' x * |φ' x| + g x * |φ'' x| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (hg'_nonneg x hx),
                      abs_of_nonneg (hg_nonneg x hx)]
              calc
                |g' x * φ' x - g x * φ'' x| / φ' x ^ 2
                  ≤ (g' x * |φ' x| + g x * |φ'' x|) / φ' x ^ 2 :=
                    div_le_div_of_nonneg_right htri (sq_nonneg _)
                _ = g' x / |φ' x| + g x * (|φ'' x| / φ' x ^ 2) := by
                    have hne := hφ'_ne x hx
                    have hsq : φ' x ^ 2 = |φ' x| ^ 2 := (sq_abs _).symm
                    rw [add_div, hsq, sq, mul_div_mul_right _ _ (abs_ne_zero.mpr hne)]
                    rw [← sq, ← hsq]; ring
                _ ≤ g' x / L + g b * (|φ'' x| / φ' x ^ 2) := by
                    refine add_le_add ?_ ?_
                    · exact div_le_div_of_nonneg_left (hg'_nonneg x hx) hL (hφ'_abs x hx)
                    · exact mul_le_mul_of_nonneg_right (hg_le x hx) (by positivity)
            exact h1.trans h2
      _ = (∫ x in a..b, g' x / L) + g b * (∫ x in a..b, |φ'' x| / φ' x ^ 2) := by
          have hint2 : IntervalIntegrable (fun x => g b * (|φ'' x| / φ' x ^ 2))
              MeasureTheory.volume a b := by
            refine (ContinuousOn.mul continuousOn_const ?_).intervalIntegrable_of_Icc hab
            exact fun x hx => (hφ''_cont.abs x hx).div ((hφ'_cont.pow 2) x hx)
              (pow_ne_zero 2 (hφ'_ne x hx))
          rw [intervalIntegral.integral_add
            ((hg'_cont.div_const L).intervalIntegrable_of_Icc hab) hint2,
            intervalIntegral.integral_const_mul]
      _ ≤ g b / L + g b * (1 / L) :=
          add_le_add h_g'_int (mul_le_mul_of_nonneg_left h_inv_int hgb_nonneg)
      _ = 2 * g b / L := by ring
  calc
    |u b * v b - u a * v a - ∫ x in a..b, u' x * v x|
      ≤ |u b * v b - u a * v a| + |∫ x in a..b, u' x * v x| := abs_sub _ _
    _ ≤ |u b * v b| + |u a * v a| + |∫ x in a..b, u' x * v x| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ g b / L + g b / L + 2 * g b / L := add_le_add (add_le_add hbd_b hbd_a) hint_norm
    _ = 4 * g b / L := by ring

lemma oscillatory_phase_integral_bound (n : ℕ) (hn : 3 ≤ n)
    {X L c₁ c₂ d₁ d₂ φ₀ : ℝ} (hX : 1 ≤ X) (hL : 0 < L)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hφ'_lb : (∀ x ∈ Set.Icc X (2 * X),
        L ≤ 2 * Real.pi * (c₁ * (x + d₁) ^ (1 / (n : ℝ) - 1) + c₂ * (x + d₂) ^ (1 / (n : ℝ) - 1))) ∨
      (∀ x ∈ Set.Icc X (2 * X),
        2 * Real.pi * (c₁ * (x + d₁) ^ (1 / (n : ℝ) - 1) + c₂ * (x + d₂) ^ (1 / (n : ℝ) - 1)) ≤ -L))
    (hφ''_sign : (∀ x ∈ Set.Icc X (2 * X),
        0 ≤ c₁ * (x + d₁) ^ (1 / (n : ℝ) - 2) + c₂ * (x + d₂) ^ (1 / (n : ℝ) - 2)) ∨
      (∀ x ∈ Set.Icc X (2 * X),
        c₁ * (x + d₁) ^ (1 / (n : ℝ) - 2) + c₂ * (x + d₂) ^ (1 / (n : ℝ) - 2) ≤ 0)) :
    |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (n : ℝ) * (c₁ * (x + d₁) ^ (1 / (n : ℝ)) +
          c₂ * (x + d₂) ^ (1 / (n : ℝ))) + φ₀)| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < (1 : ℝ) - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 3 := by gcongr
    linarith
  have h1n_lt : 1 / (n : ℝ) - 1 < 0 := by linarith
  let g : ℝ → ℝ := fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ))
  let g' : ℝ → ℝ := fun x => ((1 : ℝ) - 1 / (n : ℝ)) * x ^ (-1 / (n : ℝ))
  let φ : ℝ → ℝ := fun x => 2 * Real.pi * (n : ℝ) * (c₁ * (x + d₁) ^ (1 / (n : ℝ)) +
    c₂ * (x + d₂) ^ (1 / (n : ℝ))) + φ₀
  let φ' : ℝ → ℝ := fun x => 2 * Real.pi * (c₁ * (x + d₁) ^ (1 / (n : ℝ) - 1) +
    c₂ * (x + d₂) ^ (1 / (n : ℝ) - 1))
  let φ'' : ℝ → ℝ := fun x => 2 * Real.pi * (1 / (n : ℝ) - 1) *
    (c₁ * (x + d₁) ^ (1 / (n : ℝ) - 2) + c₂ * (x + d₂) ^ (1 / (n : ℝ) - 2))
  have hxd_pos : ∀ x ∈ Set.Icc X (2 * X), ∀ d, 0 ≤ d → 0 < x + d := fun x hx d hd => by
    have := hx.1; linarith
  have h_rpow_deriv : ∀ d, 0 ≤ d → ∀ p : ℝ, ∀ x ∈ Set.Icc X (2 * X),
      HasDerivAt (fun t => (t + d) ^ p) (p * (x + d) ^ (p - 1)) x := by
    intro d hd p x hx
    have hpos := hxd_pos x hx d hd
    have h1 := ((hasDerivAt_id x).add_const d).rpow_const (p := p) (Or.inl hpos.ne')
    simpa using h1
  refine oscillatory_integral_bound (by linarith) hL g g' φ φ' φ'' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hφ'_lb ?_
  · intro x hx; exact Real.rpow_nonneg (by linarith [hx.1]) _
  · intro x hx; exact Real.rpow_le_rpow (by linarith [hx.1]) hx.2 hr_pos.le
  · intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h := (hasDerivAt_id x).rpow_const (p := (1 : ℝ) - 1 / (n : ℝ)) (Or.inl hx_pos.ne')
    have hexp : (1 : ℝ) - 1 / (n : ℝ) - 1 = -1 / (n : ℝ) := by ring
    simpa [g, g', hexp, neg_div, one_div] using h
  · intro x hx; exact mul_nonneg hr_pos.le (Real.rpow_nonneg (by linarith [hx.1]) _)
  · refine ContinuousOn.const_mul ?_ _
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
  · intro x hx
    have h1 := (h_rpow_deriv d₁ hd₁ (1 / (n : ℝ)) x hx).const_mul c₁
    have h2 := (h_rpow_deriv d₂ hd₂ (1 / (n : ℝ)) x hx).const_mul c₂
    have h3 := ((h1.add h2).const_mul (2 * Real.pi * (n : ℝ))).add_const φ₀
    refine h3.congr_deriv ?_
    dsimp [φ']
    field_simp
  · intro x hx
    have h1 := (h_rpow_deriv d₁ hd₁ (1 / (n : ℝ) - 1) x hx).const_mul c₁
    have h2 := (h_rpow_deriv d₂ hd₂ (1 / (n : ℝ) - 1) x hx).const_mul c₂
    have h3 := (h1.add h2).const_mul (2 * Real.pi)
    refine h3.congr_deriv ?_
    dsimp [φ'']
    rw [show 1 / (n : ℝ) - 1 - 1 = 1 / (n : ℝ) - 2 by ring]
    ring
  · refine ContinuousOn.const_mul (ContinuousOn.add ?_ ?_) _
    · exact ContinuousOn.const_mul (ContinuousOn.rpow_const
        (continuousOn_id.add continuousOn_const) fun x hx => Or.inl (hxd_pos x hx d₁ hd₁).ne') c₁
    · exact ContinuousOn.const_mul (ContinuousOn.rpow_const
        (continuousOn_id.add continuousOn_const) fun x hx => Or.inl (hxd_pos x hx d₂ hd₂).ne') c₂
  · rcases hφ''_sign with hpos | hneg
    · right; intro x hx
      have h1 : 0 ≤ 2 * Real.pi := by positivity
      have h2 : 1 / (n : ℝ) - 1 ≤ 0 := h1n_lt.le
      dsimp [φ'']
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) (hpos x hx)
    · left; intro x hx
      have h1 : 0 ≤ 2 * Real.pi := by positivity
      have h2 : 1 / (n : ℝ) - 1 ≤ 0 := h1n_lt.le
      dsimp [φ'']
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h1 h2) (hneg x hx)

/-! ### Algebraic and trigonometric expansions -/

lemma two_mul_cos_mul_cos (u v : ℝ) :
    2 * Real.cos u * Real.cos v = Real.cos (u - v) + Real.cos (u + v) := by
  rw [Real.cos_sub, Real.cos_add]; ring

lemma cos_mul_cos (u v : ℝ) :
    Real.cos u * Real.cos v = (1 / 2) * Real.cos (u - v) + (1 / 2) * Real.cos (u + v) := by
  linarith [two_mul_cos_mul_cos u v]

lemma cos_sub_cos_sq (u v : ℝ) :
    (Real.cos u - Real.cos v) ^ 2 =
      1 + (1 / 2) * Real.cos (2 * u) + (1 / 2) * Real.cos (2 * v) -
        Real.cos (u - v) - Real.cos (u + v) := by
  have hu2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := by
    rw [two_mul, Real.cos_add]
    linarith [Real.cos_sq_add_sin_sq u]
  have hv2 : Real.cos (2 * v) = 2 * Real.cos v ^ 2 - 1 := by
    rw [two_mul, Real.cos_add]
    linarith [Real.cos_sq_add_sin_sq v]
  linarith [two_mul_cos_mul_cos u v]

lemma norm_sum_complex_mul_real_sq (s : Finset ℕ) (z : ℕ → ℂ) (r : ℕ → ℝ) :
    ‖∑ m ∈ s, z m * (r m : ℂ)‖ ^ 2 =
      ∑ m ∈ s, ∑ k ∈ s, (z m * star (z k)).re * (r m * r k) := by
  have hmul : ‖∑ m ∈ s, z m * (r m : ℂ)‖ ^ 2 =
      ((∑ m ∈ s, z m * (r m : ℂ)) * star (∑ k ∈ s, z k * (r k : ℂ))).re := by
    rw [← Complex.normSq_eq_norm_sq]
    have h := congr_arg Complex.re (Complex.mul_conj (∑ m ∈ s, z m * (r m : ℂ)))
    simpa [Complex.star_def] using h.symm
  rw [hmul, star_sum, Finset.sum_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstar : star (z k * (r k : ℂ)) = star (z k) * (r k : ℂ) := by
    simp [star_mul]; rw [mul_comm]
  rw [hstar]
  have hprod : z m * (r m : ℂ) * (star (z k) * (r k : ℂ)) =
      (z m * star (z k)) * ((r m * r k : ℝ) : ℂ) := by
    push_cast; ring
  rw [hprod, Complex.re_mul_ofReal]

lemma integral_rpow_dyadic {n : ℕ} (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) :
    ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) =
      X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        ((n : ℝ) * ((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : -1 < (1 : ℝ) - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 3 := by gcongr
    linarith
  rw [integral_rpow (Or.inl hr)]
  have hexp : (1 : ℝ) - 1 / (n : ℝ) + 1 = (2 : ℝ) - 1 / (n : ℝ) := by ring
  rw [hexp, Real.mul_rpow (by norm_num) hX.le]
  have hxpow : X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) = X ^ ((2 : ℝ) - 1 / (n : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one X]
    rw [← Real.rpow_add hX]
    congr 1; ring
  rw [hxpow]
  have h2n : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

/-! ### Diagonal and off-diagonal oscillatory bounds -/

lemma diag_oscillatory_bound (n : ℕ) (hn : 3 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    {X Δ : ℝ} (hX : 2 ≤ X) (hΔ0 : 0 < Δ) (hΔX : Δ ≤ X / 2) :
    let θm : ℝ → ℝ := fun y =>
      2 * Real.pi * (n : ℝ) * (((m : ℝ) * y) ^ ((1 : ℝ) / (n : ℝ))) + ((n : ℝ) - 3) / 4 * Real.pi
    |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        ((1 / 2) * Real.cos (2 * θm (x + Δ)) + (1 / 2) * Real.cos (2 * θm x) -
          Real.cos (θm (x + Δ) - θm x) - Real.cos (θm (x + Δ) + θm x))| ≤
      24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
        (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * (m : ℝ) ^ (1 / (n : ℝ))) +
      12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
        (Real.pi * Δ * (3 * X) ^ (1 / (n : ℝ) - 2) * (m : ℝ) ^ (1 / (n : ℝ))) := by
  intro θm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set μ := (m : ℝ) ^ (1 / (n : ℝ))
  have hμ_pos : 0 < μ := by positivity
  set φ₀ := ((n : ℝ) - 3) / 4 * Real.pi
  have hθm_eq : ∀ y, 0 ≤ y → θm y = 2 * Real.pi * (n : ℝ) * (μ * y ^ (1 / (n : ℝ))) + φ₀ := by
    intro y hy
    dsimp [θm, μ, φ₀]
    rw [Real.mul_rpow hm_pos.le hy]
  have h_xd_pos : ∀ x ∈ Set.Icc X (2 * X), ∀ d, 0 ≤ d → 0 < x + d := fun x hx d hd => by
    have := hx.1; linarith
  have h_xd_le : ∀ x ∈ Set.Icc X (2 * X), ∀ d, d ≤ Δ → x + d ≤ 3 * X := fun x hx d hd => by
    have := hx.2; linarith
  have h_cont_cos : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc X (2 * X)) →
      IntervalIntegrable (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (f x))
        MeasureTheory.volume X (2 * X) := by
    intro f hf
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    refine ContinuousOn.mul ?_ (Real.continuous_cos.comp_continuousOn hf)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
  have h_cont_θ : ∀ d, 0 ≤ d → ContinuousOn (fun x => θm (x + d)) (Set.Icc X (2 * X)) := by
    intro d hd
    refine ContinuousOn.add (ContinuousOn.const_mul ?_ _) continuousOn_const
    refine ContinuousOn.rpow_const (ContinuousOn.const_mul (continuousOn_id.add continuousOn_const) _) ?_
    intro x hx; left; exact mul_ne_zero hm_pos.ne' (h_xd_pos x hx d hd).ne'
  have hi1 := h_cont_cos (fun x => 2 * θm (x + Δ)) ((h_cont_θ Δ hΔ0.le).const_mul 2)
  have hi2 := h_cont_cos (fun x => 2 * θm x) (by simpa using (h_cont_θ 0 le_rfl).const_mul 2)
  have hi3 := h_cont_cos (fun x => θm (x + Δ) - θm x)
    ((h_cont_θ Δ hΔ0.le).sub (by simpa using h_cont_θ 0 le_rfl))
  have hi4 := h_cont_cos (fun x => θm (x + Δ) + θm x)
    ((h_cont_θ Δ hΔ0.le).add (by simpa using h_cont_θ 0 le_rfl))
  have hsplit : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
      ((1 / 2) * Real.cos (2 * θm (x + Δ)) + (1 / 2) * Real.cos (2 * θm x) -
        Real.cos (θm (x + Δ) - θm x) - Real.cos (θm (x + Δ) + θm x)) =
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ))) +
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x)) -
      (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x)) -
      (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x)) := by
    have hrew : (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        ((1 / 2) * Real.cos (2 * θm (x + Δ)) + (1 / 2) * Real.cos (2 * θm x) -
          Real.cos (θm (x + Δ) - θm x) - Real.cos (θm (x + Δ) + θm x))) =
        fun x => (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ))) +
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x)) -
          x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x) -
          x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x) := by
      ext x; ring
    rw [hrew]
    rw [intervalIntegral.integral_sub ((hi1.const_mul _ |>.add (hi2.const_mul _)).sub hi3) hi4]
    rw [intervalIntegral.integral_sub (hi1.const_mul _ |>.add (hi2.const_mul _)) hi3]
    rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit]
  set L₁ := 4 * Real.pi * μ * (3 * X) ^ (1 / (n : ℝ) - 1)
  have hL₁_pos : 0 < L₁ := by positivity
  have h1n_lt1 : 1 / (n : ℝ) - 1 ≤ 0 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hb1 : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁ := by
    have hcongr : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ)) =
        ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (n : ℝ) * (μ * (x + Δ) ^ (1 / (n : ℝ)) +
            μ * (x + Δ) ^ (1 / (n : ℝ))) + 2 * φ₀) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hθm_eq (x + Δ) (by linarith [hx.1])]
      congr 2; ring
    rw [hcongr]
    refine oscillatory_phase_integral_bound n hn (by linarith) hL₁_pos hΔ0.le hΔ0.le ?_ ?_
    · left; intro x hx
      have hle : (3 * X) ^ (1 / (n : ℝ) - 1) ≤ (x + Δ) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx Δ hΔ0.le) (h_xd_le x hx Δ le_rfl) h1n_lt1
      have h1 := mul_le_mul_of_nonneg_left hle hμ_pos.le
      dsimp [L₁]
      nlinarith only [Real.pi_pos, h1]
    · left; intro x hx
      have hp1 : 0 ≤ (x + Δ) ^ (1 / (n : ℝ) - 2) := Real.rpow_nonneg (by linarith [hx.1]) _
      nlinarith
  have hb2 : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x)| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁ := by
    have hcongr : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x) =
        ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (n : ℝ) * (μ * (x + 0) ^ (1 / (n : ℝ)) +
            μ * (x + 0) ^ (1 / (n : ℝ))) + 2 * φ₀) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hθm_eq x (by linarith [hx.1])]
      congr 2; simp; ring
    rw [hcongr]
    refine oscillatory_phase_integral_bound n hn (by linarith) hL₁_pos le_rfl le_rfl ?_ ?_
    · left; intro x hx
      have hle : (3 * X) ^ (1 / (n : ℝ) - 1) ≤ (x + 0) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx 0 le_rfl) (h_xd_le x hx 0 hΔ0.le) h1n_lt1
      have h1 := mul_le_mul_of_nonneg_left hle hμ_pos.le
      dsimp [L₁]
      nlinarith only [Real.pi_pos, h1]
    · left; intro x hx
      have hp1 : 0 ≤ (x + 0) ^ (1 / (n : ℝ) - 2) := Real.rpow_nonneg (by linarith [hx.1]) _
      nlinarith
  have hb4 : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x)| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁ := by
    have hcongr : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x) =
        ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (n : ℝ) * (μ * (x + Δ) ^ (1 / (n : ℝ)) +
            μ * (x + 0) ^ (1 / (n : ℝ))) + 2 * φ₀) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hθm_eq (x + Δ) (by linarith [hx.1]), hθm_eq x (by linarith [hx.1])]
      congr 2; simp; ring
    rw [hcongr]
    refine oscillatory_phase_integral_bound n hn (by linarith) hL₁_pos hΔ0.le le_rfl ?_ ?_
    · left; intro x hx
      have hle1 : (3 * X) ^ (1 / (n : ℝ) - 1) ≤ (x + Δ) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx Δ hΔ0.le) (h_xd_le x hx Δ le_rfl) h1n_lt1
      have hle2 : (3 * X) ^ (1 / (n : ℝ) - 1) ≤ (x + 0) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx 0 le_rfl) (h_xd_le x hx 0 hΔ0.le) h1n_lt1
      have h1 := mul_le_mul_of_nonneg_left hle1 hμ_pos.le
      have h2 := mul_le_mul_of_nonneg_left hle2 hμ_pos.le
      dsimp [L₁]
      nlinarith only [Real.pi_pos, h1, h2]
    · left; intro x hx
      have hp1 : 0 ≤ (x + Δ) ^ (1 / (n : ℝ) - 2) := Real.rpow_nonneg (by linarith [hx.1]) _
      have hp2 : 0 ≤ (x + 0) ^ (1 / (n : ℝ) - 2) := Real.rpow_nonneg (by linarith [hx.1]) _
      nlinarith
  set L₂ := Real.pi * Δ * (3 * X) ^ (1 / (n : ℝ) - 2) * μ / 3
  have hL₂_pos : 0 < L₂ := by positivity
  have hb3 : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x)| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₂ := by
    have hcongr : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x) =
        ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
          Real.cos (2 * Real.pi * (n : ℝ) * (μ * (x + Δ) ^ (1 / (n : ℝ)) +
            (-μ) * (x + 0) ^ (1 / (n : ℝ))) + 0) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hθm_eq (x + Δ) (by linarith [hx.1]), hθm_eq x (by linarith [hx.1])]
      congr 2; simp; ring
    rw [hcongr]
    refine oscillatory_phase_integral_bound n hn (by linarith) hL₂_pos hΔ0.le le_rfl ?_ ?_
    · right; intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have hxd_pos' : 0 < x + Δ := by linarith
      set r := 1 - 1 / (n : ℝ)
      have hr12 : 1 / 2 ≤ r := by
        have : 1 / (n : ℝ) ≤ 1 / 3 := by gcongr
        dsimp [r]; linarith
      have hu0 : 0 ≤ Δ / x := div_nonneg hΔ0.le hx_pos.le
      have hu1 : Δ / x ≤ 1 := by
        rw [div_le_one hx_pos]
        linarith [hx.1]
      have hge := one_add_rpow_sub_one_ge hu0 hu1 hr12
      have hfac : x ^ (-r) - (x + Δ) ^ (-r) = (x + Δ) ^ (-r) * ((1 + Δ / x) ^ r - 1) := by
        have h1x : 1 + Δ / x = (x + Δ) / x := by field_simp
        rw [h1x, Real.div_rpow hxd_pos'.le hx_pos.le]
        have heq1 : (x + Δ) ^ (-r) * ((x + Δ) ^ r / x ^ r) = x ^ (-r) := by
          rw [Real.rpow_neg hxd_pos'.le, Real.rpow_neg hx_pos.le]
          have hnz : (x + Δ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hxd_pos' _).ne'
          field_simp
        rw [mul_sub, mul_one, heq1]
      have h3x : (3 * X) ^ (-r) ≤ (x + Δ) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos hxd_pos' (h_xd_le x hx Δ le_rfl) (by linarith)
      have hdiff_ge : (3 * X) ^ (-r) * (Δ / (3 * x)) ≤ x ^ (-r) - (x + Δ) ^ (-r) := by
        rw [hfac]
        have hge' : Δ / (3 * x) ≤ (1 + Δ / x) ^ r - 1 := by
          simpa [div_div, mul_comm 3 x] using hge
        exact mul_le_mul h3x hge' (by positivity) (Real.rpow_nonneg hxd_pos'.le _)
      have hx2 : x ≤ 2 * X := hx.2
      have h3x2 : Δ / (6 * X) ≤ Δ / (3 * x) :=
        div_le_div_of_nonneg_left hΔ0.le (by linarith) (by linarith)
      have h3x_eq : (3 * X) ^ (-r) * (Δ / (6 * X)) =
          Δ * (3 * X) ^ (1 / (n : ℝ) - 2) / 2 := by
        have heq : (3 * X) ^ (-r) = (3 * X) ^ (1 / (n : ℝ) - 2) * (3 * X) := by
          have : -r = (1 / (n : ℝ) - 2) + 1 := by dsimp [r]; ring
          rw [this, Real.rpow_add (by linarith), Real.rpow_one]
        rw [heq]
        field_simp; ring
      have hbound : Δ * (3 * X) ^ (1 / (n : ℝ) - 2) / 2 ≤ x ^ (-r) - (x + Δ) ^ (-r) := by
        calc
          Δ * (3 * X) ^ (1 / (n : ℝ) - 2) / 2
            = (3 * X) ^ (-r) * (Δ / (6 * X)) := h3x_eq.symm
          _ ≤ (3 * X) ^ (-r) * (Δ / (3 * x)) := mul_le_mul_of_nonneg_left h3x2 (by positivity)
          _ ≤ x ^ (-r) - (x + Δ) ^ (-r) := hdiff_ge
      have h_neg_r : -r = 1 / (n : ℝ) - 1 := by dsimp [r]; ring
      rw [h_neg_r] at hbound
      simp only [add_zero]
      have hcalc : 2 * Real.pi * (μ * (x + Δ) ^ (1 / (n : ℝ) - 1) + -μ * x ^ (1 / (n : ℝ) - 1)) =
          -(2 * Real.pi * μ * (x ^ (1 / (n : ℝ) - 1) - (x + Δ) ^ (1 / (n : ℝ) - 1))) := by ring
      rw [hcalc]
      have hpi : 2 * Real.pi * μ * (Δ * (3 * X) ^ (1 / (n : ℝ) - 2) / 2) ≤
          2 * Real.pi * μ * (x ^ (1 / (n : ℝ) - 1) - (x + Δ) ^ (1 / (n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      dsimp [L₂]
      have hpi_eq : 2 * Real.pi * μ * (Δ * (3 * X) ^ (1 / (n : ℝ) - 2) / 2) =
          Real.pi * Δ * (3 * X) ^ (1 / (n : ℝ) - 2) * μ := by ring
      have hpi_nn : 0 ≤ Real.pi * Δ * (3 * X) ^ (1 / (n : ℝ) - 2) * μ := by positivity
      linarith only [hpi, hpi_eq, hpi_nn]
    · right; intro x hx
      simp only [add_zero]
      have hpow : (x + Δ) ^ (1 / (n : ℝ) - 2) ≤ x ^ (1 / (n : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (by linarith)
      nlinarith
  have hL1_div : 4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁ =
      (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * μ) := by
    dsimp [L₁]; ring
  have hL2_div : 4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₂ =
      12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * Δ * (3 * X) ^ (1 / (n : ℝ) - 2) * μ) := by
    dsimp [L₂]; ring
  calc
    |(1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ))) +
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x)) -
        (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x)) -
        (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x))|
      ≤ |(1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ)))| +
          |(1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x))| +
          |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x)| +
          |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x)| := by
        grw [abs_sub, abs_sub, abs_add_le]
    _ = (1 / 2) * |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm (x + Δ))| +
          (1 / 2) * |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (2 * θm x)| +
          |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) - θm x)| +
          |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θm (x + Δ) + θm x)| := by
        simp [abs_mul]
    _ ≤ (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁) +
          (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₂) +
          (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L₁) := by linarith
    _ ≤ 24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
          (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * μ) +
        12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
          (Real.pi * Δ * (3 * X) ^ (1 / (n : ℝ) - 2) * μ) := by
        rw [hL1_div, hL2_div, mul_div_assoc (24 : ℝ)]
        have hnn : 0 ≤ (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * μ) := by
          positivity
        linarith only [hnn]

private lemma offdiag_sign_bound (n : ℕ) (hn : 3 ≤ n) {m k M : ℕ}
    (hm : 1 ≤ m) (hmk : m < k) (hkM : k ≤ M)
    {X Δ : ℝ} (hX : 2 ≤ X) (hΔ0 : 0 < Δ) (hΔX : Δ ≤ X / 2)
    (h_sep : 2 * (Δ / X) ≤ 1 / (2 * (n : ℝ) * (M : ℝ)))
    (d₁ d₂ : ℝ) (hd₁0 : 0 ≤ d₁) (hd₁Δ : d₁ ≤ Δ) (hd₂0 : 0 ≤ d₂) (hd₂Δ : d₂ ≤ Δ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let θf : ℕ → ℝ → ℝ := fun j y =>
      2 * Real.pi * (n : ℝ) * (((j : ℝ) * y) ^ ((1 : ℝ) / (n : ℝ))) + ((n : ℝ) - 3) / 4 * Real.pi
    let δ : ℝ := 1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))
    let L : ℝ := Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * δ
    |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        Real.cos (θf k (x + d₁) + sgn * θf m (x + d₂))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := by
  intro θf δ L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set μk := (k : ℝ) ^ (1 / (n : ℝ))
  set μm := (m : ℝ) ^ (1 / (n : ℝ))
  have hμk_pos : 0 < μk := by positivity
  have hμm_pos : 0 < μm := by positivity
  have hμ_diff : δ ≤ μk - μm :=
    rpow_sub_rpow_ge n hn hm hmk hkM
  have hμ_gap : 2 * μk * (Δ / X) ≤ (μk - μm) / 2 := by
    have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    have hdiv_km : (m : ℝ) / (k : ℝ) = 1 - ((k - m : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hmk.le]; field_simp; ring
    have ht0 : 0 ≤ ((k - m : ℕ) : ℝ) / (k : ℝ) := by positivity
    have ht1 : ((k - m : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]; exact_mod_cast Nat.sub_le k m
    have hber := one_sub_rpow_inv_le n (by omega) ht0 ht1
    rw [← hdiv_km] at hber
    have hmk_rpow : μm = μk * ((m : ℝ) / (k : ℝ)) ^ (1 / (n : ℝ)) := by
      dsimp [μm, μk]; rw [← Real.mul_rpow hk_pos.le (by positivity)]
      congr 1; field_simp
    have h1km : (1 : ℝ) ≤ ((k - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - m)
    have hstep : μk / ((n : ℝ) * (M : ℝ)) ≤ μk - μm := by
      rw [hmk_rpow]
      calc
        μk / ((n : ℝ) * (M : ℝ))
          ≤ μk / ((n : ℝ) * (k : ℝ)) := div_le_div_of_nonneg_left hμk_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hk_le_M hn_pos.le)
        _ ≤ μk * ((((k - m : ℕ) : ℝ) / (k : ℝ)) / (n : ℝ)) := by
            rw [show μk / ((n : ℝ) * (k : ℝ)) = μk * (((1 : ℝ) / (k : ℝ)) / (n : ℝ)) by ring]
            refine mul_le_mul_of_nonneg_left ?_ hμk_pos.le
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1km (by positivity)) (by positivity)
        _ ≤ μk * (1 - ((m : ℝ) / (k : ℝ)) ^ (1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hμk_pos.le
        _ = μk - μk * ((m : ℝ) / (k : ℝ)) ^ (1 / (n : ℝ)) := by ring
    calc
      2 * μk * (Δ / X) = μk * (2 * (Δ / X)) := by ring
      _ ≤ μk * (1 / (2 * (n : ℝ) * (M : ℝ))) := mul_le_mul_of_nonneg_left h_sep hμk_pos.le
      _ = (μk / ((n : ℝ) * (M : ℝ))) / 2 := by ring
      _ ≤ (μk - μm) / 2 := div_le_div_of_nonneg_right hstep (by norm_num)
  set φ₀ := ((n : ℝ) - 3) / 4 * Real.pi
  have hθ_eq : ∀ j : ℕ, (0 : ℝ) < j → ∀ y, 0 ≤ y →
      θf j y = 2 * Real.pi * (n : ℝ) * ((j : ℝ) ^ (1 / (n : ℝ)) * y ^ (1 / (n : ℝ))) + φ₀ := by
    intro j hj y hy
    dsimp [θf, φ₀]
    rw [Real.mul_rpow hj.le hy]
  have h_xd_pos : ∀ x ∈ Set.Icc X (2 * X), ∀ d, 0 ≤ d → 0 < x + d := fun x hx d hd => by
    linarith [hx.1]
  have h_xd_le : ∀ x ∈ Set.Icc X (2 * X), ∀ d, d ≤ Δ → x + d ≤ 3 * X := fun x hx d hd => by
    linarith [hx.2]
  have h1n_lt1 : 1 / (n : ℝ) - 1 ≤ 0 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hδ_pos : 0 < δ := by positivity
  have hL_pos : 0 < L := by positivity
  have hcongr : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
      Real.cos (θf k (x + d₁) + sgn * θf m (x + d₂)) =
      ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (n : ℝ) * (μk * (x + d₁) ^ (1 / (n : ℝ)) +
          (sgn * μm) * (x + d₂) ^ (1 / (n : ℝ))) + (φ₀ + sgn * φ₀)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [hθ_eq k hk_pos (x + d₁) (by linarith [hx.1]),
        hθ_eq m hm_pos (x + d₂) (by linarith [hx.1])]
    congr 2; dsimp [μk, μm]; ring
  rw [hcongr]
  refine oscillatory_phase_integral_bound n hn (by linarith) hL_pos hd₁0 hd₂0 ?_ ?_
  · left; intro x hx
    rcases hsgn with rfl | rfl
    · have hle1 : (3 * X) ^ (1 / (n : ℝ) - 1) ≤ (x + d₁) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx d₁ hd₁0) (h_xd_le x hx d₁ hd₁Δ) h1n_lt1
      have hpos1 : (3 * X) ^ (1 / (n : ℝ) - 1) * μk ≤ μk * (x + d₁) ^ (1 / (n : ℝ) - 1) := by
        nlinarith only [hle1, hμk_pos]
      have hpos2 : 0 ≤ (1 : ℝ) * μm * (x + d₂) ^ (1 / (n : ℝ) - 1) :=
        mul_nonneg (mul_nonneg zero_le_one hμm_pos.le) (Real.rpow_nonneg (h_xd_pos x hx d₂ hd₂0).le _)
      have hμk_ge : δ ≤ μk := hμ_diff.trans (by linarith only [hμm_pos])
      have h1 : (3 * X) ^ (1 / (n : ℝ) - 1) * δ ≤ (3 * X) ^ (1 / (n : ℝ) - 1) * μk :=
        mul_le_mul_of_nonneg_left hμk_ge (Real.rpow_nonneg (by linarith only [hX]) _)
      have h2 : (3 * X) ^ (1 / (n : ℝ) - 1) * μk ≤
          μk * (x + d₁) ^ (1 / (n : ℝ) - 1) + 1 * μm * (x + d₂) ^ (1 / (n : ℝ) - 1) := by
        linarith only [hpos1, hpos2]
      have hnn : 0 ≤ (3 * X) ^ (1 / (n : ℝ) - 1) * δ := by positivity
      dsimp [L]
      nlinarith only [Real.pi_pos, h1, h2, hnn]
    · have hx_pos : 0 < x := by linarith [hx.1]
      have hle1 : (x + Δ) ^ (1 / (n : ℝ) - 1) ≤ (x + d₁) ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx d₁ hd₁0) (by linarith) h1n_lt1
      have hle2 : (x + d₂) ^ (1 / (n : ℝ) - 1) ≤ x ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) h1n_lt1
      have h1_eq : (x + Δ) ^ (1 / (n : ℝ) - 1) = x ^ (1 / (n : ℝ) - 1) * (1 + Δ / x) ^ (-((1 : ℝ) - 1 / (n : ℝ))) := by
        rw [show (1 : ℝ) / (n : ℝ) - 1 = -((1 : ℝ) - 1 / (n : ℝ)) by ring]
        rw [show 1 + Δ / x = (x + Δ) / x by field_simp]
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith), Real.rpow_neg (div_pos (by linarith) hx_pos).le]
        rw [Real.div_rpow (by linarith) hx_pos.le]
        field_simp
      have hu_le : Δ / x ≤ Δ / X := div_le_div_of_nonneg_left hΔ0.le (by linarith) hx.1
      have hber := one_add_rpow_neg_ge (div_nonneg hΔ0.le hx_pos.le) (p := 1 - 1 / (n : ℝ))
        (by have h1n : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            linarith only [h1n])
        (by have h0n : 0 ≤ 1 / (n : ℝ) := by positivity
            linarith only [h0n])
      have hx_rpow_nonneg : 0 ≤ x ^ (1 / (n : ℝ) - 1) := Real.rpow_nonneg hx_pos.le _
      have hstep_neg : x ^ (1 / (n : ℝ) - 1) * ((μk - μm) / 2) ≤
          μk * (x + d₁) ^ (1 / (n : ℝ) - 1) + -1 * μm * (x + d₂) ^ (1 / (n : ℝ) - 1) := by
        calc
          x ^ (1 / (n : ℝ) - 1) * ((μk - μm) / 2)
            ≤ x ^ (1 / (n : ℝ) - 1) * (μk * (1 - 2 * (Δ / X)) - μm) := by
              refine mul_le_mul_of_nonneg_left ?_ hx_rpow_nonneg
              linarith
          _ ≤ x ^ (1 / (n : ℝ) - 1) * (μk * (1 - 2 * (Δ / x)) - μm) := by
              refine mul_le_mul_of_nonneg_left ?_ hx_rpow_nonneg
              nlinarith
          _ ≤ x ^ (1 / (n : ℝ) - 1) * (μk * (1 + Δ / x) ^ (-((1 : ℝ) - 1 / (n : ℝ))) - μm) := by
              refine mul_le_mul_of_nonneg_left ?_ hx_rpow_nonneg
              nlinarith
          _ = μk * (x + Δ) ^ (1 / (n : ℝ) - 1) - μm * x ^ (1 / (n : ℝ) - 1) := by
              rw [h1_eq]; ring
          _ ≤ μk * (x + d₁) ^ (1 / (n : ℝ) - 1) + -1 * μm * (x + d₂) ^ (1 / (n : ℝ) - 1) := by
              nlinarith
      have h3x : (3 * X) ^ (1 / (n : ℝ) - 1) ≤ x ^ (1 / (n : ℝ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hx_pos (by linarith [hx.2]) h1n_lt1
      have hδ_le : δ / 2 ≤ (μk - μm) / 2 := by linarith
      have hprod : (3 * X) ^ (1 / (n : ℝ) - 1) * (δ / 2) ≤ x ^ (1 / (n : ℝ) - 1) * ((μk - μm) / 2) :=
        mul_le_mul h3x hδ_le (by positivity) (Real.rpow_nonneg (by linarith) _)
      have hnn : 0 ≤ (3 * X) ^ (1 / (n : ℝ) - 1) * δ := by positivity
      dsimp [L]
      nlinarith only [Real.pi_pos, hprod, hstep_neg, hnn]
  · left; intro x hx
    rcases hsgn with rfl | rfl
    · exact add_nonneg
        (mul_nonneg hμk_pos.le (Real.rpow_nonneg (h_xd_pos x hx d₁ hd₁0).le _))
        (mul_nonneg (mul_nonneg zero_le_one hμm_pos.le) (Real.rpow_nonneg (h_xd_pos x hx d₂ hd₂0).le _))
    · have hx_pos : 0 < x := by linarith [hx.1]
      have h1n_lt2 : 1 / (n : ℝ) - 2 ≤ 0 := by linarith
      have hle1 : (x + Δ) ^ (1 / (n : ℝ) - 2) ≤ (x + d₁) ^ (1 / (n : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos (h_xd_pos x hx d₁ hd₁0) (by linarith) h1n_lt2
      have hle2 : (x + d₂) ^ (1 / (n : ℝ) - 2) ≤ x ^ (1 / (n : ℝ) - 2) :=
        Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) h1n_lt2
      have h1_eq : (x + Δ) ^ (1 / (n : ℝ) - 2) = x ^ (1 / (n : ℝ) - 2) * (1 + Δ / x) ^ (-((2 : ℝ) - 1 / (n : ℝ))) := by
        rw [show (1 : ℝ) / (n : ℝ) - 2 = -((2 : ℝ) - 1 / (n : ℝ)) by ring]
        rw [show 1 + Δ / x = (x + Δ) / x by field_simp]
        rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith), Real.rpow_neg (div_pos (by linarith) hx_pos).le]
        rw [Real.div_rpow (by linarith) hx_pos.le]
        field_simp
      have hu_le : Δ / x ≤ Δ / X := div_le_div_of_nonneg_left hΔ0.le (by linarith) hx.1
      have hber := one_add_rpow_neg_ge (div_nonneg hΔ0.le hx_pos.le) (p := 2 - 1 / (n : ℝ))
        (by have h1n : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            linarith only [h1n])
        (by have h0n : 0 ≤ 1 / (n : ℝ) := by positivity
            linarith only [h0n])
      have hx_rpow_nonneg : 0 ≤ x ^ (1 / (n : ℝ) - 2) := Real.rpow_nonneg hx_pos.le _
      calc
        (0 : ℝ) ≤ x ^ (1 / (n : ℝ) - 2) * ((μk - μm) / 2) :=
          mul_nonneg hx_rpow_nonneg (div_nonneg (sub_nonneg.mpr (by linarith only [hμ_diff, hδ_pos])) (by norm_num))
        _ ≤ x ^ (1 / (n : ℝ) - 2) * (μk * (1 - 2 * (Δ / X)) - μm) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_rpow_nonneg; linarith only [hμ_gap]
        _ ≤ x ^ (1 / (n : ℝ) - 2) * (μk * (1 - 2 * (Δ / x)) - μm) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_rpow_nonneg; nlinarith only [hu_le, hμk_pos]
        _ ≤ x ^ (1 / (n : ℝ) - 2) * (μk * (1 + Δ / x) ^ (-((2 : ℝ) - 1 / (n : ℝ))) - μm) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_rpow_nonneg; nlinarith only [hber, hμk_pos]
        _ = μk * (x + Δ) ^ (1 / (n : ℝ) - 2) - μm * x ^ (1 / (n : ℝ) - 2) := by
            rw [h1_eq]; ring
        _ ≤ μk * (x + d₁) ^ (1 / (n : ℝ) - 2) + -1 * μm * (x + d₂) ^ (1 / (n : ℝ) - 2) := by
            nlinarith only [hle1, hle2, hμk_pos, hμm_pos]

lemma offdiag_oscillatory_bound (n : ℕ) (hn : 3 ≤ n) {m k M : ℕ}
    (hm : 1 ≤ m) (hmk : m < k) (hkM : k ≤ M)
    {X Δ : ℝ} (hX : 2 ≤ X) (hΔ0 : 0 < Δ) (hΔX : Δ ≤ X / 2)
    (h_sep : 2 * (Δ / X) ≤ 1 / (2 * (n : ℝ) * (M : ℝ))) :
    let θf : ℕ → ℝ → ℝ := fun j y =>
      2 * Real.pi * (n : ℝ) * (((j : ℝ) * y) ^ ((1 : ℝ) / (n : ℝ))) + ((n : ℝ) - 3) / 4 * Real.pi
    |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        ((Real.cos (θf k (x + Δ)) - Real.cos (θf k x)) *
         (Real.cos (θf m (x + Δ)) - Real.cos (θf m x)))| ≤
      32 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
        (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
          (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))))) := by
  intro θf
  have h_xd_pos : ∀ x ∈ Set.Icc X (2 * X), ∀ d, 0 ≤ d → 0 < x + d := fun x hx d hd => by
    linarith [hx.1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set δ := 1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))
  set L := Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * δ
  have hL_pos : 0 < L := by positivity
  have h_sign_bound := offdiag_sign_bound n hn hm hmk hkM hX hΔ0 hΔX h_sep
  have h_prod_eq : ∀ x, (Real.cos (θf k (x + Δ)) - Real.cos (θf k x)) *
      (Real.cos (θf m (x + Δ)) - Real.cos (θf m x)) =
      (1 / 2) * Real.cos (θf k (x + Δ) - θf m (x + Δ)) +
      (1 / 2) * Real.cos (θf k (x + Δ) + θf m (x + Δ)) +
      (1 / 2) * Real.cos (θf k x - θf m x) +
      (1 / 2) * Real.cos (θf k x + θf m x) -
      (1 / 2) * Real.cos (θf k (x + Δ) - θf m x) -
      (1 / 2) * Real.cos (θf k (x + Δ) + θf m x) -
      (1 / 2) * Real.cos (θf k x - θf m (x + Δ)) -
      (1 / 2) * Real.cos (θf k x + θf m (x + Δ)) := by
    intro x
    have h1 := cos_mul_cos (θf k (x + Δ)) (θf m (x + Δ))
    have h2 := cos_mul_cos (θf k x) (θf m x)
    have h3 := cos_mul_cos (θf k (x + Δ)) (θf m x)
    have h4 := cos_mul_cos (θf k x) (θf m (x + Δ))
    linarith
  have h_cont_θ : ∀ j : ℕ, 0 < j → ∀ d, 0 ≤ d →
      ContinuousOn (fun x => θf j (x + d)) (Set.Icc X (2 * X)) := by
    intro j hj d hd
    refine ContinuousOn.add (ContinuousOn.const_mul ?_ _) continuousOn_const
    refine ContinuousOn.rpow_const (ContinuousOn.const_mul (continuousOn_id.add continuousOn_const) _) ?_
    intro x hx; left; exact mul_ne_zero (by positivity) (h_xd_pos x hx d hd).ne'
  have h_int : ∀ d₁ d₂ : ℝ, 0 ≤ d₁ → 0 ≤ d₂ → ∀ sgn : ℝ,
      IntervalIntegrable (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        Real.cos (θf k (x + d₁) + sgn * θf m (x + d₂)))
        MeasureTheory.volume X (2 * X) := by
    intro d₁ d₂ hd₁ hd₂ sgn
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    refine ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])) ?_
    refine Real.continuous_cos.comp_continuousOn ?_
    exact (h_cont_θ k (by omega) d₁ hd₁).add ((h_cont_θ m hm d₂ hd₂).const_mul sgn)
  have h1 := h_sign_bound Δ Δ hΔ0.le le_rfl hΔ0.le le_rfl (-1) (Or.inr rfl)
  have h2 := h_sign_bound Δ Δ hΔ0.le le_rfl hΔ0.le le_rfl 1 (Or.inl rfl)
  have h3 := h_sign_bound 0 0 le_rfl hΔ0.le le_rfl hΔ0.le (-1) (Or.inr rfl)
  have h4 := h_sign_bound 0 0 le_rfl hΔ0.le le_rfl hΔ0.le 1 (Or.inl rfl)
  have h5 := h_sign_bound Δ 0 hΔ0.le le_rfl le_rfl hΔ0.le (-1) (Or.inr rfl)
  have h6 := h_sign_bound Δ 0 hΔ0.le le_rfl le_rfl hΔ0.le 1 (Or.inl rfl)
  have h7 := h_sign_bound 0 Δ le_rfl hΔ0.le hΔ0.le le_rfl (-1) (Or.inr rfl)
  have h8 := h_sign_bound 0 Δ le_rfl hΔ0.le hΔ0.le le_rfl 1 (Or.inl rfl)
  have hi1 := h_int Δ Δ hΔ0.le hΔ0.le (-1)
  have hi2 := h_int Δ Δ hΔ0.le hΔ0.le 1
  have hi3 := h_int 0 0 le_rfl le_rfl (-1)
  have hi4 := h_int 0 0 le_rfl le_rfl 1
  have hi5 := h_int Δ 0 hΔ0.le le_rfl (-1)
  have hi6 := h_int Δ 0 hΔ0.le le_rfl 1
  have hi7 := h_int 0 Δ le_rfl hΔ0.le (-1)
  have hi8 := h_int 0 Δ le_rfl hΔ0.le 1
  have h_eq_sum : ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
      ((Real.cos (θf k (x + Δ)) - Real.cos (θf k x)) *
       (Real.cos (θf m (x + Δ)) - Real.cos (θf m x))) =
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))) -
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))) -
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))) -
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + Δ))) -
      (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + Δ))) := by
    have hrew : (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        ((Real.cos (θf k (x + Δ)) - Real.cos (θf k x)) *
         (Real.cos (θf m (x + Δ)) - Real.cos (θf m x)))) =
        fun x =>
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))) -
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))) -
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))) -
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + Δ))) -
          (1 / 2) * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + Δ))) := by
      ext x
      have hp := h_prod_eq x
      simp only [add_zero, neg_one_mul, one_mul, ← sub_eq_add_neg] at *
      rw [hp]
      ring
    rw [hrew]
    rw [intervalIntegral.integral_sub
        (((((((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)).add (hi4.const_mul _)).sub (hi5.const_mul _)).sub (hi6.const_mul _)).sub (hi7.const_mul _))
        (hi8.const_mul _),
      intervalIntegral.integral_sub
        ((((((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)).add (hi4.const_mul _)).sub (hi5.const_mul _)).sub (hi6.const_mul _))
        (hi7.const_mul _),
      intervalIntegral.integral_sub
        (((((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)).add (hi4.const_mul _)).sub (hi5.const_mul _))
        (hi6.const_mul _),
      intervalIntegral.integral_sub
        ((((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)).add (hi4.const_mul _))
        (hi5.const_mul _),
      intervalIntegral.integral_add
        (((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _))
        (hi4.const_mul _),
      intervalIntegral.integral_add
        ((hi1.const_mul _).add (hi2.const_mul _))
        (hi3.const_mul _),
      intervalIntegral.integral_add
        (hi1.const_mul _)
        (hi2.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  rw [h_eq_sum]
  have h1' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h1
  have h2' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h2
  have h3' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h3
  have h4' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h4
  have h5' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h5
  have h6' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h6
  have h7' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + Δ))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h7
  have h8' : |∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + Δ))| ≤
      4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := h8
  calc
    |(1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))) -
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))) -
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))) -
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + Δ))) -
        (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + Δ)))|
      ≤ (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) +
          (1 / 2) * (4 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L) := by
        have hsub : ∀ p q : ℝ, |p - q| ≤ |p| + |q| := fun p q => by
          rw [sub_eq_add_neg]; exact (abs_add_le p (-q)).trans_eq (by rw [abs_neg])
        have ht1 := hsub
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))) -
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))) -
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))) -
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + Δ))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + Δ))))
        have ht2 := hsub
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))) -
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))) -
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + Δ))))
        have ht3 := hsub
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))) -
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + 0))))
        have ht4 := hsub
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + 0))))
        have ht5 := abs_add_le
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + 1 * θf m (x + 0))))
        have ht6 := abs_add_le
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))) +
           (1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + 0) + (-1) * θf m (x + 0))))
        have ht7 := abs_add_le
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + (-1) * θf m (x + Δ))))
          ((1 / 2) * (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) * Real.cos (θf k (x + Δ) + 1 * θf m (x + Δ))))
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht1 ht2 ht3 ht4 ht5 ht6 ht7
        linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7, h1', h2', h3', h4', h5', h6', h7', h8']
    _ = 16 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := by ring
    _ ≤ 32 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / L := by
        refine div_le_div_of_nonneg_right ?_ hL_pos.le
        have : 0 ≤ (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) := by positivity
        linarith

lemma split_double_sum_symm (M : ℕ) (f : ℕ → ℕ → ℝ) (hsym : ∀ m k, f m k = f k m) :
    ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, f m k =
      (∑ m ∈ Finset.Icc 1 M, f m m) +
        2 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, f m k := by
  have h_split_inner : ∀ m ∈ Finset.Icc 1 M,
      ∑ k ∈ Finset.Icc 1 M, f m k = f m m + ∑ k ∈ (Finset.Icc 1 M).erase m, f m k :=
    fun m hm => (Finset.add_sum_erase (Finset.Icc 1 M) (fun k => f m k) hm).symm
  rw [Finset.sum_congr rfl h_split_inner, Finset.sum_add_distrib]
  congr 1
  have h_split_lt : ∀ m ∈ Finset.Icc 1 M,
      ∑ k ∈ (Finset.Icc 1 M).erase m, f m k =
        (∑ k ∈ Finset.Icc (m + 1) M, f m k) + (∑ k ∈ Finset.Icc 1 (m - 1), f m k) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hunion : (Finset.Icc 1 M).erase m = Finset.Icc (m + 1) M ∪ Finset.Icc 1 (m - 1) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2; omega
  rw [Finset.sum_congr rfl h_split_lt, Finset.sum_add_distrib]
  have h_swap : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), f m k =
      ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc (k + 1) M, f k m := by
    have hprod1 : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 (m - 1), f m k =
        ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.2 < p.1), f p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    have hprod2 : ∑ k ∈ Finset.Icc 1 M, ∑ m ∈ Finset.Icc (k + 1) M, f k m =
        ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => p.1 < p.2), f p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [← Finset.sum_filter]
      congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hprod1, hprod2]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; ext <;> [exact congr_arg Prod.snd h; exact congr_arg Prod.fst h]
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro p _; exact hsym p.1 p.2
  rw [h_swap, two_mul]

noncomputable def θfn (n : ℕ) (m : ℕ) (y : ℝ) : ℝ :=
  2 * Real.pi * (n : ℝ) * (((m : ℝ) * y) ^ ((1 : ℝ) / (n : ℝ))) + ((n : ℝ) - 3) / 4 * Real.pi

noncomputable def Ufn (n : ℕ) (a : ℕ → ℂ) (M : ℕ) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M,
    (a m / (((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) : ℝ) : ℂ)) *
      ((Real.cos (θfn n m y) : ℝ) : ℂ)

noncomputable def PmainFn (n : ℕ) (a : ℕ → ℂ) (M : ℕ) (ΔX x : ℝ) : ℂ :=
  ((x ^ ((1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) / (Real.pi * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
    (Ufn n a M (x + ΔX) - Ufn n a M x)

noncomputable def PerrFn (n : ℕ) (a : ℕ → ℂ) (M : ℕ) (ΔX x : ℝ) : ℂ :=
  ((((x + ΔX) ^ ((1 : ℝ) / 2 - 1 / (2 * (n : ℝ))) -
      x ^ ((1 : ℝ) / 2 - 1 / (2 * (n : ℝ)))) / (Real.pi * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
    Ufn n a M (x + ΔX)

lemma voronoi_split (n : ℕ) (a : ℕ → ℂ) (M : ℕ) (ΔX x : ℝ) :
    voronoiMain n a M (x + ΔX) - voronoiMain n a M x =
      PmainFn n a M ΔX x + PerrFn n a M ΔX x := by
  dsimp [voronoiMain, PmainFn, PerrFn, Ufn, θfn]
  push_cast; ring

lemma Ufn_cont (n : ℕ) (a : ℕ → ℂ) (M : ℕ) {X d : ℝ} (hX : 0 < X) (hd : 0 ≤ d) :
    ContinuousOn (fun x => Ufn n a M (x + d)) (Set.Icc X (2 * X)) := by
  refine continuousOn_finsetSum _ fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  refine ContinuousOn.mul continuousOn_const ?_
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  refine Real.continuous_cos.comp_continuousOn ?_
  refine ContinuousOn.add (ContinuousOn.const_mul ?_ _) continuousOn_const
  refine ContinuousOn.rpow_const (ContinuousOn.const_mul (continuousOn_id.add continuousOn_const) _) ?_
  intro x hx; left; exact mul_ne_zero (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm.1).ne'
    (show 0 < x + d by linarith only [hx.1, hX, hd]).ne'

lemma err_int_bound_at_X (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ)
    (hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))))
    {θ X ΔX : ℝ} (hX : 2 ≤ X) (hΔ_pos : 0 < ΔX) (hΔh : ΔX ≤ X / 2) :
    let C₀ := ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
    let M := Nat.floor (X ^ θ)
    |(∫ x in X..(2 * X), ‖voronoiMain n a M (x + ΔX) - voronoiMain n a M x‖ ^ 2) -
        (∫ x in X..(2 * X), ‖PmainFn n a M ΔX x‖ ^ 2)| ≤
      X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) * (8 * C₀ * ((M : ℝ) * (ΔX / X))) := by
  intro C₀ M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity
  have hX0 : 0 < X := by linarith
  set α : ℝ := (1 : ℝ) / 2 - 1 / (2 * (n : ℝ))
  have hα0 : 0 < α := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 6 := by gcongr; linarith
    dsimp [α]; linarith only [this]
  have hα1 : α ≤ 1 := by
    have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    dsimp [α]; linarith only [this]
  have h2α : 2 * α = (1 : ℝ) - 1 / (n : ℝ) := by dsimp [α]; ring
  have hU_bd : ∀ y, ‖Ufn n a M y‖ ≤ Real.sqrt (C₀ * (M : ℝ)) := by
    intro y
    calc
      ‖Ufn n a M y‖ ≤ ∑ m ∈ Finset.Icc 1 M,
          ‖(a m / (((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) : ℝ) : ℂ)) *
            ((Real.cos (θfn n m y) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ‖a m‖ / ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ)))) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ ≤ Real.sqrt (C₀ * (M : ℝ)) := sum_Icc_norm_div_le n a hsum M
  have hPerr_bd : ∀ x ∈ Set.Icc X (2 * X),
      ‖PerrFn n a M ΔX x‖ ≤ ((2 * X) ^ α * (ΔX / X) / (Real.pi * Real.sqrt (n : ℝ))) * Real.sqrt (C₀ * (M : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := by linarith only [hx.1, hX0]
    have hdiff_nonneg : 0 ≤ (x + ΔX) ^ α - x ^ α :=
      sub_nonneg.mpr (Real.rpow_le_rpow hx_pos.le (by linarith only [hΔ_pos]) hα0.le)
    have hdiff_le : (x + ΔX) ^ α - x ^ α ≤ (2 * X) ^ α * (ΔX / X) := by
      have hfac : (x + ΔX) ^ α - x ^ α = x ^ α * ((1 + ΔX / x) ^ α - 1) := by
        have h1 : 1 + ΔX / x = (x + ΔX) / x := by field_simp
        rw [h1, Real.div_rpow (by linarith only [hx_pos, hΔ_pos]) hx_pos.le, mul_sub, mul_one]
        have hne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        field_simp
      rw [hfac]
      have hle1 : (1 + ΔX / x) ^ α - 1 ≤ ΔX / x :=
        one_add_rpow_sub_one_le (div_nonneg hΔ_pos.le hx_pos.le) hα0.le hα1
      have hle2 : ΔX / x ≤ ΔX / X := div_le_div_of_nonneg_left hΔ_pos.le hX0 hx.1
      have hle3 : x ^ α ≤ (2 * X) ^ α := Real.rpow_le_rpow hx_pos.le hx.2 hα0.le
      exact mul_le_mul hle3 (hle1.trans hle2) (sub_nonneg.mpr (Real.one_le_rpow (by
        have : 0 ≤ ΔX / x := div_nonneg hΔ_pos.le hx_pos.le; linarith only [this]) hα0.le)) (by positivity)
    dsimp [PerrFn]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hdiff_nonneg (by positivity))]
    exact mul_le_mul (div_le_div_of_nonneg_right hdiff_le (by positivity)) (hU_bd _) (norm_nonneg _) (by positivity)
  have hPmain_bd : ∀ x ∈ Set.Icc X (2 * X),
      ‖PmainFn n a M ΔX x‖ ≤ ((2 * X) ^ α / (Real.pi * Real.sqrt (n : ℝ))) * (2 * Real.sqrt (C₀ * (M : ℝ))) := by
    intro x hx
    dsimp [PmainFn]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith only [hx.1, hX0]) _) (by positivity))]
    have h1 : x ^ α / (Real.pi * Real.sqrt (n : ℝ)) ≤ (2 * X) ^ α / (Real.pi * Real.sqrt (n : ℝ)) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith only [hx.1, hX0]) hx.2 hα0.le) (by positivity)
    have h2 : ‖Ufn n a M (x + ΔX) - Ufn n a M x‖ ≤ 2 * Real.sqrt (C₀ * (M : ℝ)) := by
      calc
        ‖Ufn n a M (x + ΔX) - Ufn n a M x‖ ≤ ‖Ufn n a M (x + ΔX)‖ + ‖Ufn n a M x‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (C₀ * (M : ℝ)) + Real.sqrt (C₀ * (M : ℝ)) := add_le_add (hU_bd _) (hU_bd _)
        _ = 2 * Real.sqrt (C₀ * (M : ℝ)) := by ring
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hPmain_cont : ContinuousOn (PmainFn n a M ΔX) (Set.Icc X (2 * X)) := by
    have hU0 : ContinuousOn (fun x => Ufn n a M x) (Set.Icc X (2 * X)) := by
      simpa using Ufn_cont n a M hX0 le_rfl
    refine ContinuousOn.mul ?_ ((Ufn_cont n a M hX0 hΔ_pos.le).sub hU0)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.div_const ?_ _
    exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
      Or.inl (show 0 < x by linarith only [hx.1, hX0]).ne'
  have hPerr_cont : ContinuousOn (PerrFn n a M ΔX) (Set.Icc X (2 * X)) := by
    refine ContinuousOn.mul ?_ (Ufn_cont n a M hX0 hΔ_pos.le)
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
    · exact ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun x hx =>
        Or.inl (show 0 < x + ΔX by linarith only [hx.1, hX0, hΔ_pos]).ne'
    · exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (show 0 < x by linarith only [hx.1, hX0]).ne'
  have h_norm_int1 : IntervalIntegrable (fun x => ‖voronoiMain n a M (x + ΔX) - voronoiMain n a M x‖ ^ 2)
      MeasureTheory.volume X (2 * X) := by
    have hc : ContinuousOn (fun x => ‖PmainFn n a M ΔX x + PerrFn n a M ΔX x‖ ^ 2) (Set.Icc X (2 * X)) :=
      ((hPmain_cont.add hPerr_cont).norm).pow 2
    simpa only [← voronoi_split] using hc.intervalIntegrable_of_Icc (by linarith only [hX0])
  have h_norm_int2 : IntervalIntegrable (fun x => ‖PmainFn n a M ΔX x‖ ^ 2) MeasureTheory.volume X (2 * X) :=
    ((hPmain_cont.norm).pow 2).intervalIntegrable_of_Icc (by linarith only [hX0])
  rw [← intervalIntegral.integral_sub h_norm_int1 h_norm_int2]
  calc
    |∫ x in X..(2 * X), (‖voronoiMain n a M (x + ΔX) - voronoiMain n a M x‖ ^ 2 - ‖PmainFn n a M ΔX x‖ ^ 2)|
      ≤ ∫ x in X..(2 * X), |‖voronoiMain n a M (x + ΔX) - voronoiMain n a M x‖ ^ 2 - ‖PmainFn n a M ΔX x‖ ^ 2| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun x => ‖voronoiMain n a M (x + ΔX) - voronoiMain n a M x‖ ^ 2 - ‖PmainFn n a M ΔX x‖ ^ 2)
          (by linarith only [hX0])
    _ ≤ ∫ _x in X..(2 * X), X ^ ((1 : ℝ) - 1 / (n : ℝ)) * (8 * C₀ * ((M : ℝ) * (ΔX / X))) := by
        refine intervalIntegral.integral_mono_on (by linarith only [hX0])
          ((h_norm_int1.sub h_norm_int2).abs) (intervalIntegrable_const) fun x hx => ?_
        rw [voronoi_split]
        have htri : |‖PmainFn n a M ΔX x + PerrFn n a M ΔX x‖ ^ 2 - ‖PmainFn n a M ΔX x‖ ^ 2| ≤
            2 * ‖PmainFn n a M ΔX x‖ * ‖PerrFn n a M ΔX x‖ + ‖PerrFn n a M ΔX x‖ ^ 2 := by
          have hup : ‖PmainFn n a M ΔX x + PerrFn n a M ΔX x‖ ≤
              ‖PmainFn n a M ΔX x‖ + ‖PerrFn n a M ΔX x‖ := norm_add_le _ _
          have hlo : ‖PmainFn n a M ΔX x‖ - ‖PerrFn n a M ΔX x‖ ≤
              ‖PmainFn n a M ΔX x + PerrFn n a M ΔX x‖ := by
            have := norm_sub_le (PmainFn n a M ΔX x + PerrFn n a M ΔX x) (PerrFn n a M ΔX x)
            simpa using this
          rw [abs_sub_le_iff]
          constructor <;> nlinarith only [hup, hlo, norm_nonneg (PmainFn n a M ΔX x), norm_nonneg (PerrFn n a M ΔX x)]
        set A := (2 * X) ^ α / (Real.pi * Real.sqrt (n : ℝ))
        set B := Real.sqrt (C₀ * (M : ℝ))
        have hA : 0 ≤ A := by positivity
        have hB : 0 ≤ B := by positivity
        have hΔX_le : ΔX / X ≤ 1 / 2 := by rw [div_le_iff₀ hX0]; linarith only [hΔh]
        have he2 : ‖PerrFn n a M ΔX x‖ ≤ A * (ΔX / X) * B :=
          (hPerr_bd x hx).trans_eq (by dsimp [A, B]; ring)
        have hm2 : ‖PmainFn n a M ΔX x‖ ≤ 2 * A * B :=
          (hPmain_bd x hx).trans_eq (by dsimp [A, B]; ring)
        have hprod : 2 * ‖PmainFn n a M ΔX x‖ * ‖PerrFn n a M ΔX x‖ + ‖PerrFn n a M ΔX x‖ ^ 2 ≤
            5 * A ^ 2 * B ^ 2 * (ΔX / X) := by
          have h1 : 2 * ‖PmainFn n a M ΔX x‖ * ‖PerrFn n a M ΔX x‖ ≤ 4 * A ^ 2 * B ^ 2 * (ΔX / X) := by
            calc
              2 * ‖PmainFn n a M ΔX x‖ * ‖PerrFn n a M ΔX x‖ ≤ 2 * (2 * A * B) * (A * (ΔX / X) * B) := by gcongr
              _ = 4 * A ^ 2 * B ^ 2 * (ΔX / X) := by ring
          have h2 : ‖PerrFn n a M ΔX x‖ ^ 2 ≤ A ^ 2 * B ^ 2 * (ΔX / X) := by
            calc
              ‖PerrFn n a M ΔX x‖ ^ 2 ≤ (A * (ΔX / X) * B) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) he2 2
              _ = A ^ 2 * B ^ 2 * (ΔX / X) * (ΔX / X) := by ring
              _ ≤ A ^ 2 * B ^ 2 * (ΔX / X) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith only [hΔX_le]) (by positivity)
              _ = A ^ 2 * B ^ 2 * (ΔX / X) := mul_one _
          linarith only [h1, h2]
        have hA2 : A ^ 2 ≤ (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi ^ 2 * (n : ℝ)) := by
          dsimp [A]
          rw [div_pow, ← Real.rpow_natCast ((2 * X) ^ α), ← Real.rpow_mul (by linarith only [hX0]),
            Nat.cast_ofNat, mul_comm α 2, h2α, mul_pow, Real.sq_sqrt hn_pos.le]
        have h2pow : (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) ≤ 2 * X ^ ((1 : ℝ) - 1 / (n : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hX0.le]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (2 : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity])
          simpa using this
        have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 * (n : ℝ) := by
          have hpi3 := Real.pi_gt_three
          nlinarith only [hpi3, hn3]
        have hB2 : B ^ 2 = C₀ * (M : ℝ) := Real.sq_sqrt (by positivity)
        calc
          |‖PmainFn n a M ΔX x + PerrFn n a M ΔX x‖ ^ 2 - ‖PmainFn n a M ΔX x‖ ^ 2|
            ≤ 2 * ‖PmainFn n a M ΔX x‖ * ‖PerrFn n a M ΔX x‖ + ‖PerrFn n a M ΔX x‖ ^ 2 := htri
          _ ≤ 5 * A ^ 2 * B ^ 2 * (ΔX / X) := hprod
          _ ≤ 5 * (2 * X ^ ((1 : ℝ) - 1 / (n : ℝ)) / 9) * (C₀ * (M : ℝ)) * (ΔX / X) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← hB2]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            calc
              A ^ 2 ≤ (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi ^ 2 * (n : ℝ)) := hA2
              _ ≤ (2 * X ^ ((1 : ℝ) - 1 / (n : ℝ))) / 9 :=
                div_le_div₀ (by positivity) h2pow (by norm_num) hpi2
          _ ≤ X ^ ((1 : ℝ) - 1 / (n : ℝ)) * (8 * C₀ * ((M : ℝ) * (ΔX / X))) := by
            have hnn : 0 ≤ X ^ ((1 : ℝ) - 1 / (n : ℝ)) * C₀ * (M : ℝ) * (ΔX / X) := by positivity
            linarith only [hnn]
    _ = X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) * (8 * C₀ * ((M : ℝ) * (ΔX / X))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

noncomputable def ImkFn (n : ℕ) (X ΔX : ℝ) (m k : ℕ) : ℝ :=
  ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
    ((Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) *
     (Real.cos (θfn n k (x + ΔX)) - Real.cos (θfn n k x)))

noncomputable def coeffFn (n : ℕ) (a : ℕ → ℂ) (m k : ℕ) : ℝ :=
  (a m * star (a k)).re /
    ((m : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))) * (k : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (n : ℝ))))

noncomputable def diagOscFn (n : ℕ) (X ΔX : ℝ) (m : ℕ) : ℝ :=
  ∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
    ((1 / 2) * Real.cos (2 * θfn n m (x + ΔX)) + (1 / 2) * Real.cos (2 * θfn n m x) -
      Real.cos (θfn n m (x + ΔX) - θfn n m x) - Real.cos (θfn n m (x + ΔX) + θfn n m x))

lemma pmain_integral_split_at_X (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ) (M : ℕ)
    {X ΔX : ℝ} (hX0 : 0 < X) (hΔ_pos : 0 < ΔX) :
    ∫ x in X..(2 * X), ‖PmainFn n a M ΔX x‖ ^ 2 =
      (1 / (Real.pi ^ 2 * (n : ℝ))) *
        ((∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) *
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) *
              ((n : ℝ) * ((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1))) +
          ∑ m ∈ Finset.Icc 1 M,
            (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * diagOscFn n X ΔX m +
          2 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M,
            coeffFn n a m k * ImkFn n X ΔX m k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set α : ℝ := (1 : ℝ) / 2 - 1 / (2 * (n : ℝ))
  set β : ℝ := (1 : ℝ) / 2 + 1 / (2 * (n : ℝ))
  have h2α : 2 * α = (1 : ℝ) - 1 / (n : ℝ) := by dsimp [α]; ring
  have h_integrand : ∀ x ∈ Set.Icc X (2 * X), ‖PmainFn n a M ΔX x‖ ^ 2 =
      (1 / (Real.pi ^ 2 * (n : ℝ))) *
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          coeffFn n a m k *
            (x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
              ((Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) *
               (Real.cos (θfn n k (x + ΔX)) - Real.cos (θfn n k x)))) := by
    intro x hx
    dsimp [PmainFn]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith only [hx.1, hX0]) _) (by positivity))]
    rw [div_pow, ← Real.rpow_natCast (x ^ α), ← Real.rpow_mul (by linarith only [hx.1, hX0]),
      show α * ((2 : ℕ) : ℝ) = (1 : ℝ) - 1 / (n : ℝ) by dsimp [α]; norm_num; ring,
      mul_pow, Real.sq_sqrt hn_pos.le]
    have hUdiff : Ufn n a M (x + ΔX) - Ufn n a M x = ∑ m ∈ Finset.Icc 1 M,
        (a m / (((m : ℝ) ^ β : ℝ) : ℂ)) * ((Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x) : ℝ) : ℂ) := by
      dsimp [Ufn]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; ring
    rw [hUdiff, norm_sum_complex_mul_real_sq]
    have hdiv : ∀ m k, ((a m / (((m : ℝ) ^ β : ℝ) : ℂ)) * star (a k / (((k : ℝ) ^ β : ℝ) : ℂ))).re =
        coeffFn n a m k := by
      intro m k
      have hst : star (a k / (((k : ℝ) ^ β : ℝ) : ℂ)) = star (a k) / (((k : ℝ) ^ β : ℝ) : ℂ) := by
        simp
      rw [hst, div_mul_div_comm]
      have hprod : (((m : ℝ) ^ β : ℝ) : ℂ) * (((k : ℝ) ^ β : ℝ) : ℂ) =
          ((((m : ℝ) ^ β * (k : ℝ) ^ β : ℝ) : ℂ)) := by push_cast; rfl
      rw [hprod, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, ← div_eq_mul_inv]
      rfl
    simp_rw [hdiv]
    rw [div_eq_mul_inv, mul_comm (x ^ ((1 : ℝ) - 1 / (n : ℝ))), mul_assoc, ← one_div]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hcongr : ∫ x in X..(2 * X), ‖PmainFn n a M ΔX x‖ ^ 2 =
      ∫ x in X..(2 * X), (1 / (Real.pi ^ 2 * (n : ℝ))) *
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          coeffFn n a m k *
            (x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
              ((Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) *
               (Real.cos (θfn n k (x + ΔX)) - Real.cos (θfn n k x)))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith only [hX0])] at hx
    exact h_integrand x hx
  have h_int_mk : ∀ m k, 1 ≤ m → 1 ≤ k →
      IntervalIntegrable (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
        ((Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) *
         (Real.cos (θfn n k (x + ΔX)) - Real.cos (θfn n k x))))
        MeasureTheory.volume X (2 * X) := by
    intro m k hm hk
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith only [hX0]) ?_
    have hcont_c : ∀ j d, 0 < j → 0 ≤ d → ContinuousOn (fun x => Real.cos (θfn n j (x + d))) (Set.Icc X (2 * X)) := by
      intro j d hj hd
      refine Real.continuous_cos.comp_continuousOn ?_
      refine ContinuousOn.add (ContinuousOn.const_mul ?_ _) continuousOn_const
      refine ContinuousOn.rpow_const (ContinuousOn.const_mul (continuousOn_id.add continuousOn_const) _) ?_
      intro x hx; left; exact mul_ne_zero (show (0 : ℝ) < (j : ℝ) by exact_mod_cast hj).ne'
        (show 0 < x + d by linarith only [hx.1, hX0, hd]).ne'
    have hcm0 : ContinuousOn (fun x => Real.cos (θfn n m x)) (Set.Icc X (2 * X)) := by
      simpa using hcont_c m 0 hm le_rfl
    have hck0 : ContinuousOn (fun x => Real.cos (θfn n k x)) (Set.Icc X (2 * X)) := by
      simpa using hcont_c k 0 hk le_rfl
    refine ContinuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl (show 0 < x by linarith only [hx.1, hX0]).ne') ?_
    exact ((hcont_c m ΔX hm hΔ_pos.le).sub hcm0).mul
      ((hcont_c k ΔX hk hΔ_pos.le).sub hck0)
  have hPmain_expand : ∫ x in X..(2 * X), ‖PmainFn n a M ΔX x‖ ^ 2 =
      (1 / (Real.pi ^ 2 * (n : ℝ))) *
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, coeffFn n a m k * ImkFn n X ΔX m k := by
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [intervalIntegral.integral_const_mul]; rfl
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact (h_int_mk m k hm.1 hk.1).const_mul _
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hsum_int : IntervalIntegrable (∑ k ∈ Finset.Icc 1 M, fun x =>
          coeffFn n a m k * (x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
            ((Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) *
             (Real.cos (θfn n k (x + ΔX)) - Real.cos (θfn n k x)))))
          MeasureTheory.volume X (2 * X) :=
        IntervalIntegrable.sum (Finset.Icc 1 M) fun k hk => by
          rw [Finset.mem_Icc] at hk
          exact (h_int_mk m k hm.1 hk.1).const_mul _
      convert hsum_int using 1
      ext x
      simp [Finset.sum_apply]
  have h_symm : ∀ m k, coeffFn n a m k * ImkFn n X ΔX m k = coeffFn n a k m * ImkFn n X ΔX k m := by
    intro m k
    have hre : (a m * star (a k)).re = (a k * star (a m)).re := by
      have hst : star (a m * star (a k)) = a k * star (a m) := by simp; rw [mul_comm]
      have hre1 : (star (a m * star (a k))).re = (a m * star (a k)).re := by simp
      rw [hst] at hre1; exact hre1.symm
    have h1 : coeffFn n a m k = coeffFn n a k m := by
      change (a m * star (a k)).re / ((m : ℝ) ^ β * (k : ℝ) ^ β) =
        (a k * star (a m)).re / ((k : ℝ) ^ β * (m : ℝ) ^ β)
      rw [hre, mul_comm ((m : ℝ) ^ β) ((k : ℝ) ^ β)]
    have h2 : ImkFn n X ΔX m k = ImkFn n X ΔX k m := by
      dsimp [ImkFn]; refine intervalIntegral.integral_congr fun x _ => by ring
    rw [h1, h2]
  have h_diag_eq : ∀ m ∈ Finset.Icc 1 M,
      coeffFn n a m m * ImkFn n X ΔX m m =
        (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) *
          (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) *
            ((n : ℝ) * ((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1))) +
        (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * diagOscFn n X ΔX m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
    have hc_eq : coeffFn n a m m = ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))) := by
      change (a m * star (a m)).re / ((m : ℝ) ^ β * (m : ℝ) ^ β) = _
      have hre : (a m * star (a m)).re = ‖a m‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp
      have hpow : (m : ℝ) ^ β * (m : ℝ) ^ β = (m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)) := by
        rw [← Real.rpow_add hm_pos, show β + β = (1 : ℝ) + 1 / (n : ℝ) by dsimp [β]; ring]
      rw [hre, hpow]
    have hI_eq : ImkFn n X ΔX m m =
        (∫ x in X..(2 * X), x ^ ((1 : ℝ) - 1 / (n : ℝ))) + diagOscFn n X ΔX m := by
      have h1 : IntervalIntegrable (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)))
          MeasureTheory.volume X (2 * X) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith only [hX0]) ?_
        exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (show 0 < x by linarith only [hx.1, hX0]).ne'
      have h2 : IntervalIntegrable (fun x => x ^ ((1 : ℝ) - 1 / (n : ℝ)) *
          ((1 / 2) * Real.cos (2 * θfn n m (x + ΔX)) + (1 / 2) * Real.cos (2 * θfn n m x) -
            Real.cos (θfn n m (x + ΔX) - θfn n m x) - Real.cos (θfn n m (x + ΔX) + θfn n m x)))
          MeasureTheory.volume X (2 * X) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith only [hX0]) ?_
        have hcont_c2 : ∀ d, 0 ≤ d → ContinuousOn (fun x => Real.cos (2 * θfn n m (x + d))) (Set.Icc X (2 * X)) := by
          intro d hd
          refine Real.continuous_cos.comp_continuousOn (ContinuousOn.const_mul ?_ 2)
          refine ContinuousOn.add (ContinuousOn.const_mul ?_ _) continuousOn_const
          refine ContinuousOn.rpow_const (ContinuousOn.const_mul (continuousOn_id.add continuousOn_const) _) ?_
          intro x hx; left; exact mul_ne_zero (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm.1).ne'
            (show 0 < x + d by linarith only [hx.1, hX0, hd]).ne'
        have hcont_θ : ∀ d, 0 ≤ d → ContinuousOn (fun x => θfn n m (x + d)) (Set.Icc X (2 * X)) := by
          intro d hd
          refine ContinuousOn.add (ContinuousOn.const_mul ?_ _) continuousOn_const
          refine ContinuousOn.rpow_const (ContinuousOn.const_mul (continuousOn_id.add continuousOn_const) _) ?_
          intro x hx; left; exact mul_ne_zero (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm.1).ne'
            (show 0 < x + d by linarith only [hx.1, hX0, hd]).ne'
        have hcont_c20 : ContinuousOn (fun x => Real.cos (2 * θfn n m x)) (Set.Icc X (2 * X)) := by
          simpa using hcont_c2 0 le_rfl
        have hcont_θ0 : ContinuousOn (fun x => θfn n m x) (Set.Icc X (2 * X)) := by
          simpa using hcont_θ 0 le_rfl
        refine ContinuousOn.mul
          (ContinuousOn.rpow_const continuousOn_id fun x hx =>
            Or.inl (show 0 < x by linarith only [hx.1, hX0]).ne') ?_
        exact ((((hcont_c2 ΔX hΔ_pos.le).const_mul _).add
          (hcont_c20.const_mul _)).sub
          (Real.continuous_cos.comp_continuousOn ((hcont_θ ΔX hΔ_pos.le).sub hcont_θ0))).sub
          (Real.continuous_cos.comp_continuousOn ((hcont_θ ΔX hΔ_pos.le).add hcont_θ0))
      dsimp [diagOscFn, ImkFn]
      rw [← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hcos := cos_sub_cos_sq (θfn n m (x + ΔX)) (θfn n m x)
      have hsq : (Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) *
          (Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) =
          (Real.cos (θfn n m (x + ΔX)) - Real.cos (θfn n m x)) ^ 2 := (sq _).symm
      rw [hsq, hcos]; ring
    rw [hc_eq, hI_eq, integral_rpow_dyadic hn hX0]
    ring
  rw [hPmain_expand, split_double_sum_symm M (fun m k => coeffFn n a m k * ImkFn n X ΔX m k) h_symm]
  rw [Finset.sum_congr rfl h_diag_eq, Finset.sum_add_distrib, ← Finset.sum_mul]

lemma diag_osc_sum_bound_at_X (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ)
    (hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))))
    (M : ℕ) {X ΔX : ℝ} (hX : 2 ≤ X) (hΔ_pos : 0 < ΔX) (hΔh : ΔX ≤ X / 2) :
    let C₀ := ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
    |∑ m ∈ Finset.Icc 1 M, (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * diagOscFn n X ΔX m| ≤
      C₀ * (24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) +
        12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2))) := by
  intro C₀
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity
  calc
    |∑ m ∈ Finset.Icc 1 M, (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * diagOscFn n X ΔX m|
      ≤ ∑ m ∈ Finset.Icc 1 M, |(‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * diagOscFn n X ΔX m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) *
        (24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) +
          12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2))) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hdb := diag_oscillatory_bound n hn m hm.1 hX hΔ_pos hΔh
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / (n : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hm.1) (by positivity)
      have h1 : 24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
          (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) * (m : ℝ) ^ (1 / (n : ℝ))) ≤
          24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_right (by positivity) hm1)
      have h2 : 12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
          (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2) * (m : ℝ) ^ (1 / (n : ℝ))) ≤
          12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_right (by positivity) hm1)
      exact hdb.trans (add_le_add h1 h2)
    _ = (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * _ := by
      rw [← Finset.sum_mul]
    _ ≤ C₀ * _ := mul_le_mul_of_nonneg_right (sum_Icc_sq_div_le_tsum n a hsum M) (by positivity)

lemma offdiag_osc_sum_bound_at_X (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ)
    (hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))))
    (M : ℕ) {X ΔX : ℝ} (hX : 2 ≤ X) (hΔ_pos : 0 < ΔX) (hΔh : ΔX ≤ X / 2)
    (hsep : 2 * (ΔX / X) ≤ 1 / (2 * (n : ℝ) * (M : ℝ))) :
    let C₀ := ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
    |2 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, coeffFn n a m k * ImkFn n X ΔX m k| ≤
      2 * (C₀ * (M : ℝ)) * (32 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
        (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
          (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))))) := by
  intro C₀
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity
  set β : ℝ := (1 : ℝ) / 2 + 1 / (2 * (n : ℝ))
  set W : ℝ := 32 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
    (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
      (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))))
  have hW_pos : 0 ≤ W := by positivity
  have h_pair_bd : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M,
      |coeffFn n a m k * ImkFn n X ΔX m k| ≤ (C₀ * (M : ℝ)) * W := by
    calc
      ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, |coeffFn n a m k * ImkFn n X ΔX m k|
        ≤ ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M,
            (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β) * W := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hm hk
          rw [abs_mul]
          have hc : |coeffFn n a m k| ≤ (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β) := by
            change |(a m * star (a k)).re / ((m : ℝ) ^ β * (k : ℝ) ^ β)| ≤ _
            rw [abs_div, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (by positivity) _))]
            have hre_bd : |(a m * star (a k)).re| ≤ ‖a m‖ * ‖a k‖ := by
              calc
                |(a m * star (a k)).re| ≤ ‖a m * star (a k)‖ := Complex.abs_re_le_norm _
                _ = ‖a m‖ * ‖a k‖ := by rw [norm_mul, norm_star]
            calc
              |(a m * star (a k)).re| / ((m : ℝ) ^ β * (k : ℝ) ^ β)
                ≤ (‖a m‖ * ‖a k‖) / ((m : ℝ) ^ β * (k : ℝ) ^ β) :=
                  div_le_div_of_nonneg_right hre_bd (by positivity)
              _ = (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β) := by ring
          have hI : |ImkFn n X ΔX m k| ≤ W := by
            have hswap : ImkFn n X ΔX m k = ImkFn n X ΔX k m := by
              dsimp [ImkFn]; refine intervalIntegral.integral_congr fun x _ => by ring
            rw [hswap]
            exact offdiag_oscillatory_bound n hn hm.1 (by omega) hk.2 hX hΔ_pos hΔh hsep
          exact mul_le_mul hc hI (abs_nonneg _) (by positivity)
      _ = (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β)) * W := by
          have h1 : ∀ m, ∑ k ∈ Finset.Icc (m + 1) M, (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β) * W =
              (∑ k ∈ Finset.Icc (m + 1) M, (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β)) * W :=
            fun m => (Finset.sum_mul _ _ _).symm
          rw [Finset.sum_congr rfl fun m _ => h1 m, ← Finset.sum_mul]
      _ ≤ (∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, (‖a m‖ / (m : ℝ) ^ β) * (‖a k‖ / (k : ℝ) ^ β)) * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW_pos
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk ⊢; exact ⟨by omega, hk.2⟩
          · intro k _ _; positivity
      _ = (∑ m ∈ Finset.Icc 1 M, ‖a m‖ / (m : ℝ) ^ β) ^ 2 * W := by
          congr 1
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      _ ≤ (C₀ * (M : ℝ)) * W := by
          refine mul_le_mul_of_nonneg_right ?_ hW_pos
          have hcs := sum_Icc_norm_div_le n a hsum M
          calc
            (∑ m ∈ Finset.Icc 1 M, ‖a m‖ / (m : ℝ) ^ β) ^ 2
              ≤ (Real.sqrt (C₀ * (M : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hcs 2
            _ = C₀ * (M : ℝ) := Real.sq_sqrt (by positivity)
  calc
    |2 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, coeffFn n a m k * ImkFn n X ΔX m k|
      = 2 * |∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, coeffFn n a m k * ImkFn n X ΔX m k| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 M, |∑ k ∈ Finset.Icc (m + 1) M, coeffFn n a m k * ImkFn n X ΔX m k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, |coeffFn n a m k * ImkFn n X ΔX m k| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * (C₀ * (M : ℝ) * W) := mul_le_mul_of_nonneg_left h_pair_bd (by norm_num)
    _ = 2 * (C₀ * (M : ℝ)) * W := by ring

lemma rem_alg_identity {I₁ I₂ S₁ D₁ O₁ π2 n X Xp d2 : ℝ}
    (hπ2 : π2 ≠ 0) (hn : n ≠ 0) (hX : X ≠ 0) (hXp : Xp ≠ 0) (hd2 : 2 * n - 1 ≠ 0)
    (hI : I₂ = (1 / (π2 * n)) * (S₁ * (X * Xp * (n * (d2 - 1) / (2 * n - 1))) + D₁ + O₁)) :
    ((1 / X) * I₁) / Xp - (1 / π2) * ((d2 - 1) / (2 * n - 1)) * S₁ =
      ((I₁ - I₂) + (1 / (π2 * n)) * (D₁ + O₁)) / (X * Xp) := by
  rw [hI]
  field_simp
  ring

lemma rem_bound_at_X (n : ℕ) (hn : 3 ≤ n) (a : ℕ → ℂ)
    (hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))))
    {ε θ X ΔX : ℝ} (hθ : 0 < θ) (hθε : θ < ε)
    (hX : 2 ≤ X)
    (hΔ_lo : X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) ≤ ΔX)
    (hΔ_hi : ΔX ≤ X ^ ((1 : ℝ) - ε))
    (hΔh : ΔX ≤ X / 2)
    (hΔ1 : 1 ≤ ΔX)
    (hM1 : 1 ≤ Nat.floor (X ^ θ))
    (hsep : 2 * (X ^ (-ε)) ≤ 1 / (2 * (n : ℝ) * (X ^ θ))) :
    let C₀ := ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
    let K_const := (1 / Real.pi ^ 2) * (((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1))
    |((1 / X) * ∫ x in X..(2 * X),
        ‖voronoiMain n a (Nat.floor (X ^ θ)) (x + ΔX) -
          voronoiMain n a (Nat.floor (X ^ θ)) x‖ ^ 2) /
      X ^ ((1 : ℝ) - 1 / (n : ℝ)) -
      K_const * ∑ m ∈ Finset.Icc 1 (Nat.floor (X ^ θ)),
        ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))| ≤
      1000 * (C₀ + 1) * (n : ℝ) ^ 2 * (X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
        X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) := by
  intro C₀ K_const
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity
  have hX0 : 0 < X := by linarith
  have hΔ_pos : 0 < ΔX := by linarith
  set M := Nat.floor (X ^ θ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le : (M : ℝ) ≤ X ^ θ := Nat.floor_le (by positivity)
  have hsep' : 2 * (ΔX / X) ≤ 1 / (2 * (n : ℝ) * (M : ℝ)) := by
    have h1 : 2 * (ΔX / X) ≤ 2 * X ^ (-ε) := by
      have : ΔX / X ≤ X ^ (-ε) := by
        rw [div_le_iff₀ hX0]
        calc
          ΔX ≤ X ^ ((1 : ℝ) - ε) := hΔ_hi
          _ = X ^ (-ε) * X := by rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]; ring
      linarith only [this]
    have h2 : 1 / (2 * (n : ℝ) * (X ^ θ)) ≤ 1 / (2 * (n : ℝ) * (M : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hM_le (by positivity))
    exact h1.trans (hsep.trans h2)
  have h_err_int := err_int_bound_at_X n hn a hsum (θ := θ) hX hΔ_pos hΔh
  have hPmain_expand := pmain_integral_split_at_X n hn a M hX0 hΔ_pos
  have h_diag_osc_bd := diag_osc_sum_bound_at_X n hn a hsum M hX hΔ_pos hΔh
  have h_offdiag_bd := offdiag_osc_sum_bound_at_X n hn a hsum M hX hΔ_pos hΔh hsep'
  set I₁ := ∫ x in X..(2 * X), ‖voronoiMain n a M (x + ΔX) - voronoiMain n a M x‖ ^ 2
  set I₂ := ∫ x in X..(2 * X), ‖PmainFn n a M ΔX x‖ ^ 2
  set S₁ := ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
  set D₁ := ∑ m ∈ Finset.Icc 1 M, (‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) * diagOscFn n X ΔX m
  set O₁ := 2 * ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc (m + 1) M, coeffFn n a m k * ImkFn n X ΔX m k
  have hR_eq : ((1 / X) * I₁) / X ^ ((1 : ℝ) - 1 / (n : ℝ)) - K_const * S₁ =
      ((I₁ - I₂) + (1 / (Real.pi ^ 2 * (n : ℝ))) * (D₁ + O₁)) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) := by
    refine rem_alg_identity (pow_ne_zero 2 Real.pi_ne_zero) hn_pos.ne' hX0.ne'
      (Real.rpow_pos_of_pos hX0 _).ne' (by linarith only [hn3]) hPmain_expand
  have hX_denom_pos : 0 < X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) := by positivity
  have h_2pow_le : (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) ≤ 2 * X ^ ((1 : ℝ) - 1 / (n : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (2 : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity])
    simpa using this
  have h_3pow_ge1 : (1 / 3 : ℝ) * X ^ (1 / (n : ℝ) - 1) ≤ (3 * X) ^ (1 / (n : ℝ) - 1) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : (3 : ℝ) ^ (-(1 : ℝ)) ≤ (3 : ℝ) ^ (1 / (n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity])
    rw [Real.rpow_neg (by norm_num), Real.rpow_one] at h3
    simpa only [one_div] using h3
  have h_3pow_ge2 : (1 / 9 : ℝ) * X ^ (1 / (n : ℝ) - 2) ≤ (3 * X) ^ (1 / (n : ℝ) - 2) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (3 : ℝ) ^ (-(2 : ℝ)) ≤ (3 : ℝ) ^ (1 / (n : ℝ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show 0 ≤ 1 / (n : ℝ) by positivity])
    simpa [show (3 : ℝ) ^ (-(2 : ℝ)) = 1 / 9 by norm_num] using this
  have hp1 : |I₁ - I₂| / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) ≤ 8 * C₀ * X ^ (θ - ε) := by
    have h_err_int' : |I₁ - I₂| ≤ X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) * (8 * C₀ * ((M : ℝ) * (ΔX / X))) := by
      exact h_err_int
    rw [div_le_iff₀ hX_denom_pos]
    calc
      |I₁ - I₂| ≤ X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) * (8 * C₀ * ((M : ℝ) * (ΔX / X))) := h_err_int'
      _ = (8 * C₀ * ((M : ℝ) * (ΔX / X))) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) := mul_comm _ _
      _ ≤ (8 * C₀ * X ^ (θ - ε)) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ hX_denom_pos.le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_div_assoc, div_le_iff₀ hX0]
        calc
          (M : ℝ) * ΔX ≤ X ^ θ * X ^ ((1 : ℝ) - ε) :=
            mul_le_mul hM_le hΔ_hi hΔ_pos.le (by positivity)
          _ = X ^ (θ - ε) * X := by
            have h1 : X ^ ((1 : ℝ) - ε) = X ^ (-ε) * X := by
              rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one, mul_comm]
            have h2 : X ^ θ * X ^ (-ε) = X ^ (θ - ε) := by
              rw [← Real.rpow_add hX0, ← sub_eq_add_neg]
            rw [h1, ← mul_assoc, h2]
  have h_ratio1 : (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
      (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) ≤
      2 * X ^ (-(1 / (n : ℝ))) := by
    have h1 : X ^ (1 / (n : ℝ) - 1) * X = X ^ (1 / (n : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX0]; congr 1; ring
    have hne1 : X ^ ((1 : ℝ) - 1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX0 _).ne'
    have heq : (2 * X ^ ((1 : ℝ) - 1 / (n : ℝ))) / (3 * ((1 / 3 : ℝ) * X ^ (1 / (n : ℝ) - 1))) /
        (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) = 2 * X ^ (-(1 / (n : ℝ))) := by
      rw [show 3 * ((1 / 3 : ℝ) * X ^ (1 / (n : ℝ) - 1)) = X ^ (1 / (n : ℝ) - 1) by ring]
      rw [div_div, ← mul_assoc, h1, mul_div_mul_right _ _ hne1, Real.rpow_neg hX0.le, div_eq_mul_inv]
    calc
      (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))
        ≤ (2 * X ^ ((1 : ℝ) - 1 / (n : ℝ))) / (3 * ((1 / 3 : ℝ) * X ^ (1 / (n : ℝ) - 1))) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) := by
          refine div_le_div_of_nonneg_right ?_ hX_denom_pos.le
          exact div_le_div₀ (by positivity) h_2pow_le (by positivity)
            (mul_le_mul Real.pi_gt_three.le h_3pow_ge1 (by positivity) (by positivity))
      _ = 2 * X ^ (-(1 / (n : ℝ))) := heq
  have h_ratio2 : (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
      (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2)) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) ≤
      6 * X ^ (-ε) := by
    have h1 : X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * X ^ (1 / (n : ℝ) - 2) * X = X ^ ε := by
      conv_lhs => arg 2; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      congr 1; ring
    have heq : (2 * X ^ ((1 : ℝ) - 1 / (n : ℝ))) /
        (3 * X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * ((1 / 9 : ℝ) * X ^ (1 / (n : ℝ) - 2))) /
        (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) = 6 * X ^ (-ε) := by
      rw [show 3 * X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * ((1 / 9 : ℝ) * X ^ (1 / (n : ℝ) - 2)) =
        (1 / 3 : ℝ) * (X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * X ^ (1 / (n : ℝ) - 2)) by ring]
      rw [div_div, show (1 / 3 : ℝ) * (X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * X ^ (1 / (n : ℝ) - 2)) *
        (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) =
        (1 / 3 : ℝ) * ((X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * X ^ (1 / (n : ℝ) - 2) * X) *
          X ^ ((1 : ℝ) - 1 / (n : ℝ))) by ring]
      rw [h1, show (2 : ℝ) * X ^ ((1 : ℝ) - 1 / (n : ℝ)) = 6 * ((1 / 3 : ℝ) * X ^ ((1 : ℝ) - 1 / (n : ℝ))) by ring]
      rw [show (1 / 3 : ℝ) * (X ^ ε * X ^ ((1 : ℝ) - 1 / (n : ℝ))) =
        X ^ ε * ((1 / 3 : ℝ) * X ^ ((1 : ℝ) - 1 / (n : ℝ))) by ring]
      rw [mul_div_mul_right _ _ (by positivity)]
      rw [Real.rpow_neg hX0.le, div_eq_mul_inv]
    calc
      (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2)) /
          (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))
        ≤ (2 * X ^ ((1 : ℝ) - 1 / (n : ℝ))) /
            (3 * X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) * ((1 / 9 : ℝ) * X ^ (1 / (n : ℝ) - 2))) /
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) := by
          refine div_le_div_of_nonneg_right ?_ hX_denom_pos.le
          exact div_le_div₀ (by positivity) h_2pow_le (by positivity)
            (mul_le_mul (mul_le_mul Real.pi_gt_three.le hΔ_lo (by positivity) (by positivity))
              h_3pow_ge2 (by positivity) (by positivity))
      _ = 6 * X ^ (-ε) := heq
  have h_ratio3 : (M : ℝ) * ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
      (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
        (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))))) /
      (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) ≤
      2 * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
    have h_eq : (M : ℝ) * ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
        (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
          (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))))) /
        (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) =
        ((n : ℝ) * (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))) *
          ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) /
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) := by
      have hne_pi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hne_3X : (3 * X) ^ (1 / (n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith only [hX0]) _).ne'
      have hne_n : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hne_M : (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      have hne_X : X * X ^ ((1 : ℝ) - 1 / (n : ℝ)) ≠ 0 := hX_denom_pos.ne'
      field_simp
    rw [h_eq]
    have hM_pow : (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)) ≤ X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ))) := by
      have h1 : (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)) = (M : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      rw [h1]
      calc
        (M : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) ≤ (X ^ θ) ^ ((2 : ℝ) - 1 / (n : ℝ)) :=
          Real.rpow_le_rpow hM_pos.le hM_le (by
            have h13 : 1 / (n : ℝ) ≤ 1 / 3 := by gcongr
            linarith only [h13])
        _ = X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ))) := (Real.rpow_mul hX0.le _ _).symm
    calc
      ((n : ℝ) * (M : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))) *
          ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) /
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))))
        ≤ ((n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)))) * (2 * X ^ (-(1 / (n : ℝ)))) := by
          refine mul_le_mul ?_ h_ratio1 (by positivity) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hM_pow hn_pos.le
      _ = 2 * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
          have hrpow : X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ))) * X ^ (-(1 / (n : ℝ))) =
              X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
            rw [← Real.rpow_add hX0]; rfl
          rw [← hrpow]; ring
  have h_pi2n : 1 ≤ Real.pi ^ 2 * (n : ℝ) := by
    have hpi := Real.pi_gt_three
    nlinarith only [hpi, hn3]
  have h_final_diag : |D₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) ≤
      C₀ * (48 * X ^ (-(1 / (n : ℝ))) + 72 * X ^ (-ε)) := by
    calc
      |D₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))))
        ≤ (C₀ * (24 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) +
            12 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2)))) /
            (1 * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) := by
          exact div_le_div₀ (by positivity) h_diag_osc_bd (by positivity)
            (mul_le_mul_of_nonneg_right h_pi2n hX_denom_pos.le)
      _ = C₀ * (24 * ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1)) /
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) +
            12 * ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) / (Real.pi * ΔX * (3 * X) ^ (1 / (n : ℝ) - 2)) /
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))))) := by ring
      _ ≤ C₀ * (24 * (2 * X ^ (-(1 / (n : ℝ)))) + 12 * (6 * X ^ (-ε))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h_ratio1 (by norm_num))
            (mul_le_mul_of_nonneg_left h_ratio2 (by norm_num))) hC₀
      _ = C₀ * (48 * X ^ (-(1 / (n : ℝ))) + 72 * X ^ (-ε)) := by ring
  have h_final_off : |O₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) ≤
      128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
    calc
      |O₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))))
        ≤ (2 * (C₀ * (M : ℝ)) * (32 * (2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
            (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
              (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ))))))) /
            (1 * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) := by
          exact div_le_div₀ (by positivity) h_offdiag_bd (by positivity)
            (mul_le_mul_of_nonneg_right h_pi2n hX_denom_pos.le)
      _ = 64 * C₀ * ((M : ℝ) * ((2 * X) ^ ((1 : ℝ) - 1 / (n : ℝ)) /
            (Real.pi * (3 * X) ^ (1 / (n : ℝ) - 1) *
              (1 / ((n : ℝ) * (M : ℝ) ^ ((1 : ℝ) - 1 / (n : ℝ)))))) /
            (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) := by ring
      _ ≤ 64 * C₀ * (2 * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h_ratio3 (by positivity)
      _ = 128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by ring
  rw [hR_eq]
  calc
    |((I₁ - I₂) + (1 / (Real.pi ^ 2 * (n : ℝ))) * (D₁ + O₁)) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))|
      ≤ |I₁ - I₂| / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) +
        |D₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) +
        |O₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) := by
        rw [abs_div, abs_of_pos hX_denom_pos]
        refine (div_le_div_of_nonneg_right (abs_add_le _ _) hX_denom_pos.le).trans ?_
        rw [add_div, add_assoc]
        refine add_le_add le_rfl ?_
        rw [abs_mul, abs_of_pos (by positivity)]
        calc
          1 / (Real.pi ^ 2 * (n : ℝ)) * |D₁ + O₁| / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))
            ≤ 1 / (Real.pi ^ 2 * (n : ℝ)) * (|D₁| + |O₁|) / (X * X ^ ((1 : ℝ) - 1 / (n : ℝ))) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) hX_denom_pos.le
          _ = |D₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) +
              |O₁| / (Real.pi ^ 2 * (n : ℝ) * (X * X ^ ((1 : ℝ) - 1 / (n : ℝ)))) := by ring
    _ ≤ 8 * C₀ * X ^ (θ - ε) + C₀ * (48 * X ^ (-(1 / (n : ℝ))) + 72 * X ^ (-ε)) +
        128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) :=
        add_le_add (add_le_add hp1 h_final_diag) h_final_off
    _ ≤ 1000 * (C₀ + 1) * (n : ℝ) ^ 2 * (X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
        X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) := by
        have hnn1 : 0 ≤ C₀ * X ^ (θ - ε) := by positivity
        have hnn2 : 0 ≤ C₀ * X ^ (-ε) := by positivity
        have hnn3 : 0 ≤ C₀ * X ^ (-(1 / (n : ℝ))) := by positivity
        have hnn4 : 0 ≤ C₀ * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by positivity
        have hnn6 : 0 ≤ X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
            X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by positivity
        have hn1 : 1 ≤ (n : ℝ) := by linarith only [hn3]
        have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        have h1_sq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
        have hcn : C₀ * (n : ℝ) ≤ (C₀ + 1) * (n : ℝ) ^ 2 := by nlinarith only [hC₀, hn_sq, h1_sq]
        have h8 : 8 * C₀ * X ^ (θ - ε) ≤ 250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ - ε) := by
          nlinarith only [hnn1, h1_sq, hC₀, show 0 ≤ X ^ (θ - ε) by positivity]
        have h48 : 48 * C₀ * X ^ (-(1 / (n : ℝ))) ≤ 250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (-(1 / (n : ℝ))) := by
          nlinarith only [hnn3, h1_sq, hC₀, show 0 ≤ X ^ (-(1 / (n : ℝ))) by positivity]
        have h72 : 72 * C₀ * X ^ (-ε) ≤ 250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (-ε) := by
          nlinarith only [hnn2, h1_sq, hC₀, show 0 ≤ X ^ (-ε) by positivity]
        have h128 : 128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) ≤
            250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
          have hxp : 0 ≤ X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by positivity
          calc
            128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))
              = 128 * (C₀ * (n : ℝ)) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by ring
            _ ≤ 128 * ((C₀ + 1) * (n : ℝ) ^ 2) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (by norm_num)) hxp
            _ ≤ 250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
              rw [show 128 * ((C₀ + 1) * (n : ℝ) ^ 2) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) =
                128 * ((C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) by ring]
              rw [show 250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) =
                250 * ((C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) by ring]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        calc
          8 * C₀ * X ^ (θ - ε) + C₀ * (48 * X ^ (-(1 / (n : ℝ))) + 72 * X ^ (-ε)) +
              128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))
            = 8 * C₀ * X ^ (θ - ε) + 48 * C₀ * X ^ (-(1 / (n : ℝ))) + 72 * C₀ * X ^ (-ε) +
              128 * C₀ * (n : ℝ) * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by ring
          _ ≤ 250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ - ε) +
              250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (-(1 / (n : ℝ))) +
              250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (-ε) +
              250 * (C₀ + 1) * (n : ℝ) ^ 2 * X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
              linarith only [h8, h48, h72, h128]
          _ = 250 * (C₀ + 1) * (n : ℝ) ^ 2 * (X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
              X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) := by ring
          _ ≤ 1000 * (C₀ + 1) * (n : ℝ) ^ 2 * (X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
              X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ hnn6
              nlinarith only [hC₀, h1_sq]

end OMA.P_arxiv_1804_09702

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09702.main := by
  intro n hn a ⟨C, hC, ha⟩
  have hsum : Summable (fun m : ℕ => ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) :=
    OMA.P_arxiv_1804_09702.summable_rankin_selberg n hn a C hC ha
  refine ⟨hsum, ?_⟩
  intro ε θ hθ hθε hε Δ hΔ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set C₀ := ∑' m : ℕ, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => by positivity
  have hX_ge2 : ∀ᶠ X : ℝ in atTop, 2 ≤ X := eventually_ge_atTop 2
  have hΔ_half : ∀ᶠ X : ℝ in atTop, X ^ ((1 : ℝ) - ε) ≤ X / 2 := by
    have hneg : Tendsto (fun X : ℝ => X ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (hθ.trans hθε)
    have hev : ∀ᶠ X : ℝ in atTop, X ^ (-ε) < 1 / 2 := hneg.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hev, eventually_gt_atTop 0] with X hX1 hX0
    have hpow : X ^ ((1 : ℝ) - ε) = X * X ^ (-ε) := by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    rw [hpow]; nlinarith only [hX0, hX1]
  have hΔ_ge1 : ∀ᶠ X : ℝ in atTop, 1 ≤ X ^ ((1 : ℝ) - 1 / (n : ℝ) + ε) := by
    have hexp : 0 < (1 : ℝ) - 1 / (n : ℝ) + ε := by
      have : 1 / (n : ℝ) ≤ 1 / 3 := by gcongr
      linarith
    exact (tendsto_rpow_atTop hexp).eventually (eventually_ge_atTop 1)
  have hM_ge1 : ∀ᶠ X : ℝ in atTop, 1 ≤ Nat.floor (X ^ θ) := by
    have hev := (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop 1)
    filter_upwards [hev] with X hX
    exact Nat.le_floor (by simpa using hX)
  have h_sep_ev : ∀ᶠ X : ℝ in atTop, 2 * (X ^ (-ε)) ≤ 1 / (2 * (n : ℝ) * (X ^ θ)) := by
    have hneg : Tendsto (fun X : ℝ => X ^ (θ - ε)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hθε)
    have hev : ∀ᶠ X : ℝ in atTop, X ^ (θ - ε) < 1 / (4 * (n : ℝ)) :=
      hneg.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev, eventually_gt_atTop 0] with X hX1 hX0
    have hmul : 2 * X ^ (-ε) * (2 * (n : ℝ) * X ^ θ) = 4 * (n : ℝ) * X ^ (θ - ε) := by
      have : X ^ (-ε) * X ^ θ = X ^ (θ - ε) := by
        rw [← Real.rpow_add hX0]; congr 1; ring
      rw [← this]; ring
    rw [le_div_iff₀ (by positivity), hmul]
    have : 4 * (n : ℝ) * X ^ (θ - ε) < 4 * (n : ℝ) * (1 / (4 * (n : ℝ))) :=
      mul_lt_mul_of_pos_left hX1 (by positivity)
    have h4n : 4 * (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 := by field_simp
    linarith
  set K_const : ℝ := (1 / Real.pi ^ 2) * (((2 : ℝ) ^ ((2 : ℝ) - 1 / (n : ℝ)) - 1) / (2 * (n : ℝ) - 1))
  have h_main_tendsto : Tendsto (fun X : ℝ => K_const *
      ∑ m ∈ Finset.Icc 1 (Nat.floor (X ^ θ)),
        ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))))
      atTop (𝓝 (meanSquareConst n a)) := by
    have hfloor_atTop : Tendsto (fun X : ℝ => Nat.floor (X ^ θ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨c, hc⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hθ) (b : ℝ)
      exact ⟨c, fun x hx => Nat.le_floor (hc x hx)⟩
    have hsum_lim : Tendsto (fun M : ℕ =>
        ∑ m ∈ Finset.range M, ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ))))
        atTop (𝓝 C₀) := hsum.hasSum.tendsto_sum_nat
    have h_eq_sum : (fun X : ℝ => K_const * ∑ m ∈ Finset.Icc 1 (Nat.floor (X ^ θ)),
        ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) =
        (fun X : ℝ => K_const * ∑ m ∈ Finset.range (Nat.floor (X ^ θ)),
          ‖a (m + 1)‖ ^ 2 / ((m + 1 : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) := by
      ext X
      rw [OMA.P_arxiv_1804_09702.sum_Icc_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
    rw [h_eq_sum]
    simpa [meanSquareConst, K_const, C₀] using (hsum_lim.comp hfloor_atTop).const_mul K_const
  have h_err1 : Tendsto (fun X : ℝ => X ^ (θ - ε)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hθε)
  have h_err2 : Tendsto (fun X : ℝ => X ^ (-ε)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (hθ.trans hθε)
  have h_err3 : Tendsto (fun X : ℝ => X ^ (-(1 / (n : ℝ)))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity)
  have h_err4 : Tendsto (fun X : ℝ => X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) atTop (𝓝 0) := by
    have hexp_neg : 0 < -(θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)) := by
      have h1 : θ * ((2 : ℝ) - 1 / (n : ℝ)) < (1 / (2 * (n : ℝ))) * ((2 : ℝ) - 1 / (n : ℝ)) :=
        mul_lt_mul_of_pos_right (hθε.trans hε) (by
          have : 1 / (n : ℝ) ≤ 1 / 3 := by gcongr
          linarith)
      have h2 : (1 / (2 * (n : ℝ))) * ((2 : ℝ) - 1 / (n : ℝ)) = 1 / (n : ℝ) - 1 / (2 * (n : ℝ) ^ 2) := by
        field_simp
      have h3 : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
      linarith
    simpa [neg_sub] using tendsto_rpow_neg_atTop hexp_neg
  let R : ℝ → ℝ := fun X =>
    ((1 / X) * ∫ x in X..(2 * X),
      ‖voronoiMain n a (Nat.floor (X ^ θ)) (x + Δ X) -
        voronoiMain n a (Nat.floor (X ^ θ)) x‖ ^ 2) /
    X ^ ((1 : ℝ) - 1 / (n : ℝ)) -
    K_const * ∑ m ∈ Finset.Icc 1 (Nat.floor (X ^ θ)),
      ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))
  have hR_ev : ∀ᶠ X : ℝ in atTop,
      |R X| ≤ 1000 * (C₀ + 1) * (n : ℝ) ^ 2 * (X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
        X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ))) := by
    filter_upwards [hX_ge2, hΔ, hΔ_half, hΔ_ge1, hM_ge1, h_sep_ev] with X hX hΔ_bds hΔh hΔ1 hM1 hsep
    have hΔh' : Δ X ≤ X / 2 := hΔ_bds.2.trans hΔh
    have hΔ1' : 1 ≤ Δ X := hΔ1.trans hΔ_bds.1
    exact OMA.P_arxiv_1804_09702.rem_bound_at_X n hn a hsum hθ hθε hX hΔ_bds.1 hΔ_bds.2 hΔh' hΔ1' hM1 hsep
  have hR_tendsto : Tendsto R atTop (𝓝 0) := by
    have hsum_err : Tendsto (fun X : ℝ => 1000 * (C₀ + 1) * (n : ℝ) ^ 2 *
        (X ^ (θ - ε) + X ^ (-ε) + X ^ (-(1 / (n : ℝ))) +
          X ^ (θ * ((2 : ℝ) - 1 / (n : ℝ)) - 1 / (n : ℝ)))) atTop (𝓝 0) := by
      simpa using (((h_err1.add h_err2).add h_err3).add h_err4).const_mul (1000 * (C₀ + 1) * (n : ℝ) ^ 2)
    refine squeeze_zero_norm' ?_ hsum_err
    filter_upwards [hR_ev] with X hX
    simpa [Real.norm_eq_abs] using hX
  have h_all : (fun X : ℝ =>
      ((1 / X) * ∫ x in X..(2 * X),
        ‖voronoiMain n a (Nat.floor (X ^ θ)) (x + Δ X) -
          voronoiMain n a (Nat.floor (X ^ θ)) x‖ ^ 2) /
      X ^ ((1 : ℝ) - 1 / (n : ℝ))) =
      (fun X => (K_const * ∑ m ∈ Finset.Icc 1 (Nat.floor (X ^ θ)),
        ‖a m‖ ^ 2 / ((m : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))) + R X) := by
    ext X; dsimp [R]; ring
  rw [h_all]
  simpa using h_main_tendsto.add hR_tendsto
