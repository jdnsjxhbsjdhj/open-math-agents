import OMAReductions.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1

/-! A Chebyshev factorial estimate and discrete partial summation. -/

open Filter Real Finset ArithmeticFunction Chebyshev
open scoped Topology

noncomputable section

private def P (n : ℕ) := ∑ i ∈ Ioc 0 n, Λ i
private def L (n : ℕ) := Real.log n.factorial
private def F (n : ℕ) := L (30*n) - L (15*n) - L (10*n) - L (6*n) + L n

private lemma fac_sum (N n : ℕ) (hn : n ≤ N) :
    L n = ∑ i ∈ Ioc 0 N, ((n / i : ℕ) : ℝ) * Λ i := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have hd : (Ioc 0 N).filter (fun i => i ∣ n+1) = (n+1).divisors := by
      ext i
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hn⟩, h.1⟩⟩
    simp only [Nat.succ_div, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, ← ih (by omega),
      ← sum_filter, hd, vonMangoldt_sum]
    unfold L
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm, Nat.cast_add_one]

private lemma coeff (m : ℕ) :
    m + m/30 ≤ m/2 + m/3 + m/5 + 1 ∧ m/2 + m/3 + m/5 ≤ m + m/30 := by
  have h : m%30 + 30*(m/30) = m := Nat.mod_add_div _ _
  have aux : ∀ r : ℕ, r < 30 → r ≤ r/2+r/3+r/5+1 ∧ r/2+r/3+r/5 ≤ r := by
    intro r hr
    interval_cases r <;> decide
  specialize aux (m%30) (Nat.mod_lt _ (by decide))
  omega

private lemma sandwich (n : ℕ) : P (30*n) - P (5*n) ≤ F n ∧ F n ≤ P (30*n) := by
  have he : P (5*n) = ∑ i ∈ Ioc 0 (30*n), if i ≤ 5*n then Λ i else 0 := by
    rw [← sum_filter]
    unfold P
    congr 1
    ext i
    simp only [mem_filter, mem_Ioc]
    omega
  rw [he, sub_le_iff_le_add]
  unfold F P
  rw [fac_sum (30*n) _ le_rfl, fac_sum (30*n) (15*n) (by omega),
    fac_sum (30*n) (10*n) (by omega), fac_sum (30*n) (6*n) (by omega),
    fac_sum (30*n) n (by omega)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  have aux (i : ℕ) (hi : i ∈ Ioc 0 (30*n)) :
      let a := (((30*n/i : ℕ) : ℝ) - (↑(15*n/i : ℕ)) - (↑(10*n/i : ℕ)) -
        (↑(6*n/i : ℕ)) + (↑(n/i : ℕ)))
      0 ≤ a ∧ a ≤ 1 ∧ (5*n < i → 1 ≤ a) := by
    let m := 30*n/i
    have eq (d b : ℕ) (hd : 0 < d) (hb : d*b = 30) : m/d = b*n/i := by
      unfold m
      rw [Nat.div_div_eq_div_mul, mul_comm i, ← hb, mul_assoc, Nat.mul_div_mul_left _ _ hd]
    rw [← eq 2 15 (by decide) rfl, ← eq 3 10 (by decide) rfl,
      ← eq 5 6 (by decide) rfl, ← show m/30 = n/i by simpa using eq 30 1 (by decide) rfl]
    have h := coeff m
    have h₁ : (m : ℝ) + ↑(m/30 : ℕ) ≤ ↑(m/2 : ℕ) + ↑(m/3 : ℕ) + ↑(m/5 : ℕ) + 1 := by exact_mod_cast h.1
    have h₂ : (↑(m/2 : ℕ) : ℝ) + ↑(m/3 : ℕ) + ↑(m/5 : ℕ) ≤ m + ↑(m/30 : ℕ) := by exact_mod_cast h.2
    change 0 ≤ (m : ℝ) - _ - _ - _ + _ ∧ _
    constructor
    · linarith
    constructor
    · dsimp [m] at *
      linarith
    intro hi'
    obtain ⟨hp,hle⟩ := mem_Ioc.mp hi
    have hl : 1 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hu : m < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    change 1 ≤ (m : ℝ) - _ - _ - _ + _
    interval_cases m <;> norm_num
  constructor <;> apply sum_le_sum <;> intro i hi <;>
    rw [← sub_mul, ← sub_mul, ← sub_mul, ← add_mul]
  · split
    · exact le_add_of_nonneg_left (mul_nonneg (aux i hi).1 vonMangoldt_nonneg)
    · rw [add_zero]
      exact le_mul_of_one_le_left vonMangoldt_nonneg ((aux i hi).2.2 (by omega))
  · exact mul_le_of_le_one_left vonMangoldt_nonneg (aux i hi).2.1

private lemma scaled (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => L (a*n) / n - a * (Real.log n - 1))
      atTop (𝓝 ((a : ℝ) * Real.log a)) := by
  have ht : Tendsto (fun n : ℕ => a*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n ha) tendsto_id
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht).log
    (by positivity)).div_atTop hn
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hc := (tendsto_const_nhds (x := Real.log (2*a))).div_atTop hn
  have h := (hs.add (((hc.add hl).const_mul (1/2 : ℝ)))).add_const ((a : ℝ)*Real.log a)
  simp only [add_zero, mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp only [Function.comp_apply, id_eq, Stirling.log_stirlingSeq_formula, L, Nat.cast_mul]
  rw [← mul_assoc, Real.log_mul (by positivity : (2:ℝ)*a ≠ 0) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_mul (by positivity : (a:ℝ) ≠ 0) (by positivity)]
  field_simp
  ring

private lemma growth : ∀ᶠ n : ℕ in atTop, 27*(n:ℝ) ≤ F n ∧ F n ≤ 28*(n:ℝ) := by
  have h := ((((scaled 30 (by decide)).sub (scaled 15 (by decide))).sub
    (scaled 10 (by decide))).sub (scaled 6 (by decide))).add (scaled 1 (by decide))
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul, Real.log_one, add_zero] at h
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have e := h.eventually (Ioo_mem_nhds (a := 27) (b := 28)
    (by linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9])
    (by linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]))
  filter_upwards [e, eventually_gt_atTop 0] with n he hn
  have hp : (0:ℝ) < n := by positivity
  unfold F
  constructor
  · apply (le_div_iff₀ hp).mp
    rw [add_div, sub_div, sub_div, sub_div]
    linarith [he.1]
  · apply (div_le_iff₀ hp).mp
    rw [add_div, sub_div, sub_div, sub_div]
    linarith [he.2]

private lemma monoP : Monotone P := by
  intro a b hab
  unfold P
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hab)
    (fun _ _ _ => vonMangoldt_nonneg)

private lemma improve (a b : ℝ) (ha : 0 ≤ a) (hab : 28 + 5*a < 30*b)
    (h : ∀ᶠ n : ℕ in atTop, P n ≤ a*n) :
    ∀ᶠ n : ℕ in atTop, P n ≤ b*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 growth
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (30*(N+M)),
    ht.eventually (eventually_ge_atTop ((30*(28+5*a))/(30*b-(28+5*a))))] with n hn hn'
  let m := n/30+1
  have hm : N ≤ m := by unfold m; omega
  have hm' : M ≤ 5*m := by unfold m; omega
  have hnm : n ≤ 30*m := by unfold m; omega
  have hmn : 30*(m:ℝ) ≤ n+30 := by exact_mod_cast (show 30*m ≤ n+30 by unfold m; omega)
  have h₁ := hM _ hm'
  push_cast at h₁
  have h₂ := (div_le_iff₀ (by linarith : 0 < 30*b-(28+5*a))).mp hn'
  linarith [monoP hnm, (sandwich m).1, (hN m hm).2, mul_le_mul_of_nonneg_left hmn ha]

private lemma bounds : ∀ᶠ n : ℕ in atTop, 0.89*(n:ℝ) ≤ P n ∧ P n ≤ 1.16*n := by
  have h : ∀ᶠ n : ℕ in atTop, P n ≤ 7*n := by
    filter_upwards with n
    have e := psi_le_const_mul_self (x := n) (by positivity)
    simp only [psi, Nat.floor_natCast] at e
    exact e.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (by positivity))
  have hu := improve 1.3 1.16 (by norm_num) (by norm_num)
    (improve 2.11 1.3 (by norm_num) (by norm_num) (improve 7 2.11 (by norm_num) (by norm_num) h))
  obtain ⟨N,hN⟩ := eventually_atTop.1 growth
  filter_upwards [hu, eventually_ge_atTop (30*N+3000)] with n h₁ hn
  refine ⟨?_,h₁⟩
  have h₂ := (hN (n/30) (by omega)).1.trans ((sandwich _).2.trans
    (monoP (show 30*(n/30) ≤ n by omega)))
  have h₃ : (n:ℝ) ≤ 30*↑(n/30 : ℕ)+30 := by exact_mod_cast (show n ≤ 30*(n/30)+30 by omega)
  linarith [show (3000:ℝ) ≤ n by exact_mod_cast (show 3000 ≤ n by omega)]

private def V (n : ℕ) : ℝ := 2.32/n - P n/(n:ℝ)^2

private lemma step (n : ℕ) (hn : 0 < n) (hu : P n ≤ 1.16*n) :
    Λ (n+1) / (↑(n+1 : ℕ) : ℝ)^2 + V (n+1) ≤ V n := by
  have he : P (n+1) = Λ (n+1) + P n := by
    unfold P
    rw [← insert_Ioc_right_eq_Ioc_add_one (by omega : 0 ≤ n), sum_insert (by simp)]
  unfold V
  rw [he, Nat.cast_add_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*(n:ℝ)+1 by positivity)]

private lemma tail (m k : ℕ) (hm : 0 < m) (hk : m ≤ k) (hl : 0.89*m ≤ P m)
    (hu : ∀ n ≥ m, P n ≤ 1.16*n) :
    ∑ i ∈ Ioc m k, Λ i / (i:ℝ)^2 ≤ 1.43/m := by
  have h : ∑ i ∈ Ioc m k, Λ i / (i:ℝ)^2 + V k ≤ V m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [← insert_Ioc_right_eq_Ioc_add_one hk, sum_insert (by simp)]
      linarith [step k (hm.trans_le hk) (hu k hk)]
  have hv : 0 ≤ V k := by
    have hp := hm.trans_le hk
    unfold V
    field_simp
    linarith [hu k hk, show (0:ℝ) < k by positivity]
  have hv' : V m ≤ 1.43/m := by
    unfold V
    field_simp
    linarith
  linarith

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1095_erdos_1095_variants_log_equivalent_R1_H2_R1.H1
  dsimp only
  obtain ⟨N,hN⟩ := eventually_atTop.1 bounds
  have ht := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have he := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(N:ℝ)+2)),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.04)),
    eventually_gt_atTop 0] with k hk he' hk'
  change 2*(N:ℝ)+2 ≤ Real.log k at hk
  have hp : 0 < Real.log k := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hlog := (div_lt_iff₀ hp).mp
    (show Real.log (Real.log k) / Real.log k < 0.04 from he')
  let m := ⌈2 * ((k:ℝ) / Real.log k)⌉₊
  have hm : 2*((k:ℝ)/Real.log k) ≤ m := Nat.le_ceil _
  have hm₀ : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm₁ : 0.96 * Real.log k ≤ Real.log m := by
    have h := Real.log_le_log (by positivity : 0 < (k:ℝ)/Real.log k)
      (show (k:ℝ)/Real.log k ≤ m by linarith [div_pos (Nat.cast_pos.mpr hk') hp])
    rw [Real.log_div (by positivity) hp.ne'] at h
    linarith
  have hn : N ≤ m := by
    have : (N:ℝ) ≤ m := by linarith [Real.log_le_sub_one_of_pos hm₀, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast this
  have hmk : m ≤ k := by
    apply Nat.ceil_le.mpr
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]
  let S := (Ioc m k).filter Nat.Prime
  have htail := tail m k (by exact_mod_cast hm₀) hmk (hN _ hn).1
    (fun n h => (hN n (hn.trans h)).2)
  calc
    _ ≤ ∑ i ∈ S, ((k:ℝ)/(0.96*Real.log k)) * (Λ i / (i:ℝ)^2) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_filter.mp hi
      have hli := hm₁.trans (Real.log_le_log hm₀
        (Nat.cast_le.mpr (mem_Ioc.mp hi').1.le))
      rw [vonMangoldt_apply_prime hi'', ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hli (by positivity)
    _ ≤ ((k:ℝ)/(0.96*Real.log k)) * (1.43/m) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun i _ _ => div_nonneg vonMangoldt_nonneg (sq_nonneg _))) htail
    _ < 3/4 := by
      rw [← mul_div_assoc, div_le_iff₀ hp] at hm
      field_simp
      linarith [show (0:ℝ) < k by positivity]

end
