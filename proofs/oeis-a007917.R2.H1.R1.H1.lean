import OMAReductions.R_oeis_a007917_R2_H1_R1

open Finset
open OMA.S_oeis_a007917
open OMA.R_oeis_a007917_R2

private lemma sum_exp_le_two_mul_exp (n : ℕ) :
    (∑ k ∈ range (n + 1), Real.exp (k : ℝ)) ≤ 2 * Real.exp (n : ℝ) := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left he.le (Real.exp_pos (n : ℝ)).le
      linarith

private lemma totient_prefix_le (n : ℕ) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) ≤ 2 * Real.exp (n : ℝ) := by
  calc
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1))
        ≤ ∑ k ∈ Icc 2 n, Real.exp (k : ℝ) := by
          apply sum_le_sum
          intro k hk
          apply Real.exp_le_exp.mpr
          have hk2 := (mem_Icc.mp hk).1
          have hφ := Nat.totient_lt k (by omega)
          exact_mod_cast (show k.totient + 1 ≤ k by omega)
    _ ≤ ∑ k ∈ range (n + 1), Real.exp (k : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk
            exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
          · intro k _ _
            exact (Real.exp_pos (k : ℝ)).le
    _ ≤ 2 * Real.exp (n : ℝ) := sum_exp_le_two_mul_exp n

private lemma totient_mul_prime_add_le {r m : ℕ} (hr : r.Prime) (hm : 0 < m) :
    (r * m).totient + m ≤ r * m := by
  have h := Nat.totient_eq_mul_prod_factors (r * m)
  have hmem : r ∈ (r * m).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_right _ _, (Nat.mul_pos hr.pos hm).ne'⟩
  rw [← prod_erase_mul _ _ hmem] at h
  let b := ∏ q ∈ (r * m).primeFactors.erase r, (1 - (q : ℚ)⁻¹)
  have hb : b ≤ 1 := by
    apply prod_le_one
    · intro q hq
      have hpos := Nat.pos_of_mem_primeFactors (mem_of_mem_erase hq)
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hpos
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1)
    · intro q _
      exact sub_le_self _ (by positivity)
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr.one_lt.le
  have hfac : 0 ≤ (1 - (r : ℚ)⁻¹) := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1)
  have hc : ((r * m).totient : ℚ) ≤ (r : ℚ) * m - m := by
    calc
      _ = ((r : ℚ) * m * (1 - (r : ℚ)⁻¹)) * b := by
        rw [h]
        change (↑(r * m : ℕ) : ℚ) * (b * (1 - (r : ℚ)⁻¹)) = _
        push_cast
        ring
      _ ≤ (r : ℚ) * m * (1 - (r : ℚ)⁻¹) := by
        simpa using mul_le_mul_of_nonneg_left hb
          (mul_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) * m) hfac)
      _ = _ := by field_simp [hr0]
  have hout : ((r * m).totient : ℚ) + m ≤ (r : ℚ) * m := by linarith
  exact_mod_cast hout

private lemma totient_add_one_le_of_mul {k r m b : ℕ} (hr : r.Prime) (hm : 0 < m)
    (hk : k = r * m) (hb : k - m + 1 ≤ b) :
    k.totient + 1 ≤ b := by
  have h := totient_mul_prime_add_le hr hm
  rw [← hk] at h
  omega

private lemma totient_add_one_le_of_even {k b : ℕ} (hk : 2 ∣ k) (hpos : 0 < k)
    (hb : k / 2 + 1 ≤ b) :
    k.totient + 1 ≤ b := by
  obtain ⟨m, rfl⟩ := hk
  have hm : 0 < m := by omega
  have h := totient_mul_prime_add_le Nat.prime_two hm
  omega

private lemma sum_Icc_le_of_le {n m : ℕ} (hnm : n ≤ m) :
    (∑ k ∈ Icc 2 n, Real.exp ((k.totient : ℝ) + 1)) ≤
      ∑ k ∈ Icc 2 m, Real.exp ((k.totient : ℝ) + 1) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    have := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨this.1, this.2.trans hnm⟩
  · intro k _ _
    exact (Real.exp_pos _).le

private lemma sum_Icc_split {p m : ℕ} (hp : 2 ≤ p) (hpm : p ≤ m) :
    (∑ k ∈ Icc 2 m, Real.exp ((k.totient : ℝ) + 1)) =
      (∑ k ∈ Icc 2 p, Real.exp ((k.totient : ℝ) + 1)) +
      (∑ k ∈ Ioc p m, Real.exp ((k.totient : ℝ) + 1)) := by
  have hs : Icc 2 m = Icc 2 p ∪ Ioc p m := by
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 2 p) (Ioc p m) := by
    rw [disjoint_left]
    intro k hk₁ hk₂
    exact (mem_Ioc.mp hk₂).1.not_ge (mem_Icc.mp hk₁).2
  rw [hs, sum_union hd]

private lemma prefix_plus_five_exp_sub_two_lt (p : ℝ) :
    2 * Real.exp p + 5 * Real.exp (p - 2) < Real.exp (p + 1) := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7.2 : ℝ) < Real.exp 1 * Real.exp 1 := by
    have h := mul_lt_mul he he.le (by norm_num) (by linarith)
    linarith
  have hmul_e : (7.2 : ℝ) * 0.7 < (Real.exp 1 * Real.exp 1) * (Real.exp 1 - 2) :=
    mul_lt_mul he2 (by linarith) (by norm_num) (by linarith)
  have hkey : 2 * (Real.exp 1 * Real.exp 1) + 5 < Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    linarith
  have hp : Real.exp p = Real.exp (p - 2) * (Real.exp 1 * Real.exp 1) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  have hp1 : Real.exp (p + 1) = Real.exp (p - 2) * (Real.exp 1 * Real.exp 1 * Real.exp 1) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [hp, hp1]
  have hmul := mul_lt_mul_of_pos_left hkey (Real.exp_pos (p - 2))
  linarith

private lemma twelve_mul_exp_sub_ten_le (p : ℝ) :
    12 * Real.exp (p - 10) ≤ Real.exp (p - 2) := by
  have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h12 : (12 : ℝ) ≤ Real.exp 8 := by
    have hsplit8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    have h := mul_le_mul h5 h5 (by norm_num) (by linarith)
    linarith
  have hsplit : Real.exp (p - 2) = Real.exp 8 * Real.exp (p - 10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos (p - 10)).le

private lemma sum_upper_of_tail_five {p m : ℕ} (hp : 2 ≤ p) (hm : m = p + 5)
    (hφ : ∀ k ∈ Ioc p m, k.totient + 1 ≤ p - 2) :
    (∑ k ∈ Icc 2 m, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((p : ℝ) + 1) := by
  subst hm
  rw [sum_Icc_split (p := p) (m := p + 5) hp (by omega)]
  have ht : (∑ k ∈ Ioc p (p + 5), Real.exp ((k.totient : ℝ) + 1)) ≤
      5 * Real.exp ((p : ℝ) - 2) := by
    calc
      (∑ k ∈ Ioc p (p + 5), Real.exp ((k.totient : ℝ) + 1))
          ≤ ∑ _k ∈ Ioc p (p + 5), Real.exp ((p : ℝ) - 2) := by
            apply sum_le_sum
            intro k hk
            apply Real.exp_le_exp.mpr
            have hle : k.totient + 1 + 2 ≤ p := by
              have h := hφ k hk
              omega
            have hc : (k.totient : ℝ) + 1 + 2 ≤ (p : ℝ) := by exact_mod_cast hle
            linarith
      _ = 5 * Real.exp ((p : ℝ) - 2) := by
            rw [sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul]
            simp only [Nat.cast_ofNat]
  exact (add_le_add (totient_prefix_le p) ht).trans_lt (prefix_plus_five_exp_sub_two_lt (p : ℝ))

private lemma upper_4 :
    (∑ k ∈ Icc 2 4, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((3 : ℝ) + 1) := by
  have hset : Icc (2 : ℕ) 4 = {2, 3, 4} := by
    ext k
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [hset, sum_insert (by simp), sum_insert (by simp), sum_singleton]
  have hφ2 : (2 : ℕ).totient = 1 := Nat.totient_prime Nat.prime_two
  have hφ3 : (3 : ℕ).totient = 2 := Nat.totient_prime Nat.prime_three
  have hφ4 : (4 : ℕ).totient = 2 := by
    have h := Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)
    norm_num at h
    exact h
  rw [hφ2, hφ3, hφ4]
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
      show (3 : ℝ) + 1 = 4 by norm_num]
  set e : ℝ := Real.exp 1
  have he2 : Real.exp 2 = e ^ 2 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he3 : Real.exp 3 = e ^ 3 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he4 : Real.exp 4 = e ^ 4 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he2, he3, he4]
  have he : (2.7 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have hq : 2 * e + 1 < e ^ 2 := by
    have h := mul_lt_mul (show (1.7 : ℝ) < e - 1 by linarith)
      (show (1.7 : ℝ) ≤ e - 1 by linarith) (by norm_num) (by linarith)
    linarith [show (e - 1) * (e - 1) = e ^ 2 - 2 * e + 1 by ring]
  have hmul := mul_lt_mul_of_pos_left hq (pow_pos (Real.exp_pos 1) 2)
  linarith [show e ^ 2 * (2 * e + 1) = e ^ 2 + (e ^ 3 + e ^ 3) by ring,
            show e ^ 2 * e ^ 2 = e ^ 4 by ring]

private lemma upper_10 :
    (∑ k ∈ Icc 2 10, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((7 : ℝ) + 1) := by
  have hset : Icc (2 : ℕ) 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    ext k
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [hset, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_insert (by simp), sum_insert (by simp), sum_singleton]
  have hφ2 : (2 : ℕ).totient = 1 := Nat.totient_prime Nat.prime_two
  have hφ3 : (3 : ℕ).totient = 2 := Nat.totient_prime Nat.prime_three
  have hφ4 : (4 : ℕ).totient = 2 := by
    have h := Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 2)
    norm_num at h; exact h
  have hφ5 : (5 : ℕ).totient = 4 := Nat.totient_prime (by norm_num : Nat.Prime 5)
  have hφ6 : (6 : ℕ).totient = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by norm_num [Nat.Coprime]), hφ2, hφ3]
  have hφ7 : (7 : ℕ).totient = 6 := Nat.totient_prime (by norm_num : Nat.Prime 7)
  have hφ8 : (8 : ℕ).totient = 4 := by
    have h := Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 3)
    norm_num at h; exact h
  have hφ9 : (9 : ℕ).totient = 6 := by
    have h := Nat.totient_prime_pow Nat.prime_three (by norm_num : 0 < 2)
    norm_num at h; exact h
  have hφ10 : (10 : ℕ).totient = 4 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.totient_mul (by norm_num [Nat.Coprime]), hφ2, hφ5]
  rw [hφ2, hφ3, hφ4, hφ5, hφ6, hφ7, hφ8, hφ9, hφ10]
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
      show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num,
      show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num,
      show (7 : ℝ) + 1 = 8 by norm_num]
  set e : ℝ := Real.exp 1
  have he2 : Real.exp 2 = e ^ 2 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he3 : Real.exp 3 = e ^ 3 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he5 : Real.exp 5 = e ^ 5 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he7 : Real.exp 7 = e ^ 7 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he8 : Real.exp 8 = e ^ 8 := by dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he2, he3, he5, he7, he8]
  have he : (2.7 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have hepos : 0 < e := Real.exp_pos 1
  have he2_lb : (7 : ℝ) < e ^ 2 := by
    have h := mul_lt_mul he he.le (by norm_num) (by linarith)
    rw [show e * e = e ^ 2 by ring] at h
    linarith
  have h1 : 4 * e ≤ (4 / 7 : ℝ) * e ^ 3 := by
    have h := mul_le_mul_of_nonneg_right he2_lb.le hepos.le
    rw [show e ^ 2 * e = e ^ 3 by ring] at h
    linarith
  have h2 : 4 * e ^ 3 ≤ (4 / 7 : ℝ) * e ^ 5 := by
    have h := mul_le_mul_of_nonneg_right he2_lb.le (pow_pos hepos 3).le
    rw [show e ^ 2 * e ^ 3 = e ^ 5 by ring] at h
    linarith
  have h3 : (18 / 7 : ℝ) * e ^ 5 < e ^ 6 := by
    have h := mul_lt_mul_of_pos_right (show (18 / 7 : ℝ) < e by linarith) (pow_pos hepos 5)
    rw [show e * e ^ 5 = e ^ 6 by ring] at h
    linarith
  have hpoly : 2 * e ^ 5 + 3 * e ^ 3 + 3 * e + 1 < e ^ 6 := by
    linarith [he, h1, h2, h3, pow_pos hepos 3]
  have hmul := mul_lt_mul_of_pos_left hpoly (pow_pos hepos 2)
  linarith [show e ^ 2 * (2 * e ^ 5 + 3 * e ^ 3 + 3 * e + 1) =
              2 * e ^ 7 + 3 * e ^ 5 + 3 * e ^ 3 + e ^ 2 by ring,
            show e ^ 2 * e ^ 6 = e ^ 8 by ring]

private lemma upper_28 :
    (∑ k ∈ Icc 2 28, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((23 : ℝ) + 1) := by
  have h := sum_upper_of_tail_five (p := 23) (m := 28) (by omega) rfl (by
    intro k hk
    have hk' := mem_Ioc.mp hk
    change k.totient + 1 ≤ 21
    by_cases he : k % 2 = 0
    · exact totient_add_one_le_of_even (b := 21) (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
    · have hodd : k = 25 ∨ k = 27 := by omega
      rcases hodd with rfl | rfl
      · exact totient_add_one_le_of_mul (r := 5) (m := 5) (b := 21) (by norm_num : Nat.Prime 5)
          (by omega) (by norm_num : 25 = 5 * 5) (by omega)
      · exact totient_add_one_le_of_mul (r := 3) (m := 9) (b := 21) (by norm_num : Nat.Prime 3)
          (by omega) (by norm_num : 27 = 3 * 9) (by omega))
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma upper_52 :
    (∑ k ∈ Icc 2 52, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((47 : ℝ) + 1) := by
  have h := sum_upper_of_tail_five (p := 47) (m := 52) (by omega) rfl (by
    intro k hk
    have hk' := mem_Ioc.mp hk
    change k.totient + 1 ≤ 45
    by_cases he : k % 2 = 0
    · exact totient_add_one_le_of_even (b := 45) (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
    · have hodd : k = 49 ∨ k = 51 := by omega
      rcases hodd with rfl | rfl
      · exact totient_add_one_le_of_mul (r := 7) (m := 7) (b := 45) (by norm_num : Nat.Prime 7)
          (by omega) (by norm_num : 49 = 7 * 7) (by omega)
      · exact totient_add_one_le_of_mul (r := 3) (m := 17) (b := 45) (by norm_num : Nat.Prime 3)
          (by omega) (by norm_num : 51 = 3 * 17) (by omega))
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma upper_126 :
    (∑ k ∈ Icc 2 126, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((113 : ℝ) + 1) := by
  rw [sum_Icc_split (p := 113) (m := 126) (by omega) (by omega)]
  have hmem : (121 : ℕ) ∈ Ioc 113 126 := by
    rw [mem_Ioc]
    norm_num
  have htail_split :
      (∑ k ∈ Ioc 113 126, Real.exp ((k.totient : ℝ) + 1)) =
        (∑ k ∈ (Ioc 113 126).erase 121, Real.exp ((k.totient : ℝ) + 1)) +
        Real.exp (((121 : ℕ).totient : ℝ) + 1) := by
    rw [← sum_erase_add _ _ hmem]
  have h121 : Real.exp (((121 : ℕ).totient : ℝ) + 1) ≤ Real.exp ((113 : ℝ) - 2) := by
    apply Real.exp_le_exp.mpr
    have hφ : (121 : ℕ).totient + 1 ≤ 111 :=
      totient_add_one_le_of_mul (by norm_num : Nat.Prime 11) (by omega)
        (by norm_num : 121 = 11 * 11) (by omega)
    have hc : ((121 : ℕ).totient : ℝ) + 1 ≤ 111 := by exact_mod_cast hφ
    linarith
  have hrest :
      (∑ k ∈ (Ioc 113 126).erase 121, Real.exp ((k.totient : ℝ) + 1)) ≤
        12 * Real.exp ((113 : ℝ) - 10) := by
    calc
      (∑ k ∈ (Ioc 113 126).erase 121, Real.exp ((k.totient : ℝ) + 1))
          ≤ ∑ _k ∈ (Ioc 113 126).erase 121, Real.exp ((113 : ℝ) - 10) := by
            apply sum_le_sum
            intro k hk
            apply Real.exp_le_exp.mpr
            have hne : k ≠ 121 := (mem_erase.mp hk).1
            have hk' := mem_Ioc.mp (mem_erase.mp hk).2
            have hφ : k.totient + 1 ≤ 103 := by
              by_cases he : k % 2 = 0
              · exact totient_add_one_le_of_even (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
              · have hodd : k = 115 ∨ k = 117 ∨ k = 119 ∨ k = 123 ∨ k = 125 := by omega
                rcases hodd with rfl | rfl | rfl | rfl | rfl
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 5) (by omega)
                    (by norm_num : 115 = 5 * 23) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 3) (by omega)
                    (by norm_num : 117 = 3 * 39) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 7) (by omega)
                    (by norm_num : 119 = 7 * 17) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 3) (by omega)
                    (by norm_num : 123 = 3 * 41) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 5) (by omega)
                    (by norm_num : 125 = 5 * 25) (by omega)
            have hc : (k.totient : ℝ) + 1 ≤ 103 := by exact_mod_cast hφ
            linarith
      _ = 12 * Real.exp ((113 : ℝ) - 10) := by
            rw [sum_const, card_erase_of_mem hmem, Nat.card_Ioc, nsmul_eq_mul]
            congr 1
  rw [htail_split]
  have hpre : (∑ k ∈ Icc 2 113, Real.exp ((k.totient : ℝ) + 1)) ≤ 2 * Real.exp (113 : ℝ) := by
    have h := totient_prefix_le 113
    simp only [Nat.cast_ofNat] at h
    exact h
  linarith [hpre, hrest, h121, twelve_mul_exp_sub_ten_le (113 : ℝ),
            prefix_plus_five_exp_sub_two_lt (113 : ℝ), Real.exp_pos ((113 : ℝ) - 2)]

private lemma upper_172 :
    (∑ k ∈ Icc 2 172, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((167 : ℝ) + 1) := by
  have h := sum_upper_of_tail_five (p := 167) (m := 172) (by omega) rfl (by
    intro k hk
    have hk' := mem_Ioc.mp hk
    change k.totient + 1 ≤ 165
    by_cases he : k % 2 = 0
    · exact totient_add_one_le_of_even (b := 165) (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
    · have hodd : k = 169 ∨ k = 171 := by omega
      rcases hodd with rfl | rfl
      · exact totient_add_one_le_of_mul (r := 13) (m := 13) (b := 165) (by norm_num : Nat.Prime 13)
          (by omega) (by norm_num : 169 = 13 * 13) (by omega)
      · exact totient_add_one_le_of_mul (r := 3) (m := 57) (b := 165) (by norm_num : Nat.Prime 3)
          (by omega) (by norm_num : 171 = 3 * 57) (by omega))
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma upper_292 :
    (∑ k ∈ Icc 2 292, Real.exp ((k.totient : ℝ) + 1)) < Real.exp ((283 : ℝ) + 1) := by
  rw [sum_Icc_split (p := 283) (m := 292) (by omega) (by omega)]
  have ht : (∑ k ∈ Ioc 283 292, Real.exp ((k.totient : ℝ) + 1)) ≤
      9 * Real.exp ((283 : ℝ) - 10) := by
    calc
      (∑ k ∈ Ioc 283 292, Real.exp ((k.totient : ℝ) + 1))
          ≤ ∑ _k ∈ Ioc 283 292, Real.exp ((283 : ℝ) - 10) := by
            apply sum_le_sum
            intro k hk
            apply Real.exp_le_exp.mpr
            have hk' := mem_Ioc.mp hk
            have hφ : k.totient + 1 ≤ 273 := by
              by_cases he : k % 2 = 0
              · exact totient_add_one_le_of_even (Nat.dvd_of_mod_eq_zero he) (by omega) (by omega)
              · have hodd : k = 285 ∨ k = 287 ∨ k = 289 ∨ k = 291 := by omega
                rcases hodd with rfl | rfl | rfl | rfl
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 3) (by omega)
                    (by norm_num : 285 = 3 * 95) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 7) (by omega)
                    (by norm_num : 287 = 7 * 41) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 17) (by omega)
                    (by norm_num : 289 = 17 * 17) (by omega)
                · exact totient_add_one_le_of_mul (by norm_num : Nat.Prime 3) (by omega)
                    (by norm_num : 291 = 3 * 97) (by omega)
            have hc : (k.totient : ℝ) + 1 ≤ 273 := by exact_mod_cast hφ
            linarith
      _ = 9 * Real.exp ((283 : ℝ) - 10) := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
            congr 1
  have h9 : 9 * Real.exp ((283 : ℝ) - 10) ≤ Real.exp ((283 : ℝ) - 2) := by
    have h12 := twelve_mul_exp_sub_ten_le (283 : ℝ)
    linarith [Real.exp_pos ((283 : ℝ) - 10)]
  have hpre : (∑ k ∈ Icc 2 283, Real.exp ((k.totient : ℝ) + 1)) ≤ 2 * Real.exp (283 : ℝ) := by
    have h := totient_prefix_le 283
    simp only [Nat.cast_ofNat] at h
    exact h
  linarith [hpre, ht, h9,
            prefix_plus_five_exp_sub_two_lt (283 : ℝ), Real.exp_pos ((283 : ℝ) - 2)]

private lemma not_prime_of_dvd {k d : ℕ} (hd1 : 1 < d) (hdk : d < k) (hdvd : d ∣ k) :
    ¬ k.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private lemma eq_prime_and_le_of_sq {n p qsq p' : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (hp' : p'.Prime) (hp_le_sq : p ≤ qsq) (hsq_lt_p' : qsq < p')
    (hsq_le_n : qsq ≤ n) (ha_lt_sq : a n < qsq)
    (hno : ∀ r : ℕ, p < r → r < qsq → ¬ r.Prime) :
    a n = p ∧ n ≤ p' - 1 := by
  have hle_m : n ≤ p' - 1 := by
    by_contra! hgt
    have hp'_le : p' ≤ a n := le_previousPrime_of_prime hp' (by omega)
    omega
  have hp_le : p ≤ a n := le_previousPrime_of_prime hp (le_trans hp_le_sq hsq_le_n)
  have ha_le : a n ≤ p := by
    by_contra! hgt
    exact hno (a n) hgt ha_lt_sq (previousPrime_mem n hn).1
  exact ⟨le_antisymm ha_le hp_le, hle_m⟩

theorem OMA.solution : OMA.R_oeis_a007917_R2_H1_R1.H1 := by
  intro n hn hn_le _ hsq
  obtain ⟨q, hq, ha_lt, hsq_le⟩ := hsq
  have hq_ge : 2 ≤ q := hq.two_le
  have hq_le : q ≤ 17 := by
    by_contra! hgt
    have h18 : 18 * 18 ≤ q * q := Nat.mul_le_mul hgt hgt
    have hq2 : q ^ 2 = q * q := pow_two q
    omega
  have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    interval_cases q
    · left; rfl
    · right; left; rfl
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · right; right; left; rfl
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · right; right; right; left; rfl
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · exact absurd hq (not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num))
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · right; right; right; right; left; rfl
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · right; right; right; right; right; left; rfl
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · exact absurd hq (not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num))
    · exact absurd hq (not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    · right; right; right; right; right; right; rfl
  rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 3) (qsq := 4) (p' := 5) hn
      Nat.prime_three (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt) (fun _ h1 h2 => by omega)
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_4
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 7) (qsq := 9) (p' := 11) hn
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt)
      (fun r h1 h2 => by
        have : r = 8 := by omega
        subst this
        exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_10
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 23) (qsq := 25) (p' := 29) hn
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt)
      (fun r h1 h2 => by
        have : r = 24 := by omega
        subst this
        exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_28
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 47) (qsq := 49) (p' := 53) hn
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt)
      (fun r h1 h2 => by
        have : r = 48 := by omega
        subst this
        exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_52
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 113) (qsq := 121) (p' := 127) hn
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt)
      (fun r h1 h2 => by
        by_cases he : r % 2 = 0
        · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)
        · have hr : r = 115 ∨ r = 117 ∨ r = 119 := by omega
          rcases hr with rfl | rfl | rfl
          · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by norm_num)
          · exact not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num)
          · exact not_prime_of_dvd (d := 7) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_126
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 167) (qsq := 169) (p' := 173) hn
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt)
      (fun r h1 h2 => by
        have : r = 168 := by omega
        subst this
        exact not_prime_of_dvd (d := 2) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_172
  · have ⟨ha, hle⟩ := eq_prime_and_le_of_sq (p := 283) (qsq := 289) (p' := 293) hn
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num at hsq_le; exact hsq_le)
      (by norm_num at ha_lt; exact ha_lt)
      (fun r h1 h2 => by
        by_cases he : r % 2 = 0
        · exact not_prime_of_dvd (d := 2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero he)
        · have hr : r = 285 ∨ r = 287 := by omega
          rcases hr with rfl | rfl
          · exact not_prime_of_dvd (d := 3) (by omega) (by omega) (by norm_num)
          · exact not_prime_of_dvd (d := 7) (by omega) (by omega) (by norm_num))
    rw [floor_eq_iff_upper n hn, ha]
    simp only [Nat.cast_ofNat]
    exact (sum_Icc_le_of_le hle).trans_lt upper_292
