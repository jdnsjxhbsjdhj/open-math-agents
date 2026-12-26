import OMAReductions.R_oeis_a234644_R1_H2_R1

-- Step oeis-a234644.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a234644.R1.H2.R1
-- Credit: @leonardofz
-- H1 := ∀ n : ℕ, (q n : ℝ) ≤ Real.exp (2 * Real.sqrt n)

open Finset OMA.S_oeis_a234644

private lemma geom_Icc_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, x ^ k ≤ x / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1x]
  have hid : ∀ m : ℕ, (∑ k ∈ Icc 1 m, x ^ k) * (1 - x) = x - x ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
            ext k; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), add_mul, ih, pow_succ]
      ring
  rw [hid n]
  have hpow : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 (n + 1)
  linarith

theorem OMA.solution : OMA.R_oeis_a234644_R1_H2_R1.H1 := by
  intro n
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hq0 : q 0 = 1 := by decide
    simp [hq0]
  · set t : ℝ := 1 / Real.sqrt (n : ℝ)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
    have ht_pos : 0 < t := by positivity
    set x : ℝ := Real.exp (-t)
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_lt1 : x < 1 := by
      dsimp only [x]
      rw [Real.exp_lt_one_iff]
      linarith
    -- Map distinct partitions of n injectively into subsets of Icc 1 n with sum n
    let toF : Nat.Partition n → Finset ℕ := fun P => P.parts.toFinset
    have hnodup : ∀ P ∈ Nat.Partition.distincts n, P.parts.Nodup := by
      intro P hP
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact hP
    have hinj : Set.InjOn toF (Nat.Partition.distincts n : Set (Nat.Partition n)) := by
      intro P1 hP1 P2 hP2 heq
      have h1 : P1.parts.Nodup := hnodup P1 hP1
      have h2 : P2.parts.Nodup := hnodup P2 hP2
      apply Nat.Partition.ext
      have hv : (toF P1).val = (toF P2).val := congrArg Finset.val heq
      simpa only [toF, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h1,
        Multiset.dedup_eq_self.mpr h2] using hv
    have hsub : (Nat.Partition.distincts n).image toF ⊆ (Icc 1 n).powerset := by
      intro S hS
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hS
      rw [mem_powerset]
      intro k hk
      have hk_mem : k ∈ P.parts := Multiset.mem_toFinset.mp hk
      rw [mem_Icc]
      refine ⟨?_, ?_⟩
      · exact Nat.succ_le_of_lt (P.parts_pos hk_mem)
      · calc k ≤ P.parts.sum := Multiset.le_sum_of_mem hk_mem
          _ = n := P.parts_sum
    have hsum_eq : ∀ S ∈ (Nat.Partition.distincts n).image toF, ∑ k ∈ S, k = n := by
      intro S hS
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hS
      have hnd : P.parts.Nodup := hnodup P hP
      simp only [toF, Finset.sum, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnd, P.parts_sum]
    have hcard_img : ((Nat.Partition.distincts n).image toF).card = q n := by
      rw [Finset.card_image_of_injOn hinj]
      rfl
    -- Rankin inequality: q n * x^n ≤ ∏ k ∈ Icc 1 n, (1 + x^k)
    have hrankin : (q n : ℝ) * x ^ n ≤ ∏ k ∈ Icc 1 n, (1 + x ^ k) := by
      rw [Finset.prod_one_add]
      calc (q n : ℝ) * x ^ n
          = ∑ S ∈ (Nat.Partition.distincts n).image toF, x ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_img]
        _ = ∑ S ∈ (Nat.Partition.distincts n).image toF, ∏ k ∈ S, x ^ k := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [Finset.prod_pow_eq_pow_sum, hsum_eq S hS]
        _ ≤ ∑ S ∈ (Icc 1 n).powerset, ∏ k ∈ S, x ^ k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro S _ _
            exact Finset.prod_nonneg (fun k _ => pow_nonneg (le_of_lt hx_pos) k)
    -- Product bound: ∏ (1 + x^k) ≤ exp(∑ x^k) ≤ exp(x / (1 - x)) ≤ exp(1 / t)
    have hprod_exp : ∏ k ∈ Icc 1 n, (1 + x ^ k) ≤ Real.exp (1 / t) := by
      calc ∏ k ∈ Icc 1 n, (1 + x ^ k)
          ≤ ∏ k ∈ Icc 1 n, Real.exp (x ^ k) := by
            apply Finset.prod_le_prod
            · intro k _; positivity
            · intro k _; linarith [Real.add_one_le_exp (x ^ k)]
        _ = Real.exp (∑ k ∈ Icc 1 n, x ^ k) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (x / (1 - x)) := Real.exp_le_exp.mpr (geom_Icc_le (le_of_lt hx_pos) hx_lt1 n)
        _ ≤ Real.exp (1 / t) := by
            apply Real.exp_le_exp.mpr
            have hexp_t : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
            have hexp_pos : 0 < Real.exp t - 1 := by linarith
            have hx_eq : x / (1 - x) = 1 / (Real.exp t - 1) := by
              dsimp only [x]
              rw [Real.exp_neg]
              have he_ne : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
              have h1x_ne : 1 - (Real.exp t)⁻¹ ≠ 0 := by
                have : (Real.exp t)⁻¹ < 1 := by rw [← Real.exp_neg]; exact hx_lt1
                linarith
              field_simp [he_ne, h1x_ne]
            rw [hx_eq]
            exact one_div_le_one_div_of_le ht_pos hexp_t
    have hxn : x ^ n = Real.exp (-((n : ℝ) * t)) := by
      dsimp only [x]
      rw [← Real.exp_nat_mul]
      ring_nf
    have hcomb : (q n : ℝ) * Real.exp (-((n : ℝ) * t)) ≤ Real.exp (1 / t) := by
      rw [← hxn]
      exact le_trans hrankin hprod_exp
    have hmul : (q n : ℝ) ≤ Real.exp ((n : ℝ) * t + 1 / t) := by
      have hpos_e : 0 < Real.exp ((n : ℝ) * t) := Real.exp_pos _
      have h1 := mul_le_mul_of_nonneg_right hcomb (le_of_lt hpos_e)
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
          ← Real.exp_add, add_comm] at h1
      exact h1
    have harg : (n : ℝ) * t + 1 / t = 2 * Real.sqrt (n : ℝ) := by
      dsimp only [t]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsn_pos
      field_simp [hne]
      linarith
    rwa [harg] at hmul
