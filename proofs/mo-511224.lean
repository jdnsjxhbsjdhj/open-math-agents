import OMAStatements.S_mo_511224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511224.main := by
  dsimp only
  let χ4 : ℕ → ℤ := fun n ↦ if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
  have hχ1 : χ4 1 = 1 := by decide
  have hχper : ∀ n : ℕ, χ4 (n + 4) = χ4 n := fun n ↦ by
    simp only [χ4]; omega
  have hχmul : ∀ a b : ℕ, χ4 (a * b) = χ4 a * χ4 b := fun a b ↦ by
    simp only [χ4]
    have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
    have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
    have hmod : (a * b) % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
    have hmod2 : (a * b) % 2 = (a % 2 * (b % 2)) % 2 := Nat.mul_mod a b 2
    have h2a : a % 2 = (a % 4) % 2 := by omega
    have h2b : b % 2 = (b % 4) % 2 := by omega
    rw [hmod, hmod2, h2a, h2b]
    generalize a % 4 = ra at ha ⊢
    generalize b % 4 = rb at hb ⊢
    interval_cases ra <;> interval_cases rb <;> decide
  have hχodd : ∀ k : ℕ, χ4 (2 * k + 1) = (-1 : ℤ) ^ k := fun k ↦ by
    simp only [χ4]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [if_neg (by omega), if_pos (by omega), show m + m = 2 * m by omega, pow_mul]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), pow_add, pow_mul]
      norm_num
  have hsum_abs : Summable (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1) ^ 2) := by
    have hzeta : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
      simp [Real.summable_one_div_nat_pow]
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b h ↦ by dsimp only at h; omega
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_mul] using hzeta.comp_injective hinj
  have hsum_G : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) := by
    refine hsum_abs.of_norm_bounded fun k ↦ ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (by positivity)]
  have hsum_full : Summable (fun n : ℕ ↦ (χ4 n : ℝ) / (n : ℝ) ^ 2) := by
    have hzeta : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := by
      simp [Real.summable_one_div_nat_pow]
    refine hzeta.of_norm_bounded fun n ↦ ?_
    rw [norm_div, norm_pow, Real.norm_natCast]
    have hle : ‖(χ4 n : ℝ)‖ ≤ 1 := by
      simp only [χ4]
      split_ifs <;> norm_num
    exact div_le_div_of_nonneg_right hle (by positivity)
  have hGeq : (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) =
      ∑' n : ℕ, (χ4 n : ℝ) / (n : ℝ) ^ 2 := by
    have hts : (∑' n : ℕ, (χ4 n : ℝ) / (n : ℝ) ^ 2) =
        ∑' k : ℕ, (χ4 (2 * k + 1) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ 2 * k.1 + 1) ?_ ?_ ?_
      · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
      · intro n hn
        simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hn
        have hodd : n % 2 = 1 := by
          by_contra hev
          have h0 : χ4 n = 0 := by simp only [χ4, if_pos (show n % 2 = 0 by omega)]
          exact hn.1 (by simp [h0])
        refine ⟨⟨n / 2, ?_⟩, by dsimp only; omega⟩
        simp only [Function.mem_support, ne_eq]
        rw [show 2 * (n / 2) + 1 = n by omega]
        intro h0
        rw [div_eq_zero_iff] at h0
        exact h0.elim hn.1 hn.2
      · intro k; rfl
    rw [hts]
    refine tsum_congr fun k ↦ ?_
    rw [hχodd k]; push_cast; rfl
  have hsum_eo : ∀ g : ℕ → ℝ, Summable g →
      (∑' k : ℕ, g k) = ∑' m : ℕ, (g (2 * m) + g (2 * m + 1)) := fun g hg ↦ by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), g k)
        Filter.atTop (nhds (∑' k : ℕ, g k)) :=
      hg.hasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_mono (fun N ↦ by change N ≤ 2 * N; omega) Filter.tendsto_id)
    have hpair_eq : ∀ N : ℕ, (∑ k ∈ Finset.range (2 * N), g k) =
        ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
    have hgp : Summable (fun m : ℕ ↦ g (2 * m) + g (2 * m + 1)) :=
      (hg.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).add
        (hg.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
    have h2 : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (g (2 * m) + g (2 * m + 1)))
        Filter.atTop (nhds (∑' m : ℕ, (g (2 * m) + g (2 * m + 1)))) :=
      hgp.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique h1 (by simpa only [hpair_eq] using h2)
  have hlow : (8 / 9 : ℝ) < ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2 := by
    let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2
    have hfs : Summable f := hsum_G
    have hf1 : Summable (fun k : ℕ ↦ f (k + 1)) := hfs.comp_injective (add_left_injective 1)
    have hf2 : Summable (fun k : ℕ ↦ f (k + 2)) := hfs.comp_injective (add_left_injective 2)
    have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
      rw [hfs.tsum_eq_zero_add, hf1.tsum_eq_zero_add]
      ring
    have hpair : ∑' k : ℕ, f (k + 2) = ∑' m : ℕ, (f (2 * m + 2) + f (2 * m + 3)) :=
      hsum_eo (fun k ↦ f (k + 2)) hf2
    have hpos_m : ∀ m : ℕ, 0 < f (2 * m + 2) + f (2 * m + 3) := fun m ↦ by
      have he : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have ho : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
        rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      simp only [f, he, ho, neg_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (0 : ℝ) < (2 * (2 * (m : ℝ) + 2) + 1) ^ 2 := by positivity
      have h2 : (2 * (2 * (m : ℝ) + 2) + 1) ^ 2 < (2 * (2 * (m : ℝ) + 3) + 1) ^ 2 := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
      linarith [one_div_lt_one_div_of_lt h1 h2]
    have hsum_pair : Summable (fun m : ℕ ↦ f (2 * m + 2) + f (2 * m + 3)) := by
      have hs2 : Summable (fun k : ℕ ↦ f (k + 2)) := hsum_G.comp_injective (add_left_injective 2)
      exact (hs2.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).add
        ((hs2.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)).congr
          fun m ↦ rfl)
    have htail_pos : 0 < ∑' m : ℕ, (f (2 * m + 2) + f (2 * m + 3)) :=
      hsum_pair.tsum_pos (fun m ↦ (hpos_m m).le) 0 (hpos_m 0)
    have hf01 : f 0 + f 1 = 8 / 9 := by simp only [f]; norm_num
    change (8 / 9 : ℝ) < ∑' k : ℕ, f k
    rw [hsplit, hf01, hpair]; linarith [htail_pos]
  have hhigh : (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) < 209 / 225 := by
    let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2
    have hfs : Summable f := hsum_G
    have hf1 : Summable (fun k : ℕ ↦ f (k + 1)) := hfs.comp_injective (add_left_injective 1)
    have hf2 : Summable (fun k : ℕ ↦ f (k + 2)) := hfs.comp_injective (add_left_injective 2)
    have hf3 : Summable (fun k : ℕ ↦ f (k + 3)) := hfs.comp_injective (add_left_injective 3)
    have hsplit : ∑' k : ℕ, f k = f 0 + f 1 + f 2 + ∑' k : ℕ, f (k + 3) := by
      rw [hfs.tsum_eq_zero_add, hf1.tsum_eq_zero_add, hf2.tsum_eq_zero_add]
      ring
    have hpair : ∑' k : ℕ, f (k + 3) = ∑' m : ℕ, (f (2 * m + 3) + f (2 * m + 4)) :=
      hsum_eo (fun k ↦ f (k + 3)) hf3
    have hneg_m : ∀ m : ℕ, f (2 * m + 3) + f (2 * m + 4) < 0 := fun m ↦ by
      have ho : (-1 : ℝ) ^ (2 * m + 3) = -1 := by
        rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      have he : (-1 : ℝ) ^ (2 * m + 4) = 1 := by
        rw [show 2 * m + 4 = 2 * (m + 2) by omega, pow_mul]; norm_num
      simp only [f, he, ho, neg_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 : (0 : ℝ) < (2 * (2 * (m : ℝ) + 3) + 1) ^ 2 := by positivity
      have h2 : (2 * (2 * (m : ℝ) + 3) + 1) ^ 2 < (2 * (2 * (m : ℝ) + 4) + 1) ^ 2 := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
      linarith [one_div_lt_one_div_of_lt h1 h2]
    have hsum_pair : Summable (fun m : ℕ ↦ -(f (2 * m + 3) + f (2 * m + 4))) := by
      have hs3 : Summable (fun k : ℕ ↦ f (k + 3)) := hsum_G.comp_injective (add_left_injective 3)
      exact ((hs3.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).add
        ((hs3.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)).congr
          fun m ↦ rfl)).neg
    have htail_pos : 0 < ∑' m : ℕ, -(f (2 * m + 3) + f (2 * m + 4)) :=
      hsum_pair.tsum_pos (fun m ↦ by linarith [hneg_m m]) 0 (by linarith [hneg_m 0])
    have htail_neg : ∑' m : ℕ, (f (2 * m + 3) + f (2 * m + 4)) < 0 := by
      rw [tsum_neg] at htail_pos; linarith
    have hf012 : f 0 + f 1 + f 2 = 209 / 225 := by simp only [f]; norm_num
    change ∑' k : ℕ, f k < 209 / 225
    rw [hsplit, hf012, hpair]; linarith [htail_neg]
  exact ⟨⟨hχ1, hχper, hχmul, hχodd⟩, hsum_G, hGeq, hlow, hhigh⟩
