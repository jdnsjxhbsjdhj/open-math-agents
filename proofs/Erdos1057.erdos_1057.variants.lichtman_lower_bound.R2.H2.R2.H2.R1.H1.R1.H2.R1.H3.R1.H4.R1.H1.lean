import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1`:
Rankin `z₀`-smooth-part density bound (Lichtman Lemma 6.5 / Maynard I Lemma 13.10).
-/

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma log_four_lt : Real.log 4 < (7 / 5 : ℝ) := by
  have h4 : (4 : ℝ) < Real.exp (7 / 5 : ℝ) := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (4 : ℝ) ^ 5 < (Real.exp 1) ^ 7 := by
      have h1 : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at h1 ⊢
      linarith
    have hexp7 : (Real.exp (7 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; ring
    rw [← hexp7] at hpow
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Real.exp_pos _).le hle 5
    linarith
  rwa [Real.log_lt_iff_lt_exp (by norm_num)]

private lemma chebyshev_theta_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hfilt : (Finset.Icc 1 n).filter Nat.Prime = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hpn, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  have hprod_pos : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ≠ 0 := by
    intro p hp; exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [← Real.log_prod hprod_pos]
  have hprim : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) = ((primorial n : ℕ) : ℝ) := by
    rw [hfilt, primorial, Nat.cast_prod]
  rw [hprim]
  have hle : ((primorial n : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hpos : (0 : ℝ) < ((primorial n : ℕ) : ℝ) := by exact_mod_cast primorial_pos n
  calc Real.log ((primorial n : ℕ) : ℝ)
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n

private lemma abel_step_le (k : ℕ) (hk : 3 ≤ k) :
    let f (m : ℕ) : ℝ := (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
    0 ≤ f k - f (k + 1) ∧ (k : ℝ) * (f k - f (k + 1)) ≤ 2 * f k := by
  intro f
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_gt1 : 1 < Real.log (k : ℝ) := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ k)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos hk_le_k1
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
  have hmono : (k : ℝ) * Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
    mul_le_mul hk_le_k1 hlogk_le hlogk_pos.le hk1_pos.le
  have hf_le : f (k + 1) ≤ f k := one_div_le_one_div_of_le (mul_pos hk_pos hlogk_pos) hmono
  refine ⟨by linarith, ?_⟩
  have hlog_diff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [this]; field_simp; ring
    linarith
  have hnum : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
      2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_diff hk_pos.le
      have hsimp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    nlinarith
  have hdiff_eq : (k : ℝ) * (f k - f (k + 1)) =
      (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    dsimp [f]; field_simp
  rw [hdiff_eq]
  have hden1 : 0 < ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by positivity
  calc (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
      ≤ (2 * Real.log ((k + 1 : ℕ) : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum hden1.le
    _ = 2 / (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by field_simp
    _ ≤ 2 / ((k : ℝ) * Real.log (k : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hk_pos hlogk_pos)
          (mul_le_mul_of_nonneg_right hk_le_k1 hlogk_pos.le)
    _ = 2 * f k := by dsimp [f]; ring

private lemma inv_k_log_k_le_loglog_diff (k : ℕ) (hk : 4 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have h3_le : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k - 1)
  have hlogkm1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3_le))
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlogkm1_pos (Real.log_le_log hkm1_pos (by exact_mod_cast Nat.sub_le k 1))
  rw [← Real.log_div hlogk_pos.ne' hlogkm1_pos.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hlogk_pos hlogkm1_pos)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm1_pos)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  have hlog_step : (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    rw [← Real.log_div hk_pos.ne' hkm1_pos.ne']
    have heq : 1 - ((k : ℝ) / ((k - 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / (k : ℝ) := by
      rw [inv_div]; field_simp; linarith
    linarith
  have heq2 : 1 - (Real.log (k : ℝ) / Real.log ((k - 1 : ℕ) : ℝ))⁻¹ =
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [inv_div]; field_simp
  have hdiv : (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [show (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) = ((1 : ℝ) / (k : ℝ)) / Real.log (k : ℝ) by ring]
    exact div_le_div_of_nonneg_right hlog_step hlogk_pos.le
  linarith

private lemma sum_inv_k_log_k_le (M : ℕ) (hM : 3 ≤ M) :
    ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      1 + Real.log (Real.log (M : ℝ)) := by
  have h3_le : (1 : ℝ) / ((3 : ℝ) * Real.log 3) ≤ 1 := by
    have hlog3 := log_three_gt_one
    rw [div_le_one (by positivity)]; linarith
  have hloglog3_nn : 0 ≤ Real.log (Real.log (3 : ℝ)) := Real.log_nonneg log_three_gt_one.le
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]; linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1)]
    have hstep := inv_k_log_k_le_loglog_diff (m + 1) (by omega)
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hstep; linarith

private lemma mertens_upper_bound (V : ℕ) (hV : 3 ≤ V) :
    ∑ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      3 * Real.log (Real.log (V : ℝ)) + 6 := by
  let θ (k : ℕ) : ℝ := ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)
  let f (k : ℕ) : ℝ := (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))
  have hθ_step : ∀ k : ℕ, 3 ≤ k →
      (θ k - θ (k - 1)) * f k = if k.Prime then (1 : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hIcc : (Finset.Icc 1 k).filter Nat.Prime =
        (if k.Prime then {k} else ∅) ∪ (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hkp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          by_cases hpeq : p = k
          · exact Or.inl hpeq
          · exact Or.inr ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro (rfl | ⟨⟨hp1, hpk⟩, hpp⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hkp⟩
          · exact ⟨⟨hp1, by omega⟩, hpp⟩
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          have hne : p ≠ k := fun h => hkp (h ▸ hpp)
          exact ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩; exact ⟨⟨hp1, by omega⟩, hpp⟩
    have hdiff : θ k - θ (k - 1) = if k.Prime then Real.log (k : ℝ) else 0 := by
      dsimp only [θ]; rw [hIcc]
      split_ifs with hkp
      · rw [Finset.sum_union]
        · simp
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_singleton] at hp1
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp2; omega
      · simp
    rw [hdiff]
    split_ifs with hkp
    · dsimp [f]
      have hlogk : Real.log (k : ℝ) ≠ 0 := by
        have := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hk : (3 : ℝ) ≤ k))
        linarith
      field_simp
    · ring
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 3 V, (θ k - θ (k - 1)) * f k := by
    have hfilt_split : (Finset.Icc 1 V).filter Nat.Prime =
        {2} ∪ (Finset.Icc 3 V).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hpV⟩, hpp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · have := hpp.two_le; exact Or.inr ⟨⟨by omega, hpV⟩, hpp⟩
      · rintro (rfl | ⟨⟨hp3, hpV⟩, hpp⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpV⟩, hpp⟩
    rw [hfilt_split, Finset.sum_union]
    · simp only [Finset.sum_singleton, Nat.cast_ofNat]
      congr 1; rw [Finset.sum_filter]
      exact (Finset.sum_congr rfl (fun k hk => hθ_step k (Finset.mem_Icc.mp hk).1)).symm
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_singleton] at hp1
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp2; omega
  have habel : ∀ M : ℕ, 3 ≤ M →
      ∑ k ∈ Finset.Icc 3 M, (θ k - θ (k - 1)) * f k =
        θ M * f M - θ 2 * f 3 + ∑ k ∈ Finset.Icc 3 (M - 1), θ k * (f k - f (k + 1)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have : Finset.Icc 3 (3 - 1) = ∅ := by decide
      rw [this, Finset.sum_empty]; simp; ring
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1), ih]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1]
      have hIcc_m : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  rw [hsum_eq, habel V hV]
  have hθ2_nn : 0 ≤ θ 2 * f 3 := by
    dsimp [θ, f]
    have hlog3 : 0 < Real.log 3 := lt_trans (by norm_num) log_three_gt_one
    refine mul_nonneg (Finset.sum_nonneg (fun p hp => Real.log_nonneg ?_)) (by positivity)
    exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
  have hV_term : θ V * f V ≤ Real.log 4 := by
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have hlogV_gt1 : 1 < Real.log (V : ℝ) :=
      lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hV : (3 : ℝ) ≤ V))
    have hfV_nn : 0 ≤ f V := by dsimp [f]; positivity
    calc θ V * f V ≤ ((V : ℝ) * Real.log 4) * f V :=
          mul_le_mul_of_nonneg_right (chebyshev_theta_le V) hfV_nn
      _ = Real.log 4 / Real.log (V : ℝ) := by dsimp [f]; field_simp
      _ ≤ Real.log 4 / 1 := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hlogV_gt1.le
      _ = Real.log 4 := by ring
  have hsum_term : ∑ k ∈ Finset.Icc 3 (V - 1), θ k * (f k - f (k + 1)) ≤
      2 * Real.log 4 * (1 + Real.log (Real.log (V : ℝ))) := by
    calc ∑ k ∈ Finset.Icc 3 (V - 1), θ k * (f k - f (k + 1))
        ≤ ∑ k ∈ Finset.Icc 3 (V - 1), ((k : ℝ) * Real.log 4) * (f k - f (k + 1)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            exact mul_le_mul_of_nonneg_right (chebyshev_theta_le k) (abel_step_le k (Finset.mem_Icc.mp hk).1).1
      _ ≤ ∑ k ∈ Finset.Icc 3 (V - 1), Real.log 4 * (2 * f k) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hstep := (abel_step_le k (Finset.mem_Icc.mp hk).1).2
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have h1 : ((k : ℝ) * Real.log 4) * (f k - f (k + 1)) = Real.log 4 * ((k : ℝ) * (f k - f (k + 1))) := by ring
            rw [h1]; exact mul_le_mul_of_nonneg_left hstep hlog4_nn
      _ ≤ ∑ k ∈ Finset.Icc 3 V, Real.log 4 * (2 * f k) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le V 1)) ?_
            intro k hk _
            have hlogk_pos : 0 < Real.log (k : ℝ) :=
              lt_trans (by norm_num) (lt_of_lt_of_le log_three_gt_one
                (Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hk).1 : (3 : ℝ) ≤ k)))
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            dsimp [f]; positivity
      _ = 2 * Real.log 4 * ∑ k ∈ Finset.Icc 3 V, f k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ 2 * Real.log 4 * (1 + Real.log (Real.log (V : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_k_log_k_le V hV) (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  have hlog4 := log_four_lt
  have hllV_nn : 0 ≤ Real.log (Real.log (V : ℝ)) :=
    Real.log_nonneg (le_trans log_three_gt_one.le (Real.log_le_log (by norm_num) (by exact_mod_cast hV : (3 : ℝ) ≤ V)))
  nlinarith

private lemma euler_prod_rankin_le (N' V : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    let P := (Finset.Icc 1 V).filter Nat.Prime
    ∑ b ∈ (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V), (b : ℝ) ^ (-σ) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  intro P
  let S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
  let F : Finset ({p // p ∈ P} → ℕ) := Fintype.piFinset (fun _ : {p // p ∈ P} => Finset.range (N' + 1))
  have hprod_sum : ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) =
      ∏ p : {p // p ∈ P}, ∑ e ∈ Finset.range (N' + 1), ((p.1 : ℝ) ^ (-σ)) ^ e :=
    (Finset.prod_univ_sum (t := fun _ : {p // p ∈ P} => Finset.range (N' + 1))
      (f := fun (p : {p // p ∈ P}) (e : ℕ) => ((p.1 : ℝ) ^ (-σ)) ^ e)).symm
  have hsub_sum : ∑ b ∈ S, (b : ℝ) ^ (-σ) ≤
      ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) := by
    let g : ℕ → ({p // p ∈ P} → ℕ) := fun b p => b.factorization p.1
    have hmaps : ∀ b ∈ S, g b ∈ F := by
      intro b hb
      simp only [F, Fintype.mem_piFinset, Finset.mem_range]
      intro p
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
      have hpow_dvd : p.1 ^ (b.factorization p.1) ∣ b := Nat.ordProj_dvd b p.1
      have hpow_le : p.1 ^ (b.factorization p.1) ≤ b := Nat.le_of_dvd (by omega) hpow_dvd
      have hlt : b.factorization p.1 < 2 ^ (b.factorization p.1) := Nat.lt_two_pow_self
      have h2le : 2 ^ (b.factorization p.1) ≤ p.1 ^ (b.factorization p.1) := Nat.pow_le_pow_left hp2 _
      dsimp only [g]; omega
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
      have hb₁0 : b₁ ≠ 0 := by omega
      have hb₂0 : b₂ ≠ 0 := by omega
      apply Nat.factorization_inj hb₁0 hb₂0
      ext p
      by_cases hpP : p ∈ P
      · exact congrFun heq ⟨p, hpP⟩
      · have hp1 : p ∉ b₁.primeFactors := by
          intro h; apply hpP
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb₁.2 p h⟩, hpr⟩
        have hp2 : p ∉ b₂.primeFactors := by
          intro h; apply hpP
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb₂.2 p h⟩, hpr⟩
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp1),
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp2)]
    have hterm : ∀ b ∈ S, (b : ℝ) ^ (-σ) = ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) := by
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hpf_sub : b.primeFactors ⊆ P := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb.2 p hp⟩, hpr⟩
      have hb_prod : b = ∏ p ∈ P, p ^ (b.factorization p) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
        rw [Finsupp.prod, Nat.support_factorization]
        exact Finset.prod_subset hpf_sub (fun p _ hpnot => by
          rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot), pow_zero])
      have hb_cast : (b : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (b.factorization p)) := by
        conv_lhs => rw [hb_prod]
        push_cast; rfl
      rw [hb_cast, ← Real.finsetProd_rpow P _ (fun p _ => by positivity), ← Finset.prod_attach P]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      dsimp only [g]
      have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
    have hsubF : S.image g ⊆ F := fun f hf => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf; exact hmaps b hb
    have himg_eq : ∑ f ∈ S.image g, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) =
        ∑ b ∈ S, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) :=
      Finset.sum_image (f := fun f : {p // p ∈ P} → ℕ => ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p))
        (fun a ha b hb h => hinj ha hb h)
    calc ∑ b ∈ S, (b : ℝ) ^ (-σ)
        = ∑ b ∈ S, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) := Finset.sum_congr rfl hterm
      _ = ∑ f ∈ S.image g, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) := himg_eq.symm
      _ ≤ ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubF (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  have hgeom : ∏ p : {p // p ∈ P}, ∑ e ∈ Finset.range (N' + 1), ((p.1 : ℝ) ^ (-σ)) ^ e ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [← Finset.prod_attach P]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun p _ => ?_)
    set r : ℝ := (p.1 : ℝ) ^ (-σ)
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp p.2).2.two_le
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by linarith
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by linarith) _
    have hr_lt1 : r < 1 := by
      dsimp [r]; rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ)
    have h1mr : 0 < 1 - r := by linarith
    rw [geom_sum_eq hr_lt1.ne]
    rw [show (r ^ (N' + 1) - 1) / (r - 1) = (1 - r ^ (N' + 1)) / (1 - r) by
      have hsub : r - 1 = -(1 - r) := by ring
      rw [hsub, div_neg]; ring]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (N' + 1)]) h1mr.le
  linarith

private lemma prod_inv_one_sub_rankin_le (V : ℕ) (hV : 16 ≤ V) :
    let P := (Finset.Icc 1 V).filter Nat.Prime
    let σ := 1 - 1 / (2 * Real.log (V : ℝ))
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
  intro P σ
  have hV_real : (16 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hlog16 : 2 < Real.log (V : ℝ) := by
    have h16 : Real.exp 2 < (16 : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact lt_of_lt_of_le (Real.lt_log_iff_exp_lt (by norm_num) |>.mpr h16)
      (Real.log_le_log (by norm_num) hV_real)
  have hlogV_pos : 0 < Real.log (V : ℝ) := by linarith
  set α : ℝ := 1 / (2 * Real.log (V : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by dsimp [σ, α] at *; linarith
  have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase P _ h2mem]
  have h2_bound : (1 - (2 : ℝ) ^ (-σ))⁻¹ ≤ 3 := by
    have h2_le : (2 : ℝ) ^ (-σ) ≤ 2 / 3 := by
      have h1 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
        have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0); linarith
      linarith
    have hpos : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  have hge3_bound : ∀ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (4 / (p : ℝ)) := by
    intro p hp
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp
    have hpne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_le_V : (p : ℝ) ≤ (V : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
    have ht_le_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
      have h1 : (p : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) σ)
          (Real.rpow_le_rpow (by norm_num) hp3r (by linarith))
      have h2 : (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
        have hpow : ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0); linarith
      linarith
    have ht_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp_pos.le _
    have hinv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := by
      have h1 : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1 + 2 * (p : ℝ) ^ (-σ) := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]; nlinarith
      linarith [Real.add_one_le_exp (2 * (p : ℝ) ^ (-σ))]
    have hp_sigma : (p : ℝ) ^ (-σ) ≤ 2 / (p : ℝ) := by
      have heq : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ α := by
        rw [← Real.rpow_add hp_pos]; congr 1; dsimp [σ, α]; ring
      rw [heq, Real.rpow_neg_one]
      have hV_alpha : (V : ℝ) ^ α = Real.exp (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < V)]
        congr 1; dsimp [α]; field_simp
      have hp_alpha : (p : ℝ) ^ α ≤ 2 := by
        calc (p : ℝ) ^ α ≤ (V : ℝ) ^ α := Real.rpow_le_rpow hp_pos.le hp_le_V hα_pos.le
          _ = Real.exp (1 / 2 : ℝ) := hV_alpha
          _ ≤ 2 := by
              have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hp_alpha (by positivity)
    have h4p : 2 * (p : ℝ) ^ (-σ) ≤ 4 / (p : ℝ) := by
      have heq : 2 * (2 / (p : ℝ)) = 4 / (p : ℝ) := by ring
      linarith only [hp_sigma, heq]
    exact le_trans hinv_le (Real.exp_le_exp.mpr h4p)
  have hprod_ge3 : ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
    calc ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ p ∈ P.erase 2, Real.exp (4 / (p : ℝ)) :=
          Finset.prod_le_prod (fun p hp => by
            have hpP := Finset.mem_of_mem_erase hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
            have hlt : (p : ℝ) ^ (-σ) < 1 := by
              rw [Real.rpow_neg (by linarith)]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
            exact inv_nonneg.mpr (by linarith)) hge3_bound
      _ = Real.exp (∑ p ∈ P.erase 2, 4 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (4 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
          apply Real.exp_le_exp.mpr; rw [Finset.mul_sum]
          calc ∑ p ∈ P.erase 2, 4 / (p : ℝ)
              = ∑ p ∈ P.erase 2, 4 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_congr rfl (fun p _ => by ring)
            _ ≤ ∑ p ∈ P, 4 * ((1 : ℝ) / (p : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 2 P) (fun _ _ _ => by positivity)
      _ ≤ Real.exp (4 * (3 * Real.log (Real.log (V : ℝ)) + 6)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mertens_upper_bound V (by omega)) (by norm_num))
      _ = Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
          rw [show 4 * (3 * Real.log (Real.log (V : ℝ)) + 6) = 24 + 12 * Real.log (Real.log (V : ℝ)) by ring,
              Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogV_pos]
          congr 2; ring
  have hprod_nn : 0 ≤ ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpP := Finset.mem_of_mem_erase hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
    have hlt : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    exact inv_nonneg.mpr (by linarith)
  calc (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ 3 * (Real.exp 24 * (Real.log (V : ℝ)) ^ 12) := mul_le_mul h2_bound hprod_ge3 hprod_nn (by norm_num)
    _ = 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by ring

private lemma smoothPart_dvd {z n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors.filter (· ≤ z), p ^ n.factorization p) ∣ n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private lemma smoothPart_primeFactors_le (z n : ℕ) :
    ∀ q ∈ (∏ p ∈ n.primeFactors.filter (· ≤ z), p ^ n.factorization p).primeFactors, q ≤ z := by
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ ∏ p ∈ n.primeFactors.filter (· ≤ z), p ^ n.factorization p :=
    Nat.dvd_of_mem_primeFactors hq
  obtain ⟨p, hp, hqp_pow⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqdvd
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqp_dvd : q ∣ p := hqp.prime.dvd_of_dvd_pow hqp_pow
  have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp_dvd
  rw [hqeq]
  exact (Finset.mem_filter.mp hp).2

private lemma card_smoothPart_ge_le (B z₀ y₁ : ℕ) (hz₀ : 16 ≤ z₀) (hy₁ : 1 ≤ y₁) :
    let α := 1 / (2 * Real.log (z₀ : ℝ))
    (((Finset.Icc 1 B).filter
      (fun n => y₁ ≤ ∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p)).card : ℝ) ≤
      (B : ℝ) * (y₁ : ℝ) ^ (-α) * (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12) := by
  intro α
  let sm (n : ℕ) := ∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p
  let T := (Finset.Icc 1 B).filter (fun n => y₁ ≤ sm n)
  let S := (Finset.Icc 1 B).filter (fun d => y₁ ≤ d ∧ ∀ p ∈ d.primeFactors, p ≤ z₀)
  let S0 := (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ z₀)
  have hz₀_real : (16 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
  have hlog16 : 2 < Real.log (z₀ : ℝ) := by
    have h16 : Real.exp 2 < (16 : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact lt_of_lt_of_le ((Real.lt_log_iff_exp_lt (by norm_num)).mpr h16)
      (Real.log_le_log (by norm_num) hz₀_real)
  have hlogz_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / 4 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set σ : ℝ := 1 - α
  have hσ_pos : 0 < σ := by linarith
  have hsub : T ⊆ S.biUnion (fun d => (Finset.Icc 1 (B / d)).image (fun k => d * k)) := by
    intro n hn
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnB⟩, hny⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have hdvd : sm n ∣ n := smoothPart_dvd hn0
    have hd1 : 1 ≤ sm n := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdB : sm n ≤ B := le_trans (Nat.le_of_dvd (by omega) hdvd) hnB
    have hdS : sm n ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdB⟩, hny, smoothPart_primeFactors_le z₀ n⟩
    let k := n / sm n
    have hmul : sm n * k = n := Nat.mul_div_cancel' hdvd
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos (fun h => hk0 h)
      rw [hk_eq, mul_zero] at hmul; omega
    have hk_le : k ≤ B / sm n := (Nat.le_div_iff_mul_le (by omega : 0 < sm n)).mpr (by rw [mul_comm, hmul]; exact hnB)
    exact Finset.mem_biUnion.mpr ⟨sm n, hdS, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, hmul⟩⟩
  have hcard_nat : T.card ≤ ∑ d ∈ S, B / d := by
    calc T.card
        ≤ (S.biUnion (fun d => (Finset.Icc 1 (B / d)).image (fun k => d * k))).card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ S, ((Finset.Icc 1 (B / d)).image (fun k => d * k)).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ S, (Finset.Icc 1 (B / d)).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ d ∈ S, B / d := Finset.sum_congr rfl (fun _ _ => by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1)
  have hcard_r : (T.card : ℝ) ≤ (B : ℝ) * ∑ d ∈ S, (d : ℝ) ^ (-1 : ℝ) := by
    have h1 : (T.card : ℝ) ≤ ∑ d ∈ S, ((B / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    calc (T.card : ℝ)
        ≤ ∑ d ∈ S, ((B / d : ℕ) : ℝ) := h1
      _ ≤ ∑ d ∈ S, (B : ℝ) / (d : ℝ) := Finset.sum_le_sum (fun d _ => Nat.cast_div_le)
      _ = (B : ℝ) * ∑ d ∈ S, (d : ℝ) ^ (-1 : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun d _ => by rw [Real.rpow_neg_one, div_eq_mul_inv])
  have hsum_S : ∑ d ∈ S, (d : ℝ) ^ (-1 : ℝ) ≤ (y₁ : ℝ) ^ (-α) * ∑ d ∈ S0, (d : ℝ) ^ (-σ) := by
    have hterm : ∀ d ∈ S, (d : ℝ) ^ (-1 : ℝ) ≤ (y₁ : ℝ) ^ (-α) * (d : ℝ) ^ (-σ) := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hy_pos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast (by omega : 0 < y₁)
      have hy_le_d : (y₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.2.1
      have hsplit : (d : ℝ) ^ (-1 : ℝ) = (d : ℝ) ^ (-α) * (d : ℝ) ^ (-σ) := by
        rw [← Real.rpow_add hd_pos]; congr 1; dsimp [σ]; ring
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le _)
      rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hy_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos α) (Real.rpow_le_rpow hy_pos.le hy_le_d hα_pos.le)
    calc ∑ d ∈ S, (d : ℝ) ^ (-1 : ℝ)
        ≤ ∑ d ∈ S, (y₁ : ℝ) ^ (-α) * (d : ℝ) ^ (-σ) := Finset.sum_le_sum hterm
      _ = (y₁ : ℝ) ^ (-α) * ∑ d ∈ S, (d : ℝ) ^ (-σ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (y₁ : ℝ) ^ (-α) * ∑ d ∈ S0, (d : ℝ) ^ (-σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
          intro d hd
          simp only [S, S0, Finset.mem_filter] at hd ⊢
          exact ⟨hd.1, hd.2.2⟩
  have hS0_le : ∑ d ∈ S0, (d : ℝ) ^ (-σ) ≤ 3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12 :=
    le_trans (euler_prod_rankin_le B z₀ σ hσ_pos) (prod_inv_one_sub_rankin_le z₀ hz₀)
  calc (T.card : ℝ)
      ≤ (B : ℝ) * ∑ d ∈ S, (d : ℝ) ^ (-1 : ℝ) := hcard_r
    _ ≤ (B : ℝ) * ((y₁ : ℝ) ^ (-α) * ∑ d ∈ S0, (d : ℝ) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hsum_S (Nat.cast_nonneg _)
    _ ≤ (B : ℝ) * ((y₁ : ℝ) ^ (-α) * (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hS0_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Nat.cast_nonneg _)
    _ = (B : ℝ) * (y₁ : ℝ) ^ (-α) * (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12) := by ring

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro K hK
  have hlog_atTop : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have hll_atTop : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hev_log_div_cube : ∀ᶠ x : ℝ in atTop,
      Real.log 17 ≤ Real.log x / (Real.log (Real.log x)) ^ 3 := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)
    have h1 := hlo.bound (show (0 : ℝ) < 1 by norm_num)
    have h2 : ∀ᶠ u : ℝ in atTop, Real.log 17 ≤ u ^ ((1 : ℝ) / 4) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).eventually_ge_atTop (Real.log 17)
    have hu_ev : ∀ᶠ u : ℝ in atTop, Real.log 17 ≤ u / (Real.log u) ^ 3 := by
      filter_upwards [h1, h2, eventually_ge_atTop (Real.exp 1)] with u hu1 hu2 hue
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hue
      have hlogu_ge1 : 1 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 1) hue; rwa [Real.log_exp] at this
      have hlogu_le : Real.log u ≤ u ^ ((1 : ℝ) / 4) := by
        rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul] at hu1
        exact hu1
      have hcube : (Real.log u) ^ 3 ≤ u ^ ((3 : ℝ) / 4) := by
        calc (Real.log u) ^ 3 ≤ (u ^ ((1 : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ (by linarith) hlogu_le 3
          _ = u ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      have hprod : u ^ ((1 : ℝ) / 4) * u ^ ((3 : ℝ) / 4) = u := by
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [le_div_iff₀ (pow_pos (by linarith) 3)]
      calc Real.log 17 * (Real.log u) ^ 3
          ≤ u ^ ((1 : ℝ) / 4) * u ^ ((3 : ℝ) / 4) :=
            mul_le_mul hu2 hcube (by positivity) (by positivity)
        _ = u := hprod
    exact hlog_atTop.eventually hu_ev
  have hev_ll_big : ∀ᶠ x : ℝ in atTop, (16 * (K + 12 : ℕ) + 500 : ℝ) ≤ Real.log (Real.log x) :=
    hll_atTop.eventually_ge_atTop _
  filter_upwards [hev_log_div_cube, hev_ll_big, eventually_gt_atTop (Real.exp (Real.exp 2))] with
    x hcube hll hx_big
  have hx1 : (1 : ℝ) < x := lt_trans (by
    have h1 : (1 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h2 : Real.exp 2 < Real.exp (Real.exp 2) := Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
    linarith) hx_big
  have hx0 : 0 < x := by linarith
  have hlogx_gt2 : 2 < Real.log x := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hx_big
    rw [Real.log_exp] at h1
    have h2 : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_ge500 : (500 : ℝ) ≤ Real.log (Real.log x) := by
    have : (0 : ℝ) ≤ (16 * (K + 12 : ℕ) : ℝ) := by positivity
    linarith
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  dsimp only
  set z₀ : ℕ := ⌊x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3)⌋₊
  set y₁ : ℕ := ⌊x ^ ((1 : ℝ) / (4 * Real.log (Real.log x)))⌋₊
  have hz₀_ge16 : 16 ≤ z₀ := by
    have hexp : (17 : ℝ) ≤ x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3) := by
      rw [Real.rpow_def_of_pos hx0]
      have h1 : Real.log 17 ≤ Real.log x * ((1 : ℝ) / (Real.log (Real.log x)) ^ 3) := by
        rw [mul_one_div]; exact hcube
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by norm_num)] at h2
    exact Nat.le_floor (by linarith)
  have hpow8_ge2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / (8 * Real.log (Real.log x))) := by
    have hexp_le : (1 : ℝ) / (Real.log (Real.log x)) ^ 3 ≤ (1 : ℝ) / (8 * Real.log (Real.log x)) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      have hsq : 8 ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith only [hll_ge500]
      calc 8 * Real.log (Real.log x)
          ≤ (Real.log (Real.log x)) ^ 2 * Real.log (Real.log x) :=
            mul_le_mul_of_nonneg_right hsq hll_pos.le
        _ = (Real.log (Real.log x)) ^ 3 := by ring
    have h17 : (17 : ℝ) ≤ x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3) := by
      rw [Real.rpow_def_of_pos hx0]
      have h1 : Real.log 17 ≤ Real.log x * ((1 : ℝ) / (Real.log (Real.log x)) ^ 3) := by
        rw [mul_one_div]; exact hcube
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by norm_num)] at h2
    have hmono := Real.rpow_le_rpow_of_exponent_le hx1.le hexp_le
    linarith
  have hy₁_ge_pow8 : x ^ ((1 : ℝ) / (8 * Real.log (Real.log x))) ≤ (y₁ : ℝ) := by
    set t : ℝ := x ^ ((1 : ℝ) / (8 * Real.log (Real.log x)))
    have htsq : t ^ 2 = x ^ ((1 : ℝ) / (4 * Real.log (Real.log x))) := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1; field_simp; ring
    have hlt : t ^ 2 < (y₁ : ℝ) + 1 := by rw [htsq]; exact Nat.lt_floor_add_one _
    nlinarith only [hpow8_ge2, hlt]
  have hy₁_ge1 : 1 ≤ y₁ := by
    have : (2 : ℝ) ≤ (y₁ : ℝ) := le_trans hpow8_ge2 hy₁_ge_pow8
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (y₁ : ℝ))
  have hlogz_le : Real.log (z₀ : ℝ) ≤ Real.log x / (Real.log (Real.log x)) ^ 3 := by
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
    have hz_le : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3) := Nat.floor_le (by positivity)
    calc Real.log (z₀ : ℝ)
        ≤ Real.log (x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3)) := Real.log_le_log hz_pos hz_le
      _ = Real.log x / (Real.log (Real.log x)) ^ 3 := by
          rw [Real.log_rpow hx0]; ring
  have hlogz_pos : 0 < Real.log (z₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hlogy_ge : Real.log x / (8 * Real.log (Real.log x)) ≤ Real.log (y₁ : ℝ) := by
    calc Real.log x / (8 * Real.log (Real.log x))
        = Real.log (x ^ ((1 : ℝ) / (8 * Real.log (Real.log x)))) := by
            rw [Real.log_rpow hx0]; ring
      _ ≤ Real.log (y₁ : ℝ) := Real.log_le_log (by positivity) hy₁_ge_pow8
  have hlogz_le_logx : Real.log (z₀ : ℝ) ≤ Real.log x := by
    have h1 : (1 : ℝ) ≤ (Real.log (Real.log x)) ^ 3 := one_le_pow₀ (by linarith)
    exact le_trans hlogz_le (div_le_self hlogx_pos.le h1)
  have hdecay : (y₁ : ℝ) ^ (-(1 / (2 * Real.log (z₀ : ℝ)))) ≤
      Real.exp (-((Real.log (Real.log x)) ^ 2 / 16)) := by
    have hy_pos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast (by omega : 0 < y₁)
    rw [Real.rpow_def_of_pos hy_pos]
    apply Real.exp_le_exp.mpr
    have hquot : (Real.log (Real.log x)) ^ 2 / 16 ≤ Real.log (y₁ : ℝ) / (2 * Real.log (z₀ : ℝ)) := by
      have h1 : (Real.log x / (8 * Real.log (Real.log x))) / (2 * (Real.log x / (Real.log (Real.log x)) ^ 3)) =
          (Real.log (Real.log x)) ^ 2 / 16 := by
        field_simp; ring
      rw [← h1]
      exact div_le_div₀ (by positivity) hlogy_ge (by positivity) (mul_le_mul_of_nonneg_left hlogz_le (by norm_num))
    have heq : Real.log (y₁ : ℝ) * -(1 / (2 * Real.log (z₀ : ℝ))) = -(Real.log (y₁ : ℝ) / (2 * Real.log (z₀ : ℝ))) := by
      ring
    rw [heq]; linarith
  have hmain_factor : (y₁ : ℝ) ^ (-(1 / (2 * Real.log (z₀ : ℝ)))) *
      (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12) ≤ 1 / Real.log x ^ K := by
    have h3e24 : 3 * Real.exp 24 ≤ Real.exp 26 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      calc 3 * Real.exp 24 ≤ Real.exp 2 * Real.exp 24 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = Real.exp 26 := by rw [← Real.exp_add]; norm_num
    have hpow12 : (Real.log (z₀ : ℝ)) ^ 12 ≤ (Real.log x) ^ 12 :=
      pow_le_pow_left₀ hlogz_pos.le hlogz_le_logx 12
    have hmul_le : (y₁ : ℝ) ^ (-(1 / (2 * Real.log (z₀ : ℝ)))) *
        (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12) ≤
        Real.exp (-((Real.log (Real.log x)) ^ 2 / 16)) * (Real.exp 26 * (Real.log x) ^ 12) := by
      gcongr
    refine le_trans hmul_le ?_
    rw [le_div_iff₀ (by positivity)]
    have hpow_eq : (Real.log x) ^ 12 * (Real.log x) ^ K = Real.exp (((K + 12 : ℕ) : ℝ) * Real.log (Real.log x)) := by
      rw [← pow_add, show 12 + K = K + 12 by omega, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]
      congr 1; ring
    have hprod_eq : Real.exp (-((Real.log (Real.log x)) ^ 2 / 16)) *
        (Real.exp 26 * (Real.log x) ^ 12) * (Real.log x) ^ K =
        Real.exp (26 + ((K + 12 : ℕ) : ℝ) * Real.log (Real.log x) - (Real.log (Real.log x)) ^ 2 / 16) := by
      calc _ = Real.exp (-((Real.log (Real.log x)) ^ 2 / 16)) * Real.exp 26 *
            ((Real.log x) ^ 12 * (Real.log x) ^ K) := by ring
        _ = Real.exp (-((Real.log (Real.log x)) ^ 2 / 16)) * Real.exp 26 *
            Real.exp (((K + 12 : ℕ) : ℝ) * Real.log (Real.log x)) := by rw [hpow_eq]
        _ = Real.exp (26 + ((K + 12 : ℕ) : ℝ) * Real.log (Real.log x) - (Real.log (Real.log x)) ^ 2 / 16) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hprod_eq]
    have hneg : 26 + ((K + 12 : ℕ) : ℝ) * Real.log (Real.log x) - (Real.log (Real.log x)) ^ 2 / 16 ≤ 0 := by
      have h16 : (16 * (K + 12 : ℕ) + 500 : ℝ) = 16 * ((K + 12 : ℕ) : ℝ) + 500 := by push_cast; ring
      rw [h16] at hll
      nlinarith only [hll, hll_ge500]
    calc Real.exp (26 + ((K + 12 : ℕ) : ℝ) * Real.log (Real.log x) - (Real.log (Real.log x)) ^ 2 / 16)
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hneg
      _ = 1 := Real.exp_zero
  intro B _ _
  have hbase := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1.card_smoothPart_ge_le
    B z₀ y₁ hz₀_ge16 hy₁_ge1
  calc (((Finset.Icc 1 B).filter
        (fun n => y₁ ≤ ∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p)).card : ℝ)
      ≤ (B : ℝ) * (y₁ : ℝ) ^ (-(1 / (2 * Real.log (z₀ : ℝ)))) *
          (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12) := hbase
    _ = (B : ℝ) * ((y₁ : ℝ) ^ (-(1 / (2 * Real.log (z₀ : ℝ)))) *
          (3 * Real.exp 24 * (Real.log (z₀ : ℝ)) ^ 12)) := by ring
    _ ≤ (B : ℝ) * (1 / Real.log x ^ K) := mul_le_mul_of_nonneg_left hmain_factor (Nat.cast_nonneg _)
    _ = (B : ℝ) / Real.log x ^ K := by ring
