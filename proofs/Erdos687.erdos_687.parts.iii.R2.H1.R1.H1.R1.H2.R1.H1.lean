import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1
import Mathlib

namespace BrunLower
open Filter Finset Real
private lemma sum_by_parts_Icc (f a : ℕ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∑ k ∈ Icc k₁ k₂, (f (k + 1) - f k) * a k =
      f (k₂ + 1) * a k₂ - f k₁ * a k₁ +
        ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k) := by
  induction k₂, hk using Nat.le_induction with
  | base =>
    rw [Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k₁),
      Finset.sum_empty]
    ring
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ hm)]
    simp only [Nat.add_sub_cancel]
    ring

private lemma inv_le_log_sub_log {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hratio : ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 1 - (k : ℝ)⁻¹ := by
    rw [hcast, sub_div, div_self hk_pos.ne', one_div]
  have hexp : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp (-(k : ℝ)⁻¹) := by
    rw [hratio]
    linarith [Real.add_one_le_exp (-(k : ℝ)⁻¹)]
  have hlog := Real.log_le_log (div_pos hk1_pos hk_pos) hexp
  rw [Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_exp] at hlog
  linarith

private lemma sum_telescoping_Icc (g : ℕ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ∑ k ∈ Icc (k₁ + 1) k₂, (g k - g (k - 1)) = g k₂ - g k₁ := by
  induction k₂, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k₁), Finset.sum_empty, sub_self]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hm), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma theta_sub_theta_eq (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ q ∈ (Ioc a b).filter Nat.Prime, Real.log (q : ℝ) := by
  have hθ (n : ℕ) : Chebyshev.theta (n : ℝ) =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
    simp [Chebyshev.theta]
  rw [hθ b, hθ a]
  have hdisj : Disjoint ((Ioc 0 a).filter Nat.Prime) ((Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
    have h2 := (mem_Ioc.mp (mem_filter.mp hp₂).1).1
    omega
  have hunion : (Ioc 0 b).filter Nat.Prime =
      (Ioc 0 a).filter Nat.Prime ∪ (Ioc a b).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hp0, hpb⟩, hpp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨hp0, hpa⟩, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpb⟩, hpp⟩
    · rintro (⟨⟨hp0, hpa⟩, hpp⟩ | ⟨⟨hpa, hpb⟩, hpp⟩)
      · exact ⟨⟨hp0, hpa.trans hab⟩, hpp⟩
      · exact ⟨⟨by omega, hpb⟩, hpp⟩
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Elementary dyadic Chebyshev bound on the reciprocal prime sum over `(z, x]`. -/
lemma sum_prime_inv_Ioc_le {z x : ℕ} (hz : 10 ≤ z) (hzx : z ≤ x) :
    ∑ q ∈ (Ioc z x).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      4 + 2 * Real.log ((Nat.log 2 x : ℝ) / (Nat.log 2 z : ℝ)) := by
  let k₁ := Nat.log 2 z
  let k₂ := Nat.log 2 x
  have hk₁3 : 3 ≤ k₁ := by
    dsimp [k₁]
    exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 3 ≤ z)
  have hk₁₂ : k₁ ≤ k₂ := Nat.log_mono_right hzx
  have hz_ge : 2 ^ k₁ ≤ z := Nat.pow_log_le_self 2 (by omega)
  have hx_lt : x < 2 ^ (k₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  -- Cover `(Ioc z x).filter Nat.Prime` by dyadic blocks `(2^k, 2^(k+1)]`.
  let B : ℕ → Finset ℕ := fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hsub : (Ioc z x).filter Nat.Prime ⊆ (Icc k₁ k₂).biUnion B := by
    intro q hq
    rw [mem_filter, mem_Ioc] at hq
    have hq_lo : 2 ^ k₁ < q := lt_of_le_of_lt hz_ge hq.1.1
    have hq_hi : q ≤ 2 ^ (k₂ + 1) := le_of_lt (lt_of_le_of_lt hq.1.2 hx_lt)
    set k := Nat.log 2 (q - 1)
    have hq1_pos : q - 1 ≠ 0 := by
      have := hq.2.two_le
      omega
    have hk_lo : 2 ^ k < q := by
      have h : 2 ^ k ≤ q - 1 := Nat.pow_log_le_self 2 hq1_pos
      omega
    have hk_hi : q ≤ 2 ^ (k + 1) := by
      have h : q - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q - 1)
      omega
    have hk_ge : k₁ ≤ k := by
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hk_le : k ≤ k₂ := by
      by_contra hgt
      push Not at hgt
      have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_ge, hk_le⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, hq.2⟩⟩
  have hpw_B : (Icc k₁ k₂ : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    have hi := mem_Ioc.mp (mem_filter.mp hqi).1
    have hj := mem_Ioc.mp (mem_filter.mp hqj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hstep1 : ∑ q ∈ (Ioc z x).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      ∑ k ∈ Icc k₁ k₂, ∑ q ∈ B k, (q : ℝ)⁻¹ := by
    calc
      ∑ q ∈ (Ioc z x).filter Nat.Prime, (q : ℝ)⁻¹
          ≤ ∑ q ∈ (Icc k₁ k₂).biUnion B, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Icc k₁ k₂, ∑ q ∈ B k, (q : ℝ)⁻¹ :=
        Finset.sum_biUnion hpw_B
  let f : ℕ → ℝ := fun k => Chebyshev.theta ((2 ^ k : ℕ) : ℝ)
  let a : ℕ → ℝ := fun k => ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2)⁻¹
  have hblock (k : ℕ) (hk : k ∈ Icc k₁ k₂) :
      ∑ q ∈ B k, (q : ℝ)⁻¹ ≤ (f (k + 1) - f k) * a k := by
    have hk_ge3 : 3 ≤ k := le_trans hk₁3 (mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hden_pos : 0 < (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 := by positivity
    have hterm : ∀ q ∈ B k, (q : ℝ)⁻¹ ≤ Real.log (q : ℝ) * a k := by
      intro q hq
      have hq_lo : 2 ^ k < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.pos
      have h2k_le : (2 ^ k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo.le
      have hlog_le : (k : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ k : ℝ)) h2k_le
        rwa [Real.log_pow] at h
      have hmul : (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 ≤ (q : ℝ) * Real.log (q : ℝ) := by
        calc
          (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 = (2 ^ k : ℝ) * ((k : ℝ) * Real.log 2) := by ring
          _ ≤ (q : ℝ) * Real.log (q : ℝ) :=
            mul_le_mul h2k_le hlog_le (by positivity) hq_pos.le
      dsimp [a]
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hq_pos hden_pos]
      linarith
    calc
      ∑ q ∈ B k, (q : ℝ)⁻¹ ≤ ∑ q ∈ B k, Real.log (q : ℝ) * a k := Finset.sum_le_sum hterm
      _ = (∑ q ∈ B k, Real.log (q : ℝ)) * a k := (Finset.sum_mul _ _ _).symm
      _ = (f (k + 1) - f k) * a k := by
        congr 1
        exact (theta_sub_theta_eq (2 ^ k) (2 ^ (k + 1))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))).symm
  have hstep2 : ∑ k ∈ Icc k₁ k₂, ∑ q ∈ B k, (q : ℝ)⁻¹ ≤
      f (k₂ + 1) * a k₂ - f k₁ * a k₁ +
        ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k) := by
    rw [← sum_by_parts_Icc f a hk₁₂]
    exact Finset.sum_le_sum hblock
  -- Bound the boundary terms.
  have hfk1_nn : 0 ≤ f k₁ * a k₁ :=
    mul_nonneg (Chebyshev.theta_nonneg _) (by dsimp [a]; positivity)
  have htop : f (k₂ + 1) * a k₂ ≤ 2 := by
    have hk2_ge3 : (3 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (le_trans hk₁3 hk₁₂)
    have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k₂ + 1) : ℕ) : ℝ)) (by positivity)
    have ha_nn : 0 ≤ a k₂ := by dsimp [a]; positivity
    have h1 : f (k₂ + 1) * a k₂ ≤ Real.log 4 * ((2 ^ (k₂ + 1) : ℕ) : ℝ) * a k₂ :=
      mul_le_mul_of_nonneg_right hθ ha_nn
    have hsimp : Real.log 4 * ((2 ^ (k₂ + 1) : ℕ) : ℝ) * a k₂ = 4 / (k₂ : ℝ) := by
      dsimp [a]
      rw [hlog4, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      have h2k_ne : (2 : ℝ) ^ k₂ ≠ 0 := by positivity
      have hk2_ne : (k₂ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [hsimp] at h1
    have h43 : 4 / (k₂ : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact h1.trans h43
  -- Bound the interior sum term-by-term.
  have hinterior : ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k) ≤
      2 + 2 * Real.log ((k₂ : ℝ) / (k₁ : ℝ)) := by
    have hterm (k : ℕ) (hk : k ∈ Icc (k₁ + 1) k₂) :
        f k * (a (k - 1) - a k) ≤
          2 * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) +
            4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
      have hk4 : 4 ≤ k := by
        have := (mem_Icc.mp hk).1
        omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpow1 : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hadiff : a (k - 1) - a k =
          ((2 ^ k : ℝ) * Real.log 2)⁻¹ * (((k : ℝ) + 1) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ))) := by
        dsimp [a]
        have h2k1_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        rw [← hpow1]
        field_simp
        rw [hcast1]
        ring
      have hadiff_nn : 0 ≤ a (k - 1) - a k := by
        rw [hadiff]
        positivity
      have hθ := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ k : ℕ) : ℝ)) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hθ hadiff_nn
      have hsimp : Real.log 4 * ((2 ^ k : ℕ) : ℝ) * (a (k - 1) - a k) =
          2 * (k : ℝ)⁻¹ + 4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
        rw [hadiff, hlog4, Nat.cast_pow, Nat.cast_ofNat]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        field_simp
        rw [hcast1]
        ring
      have hfk : f k * (a (k - 1) - a k) ≤
          2 * (k : ℝ)⁻¹ + 4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) := by
        dsimp [f]
        exact hmul.trans_eq hsimp
      have hlog := inv_le_log_sub_log (by omega : 2 ≤ k)
      linarith
    calc
      ∑ k ∈ Icc (k₁ + 1) k₂, f k * (a (k - 1) - a k)
          ≤ ∑ k ∈ Icc (k₁ + 1) k₂,
              (2 * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) +
                4 * (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹)) := Finset.sum_le_sum hterm
      _ = 2 * ∑ k ∈ Icc (k₁ + 1) k₂, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) -
            4 * ∑ k ∈ Icc (k₁ + 1) k₂, ((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hneg : ∑ k ∈ Icc (k₁ + 1) k₂, (((k - 1 : ℕ) : ℝ)⁻¹ - (k : ℝ)⁻¹) =
            -(∑ k ∈ Icc (k₁ + 1) k₂, ((k : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hneg]
        ring
      _ = 2 * (Real.log (k₂ : ℝ) - Real.log (k₁ : ℝ)) + 4 * ((k₁ : ℝ)⁻¹ - (k₂ : ℝ)⁻¹) := by
        rw [sum_telescoping_Icc (fun n => Real.log (n : ℝ)) hk₁₂,
          sum_telescoping_Icc (fun n => (n : ℝ)⁻¹) hk₁₂]
        ring
      _ ≤ 2 + 2 * Real.log ((k₂ : ℝ) / (k₁ : ℝ)) := by
        have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (show 0 < k₁ by omega)
        have hk2_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (show 0 < k₂ by omega)
        have hk1_3 : (3 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁3
        have hinv1 : (k₁ : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hk1_3
        have hinv2 : 0 ≤ (k₂ : ℝ)⁻¹ := by positivity
        rw [Real.log_div hk2_pos.ne' hk1_pos.ne']
        linarith
  linarith


open Filter Finset Real

private lemma alternating_choose_sum {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((n - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : n.choose (m + 1) = (n - 1).choose m + (n - 1).choose (m + 1) := by
      have h := Nat.choose_succ_succ (n - 1) m
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] at h
      exact h
    have hpas_r : (n.choose (m + 1) : ℝ) = ((n - 1).choose m : ℝ) + ((n - 1).choose (m + 1) : ℝ) := by
      exact_mod_cast hpas
    rw [hpas_r, pow_succ (-1 : ℝ) m]
    ring

private lemma alternating_powerset_eq (B : Finset ℕ) (M : ℕ) :
    ∑ D ∈ B.powerset.filter (fun D => D.card ≤ M), (-1 : ℝ) ^ D.card =
      ∑ j ∈ Finset.range (M + 1), (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
  have hpart : B.powerset.filter (fun D => D.card ≤ M) =
      (Finset.range (M + 1)).biUnion (fun j => B.powersetCard j) := by
    ext D
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨hDB, hcard⟩
      exact ⟨D.card, by omega, hDB, rfl⟩
    · rintro ⟨j, hj, hDB, rfl⟩
      exact ⟨hDB, by omega⟩
  have hpw : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (fun j => B.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    have hi := (mem_powersetCard.mp hDi).2
    have hj := (mem_powersetCard.mp hDj).2
    exact hij (hi.symm.trans hj)
  rw [hpart, Finset.sum_biUnion hpw]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∑ D ∈ B.powersetCard j, (-1 : ℝ) ^ D.card =
      ∑ _D ∈ B.powersetCard j, (-1 : ℝ) ^ j :=
    Finset.sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

private lemma icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Icc a (b + 1) = insert (b + 1) (Icc a b) := by
  ext x
  simp only [mem_Icc, mem_insert]
  omega

private def brunPredIco (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (i : ℕ) (D : Finset ℕ) : Prop :=
  ∀ j ∈ Ico 1 i, (D ∩ Q j).card ≤ 2 * b j - 1

private instance instDecidableBrunPredIco (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (i : ℕ) :
    DecidablePred (brunPredIco Q b i) :=
  fun _ => Finset.decidableDforallFinset

private def brunPred (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (r : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i ∈ Icc 1 r, (D ∩ Q i).card ≤ 2 * b i - 1

private instance instDecidableBrunPred (Q : ℕ → Finset ℕ) (b : ℕ → ℕ) (r : ℕ) :
    DecidablePred (brunPred Q b r) :=
  fun _ => Finset.decidableDforallFinset

/-- Brun's combinatorial lower bound: for pairwise disjoint blocks `P 1, ..., P r` and
nondecreasing depths `1 ≤ b 1 ≤ b 2 ≤ ...`, restricting inclusion-exclusion to sets with
`|D ∩ (P 1 ∪ ⋯ ∪ P i)| ≤ 2 * b i - 1` yields a pointwise lower bound on `1_{B = ∅}`. -/
private lemma brun_pointwise_lower (P : ℕ → Finset ℕ) (b : ℕ → ℕ)
    (hb1 : 1 ≤ b 1) (hb_mono : ∀ i, 1 ≤ i → b i ≤ b (i + 1))
    (hdisj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j)) :
    ∀ (r : ℕ) (B : Finset ℕ), B ⊆ (Icc 1 r).biUnion P →
      ∑ D ∈ B.powerset.filter (brunPred (fun k => (Icc 1 k).biUnion P) b r),
        (-1 : ℝ) ^ D.card ≤ if B = ∅ then 1 else 0 := by
  have hb_ge1 : ∀ k, 1 ≤ k → 1 ≤ b k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hb1
    | succ m hm ih => exact ih.trans (hb_mono m hm)
  intro r
  induction r with
  | zero =>
    intro B hB
    have hBe : B = ∅ := by
      rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hB
      exact Finset.subset_empty.mp hB
    subst hBe
    have hfilt : (∅ : Finset ℕ).powerset.filter (brunPred (fun k => (Icc 1 k).biUnion P) b 0) = {∅} := by
      ext D
      simp [brunPred]
    rw [hfilt]
    simp
  | succ r ih =>
    intro B hB
    let Q : ℕ → Finset ℕ := fun k => (Icc 1 k).biUnion P
    have hQsucc : Q (r + 1) = Q r ∪ P (r + 1) := by
      dsimp [Q]
      rw [icc_succ_eq_insert (by omega : 1 ≤ r + 1), Finset.biUnion_insert,
        Finset.union_comm]
    have hQdisj : Disjoint (Q r) (P (r + 1)) := by
      rw [Finset.disjoint_left]
      intro x hxQ hxP
      rw [mem_biUnion] at hxQ
      obtain ⟨j, hj, hxj⟩ := hxQ
      have hj_mem := mem_Icc.mp hj
      exact Finset.disjoint_left.mp (hdisj j (r + 1) hj_mem.1 (by omega) (by omega)) hxj hxP
    let B' := B ∩ Q r
    let B₁ := B ∩ P (r + 1)
    have hB_union : B = B' ∪ B₁ := by
      ext x
      simp only [B', B₁, mem_union, mem_inter]
      constructor
      · intro hxB
        have hxQ := hB hxB
        change x ∈ Q (r + 1) at hxQ
        rw [hQsucc, mem_union] at hxQ
        rcases hxQ with h | h
        · exact Or.inl ⟨hxB, h⟩
        · exact Or.inr ⟨hxB, h⟩
      · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
    by_cases hB₁_empty : B₁ = ∅
    · have hBeq : B = B' := by rw [hB_union, hB₁_empty, Finset.union_empty]
      have hB_sub : B ⊆ Q r := by
        rw [hBeq]
        exact Finset.inter_subset_right
      have hfilt_eq :
          B.powerset.filter (brunPred Q b (r + 1)) =
          B.powerset.filter (brunPred Q b r) := by
        ext D
        simp only [mem_filter, mem_powerset, brunPred]
        constructor
        · rintro ⟨hDB, hall⟩
          exact ⟨hDB, fun i hi => hall i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (Nat.le_succ r)⟩)⟩
        · rintro ⟨hDB, hall⟩
          refine ⟨hDB, fun i hi => ?_⟩
          have hi' := mem_Icc.mp hi
          by_cases hir : i ≤ r
          · exact hall i (mem_Icc.mpr ⟨hi'.1, hir⟩)
          · have hieq : i = r + 1 := by omega
            subst hieq
            have hDsub : D ⊆ Q r := hDB.trans hB_sub
            have hDQ : D ∩ Q (r + 1) = D := by
              rw [hQsucc]
              exact Finset.inter_eq_left.mpr (hDsub.trans Finset.subset_union_left)
            rw [hDQ]
            by_cases hr0 : r = 0
            · subst hr0
              have hDe : D = ∅ := by
                dsimp [Q] at hDsub
                rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hDsub
                exact Finset.subset_empty.mp hDsub
              subst hDe
              simp only [Finset.card_empty]
              exact Nat.zero_le _
            · have hr1 : 1 ≤ r := by omega
              have hDr := hall r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
              rw [Finset.inter_eq_left.mpr hDsub] at hDr
              have hbm := hb_mono r hr1
              omega
      change ∑ D ∈ B.powerset.filter (brunPred Q b (r + 1)),
          (-1 : ℝ) ^ D.card ≤ _
      rw [hfilt_eq]
      exact ih B hB_sub
    · have hB₁_ne : B₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₁_empty
      have hB_ne : B ≠ ∅ := by
        intro h
        obtain ⟨x, hx⟩ := hB₁_ne
        simp [B₁, h] at hx
      rw [if_neg hB_ne]
      let M := 2 * b (r + 1) - 1
      have hM_odd : (-1 : ℝ) ^ M = -1 := by
        have hbr1 : 1 ≤ b (r + 1) := hb_ge1 (r + 1) (by omega)
        have hMeq : M = 2 * (b (r + 1) - 1) + 1 := by dsimp [M]; omega
        rw [hMeq, pow_succ, pow_mul]
        norm_num
      let F_prev := B'.powerset.filter (brunPred Q b r)
      let F_full := B.powerset.filter (brunPred Q b (r + 1))
      let S_sig := F_prev.sigma fun D' => B₁.powerset.filter (fun D₁ => D₁.card ≤ M - D'.card)
      have hD'_le_M : ∀ D' ∈ F_prev, D'.card ≤ M := by
        intro D' hD'
        have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
        by_cases hr0 : r = 0
        · subst hr0
          dsimp [Q] at hD'sub
          rw [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.biUnion_empty] at hD'sub
          rw [Finset.subset_empty.mp hD'sub]
          simp [M]
        · have hr1 : 1 ≤ r := by omega
          have h := (mem_filter.mp hD').2 r (mem_Icc.mpr ⟨hr1, le_rfl⟩)
          rw [Finset.inter_eq_left.mpr hD'sub] at h
          have hbm := hb_mono r hr1
          dsimp [M]
          omega
      have hbij : ∑ D ∈ F_full, (-1 : ℝ) ^ D.card =
          ∑ x ∈ S_sig, (-1 : ℝ) ^ (x.1 ∪ x.2).card := by
        refine (Finset.sum_nbij (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_sigma] at hx
          obtain ⟨hD', hD₁⟩ := hx
          have hD'p := mem_filter.mp hD'
          have hD₁p := mem_filter.mp hD₁
          have hD'B' : x.1 ⊆ B' := mem_powerset.mp hD'p.1
          have hD₁B₁ : x.2 ⊆ B₁ := mem_powerset.mp hD₁p.1
          have hdisj_x : Disjoint x.1 x.2 :=
            Disjoint.mono (hD'B'.trans Finset.inter_subset_right)
              (hD₁B₁.trans Finset.inter_subset_right) hQdisj
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun i hi => ?_⟩
          · rw [hB_union]
            exact Finset.union_subset_union hD'B' hD₁B₁
          · have hi' := mem_Icc.mp hi
            by_cases hir : i ≤ r
            · have hQi_sub : Q i ⊆ Q r :=
                Finset.biUnion_subset_biUnion_of_subset_left P
                  (Finset.Icc_subset_Icc_right hir)
              have hdisj_2 : Disjoint x.2 (Q i) :=
                (Disjoint.mono (hD₁B₁.trans Finset.inter_subset_right) hQi_sub hQdisj.symm)
              have hinter : (x.1 ∪ x.2) ∩ Q i = x.1 ∩ Q i := by
                rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj_2,
                  Finset.union_empty]
              rw [hinter]
              exact hD'p.2 i (mem_Icc.mpr ⟨hi'.1, hir⟩)
            · have hieq : i = r + 1 := by omega
              subst hieq
              have hsub_Q : x.1 ∪ x.2 ⊆ Q (r + 1) := by
                rw [hQsucc]
                exact Finset.union_subset_union (hD'B'.trans Finset.inter_subset_right)
                  (hD₁B₁.trans Finset.inter_subset_right)
              rw [Finset.inter_eq_left.mpr hsub_Q, Finset.card_union_of_disjoint hdisj_x]
              have h1 := hD'_le_M x.1 hD'
              have h2 : x.2.card ≤ M - x.1.card := hD₁p.2
              change x.1.card + x.2.card ≤ M
              omega
        · intro x hx y hy hxy
          rw [mem_coe, mem_sigma] at hx hy
          have hx1 : x.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hx.1).1).trans Finset.inter_subset_right
          have hx2 : x.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hx.2).1).trans Finset.inter_subset_right
          have hy1 : y.1 ⊆ Q r := (mem_powerset.mp (mem_filter.mp hy.1).1).trans Finset.inter_subset_right
          have hy2 : y.2 ⊆ P (r + 1) := (mem_powerset.mp (mem_filter.mp hy.2).1).trans Finset.inter_subset_right
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q r) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQdisj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQdisj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P (r + 1)) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQdisj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQdisj),
              Finset.empty_union] using this
          exact Sigma.ext heq1 (heq_of_eq heq2)
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDB : D ⊆ B := mem_powerset.mp hDp.1
          let D' := D ∩ Q r
          let D₁ := D ∩ P (r + 1)
          have hD_eq : D' ∪ D₁ = D := by
            ext z
            simp only [D', D₁, mem_union, mem_inter]
            constructor
            · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
            · intro hz
              have hzQ : z ∈ Q (r + 1) := hB (hDB hz)
              rw [hQsucc, mem_union] at hzQ
              rcases hzQ with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
          have hD'mem : D' ∈ F_prev := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), fun i hi => ?_⟩
            have hi' := mem_Icc.mp hi
            have hQi_sub : Q i ⊆ Q r :=
              Finset.biUnion_subset_biUnion_of_subset_left P (Finset.Icc_subset_Icc_right hi'.2)
            have hinter : D' ∩ Q i = D ∩ Q i := by
              dsimp [D']
              rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQi_sub]
            rw [hinter]
            exact hDp.2 i (mem_Icc.mpr ⟨hi'.1, hi'.2.trans (Nat.le_succ r)⟩)
          have hD₁mem : D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card) := by
            refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.inter_subset_inter_right hDB), ?_⟩
            have hdisj_D : Disjoint D' D₁ :=
              Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hQdisj
            have htot := hDp.2 (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
            have hDQ : D ∩ Q (r + 1) = D := Finset.inter_eq_left.mpr (hDB.trans hB)
            rw [hDQ, ← hD_eq, Finset.card_union_of_disjoint hdisj_D] at htot
            change D₁.card ≤ M - D'.card
            dsimp [M]
            omega
          exact ⟨⟨D', D₁⟩, mem_coe.mpr (mem_sigma.mpr ⟨hD'mem, hD₁mem⟩), hD_eq⟩
        · intro _ _
          rfl
      change ∑ D ∈ F_full, (-1 : ℝ) ^ D.card ≤ 0
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_nonpos fun D' hD' => ?_
      have hD'sub : D' ⊆ Q r := (mem_powerset.mp (mem_filter.mp hD').1).trans Finset.inter_subset_right
      have hfactor : ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card),
          (-1 : ℝ) ^ (D' ∪ D₁).card =
          (-1 : ℝ) ^ D'.card *
            ∑ D₁ ∈ B₁.powerset.filter (fun E => E.card ≤ M - D'.card), (-1 : ℝ) ^ D₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D₁ hD₁ => ?_
        have hD₁sub : D₁ ⊆ P (r + 1) :=
          (mem_powerset.mp (mem_filter.mp hD₁).1).trans Finset.inter_subset_right
        have hdisj_D : Disjoint D' D₁ := Disjoint.mono hD'sub hD₁sub hQdisj
        rw [Finset.card_union_of_disjoint hdisj_D, pow_add]
      rw [hfactor, alternating_powerset_eq,
        alternating_choose_sum (Finset.card_pos.mpr hB₁_ne), ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (hD'_le_M D' hD'), hM_odd]
      have hnn : (0 : ℝ) ≤ ((B₁.card - 1).choose (M - D'.card) : ℝ) := Nat.cast_nonneg _
      linarith

/-- Counting elements of `[1, y]` in a fixed residue class modulo `d > 0` has error at most `1`. -/
private lemma count_modEq_Icc_error {d : ℕ} (hd : 0 < d) (k y : ℕ) :
    |(((Icc 1 y).filter fun m => m ≡ k [MOD d]).card : ℝ) - (y : ℝ) / (d : ℝ)| ≤ 1 := by
  let r := k % d
  let r' := if r = 0 then d else r
  have hr_lt : r < d := Nat.mod_lt k hd
  have hr'1 : 1 ≤ r' := by
    dsimp [r', r]
    split_ifs <;> omega
  have hr'd : r' ≤ d := by
    dsimp [r', r]
    split_ifs <;> omega
  have hr'mod : r' % d = r := by
    dsimp [r', r]
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt hr_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hyr : y < r'
  · have hemp : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      have hmod : m % d = r := hm.2
      have hm_lt : m < d := by omega
      have hmr : m = r := by rwa [Nat.mod_eq_of_lt hm_lt] at hmod
      dsimp [r'] at hyr
      split_ifs at hyr with h0
      · omega
      · omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    rw [div_le_one hd_pos]
    exact_mod_cast (show y ≤ d by omega)
  · push Not at hyr
    let q := (y - r') / d
    have hcard : ((Icc 1 y).filter fun m => m ≡ k [MOD d]).card = q + 1 := by
      have himg : ((Icc 1 y).filter fun m => m ≡ k [MOD d]) =
          (Finset.range (q + 1)).image (fun j => j * d + r') := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hm1, hmy⟩, hmod⟩
          have hmd : m % d = r := hmod
          have hmr' : r' ≤ m := by
            by_contra hlt
            push Not at hlt
            have hm_lt_d : m < d := by omega
            have := Nat.mod_eq_of_lt hm_lt_d
            dsimp [r'] at hlt
            split_ifs at hlt with h0 <;> omega
          have hdvd : d ∣ m - r' := by
            have h1 : m ≡ r' [MOD d] := hmod.trans (Nat.ModEq.symm (by
              change r' % d = k % d
              exact hr'mod))
            exact (Nat.modEq_iff_dvd' hmr').mp h1.symm
          obtain ⟨j, hj⟩ := hdvd
          have hmeq : j * d + r' = m := by
            rw [Nat.mul_comm]
            omega
          refine ⟨j, ?_, hmeq⟩
          have hj_le : j ≤ q := by
            dsimp [q]
            exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
          omega
        · rintro ⟨j, hj, rfl⟩
          have hj_le : j ≤ q := by omega
          have hmul : j * d ≤ y - r' := by
            have hqmul : q * d ≤ y - r' := Nat.div_mul_le_self (y - r') d
            exact (Nat.mul_le_mul_right d hj_le).trans hqmul
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          change (j * d + r') % d = k % d
          rw [Nat.mul_add_mod_self_right, hr'mod]
      rw [himg, Finset.card_image_of_injective _ (fun j₁ j₂ h => by
        have := Nat.add_right_cancel h
        exact Nat.eq_of_mul_eq_mul_right hd this), Finset.card_range]
    rw [hcard, abs_le]
    have hlo_nat : q * d ≤ y := (Nat.div_mul_le_self (y - r') d).trans (Nat.sub_le y r')
    have hhi_nat : y < (q + 2) * d := by
      have hlt : y - r' < (q + 1) * d := by
        dsimp [q]
        rw [Nat.add_mul, Nat.one_mul]
        have hdm : ((y - r') / d) * d + (y - r') % d = y - r' := by
          rw [Nat.mul_comm]
          exact Nat.div_add_mod (y - r') d
        have := Nat.mod_lt (y - r') hd
        omega
      rw [show q + 2 = (q + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hlo : (q : ℝ) ≤ (y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast hlo_nat
    have hhi : (y : ℝ) / (d : ℝ) ≤ (q : ℝ) + 2 := by
      rw [div_le_iff₀ hd_pos]
      have : (y : ℝ) < ((q + 2 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hhi_nat
      push_cast at this
      linarith
    push_cast
    constructor <;> linarith

private lemma finset_prod_dvd_of_nat_coprime {D : Finset ℕ} {n : ℕ}
    (hcop : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id))
    (hdvd : ∀ p ∈ D, p ∣ n) : (∏ p ∈ D, p) ∣ n := by
  induction D using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have hcop_s : Set.Pairwise (s : Set ℕ) (Function.onFun Nat.Coprime id) :=
      hcop.mono fun x hx => Finset.mem_coe.mpr (Finset.mem_cons_of_mem (Finset.mem_coe.mp hx))
    have hs_dvd : (∏ p ∈ s, p) ∣ n := ih hcop_s (fun p hp => hdvd p (Finset.mem_cons_of_mem hp))
    have ha_dvd : a ∣ n := hdvd a (Finset.mem_cons_self a s)
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        hcop (Finset.mem_coe.mpr (Finset.mem_cons_self a s))
          (Finset.mem_coe.mpr (Finset.mem_cons_of_mem hp))
          (fun heq => has (heq ▸ hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

/-- Chinese remainder theorem count of simultaneous residue hits in `[1, y]`. -/
private lemma crt_count_sub_div_le_one {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime)
    (a : ℕ → ℕ) (y : ℕ) :
    |(((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
      (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤ 1 := by
  let d := ∏ p ∈ D, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hD p hp).pos
  have hs : ∀ p ∈ D, id p ≠ 0 := fun p hp => (hD p hp).ne_zero
  have pp : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hD p hp) (hD q hq)).2 hpq
  let k := Nat.chineseRemainderOfFinset a id D hs pp
  have hfilt : ((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]) =
      ((Icc 1 y).filter fun m => m ≡ (k : ℕ) [MOD d]) := by
    ext m
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hm
      have hmk : ∀ p ∈ D, m ≡ (k : ℕ) [MOD p] := fun p hp => (hm p hp).trans (k.2 p hp).symm
      rcases le_total (k : ℕ) m with hle | hle
      · apply Nat.ModEq.symm
        apply (Nat.modEq_iff_dvd' hle).mpr
        refine finset_prod_dvd_of_nat_coprime pp fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hmk p hp).symm
      · apply (Nat.modEq_iff_dvd' hle).mpr
        refine finset_prod_dvd_of_nat_coprime pp fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hmk p hp)
    · intro hmd p hp
      have hpd : p ∣ d := Finset.dvd_prod_of_mem id hp
      exact (hmd.of_dvd hpd).trans (k.2 p hp)
  have hprod : (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹) = (y : ℝ) / (d : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    dsimp [d]
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hfilt, hprod]
  exact count_modEq_Icc_error hd_pos k y

private lemma eulerProd_eq_powerset_sum (S : Finset ℕ) :
    ∏ p ∈ S, (1 - (p : ℝ)⁻¹) =
      ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
  have h1 : ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = ∏ p ∈ S, (-(p : ℝ)⁻¹ + 1) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

private lemma eulerProd_pos_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
  have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith

private lemma eulerProd_ge_inv {z : ℕ} (hz : 1 ≤ z) :
    (z : ℝ)⁻¹ ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have htele : ∏ n ∈ Icc 2 z, (1 - (n : ℝ)⁻¹) = (z : ℝ)⁻¹ := by
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      push_cast
      field_simp
      ring
  rw [← htele]
  have hsub : (range (z + 1)).filter Nat.Prime ⊆ Icc 2 z := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, by omega⟩
  rw [← Finset.prod_sdiff hsub]
  have hle1 : ∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hn).1).1
      have hinv : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn2
      linarith
    · intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      linarith
  have hpos : 0 ≤ ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2).le
  calc
    (∏ n ∈ Icc 2 z \ (range (z + 1)).filter Nat.Prime, (1 - (n : ℝ)⁻¹)) *
        (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
        ≤ 1 * (∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right hle1 hpos
    _ = _ := one_mul _

private lemma one_sub_inv_inv_le_exp_two {p : ℕ} (hp : 2 ≤ p) :
    (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp (2 * (p : ℝ)⁻¹) := by
  set u : ℝ := (p : ℝ)⁻¹
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hu_pos : 0 < u := inv_pos.mpr hp_pos
  have hu_le : u ≤ 1 / 2 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    simpa [u, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2
  have h1u_pos : 0 < 1 - u := by linarith
  have hquad : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp h1u_pos.le)
  rw [inv_eq_one_div, div_le_iff₀ h1u_pos]
  linarith

/-- Rankin's trick bound on the tail of reciprocal products over subsets of size `≥ m`. -/
private lemma brun_tail_bound (Q : Finset ℕ) (m : ℕ) :
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
  have h1 : ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹) ≤
      Real.exp (-(m : ℝ)) *
        ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
    rw [Finset.mul_sum]
    calc
      ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
          ≤ ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card),
              Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hmD : (m : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast (mem_filter.mp hD).2
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul, mul_one,
          ← mul_assoc, ← Real.exp_add]
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) :=
          Real.one_le_exp (by linarith)
        have hprod_nn : 0 ≤ ∏ p ∈ D, (p : ℝ)⁻¹ := Finset.prod_nonneg fun _ _ => by positivity
        calc
          ∏ p ∈ D, (p : ℝ)⁻¹ = 1 * ∏ p ∈ D, (p : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ Real.exp (-(m : ℝ) + (D.card : ℝ)) * ∏ p ∈ D, (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hexp_ge1 hprod_nn
      _ ≤ ∑ D ∈ Q.powerset, Real.exp (-(m : ℝ)) * (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
        positivity
  have h2 : ∑ D ∈ Q.powerset, (∏ p ∈ D, (Real.exp 1 * (p : ℝ)⁻¹)) =
      ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) := by
    have hadd := Finset.prod_add (fun p : ℕ => Real.exp 1 * (p : ℝ)⁻¹) (fun _ => (1 : ℝ)) Q
    have hcomm : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) =
        ∏ p ∈ Q, (Real.exp 1 * (p : ℝ)⁻¹ + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, hadd]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.prod_const_one, mul_one]
  have h3 : ∏ p ∈ Q, (1 + Real.exp 1 * (p : ℝ)⁻¹) ≤
      Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p _; linarith [Real.add_one_le_exp (Real.exp 1 * (p : ℝ)⁻¹)]
  calc
    ∑ D ∈ Q.powerset.filter (fun D => m ≤ D.card), (∏ p ∈ D, (p : ℝ)⁻¹)
        ≤ Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) :=
      h1.trans (mul_le_mul_of_nonneg_left (h2.le.trans h3) (by positivity))
    _ = Real.exp (-(m : ℝ) + Real.exp 1 * ∑ p ∈ Q, (p : ℝ)⁻¹) := (Real.exp_add _ _).symm

/-- Distinct finite sets of primes have distinct products. -/
private lemma prime_finset_prod_injOn (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (P.powerset : Set (Finset ℕ)) := by
  intro D₁ hD₁ D₂ hD₂ heq
  have hD₁p : ∀ p ∈ D₁, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₁) hp)
  have hD₂p : ∀ p ∈ D₂, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_coe.mp hD₂) hp)
  dsimp only at heq
  ext p
  constructor
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₂, q := by
      rw [← heq]
      exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₁p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₂p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₁p p hp).ne_one
    rwa [hpeq]
  · intro hp
    have hdvd : p ∣ ∏ q ∈ D₁, q := by
      rw [heq]
      exact Finset.dvd_prod_of_mem id hp
    obtain ⟨q, hq, hpq⟩ := ((hD₂p p hp).prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = q := ((hD₁p q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hD₂p p hp).ne_one
    rwa [hpeq]

/-- Summation by parts bound for Brun's dyadic block exponents. -/
private lemma brun_dyadic_weight_bound (b K : ℕ) :
    ∀ r : ℕ, 1 ≤ r →
      ((2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1)) +
        ∑ i ∈ Icc 1 (r - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
      (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    have hm1 : 1 ≤ m := hm
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have hnotmem : m ∉ Icc 1 (m - 1) := by
      simp only [mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    have hsum_eq : ∑ i ∈ Icc 1 (m - 1), ((2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i) =
        (2 * b + 4 * K : ℝ) - (2 * K : ℝ) / (2 : ℝ) ^ (m - 1) -
          ((2 * b + 2 * K * m : ℝ) / (2 : ℝ) ^ (m - 1)) := by
      linarith
    rw [hsum_eq, hpow]
    have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma geom_half_sum_le_one (r : ℕ) :
    ∑ i ∈ Icc 1 r, ((1 / 2 : ℝ) ^ i) ≤ 1 := by
  have heq : ∀ n : ℕ, ∑ i ∈ Icc 1 n, ((1 / 2 : ℝ) ^ i) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, pow_succ]
      ring
  rw [heq r]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith

private lemma pow_four_div_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 / 256 ≤ Real.exp x := by
  have h1 : x / 4 ≤ 1 + x / 4 := by linarith
  have h2 : 1 + x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h3 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
  rw [← Real.exp_nat_mul] at h3
  have hexp : (4 : ℕ) * (x / 4) = x := by push_cast; ring
  rw [hexp] at h3
  have hpow : (x / 4) ^ 4 = x ^ 4 / 256 := by ring
  rwa [hpow] at h3

/-- Reciprocal prime sum over `(cut, z]` for Brun's doubly-exponential cutoff `cut i`. -/
private lemma brun_block_recip_sum_le {z i : ℕ} (hz : 16 ≤ z) (hi : 1 ≤ i) :
    let L := Nat.log 2 z + 1
    let c := min z (2 ^ (L / 2 ^ i))
    ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤ 18 + 2 * (i : ℝ) := by
  intro L c
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have hc_eq : c = 2 ^ (L / 2 ^ i) := by
    dsimp [c]
    apply min_eq_right
    have hdiv : L / 2 ^ i ≤ L - 1 := by
      have h2i : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hq : L / 2 ^ i ≤ L / 2 := Nat.div_le_div_left h2i (by norm_num)
      omega
    have h1 : 2 ^ (L / 2 ^ i) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hdiv
    have h2 : 2 ^ (L - 1) ≤ z := by
      have hsub : L - 1 = Nat.log 2 z := Nat.add_sub_cancel _ 1
      rw [hsub]
      exact Nat.pow_log_le_self 2 (by omega)
    exact h1.trans h2
  have hc_le_z : c ≤ z := min_le_left _ _
  by_cases hc10 : 10 ≤ c
  · have hbase := sum_prime_inv_Ioc_le hc10 hc_le_z
    have hlogc : Nat.log 2 c = L / 2 ^ i := by
      rw [hc_eq, Nat.log_pow (by norm_num : 1 < 2)]
    have hlogc_ge3 : 3 ≤ Nat.log 2 c :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 3 ≤ c)
    have hratio : (Nat.log 2 z : ℝ) / (Nat.log 2 c : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      have hlogc_pos : (0 : ℝ) < (Nat.log 2 c : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 c by omega)
      rw [div_le_iff₀ hlogc_pos]
      have hnat : Nat.log 2 z ≤ 2 ^ (i + 1) * Nat.log 2 c := by
        rw [hlogc, pow_succ, Nat.mul_assoc]
        have hdm := Nat.div_add_mod L (2 ^ i)
        have hmod := Nat.mod_lt L (Nat.two_pow_pos i)
        have hq1 : 1 ≤ L / 2 ^ i := by omega
        have hL_le : L ≤ 2 ^ i * (L / 2 ^ i + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have h2q : L / 2 ^ i + 1 ≤ 2 * (L / 2 ^ i) := by omega
        have h1 : L ≤ 2 ^ i * (2 * (L / 2 ^ i)) := hL_le.trans (Nat.mul_le_mul_left _ h2q)
        exact (Nat.le_succ (Nat.log 2 z)).trans h1
      exact_mod_cast hnat
    have hlogz_pos : (0 : ℝ) < (Nat.log 2 z : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 z by omega)
    have hlogc_pos : (0 : ℝ) < (Nat.log 2 c : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 c by omega)
    have hlog_mono : Real.log ((Nat.log 2 z : ℝ) / (Nat.log 2 c : ℝ)) ≤
        Real.log ((2 : ℝ) ^ (i + 1)) :=
      Real.log_le_log (div_pos hlogz_pos hlogc_pos) hratio
    rw [Real.log_pow] at hlog_mono
    have hlog_le : ((i + 1 : ℕ) : ℝ) * Real.log 2 ≤ (i : ℝ) + 1 := by
      push_cast
      nlinarith
    linarith
  · push Not at hc10
    have hdiv_le3 : L / 2 ^ i ≤ 3 := by
      by_contra hgt
      push Not at hgt
      have hpow : 2 ^ 4 ≤ 2 ^ (L / 2 ^ i) := Nat.pow_le_pow_right (by norm_num) hgt
      rw [← hc_eq] at hpow
      omega
    have hL_lt : L < 2 ^ (i + 2) := by
      have hdm := Nat.div_add_mod L (2 ^ i)
      have hmod := Nat.mod_lt L (Nat.two_pow_pos i)
      have hmul : 2 ^ i * (L / 2 ^ i) ≤ 2 ^ i * 3 := Nat.mul_le_mul_left _ hdiv_le3
      have hpow : 2 ^ (i + 2) = 2 ^ i * 4 := by rw [pow_add]; norm_num
      omega
    have hsplit : (Ioc c z).filter Nat.Prime ⊆
        (range 11).filter Nat.Prime ∪ (Ioc 10 z).filter Nat.Prime := by
      intro q hq
      rw [mem_filter, mem_Ioc] at hq
      rw [mem_union, mem_filter, mem_filter, mem_range, mem_Ioc]
      by_cases hq10 : q ≤ 10
      · exact Or.inl ⟨by omega, hq.2⟩
      · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have hdisj_sp : Disjoint ((range 11).filter Nat.Prime) ((Ioc 10 z).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := mem_range.mp (mem_filter.mp hp1).1
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hsum_split : ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹ ≤
        ∑ q ∈ (range 11).filter Nat.Prime, (q : ℝ)⁻¹ +
          ∑ q ∈ (Ioc 10 z).filter Nat.Prime, (q : ℝ)⁻¹ := by
      calc
        ∑ q ∈ (Ioc c z).filter Nat.Prime, (q : ℝ)⁻¹
            ≤ ∑ q ∈ (range 11).filter Nat.Prime ∪ (Ioc 10 z).filter Nat.Prime, (q : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)
        _ = _ := Finset.sum_union hdisj_sp
    have hsmall : ∑ q ∈ (range 11).filter Nat.Prime, (q : ℝ)⁻¹ ≤ 10 := by
      calc
        ∑ q ∈ (range 11).filter Nat.Prime, (q : ℝ)⁻¹
            ≤ ∑ _q ∈ (range 11).filter Nat.Prime, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.one_le
          exact inv_le_one_of_one_le₀ hq1
        _ = (((range 11).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ 10 := by
          have hcard : ((range 11).filter Nat.Prime).card ≤ 10 := by decide
          exact_mod_cast hcard
    have hbig := sum_prime_inv_Ioc_le
      (show 10 ≤ 10 by norm_num) (by omega : 10 ≤ z)
    have hlog10 : Nat.log 2 10 = 3 := by decide
    have hratio : (Nat.log 2 z : ℝ) / (Nat.log 2 10 : ℝ) ≤ (2 : ℝ) ^ (i + 2) := by
      rw [hlog10]
      have h1 : (Nat.log 2 z : ℝ) ≤ (2 : ℝ) ^ (i + 2) := by
        have : Nat.log 2 z ≤ 2 ^ (i + 2) := by dsimp [L] at hL_lt; omega
        exact_mod_cast this
      have h2 : (Nat.log 2 z : ℝ) / (3 : ℝ) ≤ (Nat.log 2 z : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by norm_num)
      exact h2.trans h1
    have hlogz_pos : (0 : ℝ) < (Nat.log 2 z : ℝ) := by exact_mod_cast (show 0 < Nat.log 2 z by omega)
    have hlog10_pos : (0 : ℝ) < (Nat.log 2 10 : ℝ) := by rw [hlog10]; norm_num
    have hlog_mono : Real.log ((Nat.log 2 z : ℝ) / (Nat.log 2 10 : ℝ)) ≤
        Real.log ((2 : ℝ) ^ (i + 2)) :=
      Real.log_le_log (div_pos hlogz_pos hlog10_pos) hratio
    rw [Real.log_pow] at hlog_mono
    have hlog_le : ((i + 2 : ℕ) : ℝ) * Real.log 2 ≤ (i : ℝ) + 2 := by
      push_cast
      nlinarith
    linarith

/-- Product bound for every divisor set `D` retained in Brun's combinatorial sieve. -/
private lemma brun_prod_le {z b K : ℕ} (hz : 16 ≤ z) (_hb : 1 ≤ b)
    (D : Finset ℕ) (hD_sub : D ⊆ (range (z + 1)).filter Nat.Prime)
    (hD_brun :
      let L := Nat.log 2 z + 1
      let r := Nat.log 2 L + 1
      let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
      ∀ i ∈ Icc 1 r, (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i) - 1) :
    ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := by
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  have hL_ge5 : 5 ≤ L := by
    dsimp [L]
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 4 ≤ z)
    omega
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [cut]
      rw [if_pos rfl]
      split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]
      rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hcut_le_pow : ∀ i : ℕ, cut i ≤ 2 ^ (L / 2 ^ i) := by
    intro i
    dsimp [cut]
    split_ifs with h0
    · subst h0
      rw [pow_zero, Nat.div_one]
      exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z)
    · exact min_le_right _ _
  have hP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint P := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega)
      omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega)
      omega
  have hP_union : ∀ k ≤ r, (Icc 1 k).biUnion P = (Ioc (cut k) z).filter Nat.Prime := by
    intro k hk
    induction k with
    | zero =>
      simp [cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert,
        hm (by omega)]
      ext p
      simp only [P, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hD_part : D = (Icc 1 r).biUnion (fun i => D ∩ P i) := by
    have hfull : (range (z + 1)).filter Nat.Prime = (Icc 1 r).biUnion P := by
      rw [hP_union r le_rfl, hcut_r]
      ext p
      simp only [mem_filter, mem_range, mem_Ioc]
      constructor
      · rintro ⟨hpz, hpp⟩
        exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
      · rintro ⟨⟨_, hpz⟩, hpp⟩
        exact ⟨by omega, hpp⟩
    rw [← Finset.inter_biUnion, ← hfull, Finset.inter_eq_left.mpr hD_sub]
  have hDP_disj : (Icc 1 r : Set ℕ).PairwiseDisjoint (fun i => D ∩ P i) := by
    intro i hi j hj hij
    rw [Function.onFun]
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hP_disj hi hj hij)
  have hprod_bound : ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := by
    conv_lhs => rw [hD_part]
    rw [Finset.prod_biUnion hDP_disj, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun i _ => ?_
    calc
      ∏ p ∈ D ∩ P i, p ≤ ∏ _p ∈ D ∩ P i, 2 ^ (L / 2 ^ (i - 1)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have hp_le : p ≤ cut (i - 1) := (mem_Ioc.mp (mem_filter.mp (mem_inter.mp hp).2).1).2
        exact hp_le.trans (hcut_le_pow (i - 1))
      _ = (2 ^ (L / 2 ^ (i - 1))) ^ (D ∩ P i).card := Finset.prod_const _
      _ = 2 ^ ((D ∩ P i).card * (L / 2 ^ (i - 1))) := by rw [← pow_mul, Nat.mul_comm]
  -- Bound the natural-number exponent via summation by parts in `ℝ`.
  let N : ℕ → ℝ := fun k => ((D ∩ (Ioc (cut k) z).filter Nat.Prime).card : ℝ)
  have hN0 : N 0 = 0 := by simp [N, cut]
  have hN_step : ∀ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) = N i - N (i - 1) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have hdisj_i : Disjoint (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) (D ∩ P i) := by
      rw [← hP_union (i - 1) (by omega), Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_inter.mp hp1).2
      have h2 := (mem_inter.mp hp2).2
      rw [mem_biUnion] at h1
      obtain ⟨j, hj, hpj⟩ := h1
      have hj' := mem_Icc.mp hj
      exact Finset.disjoint_left.mp
        (hP_disj (mem_coe.mpr (mem_Icc.mpr ⟨hj'.1, by omega⟩)) (mem_coe.mpr hi) (by omega)) hpj h2
    have hunion_i : D ∩ (Ioc (cut i) z).filter Nat.Prime =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime) ∪ (D ∩ P i) := by
      rw [← hP_union i hi'.2, ← hP_union (i - 1) (by omega)]
      have hIcc : Icc 1 i = insert i (Icc 1 (i - 1)) := by
        ext j
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, Finset.biUnion_insert, Finset.inter_union_distrib_left, Finset.union_comm]
    have hcard_add : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card =
        (D ∩ (Ioc (cut (i - 1)) z).filter Nat.Prime).card + (D ∩ P i).card := by
      rw [hunion_i, Finset.card_union_of_disjoint hdisj_i]
    have hcard_r : N i = N (i - 1) + ((D ∩ P i).card : ℝ) := by
      dsimp [N]
      exact_mod_cast hcard_add
    linarith
  have hN_le : ∀ i ∈ Icc 1 r, N i ≤ (2 * b + 2 * K * i : ℝ) := by
    intro i hi
    have h : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i) - 1 := hD_brun i hi
    have hle : (D ∩ (Ioc (cut i) z).filter Nat.Prime).card ≤ 2 * (b + K * i) :=
      h.trans (Nat.sub_le _ _)
    have hle_r : N i ≤ ((2 * (b + K * i) : ℕ) : ℝ) := by
      dsimp [N]
      exact_mod_cast hle
    push_cast at hle_r
    linarith
  have hexp_real : ((∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) : ℕ) : ℝ) ≤
      ((2 * b + 4 * K) * L : ℝ) := by
    push_cast
    have h1 : ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤
        ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hN_step i hi]
      have hnn : 0 ≤ N i - N (i - 1) := by rw [← hN_step i hi]; exact Nat.cast_nonneg _
      have hdiv : ((L / 2 ^ (i - 1) : ℕ) : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ (i - 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self L (2 ^ (i - 1))
      exact mul_le_mul_of_nonneg_left hdiv hnn
    have hsbp : ∑ i ∈ Icc 1 r, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
        (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) := by
      have htele : ∀ n : ℕ, 1 ≤ n →
          ∑ i ∈ Icc 1 n, (N i - N (i - 1)) * ((L : ℝ) / (2 : ℝ) ^ (i - 1)) =
          (L : ℝ) * (N n / (2 : ℝ) ^ (n - 1) + ∑ i ∈ Icc 1 (n - 1), N i / (2 : ℝ) ^ i) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp [hN0]; ring
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
          have hsub : m + 1 - 1 = m := by omega
          rw [hsub]
          have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          have hnotmem : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnotmem]
          have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [hpow]
          have h2m : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          field_simp
          ring
      exact htele r hr_ge1
    have h2 : N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
        (2 * b + 4 * K : ℝ) := by
      have hterm1 : N r / (2 : ℝ) ^ (r - 1) ≤ (2 * b + 2 * K * r : ℝ) / (2 : ℝ) ^ (r - 1) :=
        div_le_div_of_nonneg_right (hN_le r (mem_Icc.mpr ⟨hr_ge1, le_rfl⟩)) (by positivity)
      have hterm2 : ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i ≤
          ∑ i ∈ Icc 1 (r - 1), (2 * b + 2 * K * i : ℝ) / (2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := mem_Icc.mp hi
        exact div_le_div_of_nonneg_right (hN_le i (mem_Icc.mpr ⟨hi'.1, by omega⟩)) (by positivity)
      have hident := brun_dyadic_weight_bound b K r hr_ge1
      have hKnn : (0 : ℝ) ≤ (2 * K : ℝ) / (2 : ℝ) ^ (r - 1) := by positivity
      linarith
    calc
      ∑ i ∈ Icc 1 r, ((D ∩ P i).card : ℝ) * ((L / 2 ^ (i - 1) : ℕ) : ℝ)
          ≤ (L : ℝ) * (N r / (2 : ℝ) ^ (r - 1) + ∑ i ∈ Icc 1 (r - 1), N i / (2 : ℝ) ^ i) :=
        h1.trans_eq hsbp
      _ ≤ (L : ℝ) * (2 * b + 4 * K : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
      _ = ((2 * b + 4 * K) * L : ℝ) := by ring
  have hexp_nat : ∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1)) ≤ (2 * b + 4 * K) * L := by
    exact_mod_cast hexp_real
  have h2L_le : 2 ^ L ≤ z ^ 2 := by
    have h1 : 2 ^ (Nat.log 2 z) ≤ z := Nat.pow_log_le_self 2 (by omega)
    dsimp [L]
    rw [pow_succ, sq]
    nlinarith
  calc
    ∏ p ∈ D, p ≤ 2 ^ (∑ i ∈ Icc 1 r, (D ∩ P i).card * (L / 2 ^ (i - 1))) := hprod_bound
    _ ≤ 2 ^ ((2 * b + 4 * K) * L) := Nat.pow_le_pow_right (by norm_num) hexp_nat
    _ = (2 ^ L) ^ (2 * b + 4 * K) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ (z ^ 2) ^ (2 * b + 4 * K) := Nat.pow_le_pow_left h2L_le _
    _ = z ^ (4 * b + 8 * K) := by rw [← pow_mul]; congr 1; ring

theorem brun_lower_fundamental : ∀ δ : ℝ, 0 < δ → ∀ s₀ : ℕ, ∃ s : ℕ, s₀ ≤ s ∧ 2 ≤ s ∧ ∀ᶠ z : ℕ in Filter.atTop, ∀ y : ℕ, z ^ s ≤ y → ∀ a : ℕ → ℕ, (1 - δ / (s : ℝ) ^ 3) * (y : ℝ) * (∏ p ∈ (Finset.range (z + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) ≤ (((Finset.Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card : ℝ) := by
  intro δ hδ s₀
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (2 + Real.exp 1)
  let K : ℕ := K₀ + 1
  let A : ℝ := 18 * (K₀ : ℝ)
  let C₁ : ℝ := (24 + 16 * (K : ℝ)) ^ 3
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  obtain ⟨b₀, hb₀⟩ := exists_nat_ge (32 * Real.exp A * C₁ / δ)
  let b : ℕ := max 1 (max s₀ (b₀ + 1))
  have hb1 : 1 ≤ b := le_max_left _ _
  have hbs₀ : s₀ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbb₀ : b₀ + 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  let s : ℕ := 8 * b + 16 * K + 4
  refine ⟨s, by dsimp [s]; omega, by dsimp [s]; omega, ?_⟩
  obtain ⟨Z₁, hZ₁⟩ := exists_nat_ge (2 * (s : ℝ) ^ 3 / δ)
  rw [eventually_atTop]
  refine ⟨max 16 (Z₁ + 1), fun z hz y hzy a => ?_⟩
  have hz16 : 16 ≤ z := le_trans (le_max_left _ _) hz
  have hzZ₁ : Z₁ + 1 ≤ z := le_trans (le_max_right _ _) hz
  let P_all := (range (z + 1)).filter Nat.Prime
  let L := Nat.log 2 z + 1
  let r := Nat.log 2 L + 1
  let cut : ℕ → ℕ := fun i => if i = 0 then z else min z (2 ^ (L / 2 ^ i))
  let P : ℕ → Finset ℕ := fun i => (Ioc (cut i) (cut (i - 1))).filter Nat.Prime
  let Q : ℕ → Finset ℕ := fun i => (Ioc (cut i) z).filter Nat.Prime
  let bf : ℕ → ℕ := fun i => b + K * i
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hcut_anti : Antitone cut := by
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0
      dsimp only [cut]
      rw [if_pos rfl]
      split_ifs
      · exact le_rfl
      · exact min_le_left z _
    · have hj0 : j ≠ 0 := by omega
      dsimp only [cut]
      rw [if_neg hi0, if_neg hj0]
      apply min_le_min_left z
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hij) (Nat.two_pow_pos i))
  have hcut_r : cut r = 1 := by
    dsimp [cut, r]
    have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    rw [Nat.div_eq_of_lt hlt, pow_zero]
    exact min_eq_right (by omega)
  have hP_disj : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (P i) (P j) := by
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have h1 := mem_Ioc.mp (mem_filter.mp hpi).1
    have h2 := mem_Ioc.mp (mem_filter.mp hpj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : cut (j - 1) ≤ cut i := hcut_anti (by omega)
      omega
    · have : cut (i - 1) ≤ cut j := hcut_anti (by omega)
      omega
  have hQ_eq : ∀ k ≤ r, (Icc 1 k).biUnion P = Q k := by
    intro k hk
    induction k with
    | zero => simp [Q, cut]
    | succ m hm =>
      rw [icc_succ_eq_insert (by omega : 1 ≤ m + 1), Finset.biUnion_insert,
        hm (by omega)]
      ext p
      simp only [P, Q, mem_union, mem_filter, mem_Ioc, Nat.add_sub_cancel]
      have hm1 : cut (m + 1) ≤ cut m := hcut_anti (Nat.le_succ m)
      have hm2 : cut m ≤ z := hcut_anti (Nat.zero_le m)
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hm2⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hm1 h1, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpm : p ≤ cut m
        · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  have hP_all_eq : P_all = (Icc 1 r).biUnion P := by
    rw [hQ_eq r le_rfl]
    dsimp [P_all, Q]
    rw [hcut_r]
    ext p
    simp only [mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨hpz, hpp⟩; exact ⟨⟨hpp.one_lt, by omega⟩, hpp⟩
    · rintro ⟨⟨_, hpz⟩, hpp⟩; exact ⟨by omega, hpp⟩
  -- Define Brun's retained divisor family `D_brun ⊆ P_all.powerset`.
  let D_brun := P_all.powerset.filter (brunPred Q bf r)
  -- Step 1: Pointwise Brun lower bound summed over `m ∈ Icc 1 y`.
  have hstep1 :
      ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) ≤
      (((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card : ℝ) := by
    let B : ℕ → Finset ℕ := fun m => P_all.filter (fun p => m ≡ a p [MOD p])
    have hsurv : (((Icc 1 y).filter fun m => ∀ p ≤ z, p.Prime → ¬ (m ≡ a p [MOD p])).card : ℝ) =
        ∑ m ∈ Icc 1 y, (if B m = ∅ then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 2
      ext m
      simp only [B, P_all, mem_filter, Finset.eq_empty_iff_forall_notMem, mem_range]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h p ⟨⟨hpz, hpp⟩, hmod⟩
        exact h p (by omega) hpp hmod
      · intro h p hpz hpp hmod
        exact h p ⟨⟨by omega, hpp⟩, hmod⟩
    rw [hsurv]
    have hpt : ∀ m ∈ Icc 1 y,
        ∑ D ∈ D_brun, (if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0) ≤
          if B m = ∅ then (1 : ℝ) else 0 := by
      intro m _
      have hBm_sub : B m ⊆ (Icc 1 r).biUnion P := by
        rw [← hP_all_eq]
        exact Finset.filter_subset _ _
      have hfilt_eq : D_brun.filter (fun D => ∀ p ∈ D, m ≡ a p [MOD p]) =
          (B m).powerset.filter (brunPred (fun k => (Icc 1 k).biUnion P) bf r) := by
        ext D
        simp only [D_brun, B, brunPred, mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨hDP, hDb⟩, hDm⟩
          refine ⟨fun p hp => mem_filter.mpr ⟨hDP hp, hDm p hp⟩, fun i hi => ?_⟩
          rw [hQ_eq i (mem_Icc.mp hi).2]
          exact hDb i hi
        · rintro ⟨hDB, hDb⟩
          refine ⟨⟨fun p hp => (mem_filter.mp (hDB hp)).1, fun i hi => ?_⟩,
            fun p hp => (mem_filter.mp (hDB hp)).2⟩
          rw [← hQ_eq i (mem_Icc.mp hi).2]
          exact hDb i hi
      rw [← Finset.sum_filter, hfilt_eq]
      exact brun_pointwise_lower P bf (by dsimp [bf]; omega)
        (fun i _ => by dsimp [bf]; rw [Nat.mul_succ]; omega) hP_disj r (B m) hBm_sub
    have hswap :
        ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
          (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) =
        ∑ m ∈ Icc 1 y, ∑ D ∈ D_brun,
          if ∀ p ∈ D, m ≡ a p [MOD p] then (-1 : ℝ) ^ D.card else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        mul_comm]
    rw [hswap]
    exact Finset.sum_le_sum hpt
  -- Step 2: Apply CRT approximation to every retained divisor `D ∈ D_brun`.
  have hstep2 :
      (y : ℝ) * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) -
        (D_brun.card : ℝ) ≤
      ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card *
        (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
    have hdiff : ∀ D ∈ D_brun,
        (y : ℝ) * ((-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) - 1 ≤
          (-1 : ℝ) ^ D.card *
            (((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) := by
      intro D hD
      have hDp : ∀ p ∈ D, p.Prime := fun p hp =>
        (mem_filter.mp (mem_powerset.mp (mem_filter.mp hD).1 hp)).2
      have hcrt := crt_count_sub_div_le_one hDp a y
      have hmul_abs :
          |(-1 : ℝ) ^ D.card *
            ((((Icc 1 y).filter fun m => ∀ p ∈ D, m ≡ a p [MOD p]).card : ℝ) -
              (y : ℝ) * (∏ p ∈ D, (p : ℝ)⁻¹))| ≤ 1 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hcrt
      have hlo := (abs_le.mp hmul_abs).1
      linarith
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  -- Step 3: Bound the truncation tail `|V(z) - ∑_{D ∈ D_brun} (-1)^|D| w(D)|`.
  let V : ℕ → ℝ := fun u => ∏ p ∈ (range (u + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
  have hVz_pos : 0 < V z := eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2
  have htrunc :
      |V z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
        Real.exp (A - 2 * (b : ℝ)) * V z := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    -- Partition `P_all.powerset \ D_brun` by the first violated block `i ∈ Icc 1 r`.
    let Bad : ℕ → Finset (Finset ℕ) := fun i =>
      P_all.powerset.filter fun D =>
        brunPredIco Q bf i D ∧ 2 * bf i ≤ (D ∩ Q i).card
    have hBad_pw : (Icc 1 r : Set ℕ).PairwiseDisjoint Bad := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro D hDi hDj
      have h1 := (mem_filter.mp hDi).2
      have h2 := (mem_filter.mp hDj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := h2.1 i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1, hlt⟩)
        have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
        omega
      · have := h1.1 j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, hgt⟩)
        have hbf1 : 1 ≤ bf j := by dsimp [bf]; omega
        omega
    have hBad_eq : P_all.powerset \ D_brun = (Icc 1 r).biUnion Bad := by
      ext D
      simp only [Finset.mem_sdiff, mem_biUnion, D_brun, Bad, mem_filter]
      simp only [brunPred, brunPredIco]
      constructor
      · rintro ⟨hDP, hnot⟩
        let S := (Icc 1 r).filter fun i => 2 * bf i ≤ (D ∩ Q i).card
        have hS_ne : S.Nonempty := by
          by_contra hnone
          rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hnone
          refine hnot ⟨hDP, fun i hi => ?_⟩
          have hni := hnone i
          simp only [S, mem_filter, hi, true_and, not_le] at hni
          omega
        let i := S.min' hS_ne
        have hi_mem : i ∈ S := Finset.min'_mem S hS_ne
        have hi_p := mem_filter.mp hi_mem
        refine ⟨i, hi_p.1, hDP, fun j hj => ?_, hi_p.2⟩
        have hj' := mem_Ico.mp hj
        have hj_not : j ∉ S := fun hjS =>
          (not_le_of_gt hj'.2) (Finset.min'_le S j hjS)
        have hj_icc : j ∈ Icc 1 r := mem_Icc.mpr ⟨hj'.1, hj'.2.le.trans (mem_Icc.mp hi_p.1).2⟩
        simp only [S, mem_filter, hj_icc, true_and, not_le] at hj_not
        omega
      · rintro ⟨i, hi, hDP, _, hviol⟩
        refine ⟨hDP, fun h => ?_⟩
        have hle := h.2 i hi
        have hbf1 : 1 ≤ bf i := by dsimp [bf]; omega
        omega
    have hdiff_eq : V z - ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
        ∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
      rw [show V z = ∑ D ∈ P_all.powerset, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) from
        eulerProd_eq_powerset_sum P_all, ← Finset.sum_sdiff hsub_D, add_sub_cancel_right,
        hBad_eq, Finset.sum_biUnion hBad_pw]
    rw [hdiff_eq]
    have hterm_i : ∀ i ∈ Icc 1 r,
        |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| ≤
          Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * V z := by
      intro i hi
      have hi' := mem_Icc.mp hi
      let P_lo := (range (cut i + 1)).filter Nat.Prime
      have hQ_sub : Q i ⊆ P_all := by
        intro p hp
        rw [mem_filter, mem_Ioc] at hp
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp.2⟩
      have hPlo_sub : P_lo ⊆ P_all := by
        intro p hp
        rw [mem_filter, mem_range] at hp
        have hcz : cut i ≤ z := hcut_anti (Nat.zero_le i)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp.2⟩
      have hQP_disj : Disjoint (Q i) P_lo := by
        rw [Finset.disjoint_left]
        intro p hpQ hpL
        have h1 := (mem_Ioc.mp (mem_filter.mp hpQ).1).1
        have h2 := mem_range.mp (mem_filter.mp hpL).1
        omega
      have hQP_union : Q i ∪ P_lo = P_all := by
        ext p
        simp only [Q, P_lo, P_all, mem_union, mem_filter, mem_Ioc, mem_range]
        have hcz : cut i ≤ z := hcut_anti (Nat.zero_le i)
        constructor
        · rintro (⟨⟨_, h2⟩, hp⟩ | ⟨h1, hp⟩) <;> exact ⟨by omega, hp⟩
        · rintro ⟨h1, hp⟩
          by_cases hpc : p ≤ cut i
          · exact Or.inr ⟨by omega, hp⟩
          · exact Or.inl ⟨⟨by omega, by omega⟩, hp⟩
      let A_i := (Q i).powerset.filter fun D₁ =>
        brunPredIco Q bf i D₁ ∧ 2 * bf i ≤ D₁.card
      -- Factor `Bad i` as `A_i ×ˢ P_lo.powerset`.
      have hfac : ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) =
          (∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)) * V (cut i) := by
        rw [show V (cut i) = ∑ D₂ ∈ P_lo.powerset, (-1 : ℝ) ^ D₂.card * (∏ p ∈ D₂, (p : ℝ)⁻¹) from
          eulerProd_eq_powerset_sum P_lo, Finset.sum_mul_sum, ← Finset.sum_product']
        refine (Finset.sum_nbij (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          rw [mem_product] at hx
          obtain ⟨hD₁, hD₂⟩ := hx
          have hD₁p := mem_filter.mp hD₁
          have hD₁Q : x.1 ⊆ Q i := mem_powerset.mp hD₁p.1
          have hD₂L : x.2 ⊆ P_lo := mem_powerset.mp hD₂
          refine mem_filter.mpr ⟨mem_powerset.mpr ?_, fun j hj => ?_, ?_⟩
          · rw [← hQP_union]
            exact Finset.union_subset_union hD₁Q hD₂L
          · have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            have hdisj2 : Disjoint x.2 (Q j) := Disjoint.mono hD₂L hQj_sub hQP_disj.symm
            rw [Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.1 j hj
          · have hdisj2 : Disjoint x.2 (Q i) := Disjoint.mono_left hD₂L hQP_disj.symm
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hD₁Q,
              Finset.disjoint_iff_inter_eq_empty.mp hdisj2, Finset.union_empty]
            exact hD₁p.2.2
        · intro x hx y hy hxy
          rw [mem_coe, mem_product] at hx hy
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hy1 : y.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hy.1).1
          have hy2 : y.2 ⊆ P_lo := mem_powerset.mp hy.2
          have heq1 : x.1 = y.1 := by
            have := congrArg (· ∩ Q i) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx1,
              Finset.inter_eq_left.mpr hy1,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx2 hQP_disj.symm),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy2 hQP_disj.symm),
              Finset.union_empty] using this
          have heq2 : x.2 = y.2 := by
            have := congrArg (· ∩ P_lo) hxy
            simpa only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx2,
              Finset.inter_eq_left.mpr hy2,
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hx1 hQP_disj),
              Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hy1 hQP_disj),
              Finset.empty_union] using this
          exact Prod.ext heq1 heq2
        · intro D hD
          rw [mem_coe] at hD
          have hDp := mem_filter.mp hD
          have hDP : D ⊆ P_all := mem_powerset.mp hDp.1
          let D₁ := D ∩ Q i
          let D₂ := D ∩ P_lo
          have hDeq : D₁ ∪ D₂ = D := by
            rw [← Finset.inter_union_distrib_left, hQP_union, Finset.inter_eq_left.mpr hDP]
          have hD₁mem : D₁ ∈ A_i := by
            refine mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right, fun j hj => ?_, hDp.2.2⟩
            have hj' := mem_Ico.mp hj
            have hQj_sub : Q j ⊆ Q i := by
              intro p hp
              rw [mem_filter, mem_Ioc] at hp ⊢
              have : cut i ≤ cut j := hcut_anti hj'.2.le
              exact ⟨⟨lt_of_le_of_lt this hp.1.1, hp.1.2⟩, hp.2⟩
            dsimp [D₁]
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hQj_sub]
            exact hDp.2.1 j hj
          have hD₂mem : D₂ ∈ P_lo.powerset := mem_powerset.mpr Finset.inter_subset_right
          exact ⟨(D₁, D₂), mem_coe.mpr (mem_product.mpr ⟨hD₁mem, hD₂mem⟩), hDeq⟩
        · intro x hx
          rw [mem_product] at hx
          have hx1 : x.1 ⊆ Q i := mem_powerset.mp (mem_filter.mp hx.1).1
          have hx2 : x.2 ⊆ P_lo := mem_powerset.mp hx.2
          have hdisj : Disjoint x.1 x.2 := Disjoint.mono hx1 hx2 hQP_disj
          rw [Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_union hdisj]
          ring
      rw [hfac, abs_mul, abs_of_pos (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2)]
      have hAi_le : |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| ≤
          ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
            (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
        calc
          |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)|
              ≤ ∑ D₁ ∈ A_i, |(-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = ∑ D₁ ∈ A_i, (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
            refine Finset.sum_congr rfl fun D₁ _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
          _ ≤ ∑ D₁ ∈ (Q i).powerset.filter (fun D₁ => 2 * bf i ≤ D₁.card),
                (∏ p ∈ D₁, (p : ℝ)⁻¹) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity)
            intro D₁ hD₁
            have h := mem_filter.mp hD₁
            exact mem_filter.mpr ⟨h.1, h.2.2⟩
      -- Bound `V (cut i) ≤ Real.exp (2 * S_i) * V z`.
      let S_i := ∑ q ∈ Q i, (q : ℝ)⁻¹
      have hV_ratio : V (cut i) ≤ Real.exp (2 * S_i) * V z := by
        have hVsplit : V z = V (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) := by
          dsimp [V]
          rw [show (range (z + 1)).filter Nat.Prime = Q i ∪ P_lo from hQP_union.symm,
            Finset.prod_union hQP_disj, mul_comm]
        have hQprod_pos : 0 < ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹) :=
          eulerProd_pos_finset _ fun _ hq => (mem_filter.mp hq).2
        have hQinv : (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ ≤ Real.exp (2 * S_i) := by
          rw [← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
          apply Finset.prod_le_prod
          · intro q hq
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_filter.mp hq).2.two_le
            have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
            exact inv_nonneg.mpr (by linarith)
          · intro q hq
            exact one_sub_inv_inv_le_exp_two (mem_filter.mp hq).2.two_le
        rw [hVsplit]
        calc
          V (cut i) = V (cut i) * ((∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))⁻¹ *
              (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
            rw [inv_mul_cancel₀ hQprod_pos.ne', mul_one]
          _ ≤ V (cut i) * (Real.exp (2 * S_i) * (∏ q ∈ Q i, (1 - (q : ℝ)⁻¹))) := by
            gcongr
            exact (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2).le
          _ = Real.exp (2 * S_i) * (V (cut i) * ∏ q ∈ Q i, (1 - (q : ℝ)⁻¹)) := by ring
      have hS_i : S_i ≤ 18 + 2 * (i : ℝ) := by
        have hcut_eq : cut i = min z (2 ^ (L / 2 ^ i)) := if_neg (by omega)
        dsimp [S_i, Q]
        rw [hcut_eq]
        exact brun_block_recip_sum_le hz16 hi'.1
      have htail := brun_tail_bound (Q i) (2 * bf i)
      have hcomb_exp : -(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i ≤
          A - 2 * (b : ℝ) - 2 * (i : ℝ) := by
        have hS_nn : 0 ≤ S_i := Finset.sum_nonneg fun _ _ => by positivity
        have h1 : (2 + Real.exp 1) * S_i ≤ (K₀ : ℝ) * (18 + 2 * (i : ℝ)) :=
          mul_le_mul hK₀ hS_i hS_nn (by positivity)
        have hbf_cast : ((2 * bf i : ℕ) : ℝ) = 2 * (b : ℝ) + 2 * ((K₀ : ℝ) + 1) * (i : ℝ) := by
          dsimp [bf, K]
          push_cast
          ring
        rw [hbf_cast]
        dsimp [A]
        linarith
      have hexp_half : Real.exp (-2 * (i : ℝ)) ≤ (1 / 2 : ℝ) ^ i := by
        have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have he_le : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2e
        have hpow : Real.exp (-2 * (i : ℝ)) = (Real.exp (-2 : ℝ)) ^ i := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        rw [hpow]
        exact pow_le_pow_left₀ (by positivity) he_le i
      calc
        |∑ D₁ ∈ A_i, (-1 : ℝ) ^ D₁.card * (∏ p ∈ D₁, (p : ℝ)⁻¹)| * V (cut i)
            ≤ Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i) * (Real.exp (2 * S_i) * V z) := by
          exact mul_le_mul (hAi_le.trans htail) hV_ratio
            (eulerProd_pos_finset _ fun _ hp => (mem_filter.mp hp).2).le (by positivity)
        _ = Real.exp (-(2 * bf i : ℕ) + Real.exp 1 * S_i + 2 * S_i) * V z := by
          rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (A - 2 * (b : ℝ) - 2 * (i : ℝ)) * V z := by
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb_exp) hVz_pos.le
        _ = Real.exp (A - 2 * (b : ℝ)) * Real.exp (-2 * (i : ℝ)) * V z := by
          rw [← Real.exp_add]
          congr 2
          ring
        _ ≤ Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * V z := by
          have h1 := mul_le_mul_of_nonneg_left hexp_half (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
          exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
    calc
      |∑ i ∈ Icc 1 r, ∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)|
          ≤ ∑ i ∈ Icc 1 r, |∑ D ∈ Bad i, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Icc 1 r, Real.exp (A - 2 * (b : ℝ)) * ((1 / 2 : ℝ) ^ i) * V z :=
        Finset.sum_le_sum hterm_i
      _ = Real.exp (A - 2 * (b : ℝ)) * (∑ i ∈ Icc 1 r, (1 / 2 : ℝ) ^ i) * V z := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (A - 2 * (b : ℝ)) * 1 * V z := by
        have h1 := mul_le_mul_of_nonneg_left (geom_half_sum_le_one r)
          (by positivity : 0 ≤ Real.exp (A - 2 * (b : ℝ)))
        exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
      _ = Real.exp (A - 2 * (b : ℝ)) * V z := by rw [mul_one]
  -- Step 4: Bound `D_brun.card ≤ z ^ (4 * b + 8 * K)` using `brun_prod_le`.
  have hD_card : D_brun.card ≤ z ^ (4 * b + 8 * K) := by
    have hsub_D : D_brun ⊆ P_all.powerset := Finset.filter_subset _ _
    have hinj : Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ)) :=
      (prime_finset_prod_injOn P_all fun _ hp => (mem_filter.mp hp).2).mono
        (Finset.coe_subset.mpr hsub_D)
    have hmaps : Set.MapsTo (fun D : Finset ℕ => ∏ p ∈ D, p) (D_brun : Set (Finset ℕ))
        (Icc 1 (z ^ (4 * b + 8 * K)) : Set ℕ) := by
      intro D hD
      rw [mem_coe] at hD ⊢
      have hDp := mem_filter.mp hD
      have hDsub : D ⊆ P_all := mem_powerset.mp hDp.1
      have hpos : 1 ≤ ∏ p ∈ D, p :=
        Finset.prod_pos fun p hp => (mem_filter.mp (hDsub hp)).2.pos
      have hle : ∏ p ∈ D, p ≤ z ^ (4 * b + 8 * K) := brun_prod_le hz16 hb1 D hDsub hDp.2
      exact mem_Icc.mpr ⟨hpos, hle⟩
    have hle := Finset.card_le_card_of_injOn (fun D : Finset ℕ => ∏ p ∈ D, p) hmaps hinj
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  -- Step 5: Verify both error terms are at most `(δ / (2 * s ^ 3)) * y * V z`.
  have herr_trunc : Real.exp (A - 2 * (b : ℝ)) ≤ δ / (2 * (s : ℝ) ^ 3) := by
    have hs_le : (s : ℝ) ≤ (24 + 16 * (K : ℝ)) * (b : ℝ) := by
      have hb1_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      dsimp [s]
      push_cast
      nlinarith
    have hs3_le : (s : ℝ) ^ 3 ≤ C₁ * (b : ℝ) ^ 3 := by
      dsimp [C₁]
      calc
        (s : ℝ) ^ 3 ≤ ((24 + 16 * (K : ℝ)) * (b : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 3
        _ = (24 + 16 * (K : ℝ)) ^ 3 * (b : ℝ) ^ 3 := mul_pow _ _ 3
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hexp_ge : (2 * (b : ℝ)) ^ 4 / 256 ≤ Real.exp (2 * (b : ℝ)) :=
      pow_four_div_le_exp (by positivity)
    have h1 : Real.exp (A - 2 * (b : ℝ)) ≤ 16 * Real.exp A / (b : ℝ) ^ 4 := by
      rw [Real.exp_sub, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 16 * Real.exp A * ((2 * (b : ℝ)) ^ 4 / 256) = Real.exp A * (b : ℝ) ^ 4 := by ring
      nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 16 * Real.exp A)]
    have hb_ge : 32 * Real.exp A * C₁ / δ ≤ (b : ℝ) := by
      have h1' : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show b₀ ≤ b by omega)
      exact hb₀.trans h1'
    have h2 : 16 * Real.exp A / (b : ℝ) ^ 4 ≤ δ / (2 * (s : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkey : 32 * Real.exp A * C₁ ≤ δ * (b : ℝ) := by
        rw [mul_comm δ]
        exact (div_le_iff₀ hδ).mp hb_ge
      have hkey2 : 32 * Real.exp A * (C₁ * (b : ℝ) ^ 3) ≤ δ * (b : ℝ) ^ 4 := by
        calc
          32 * Real.exp A * (C₁ * (b : ℝ) ^ 3) = (32 * Real.exp A * C₁) * (b : ℝ) ^ 3 := by ring
          _ ≤ (δ * (b : ℝ)) * (b : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hkey (by positivity)
          _ = δ * (b : ℝ) ^ 4 := by ring
      have hkey3 : 32 * Real.exp A * (s : ℝ) ^ 3 ≤ 32 * Real.exp A * (C₁ * (b : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hs3_le (by positivity)
      linarith
    exact h1.trans h2
  have herr_crt : (D_brun.card : ℝ) ≤ (δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hVz_ge : (z : ℝ)⁻¹ ≤ V z := eulerProd_ge_inv (by omega)
    have hD_le_z : (D_brun.card : ℝ) ≤ (z : ℝ)⁻¹ * ((y : ℝ) * V z) := by
      have hpow_nat : z ^ (4 * b + 8 * K) * z ^ 2 ≤ z ^ s := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by dsimp [s]; omega)
      have hpow_y : ((z ^ (4 * b + 8 * K) : ℕ) : ℝ) * ((z : ℝ) ^ 2) ≤ (y : ℝ) := by
        exact_mod_cast hpow_nat.trans hzy
      have hcard_r : (D_brun.card : ℝ) ≤ ((z ^ (4 * b + 8 * K) : ℕ) : ℝ) := by
        exact_mod_cast hD_card
      have hcard_y : (D_brun.card : ℝ) ≤ (z : ℝ)⁻¹ * ((y : ℝ) * (z : ℝ)⁻¹) := by
        have h1 : (D_brun.card : ℝ) * (z : ℝ) ^ 2 ≤ (y : ℝ) :=
          (mul_le_mul_of_nonneg_right hcard_r (by positivity)).trans hpow_y
        have h2 : (D_brun.card : ℝ) ≤ (y : ℝ) / (z : ℝ) ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr h1
        have h3 : (y : ℝ) / (z : ℝ) ^ 2 = (z : ℝ)⁻¹ * ((y : ℝ) * (z : ℝ)⁻¹) := by
          field_simp
        rwa [h3] at h2
      have h4 : (z : ℝ)⁻¹ * ((y : ℝ) * (z : ℝ)⁻¹) ≤ (z : ℝ)⁻¹ * ((y : ℝ) * V z) := by
        gcongr
      exact hcard_y.trans h4
    have hz_ge : 2 * (s : ℝ) ^ 3 / δ ≤ (z : ℝ) := by
      have h1 : (Z₁ : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show Z₁ ≤ z by omega)
      exact hZ₁.trans h1
    have hinv_le : (z : ℝ)⁻¹ ≤ δ / (2 * (s : ℝ) ^ 3) := by
      have hs3_pos : (0 : ℝ) < 2 * (s : ℝ) ^ 3 := by dsimp [s]; positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hz_pos hs3_pos, one_mul, mul_comm δ]
      exact (div_le_iff₀ hδ).mp hz_ge
    exact hD_le_z.trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))
  -- Final assembly.
  have hmain_lo : (1 - δ / (2 * (s : ℝ) ^ 3)) * V z ≤
      ∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹) := by
    have h1 := (abs_le.mp htrunc).2
    have h2 : Real.exp (A - 2 * (b : ℝ)) * V z ≤ (δ / (2 * (s : ℝ) ^ 3)) * V z :=
      mul_le_mul_of_nonneg_right herr_trunc hVz_pos.le
    linarith
  have hmain_mul : (1 - δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) ≤
      (y : ℝ) * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) := by
    have h := mul_le_mul_of_nonneg_left hmain_lo (Nat.cast_nonneg y)
    linarith
  have hcomb : (1 - δ / (s : ℝ) ^ 3) * (y : ℝ) * V z ≤
      (y : ℝ) * (∑ D ∈ D_brun, (-1 : ℝ) ^ D.card * (∏ p ∈ D, (p : ℝ)⁻¹)) - (D_brun.card : ℝ) := by
    have hs_eq : (1 - δ / (s : ℝ) ^ 3) * (y : ℝ) * V z =
        (1 - δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) -
          (δ / (2 * (s : ℝ) ^ 3)) * ((y : ℝ) * V z) := by
      ring
    rw [hs_eq]
    linarith
  exact hcomb.trans (hstep2.trans hstep1)
end BrunLower

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩

theorem log_one_sub_inv_bounds {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        Real.log (1 - 1 / (p : ℝ)) ∧
      Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + primePowerConst / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(mertens2Const + primePowerConst / Real.log 2)) / Real.log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ Real.exp mertens2Const / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := Real.log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / Real.log 2 ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sum_log_div_mul_sub_one_le (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        primePowerConst / Real.log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, Real.exp t / Real.log z = Real.exp (t - Real.log (Real.log z)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log hlz]
  rw [hexp, hexp, ← Real.exp_log hPpos]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]

/-- **Mertens' third theorem**, existential form: there are constants `0 < c₁` and `c₂` with
`c₁ / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ c₂ / log z` for all real `z ≥ 2`. -/
theorem mertens3 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℝ, 2 ≤ z →
    c₁ / Real.log z ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ c₂ / Real.log z :=
  ⟨_, _, Real.exp_pos _, Real.exp_pos _, prod_one_sub_inv_bounds⟩


/-- Upper half of Mertens' second theorem for any subset of the primes, for instance the primes
in a residue class: `∑_{p ≤ x, P p} 1 / p ≤ log log x + mertens2Const` for real `x ≥ 2`. -/
theorem sum_inv_filter_le (P : ℕ → Prop) [DecidablePred P] (x : ℝ) (hx : 2 ≤ x) :
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter P, (1 : ℝ) / p ≤
      Real.log (Real.log x) + mertens2Const := by
  have h := abs_sum_inv_sub_log_log_le x hx
  rw [abs_le] at h
  have hsub : ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter P, (1 : ℝ) / p ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => by positivity)
  linarith [h.2]

end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-! ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have key := selberg_residue N Q hQ C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Prime pairs `p, p + d` -/


/-! ## A lower bound for `G` (Rankin's trick) -/

/-- **Rankin lower bound for Selberg's `G`.** If `Q ⊆ Qbig` consists of primes and `h ≥ 0`
on `Qbig`, then for every `ε ≥ 0`,
`Π_{p∈Q} (1 + h p) - z^{-ε} Π_{p∈Q} (1 + h p · p^ε) ≤ G` (support `levelFamily Qbig z`). -/
theorem selbergG_ge_rankin (g : ℕ → ℝ) (Q Qbig : Finset ℕ) (hQQ : Q ⊆ Qbig)
    (hQ : ∀ p ∈ Q, p.Prime) (hh : ∀ p ∈ Qbig, 0 ≤ hFun g p) (z : ℕ) (hz : 1 ≤ z)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∏ p ∈ Q, (1 + hFun g p) - (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + hFun g p * (p : ℝ) ^ ε)
      ≤ selbergG g (levelFamily Qbig z) := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hnn : ∀ S ∈ Q.powerset, 0 ≤ ∏ p ∈ S, hFun g p := fun S hS =>
    prod_nonneg fun p hp => hh p (hQQ (mem_powerset.mp hS hp))
  rw [prod_one_add, prod_one_add]
  rw [← sum_filter_add_sum_filter_not Q.powerset (fun S => ∏ p ∈ S, p < z)]
  have h1 : ∑ S ∈ Q.powerset with ∏ p ∈ S, p < z, ∏ p ∈ S, hFun g p
      ≤ selbergG g (levelFamily Qbig z) := by
    unfold selbergG
    apply sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      simp only [levelFamily, mem_filter, mem_powerset]
      exact ⟨hS.1.trans hQQ, hS.2⟩
    · intro S hS _
      simp only [levelFamily, mem_filter, mem_powerset] at hS
      exact prod_nonneg fun p hp => hh p (hS.1 hp)
  have h2 : ∑ S ∈ Q.powerset with ¬ ∏ p ∈ S, p < z, ∏ p ∈ S, hFun g p
      ≤ (z : ℝ) ^ (-ε) * ∑ S ∈ Q.powerset, ∏ p ∈ S, hFun g p * (p : ℝ) ^ ε := by
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S : Finset ℕ => ¬ ∏ p ∈ S, p < z) Q.powerset) ?_).trans' ?_
    · intro S hS _
      have := hnn S hS
      rw [prod_mul_distrib]
      exact mul_nonneg (Real.rpow_nonneg hz0.le _)
        (mul_nonneg this (prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _))
    · refine sum_le_sum fun S hS => ?_
      simp only [mem_filter, not_lt] at hS
      have hpos := hnn S hS.1
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
      have hge : (z : ℝ) ^ ε ≤ (∏ p ∈ S, (p : ℝ)) ^ ε := by
        apply Real.rpow_le_rpow hz0.le _ hε
        have := hS.2
        rw [← Nat.cast_prod]; exact_mod_cast this
      have hzz : (z : ℝ) ^ (-ε) * (z : ℝ) ^ ε = 1 := by
        rw [Real.rpow_neg hz0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hz0 ε).ne']
      have : 1 ≤ (z : ℝ) ^ (-ε) * (∏ p ∈ S, (p : ℝ)) ^ ε := by
        rw [← hzz]
        exact mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hz0.le _)
      nlinarith
  linarith

end OMALib.Sieve


namespace Erdos687LowerSieve

open Filter Finset Real

noncomputable def V (n : ℕ) : ℝ :=
  ∏ p ∈ n.primesLE, (1 - (p : ℝ)⁻¹)

lemma V_pos (n : ℕ) : 0 < V n := by
  unfold V
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith

lemma V_le_one (n : ℕ) : V n ≤ 1 := by
  unfold V
  apply Finset.prod_le_one
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  · intro p _
    have : 0 ≤ (p : ℝ)⁻¹ := by positivity
    linarith

lemma V_antitone {a b : ℕ} (hab : a ≤ b) : V b ≤ V a := by
  unfold V
  have hsub : a.primesLE ⊆ b.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hab, (Nat.mem_primesLE.mp hp).2⟩
  rw [← Finset.prod_sdiff hsub]
  have hle : ∏ p ∈ b.primesLE \ a.primesLE, (1 - (p : ℝ)⁻¹) ≤ 1 := by
    apply Finset.prod_le_one
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    · intro p _
      have : 0 ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  calc (∏ p ∈ b.primesLE \ a.primesLE, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ a.primesLE, (1 - (p : ℝ)⁻¹)
      ≤ 1 * ∏ p ∈ a.primesLE, (1 - (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hle (V_pos a).le
    _ = V a := one_mul _

lemma V_sub_V_eq {a b : ℕ} (hab : a ≤ b) :
    V a - V b = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹ * V (p - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : (Finset.Ioc a (m + 1)).filter Nat.Prime =
        if (m + 1).Prime then insert (m + 1) ((Finset.Ioc a m).filter Nat.Prime)
        else (Finset.Ioc a m).filter Nat.Prime := by
      ext p
      split_ifs with hp
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hap, hpm⟩, hpp⟩
          rcases eq_or_lt_of_le hpm with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hap, by omega⟩, hpp⟩
        · rintro (rfl | ⟨⟨hap, hpm⟩, hpp⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hp⟩
          · exact ⟨⟨hap, by omega⟩, hpp⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hap, hpm⟩, hpp⟩
          have : p ≠ m + 1 := fun h => hp (h ▸ hpp)
          exact ⟨⟨hap, by omega⟩, hpp⟩
        · rintro ⟨⟨hap, hpm⟩, hpp⟩
          exact ⟨⟨hap, by omega⟩, hpp⟩
    rw [hIoc]
    by_cases hp : (m + 1).Prime
    · rw [if_pos hp, Finset.sum_insert]
      · have hV : V (m + 1) = (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * V m := by
          unfold V
          rw [Nat.primesLE_succ, if_pos hp, Finset.prod_insert]
          intro hmem
          have := (Nat.mem_primesLE.mp hmem).1
          omega
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, ← ih, hV]
        ring
      · intro hmem
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).2
        omega
    · rw [if_neg hp]
      have hV : V (m + 1) = V m := by
        unfold V
        rw [Nat.primesLE_succ, if_neg hp]
      rw [hV, ih]

lemma sum_inv_Ioc_eq (A B : ℕ) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      (∑ p ∈ B.primesLE, (1 : ℝ) / p) - ∑ p ∈ A.primesLE, (1 : ℝ) / p := by
  have hsub : A.primesLE ⊆ B.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hAB, (Nat.mem_primesLE.mp hp).2⟩
  have hdiff : (Finset.Ioc A B).filter Nat.Prime = B.primesLE \ A.primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hAp, hBp⟩, hp⟩
      exact ⟨⟨hBp, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨hBp, hp⟩, hnot⟩
      refine ⟨⟨?_, hBp⟩, hp⟩
      by_contra hle
      exact hnot ⟨by omega, hp⟩
  rw [hdiff, Finset.sum_sdiff_eq_sub hsub]
  simp_rw [one_div]

lemma sum_inv_Ioc_bounds {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ - Real.log (Real.log B / Real.log A)| ≤
      (3 * OMALib.Mertens.mertens1Const + 1) / Real.log A := by
  have hG : |OMALib.Mertens.mertensG B - OMALib.Mertens.mertensG A| ≤
      (OMALib.Mertens.mertens1Const + 1) * (1 / Real.log A - 1 / Real.log B) := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep := OMALib.Mertens.mertensG_step m (hA.trans hm)
      calc |OMALib.Mertens.mertensG (m + 1) - OMALib.Mertens.mertensG A|
          = |(OMALib.Mertens.mertensG (m + 1) - OMALib.Mertens.mertensG m) +
              (OMALib.Mertens.mertensG m - OMALib.Mertens.mertensG A)| := by ring_nf
        _ ≤ |OMALib.Mertens.mertensG (m + 1) - OMALib.Mertens.mertensG m| +
              |OMALib.Mertens.mertensG m - OMALib.Mertens.mertensG A| := abs_add_le _ _
        _ ≤ _ := add_le_add hstep ih
        _ = _ := by push_cast; ring
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (hA.trans hAB)
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) (by exact_mod_cast hAB)
  have hG' : |OMALib.Mertens.mertensG B - OMALib.Mertens.mertensG A| ≤
      (OMALib.Mertens.mertens1Const + 1) / Real.log A := by
    refine hG.trans ?_
    have hC : 0 ≤ OMALib.Mertens.mertens1Const + 1 := by
      linarith [OMALib.Mertens.mertens1Const_nonneg]
    have h1 : 1 / Real.log A - 1 / Real.log B ≤ 1 / Real.log A := by
      have : 0 ≤ 1 / Real.log B := by positivity
      linarith
    calc (OMALib.Mertens.mertens1Const + 1) * (1 / Real.log A - 1 / Real.log B)
        ≤ (OMALib.Mertens.mertens1Const + 1) * (1 / Real.log A) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = (OMALib.Mertens.mertens1Const + 1) / Real.log A := by ring
  have hRA : |(∑ p ∈ A.primesLE, Real.log p / p - Real.log A) / Real.log A| ≤
      OMALib.Mertens.mertens1Const / Real.log A := by
    rw [abs_div, abs_of_pos hlA]
    exact div_le_div_of_nonneg_right (OMALib.Mertens.abs_sum_log_div_sub_log_le_nat A) hlA.le
  have hRB : |(∑ p ∈ B.primesLE, Real.log p / p - Real.log B) / Real.log B| ≤
      OMALib.Mertens.mertens1Const / Real.log A := by
    rw [abs_div, abs_of_pos hlB]
    calc |∑ p ∈ B.primesLE, Real.log p / p - Real.log B| / Real.log B
        ≤ OMALib.Mertens.mertens1Const / Real.log B :=
          div_le_div_of_nonneg_right (OMALib.Mertens.abs_sum_log_div_sub_log_le_nat B) hlB.le
      _ ≤ OMALib.Mertens.mertens1Const / Real.log A :=
          div_le_div_of_nonneg_left OMALib.Mertens.mertens1Const_nonneg hlA hlAB
  have heq : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ - Real.log (Real.log B / Real.log A) =
      (OMALib.Mertens.mertensG B - OMALib.Mertens.mertensG A) +
      (∑ p ∈ B.primesLE, Real.log p / p - Real.log B) / Real.log B -
      (∑ p ∈ A.primesLE, Real.log p / p - Real.log A) / Real.log A := by
    rw [sum_inv_Ioc_eq A B hAB, Real.log_div hlB.ne' hlA.ne']
    unfold OMALib.Mertens.mertensG
    ring
  rw [heq]
  have htri : ∀ x y z : ℝ, |x + y - z| ≤ |x| + |y| + |z| := fun x y z => by
    calc |x + y - z| = |(x + y) + (-z)| := by ring_nf
      _ ≤ |x + y| + |-z| := abs_add_le _ _
      _ ≤ |x| + |y| + |z| := by rw [abs_neg]; gcongr; exact abs_add_le _ _
  calc _ ≤ |OMALib.Mertens.mertensG B - OMALib.Mertens.mertensG A| +
          |(∑ p ∈ B.primesLE, Real.log p / p - Real.log B) / Real.log B| +
          |(∑ p ∈ A.primesLE, Real.log p / p - Real.log A) / Real.log A| := htri _ _ _
    _ ≤ (OMALib.Mertens.mertens1Const + 1) / Real.log A +
          OMALib.Mertens.mertens1Const / Real.log A +
          OMALib.Mertens.mertens1Const / Real.log A := by gcongr
    _ = (3 * OMALib.Mertens.mertens1Const + 1) / Real.log A := by ring

lemma log_factorial_le_sub (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N.factorial : ℝ) ≤ (N + 1 : ℝ) * Real.log (N + 1 : ℝ) - N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  | succ m hm ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hpos1 : (0 : ℝ) < m + 1 := by positivity
    have hpos2 : (0 : ℝ) < m + 2 := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
    rw [Real.log_div hpos2.ne' hpos1.ne', inv_div] at h
    have h1 : 1 ≤ (m + 2 : ℝ) * (Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ)) := by
      have hm2 : (m + 2 : ℝ) ≠ 0 := hpos2.ne'
      have hmul := mul_le_mul_of_nonneg_left h hpos2.le
      have : (m + 2 : ℝ) * (1 - (m + 1 : ℝ) / (m + 2 : ℝ)) = 1 := by field_simp; ring
      linarith
    push_cast
    have h2 : (m : ℝ) + 1 + 1 = m + 2 := by ring
    rw [h2]
    linarith

lemma sum_log_div_le_sharp {N : ℕ} (hN : 1000 ≤ N) :
    ∑ p ∈ N.primesLE, Real.log p / p ≤ Real.log N + (Real.log 4 - 1 + 0.025) := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1000 : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have key : ∑ p ∈ N.primesLE, Real.log p * ((N : ℝ) / p - 1) ≤
      Real.log (N.factorial : ℝ) := by
    rw [OMALib.Mertens.log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) :=
          OMALib.Mertens.real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast OMALib.Mertens.div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ N.primesLE, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ N.primesLE, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le_sub N hN1
  rw [hsplit] at key
  have hlog1 : (N : ℝ) * (Real.log (N + 1 : ℝ) - Real.log N) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < N + 1) hNr)
    rw [Real.log_div (by positivity) hNr.ne'] at h
    have heq : (N + 1 : ℝ) / N - 1 = 1 / N := by field_simp; ring
    rw [heq] at h
    have := mul_le_mul_of_nonneg_left h hNr.le
    have heq2 : (N : ℝ) * (1 / N) = 1 := by field_simp
    linarith
  have hlog_bound : Real.log (N + 1 : ℝ) ≤ 4 * (N + 1 : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ N + 1) (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hN_ratio : (N + 1 : ℝ) ≤ (103 / 100 : ℝ) ^ 4 * N := by nlinarith
  have hrpow1 : (N + 1 : ℝ) ^ (1 / 4 : ℝ) ≤ (103 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hN_ratio (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((103 / 100 : ℝ)) 4,
      ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have hN34 : (177 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (177 : ℝ) ^ 4 ≤ (N : ℝ) ^ 3 := by
      have : (177 : ℝ) ^ 4 ≤ 1000 ^ 3 := by norm_num
      have : (1000 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hN1000 3
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (177 : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hprod : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = N := by
    rw [← Real.rpow_add hNr]
    norm_num
  have hsmall : 1 + Real.log (N + 1 : ℝ) ≤ 0.025 * N := by
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) * 177 ≤ N := by
      calc (N : ℝ) ^ (1 / 4 : ℝ) * 177 ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hN34 (Real.rpow_nonneg hNr.le _)
        _ = N := hprod
    linarith
  have hmul : (N : ℝ) * ∑ p ∈ N.primesLE, Real.log p / p ≤
      (N : ℝ) * (Real.log N + (Real.log 4 - 1 + 0.025)) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hNr

def ps_a : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433]
def ps_b : List ℕ := [439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
def ps1000 : List ℕ := ps_a ++ ps_b
def pk_a : List (ℕ × ℕ) := [(2, 10), (3, 15), (5, 23), (7, 28), (11, 34), (13, 37), (17, 40), (19, 42), (23, 45), (29, 48), (31, 49), (37, 52), (41, 53), (43, 54), (47, 55), (53, 57), (59, 58), (61, 59), (67, 60), (71, 61), (73, 61), (79, 63), (83, 63), (89, 64), (97, 65), (101, 66), (103, 66), (107, 67), (109, 67), (113, 68), (127, 69), (131, 70), (137, 70), (139, 71), (149, 72), (151, 72), (157, 72), (163, 73), (167, 73), (173, 74), (179, 74), (181, 74), (191, 75), (193, 75), (197, 76), (199, 76), (211, 77), (223, 78), (227, 78), (229, 78), (233, 78), (239, 79), (241, 79), (251, 79), (257, 80), (263, 80), (269, 80), (271, 80), (277, 81), (281, 81), (283, 81), (293, 81), (307, 82), (311, 82), (313, 82), (317, 83), (331, 83), (337, 83), (347, 84), (349, 84), (353, 84), (359, 84), (367, 85), (373, 85), (379, 85), (383, 85), (389, 86), (397, 86), (401, 86), (409, 86), (419, 87), (421, 87), (431, 87), (433, 87)]
def pk_b : List (ℕ × ℕ) := [(439, 87), (443, 87), (449, 88), (457, 88), (461, 88), (463, 88), (467, 88), (479, 89), (487, 89), (491, 89), (499, 89), (503, 89), (509, 89), (521, 90), (523, 90), (541, 90), (547, 90), (557, 91), (563, 91), (569, 91), (571, 91), (577, 91), (587, 91), (593, 92), (599, 92), (601, 92), (607, 92), (613, 92), (617, 92), (619, 92), (631, 93), (641, 93), (643, 93), (647, 93), (653, 93), (659, 93), (661, 93), (673, 93), (677, 94), (683, 94), (691, 94), (701, 94), (709, 94), (719, 94), (727, 95), (733, 95), (739, 95), (743, 95), (751, 95), (757, 95), (761, 95), (769, 95), (773, 95), (787, 96), (797, 96), (809, 96), (811, 96), (821, 96), (823, 96), (827, 96), (829, 96), (839, 97), (853, 97), (857, 97), (859, 97), (863, 97), (877, 97), (881, 97), (883, 97), (887, 97), (907, 98), (911, 98), (919, 98), (929, 98), (937, 98), (941, 98), (947, 98), (953, 98), (967, 99), (971, 99), (977, 99), (983, 99), (991, 99), (997, 99)]
def pp100 : List (ℕ × ℕ) := [(2, 11), (3, 16), (4, 21), (5, 24), (6, 26), (7, 29), (8, 31), (9, 32), (10, 34), (11, 35), (12, 36), (13, 38), (14, 39), (15, 40), (16, 41), (17, 41), (18, 42), (19, 43), (20, 44), (21, 44), (22, 45), (23, 46), (24, 46), (25, 47), (26, 48), (27, 48), (28, 49), (29, 49), (30, 50), (31, 50), (32, 51), (33, 51), (34, 51), (35, 52), (36, 52), (37, 53), (38, 53), (39, 53), (40, 54), (41, 54), (42, 54), (43, 55), (44, 55), (45, 55), (46, 56), (47, 56), (48, 56), (49, 57), (50, 57), (51, 57), (52, 58), (53, 58), (54, 58), (55, 58), (56, 59), (57, 59), (58, 59), (59, 59), (60, 60), (61, 60), (62, 60), (63, 60), (64, 61), (65, 61), (66, 61), (67, 61), (68, 61), (69, 62), (70, 62), (71, 62), (72, 62), (73, 62), (74, 63), (75, 63), (76, 63), (77, 63), (78, 63), (79, 64), (80, 64), (81, 64), (82, 64), (83, 64), (84, 64), (85, 65), (86, 65), (87, 65), (88, 65), (89, 65), (90, 65), (91, 66), (92, 66), (93, 66), (94, 66), (95, 66), (96, 66), (97, 66), (98, 67), (99, 67)]

def checkOffset50 (off : ℕ) : Bool :=
  (List.range 51).all fun k =>
    let n := off + k
    ps_a.elem n || ps_b.elem n || n < 2 ||
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any (fun d => d < n && n % d == 0)

lemma check_offsets_1000 :
    (List.range 20).all (fun i => checkOffset50 (50 * i)) = true := by decide

lemma ps_primes_aux (l : List ℕ)
    (h1 : l.all (fun q => 2 ≤ q && q ≤ 1000 &&
      (List.range 32).all (fun d => d < 2 || q ≤ d || q % d != 0)) = true) :
    ∀ p ∈ l, p.Prime := by
  intro p hp
  rw [List.all_eq_true] at h1
  have hq := h1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hq
  obtain ⟨⟨hq2, _⟩, hdvd⟩ := hq
  rw [Nat.prime_def_lt']
  refine ⟨hq2, fun m hm2 hmp hm_dvd => ?_⟩
  by_cases hm32 : m < 32
  · have hd := hdvd m (List.mem_range.mpr hm32)
    rcases hd with (h | h) | h
    · omega
    · omega
    · exact h (Nat.dvd_iff_mod_eq_zero.mp hm_dvd)
  · obtain ⟨k, hk⟩ := hm_dvd
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp at hk; omega
      · exact hk0
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have : k = 1 := by omega
      subst this; simp at hk; omega
    have hk32 : k < 32 := by nlinarith
    have hkdvd : p % k = 0 := Nat.dvd_iff_mod_eq_zero.mp ⟨m, by rw [hk, mul_comm]⟩
    have hd := hdvd k (List.mem_range.mpr hk32)
    rcases hd with (h | h) | h
    · omega
    · nlinarith
    · exact h hkdvd

lemma ps_a_primes : ∀ p ∈ ps_a, p.Prime := ps_primes_aux ps_a (by decide)
lemma ps_b_primes : ∀ p ∈ ps_b, p.Prime := ps_primes_aux ps_b (by decide)
lemma ps_a_le : ps_a.all (fun p => p ≤ 1000) = true := by decide
lemma ps_b_le : ps_b.all (fun p => p ≤ 1000) = true := by decide
lemma ps_a_nodup : ps_a.Pairwise (· < ·) := by decide
lemma ps_b_nodup : ps_b.Pairwise (· < ·) := by decide
lemma ps_ab_disj : ps_a.all (fun p => !ps_b.elem p) = true := by decide
lemma pk_a_map : pk_a.map Prod.fst = ps_a := by decide
lemma pk_b_map : pk_b.map Prod.fst = ps_b := by decide
lemma pk_a_pow_low : ∀ x ∈ pk_a, 2 ^ x.2 ≤ x.1 ^ 10 := by decide
lemma pk_b_pow_low : ∀ x ∈ pk_b, 2 ^ x.2 ≤ x.1 ^ 10 := by decide
lemma pk_a_pow_up : ∀ x ∈ pk_a, x.1 ^ 10 ≤ 2 ^ (x.2 + 1) := by decide
lemma pk_b_pow_up : ∀ x ∈ pk_b, x.1 ^ 10 ≤ 2 ^ (x.2 + 1) := by decide
lemma pk_a_sum_low : 68424 ≤ (pk_a.map (fun x => x.2 * 1000 / x.1)).sum := by decide
lemma pk_b_sum_low : 11577 ≤ (pk_b.map (fun x => x.2 * 1000 / x.1)).sum := by decide
lemma pk_a_sum_up : (pk_a.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum ≤ 70577 := by decide
lemma pk_b_sum_up : (pk_b.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum ≤ 11785 := by decide
lemma pp100_nodup : (pp100.map Prod.fst).Nodup := by decide
lemma pp100_bounds : pp100.all (fun x => 2 ≤ x.1 && x.1 < 100) = true := by decide
lemma pp100_mem_all : (List.range' 2 98).all (fun n => (pp100.map Prod.fst).elem n) = true := by decide
lemma pp100_pow : ∀ x ∈ pp100, x.1 ^ 10 ≤ 2 ^ x.2 := by decide
lemma pp100_sum : (pp100.map (fun x => (x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1)))).sum ≤ 18133 := by decide
lemma va_low : 9175 * (ps_a.map id).prod ≤ 100000 * (ps_a.map (fun p => p - 1)).prod := by decide
lemma va_up : 100000 * (ps_a.map (fun p => p - 1)).prod ≤ 9176 * (ps_a.map id).prod := by decide
lemma vb_low : 88243 * (ps_b.map id).prod ≤ 100000 * (ps_b.map (fun p => p - 1)).prod := by decide
lemma vb_up : 100000 * (ps_b.map (fun p => p - 1)).prod ≤ 88244 * (ps_b.map id).prod := by decide

lemma primesLE_1000_eq : (1000 : ℕ).primesLE = ps1000.toFinset := by
  ext p
  simp only [Nat.mem_primesLE, List.mem_toFinset, ps1000, List.mem_append]
  constructor
  · rintro ⟨hp1000, hp⟩
    have hchk := check_offsets_1000
    rw [List.all_eq_true] at hchk
    let i := min (p / 50) 19
    have hi : i ∈ List.range 20 := List.mem_range.mpr (by omega)
    have hbi := hchk i hi
    unfold checkOffset50 at hbi
    rw [List.all_eq_true] at hbi
    let k := p - 50 * i
    have hk : k ∈ List.range 51 := List.mem_range.mpr (by omega)
    have hbk := hbi k hk
    have hpk : 50 * i + k = p := by omega
    rw [hpk] at hbk
    simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hbk
    rcases hbk with ((h | h) | h) | ⟨d, hd_mem, hd_lt, hd_mod⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hp.two_le (by omega)
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_mod
      have hd2 : 2 ≤ d := by
        fin_cases hd_mem <;> omega
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  · rintro (hp | hp)
    · have hle := List.all_eq_true.mp ps_a_le p hp
      exact ⟨of_decide_eq_true hle, ps_a_primes p hp⟩
    · have hle := List.all_eq_true.mp ps_b_le p hp
      exact ⟨of_decide_eq_true hle, ps_b_primes p hp⟩

lemma ps_ab_disj_mem {p : ℕ} (hpa : p ∈ ps_a) (hpb : p ∈ ps_b) : False := by
  have hdisj := List.all_eq_true.mp ps_ab_disj p hpa
  simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at hdisj
  exact hdisj hpb

lemma prod_list_eq (l : List ℕ) (hl : l.Nodup) (hpr : ∀ p ∈ l, p.Prime) :
    ∏ p ∈ l.toFinset, (1 - (p : ℝ)⁻¹) =
      (((l.map (fun p => p - 1)).prod : ℕ) : ℝ) / (((l.map id).prod : ℕ) : ℝ) := by
  rw [List.prod_toFinset _ hl]
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at hl
    have hp := hpr p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hpr q (by simp [hq])
    have ht0N : (t.map id).prod ≠ 0 := List.prod_ne_zero (by
      intro h0; rw [List.mem_map] at h0; obtain ⟨q, hqt, hq0⟩ := h0
      exact (ht q hqt).ne_zero hq0)
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; simp
    have ht0 : (((t.map id).prod : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ht0N
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      ih hl.2 ht]
    rw [Nat.cast_mul, Nat.cast_mul, hcast]
    simp only [id_eq]
    field_simp

lemma V_1000_bounds : 0.080962 ≤ V 1000 ∧ V 1000 ≤ 0.080973 := by
  unfold V
  rw [primesLE_1000_eq]
  have hprod : ∏ p ∈ ps1000.toFinset, (1 - (p : ℝ)⁻¹) =
      (∏ p ∈ ps_a.toFinset, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ ps_b.toFinset, (1 - (p : ℝ)⁻¹) := by
    rw [ps1000, List.toFinset_append, Finset.prod_union]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [List.mem_toFinset] at hpa hpb
    exact ps_ab_disj_mem hpa hpb
  have ha_eq := prod_list_eq ps_a (ps_a_nodup.imp (fun {_ _} h => ne_of_lt h)) ps_a_primes
  have hb_eq := prod_list_eq ps_b (ps_b_nodup.imp (fun {_ _} h => ne_of_lt h)) ps_b_primes
  have ha_den : (0 : ℝ) < (ps_a.map id).prod := by
    exact_mod_cast Nat.pos_of_ne_zero (List.prod_ne_zero (by
      intro h0; rw [List.mem_map] at h0; obtain ⟨q, hqt, hq0⟩ := h0
      exact (ps_a_primes q hqt).ne_zero hq0))
  have hb_den : (0 : ℝ) < (ps_b.map id).prod := by
    exact_mod_cast Nat.pos_of_ne_zero (List.prod_ne_zero (by
      intro h0; rw [List.mem_map] at h0; obtain ⟨q, hqt, hq0⟩ := h0
      exact (ps_b_primes q hqt).ne_zero hq0))
  have hva_lo : (9175 / 100000 : ℝ) ≤ ∏ p ∈ ps_a.toFinset, (1 - (p : ℝ)⁻¹) := by
    rw [ha_eq, div_le_div_iff₀ (by norm_num) ha_den]
    exact_mod_cast va_low
  have hva_hi : ∏ p ∈ ps_a.toFinset, (1 - (p : ℝ)⁻¹) ≤ (9176 / 100000 : ℝ) := by
    rw [ha_eq, div_le_div_iff₀ ha_den (by norm_num)]
    exact_mod_cast va_up
  have hvb_lo : (88243 / 100000 : ℝ) ≤ ∏ p ∈ ps_b.toFinset, (1 - (p : ℝ)⁻¹) := by
    rw [hb_eq, div_le_div_iff₀ (by norm_num) hb_den]
    exact_mod_cast vb_low
  have hvb_hi : ∏ p ∈ ps_b.toFinset, (1 - (p : ℝ)⁻¹) ≤ (88244 / 100000 : ℝ) := by
    rw [hb_eq, div_le_div_iff₀ hb_den (by norm_num)]
    exact_mod_cast vb_up
  rw [hprod]
  constructor
  · have h1 := mul_le_mul hva_lo hvb_lo (by norm_num) (by linarith)
    linarith [show (0.080962 : ℝ) ≤ (9175 / 100000 : ℝ) * (88243 / 100000 : ℝ) by norm_num]
  · have ha0 : 0 ≤ ∏ p ∈ ps_a.toFinset, (1 - (p : ℝ)⁻¹) := by linarith
    have h1 := mul_le_mul hva_hi hvb_hi (by linarith) (by norm_num)
    linarith [show (9176 / 100000 : ℝ) * (88244 / 100000 : ℝ) ≤ (0.080973 : ℝ) by norm_num]

lemma log_bound_from_pow_low {p k : ℕ} (hp : 1 ≤ p) (hk : 2 ^ k ≤ p ^ 10) :
    (k : ℝ) / 10 * Real.log 2 ≤ Real.log p := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hkR : ((2 ^ k : ℕ) : ℝ) ≤ ((p ^ 10 : ℕ) : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) hkR
  push_cast at h
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

lemma log_bound_from_pow_up {p k : ℕ} (hp : 1 ≤ p) (hk : p ^ 10 ≤ 2 ^ k) :
    Real.log p ≤ (k : ℝ) / 10 * Real.log 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hkR : ((p ^ 10 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk
  have h := Real.log_le_log (by positivity) hkR
  push_cast at h
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

lemma S_log_1000_bounds :
    5.5452 ≤ ∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p ∧
    ∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p ≤ 5.7090 := by
  rw [primesLE_1000_eq]
  have hsum : ∑ p ∈ ps1000.toFinset, Real.log p / p =
      (pk_a.map (fun x => Real.log x.1 / x.1)).sum +
      (pk_b.map (fun x => Real.log x.1 / x.1)).sum := by
    have hdisj : Disjoint ps_a.toFinset ps_b.toFinset := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      rw [List.mem_toFinset] at hpa hpb
      exact ps_ab_disj_mem hpa hpb
    rw [ps1000, List.toFinset_append, Finset.sum_union hdisj,
      List.sum_toFinset _ (ps_a_nodup.imp (fun {_ _} h => ne_of_lt h)),
      List.sum_toFinset _ (ps_b_nodup.imp (fun {_ _} h => ne_of_lt h)),
      ← pk_a_map, ← pk_b_map, List.map_map, List.map_map]
    rfl
  rw [hsum]
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlow_list : ∀ (l : List (ℕ × ℕ)) (hpr : ∀ x ∈ l, 2 ≤ x.1) (hpow : ∀ x ∈ l, 2 ^ x.2 ≤ x.1 ^ 10),
      (((l.map (fun x => x.2 * 1000 / x.1)).sum : ℕ) : ℝ) / 10000 * Real.log 2 ≤
        (l.map (fun x => Real.log x.1 / x.1)).sum := by
    intro l hpr hpow
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hx2 : 2 ≤ x.1 := hpr x (by simp)
      have hx0 : (0 : ℝ) < x.1 := by exact_mod_cast (by omega : 0 < x.1)
      have hlog := log_bound_from_pow_low (by omega : 1 ≤ x.1) (hpow x (by simp))
      have hdiv : ((x.2 * 1000 / x.1 : ℕ) : ℝ) * x.1 ≤ (x.2 * 1000 : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (x.2 * 1000) x.1
      have hterm : ((x.2 * 1000 / x.1 : ℕ) : ℝ) / 10000 * Real.log 2 ≤ Real.log x.1 / x.1 := by
        have h1 : ((x.2 * 1000 / x.1 : ℕ) : ℝ) / 10000 ≤ (x.2 : ℝ) / 10 / x.1 := by
          rw [div_le_div_iff₀ (by norm_num) hx0]
          linarith
        have h2 : (x.2 : ℝ) / 10 / x.1 * Real.log 2 ≤ Real.log x.1 / x.1 := by
          calc (x.2 : ℝ) / 10 / x.1 * Real.log 2
              = ((x.2 : ℝ) / 10 * Real.log 2) / x.1 := by ring
            _ ≤ Real.log x.1 / x.1 := div_le_div_of_nonneg_right hlog hx0.le
        calc ((x.2 * 1000 / x.1 : ℕ) : ℝ) / 10000 * Real.log 2
            ≤ ((x.2 : ℝ) / 10 / x.1) * Real.log 2 :=
              mul_le_mul_of_nonneg_right h1 (Real.log_pos (by norm_num)).le
          _ ≤ Real.log x.1 / x.1 := h2
      have iht := ih (fun y hy => hpr y (by simp [hy])) (fun y hy => hpow y (by simp [hy]))
      linarith
  have hup_list : ∀ (l : List (ℕ × ℕ)) (hpr : ∀ x ∈ l, 2 ≤ x.1) (hpow : ∀ x ∈ l, x.1 ^ 10 ≤ 2 ^ (x.2 + 1)),
      (l.map (fun x => Real.log x.1 / x.1)).sum ≤
        (((l.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum : ℕ) : ℝ) / 10000 * Real.log 2 := by
    intro l hpr hpow
    induction l with
    | nil => simp
    | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hx2 : 2 ≤ x.1 := hpr x (by simp)
      have hx0 : (0 : ℝ) < x.1 := by exact_mod_cast (by omega : 0 < x.1)
      have hlog := log_bound_from_pow_up (by omega : 1 ≤ x.1) (hpow x (by simp))
      have hdiv : (x.2 + 1 : ℝ) * 1000 ≤ (((x.2 + 1) * 1000 + x.1 - 1) / x.1 : ℕ) * (x.1 : ℝ) := by
        have hnat : (x.2 + 1) * 1000 ≤ (((x.2 + 1) * 1000 + x.1 - 1) / x.1) * x.1 := by
          have := Nat.lt_div_mul_add (a := (x.2 + 1) * 1000 + x.1 - 1) (by omega : 0 < x.1)
          omega
        exact_mod_cast hnat
      have hterm : Real.log x.1 / x.1 ≤
          (((x.2 + 1) * 1000 + x.1 - 1) / x.1 : ℕ) / 10000 * Real.log 2 := by
        have h1 : ((x.2 + 1 : ℕ) : ℝ) / 10 / x.1 ≤
            (((x.2 + 1) * 1000 + x.1 - 1) / x.1 : ℕ) / 10000 := by
          rw [div_le_div_iff₀ hx0 (by norm_num)]
          push_cast at hdiv ⊢
          linarith
        have h2 : Real.log x.1 / x.1 ≤ ((x.2 + 1 : ℕ) : ℝ) / 10 / x.1 * Real.log 2 := by
          calc Real.log x.1 / x.1
              ≤ (((x.2 + 1 : ℕ) : ℝ) / 10 * Real.log 2) / x.1 :=
                div_le_div_of_nonneg_right hlog hx0.le
            _ = ((x.2 + 1 : ℕ) : ℝ) / 10 / x.1 * Real.log 2 := by ring
        exact h2.trans (mul_le_mul_of_nonneg_right h1 (Real.log_pos (by norm_num)).le)
      have iht := ih (fun y hy => hpr y (by simp [hy])) (fun y hy => hpow y (by simp [hy]))
      linarith
  have hpa : ∀ x ∈ pk_a, 2 ≤ x.1 := fun x hx => by
    have : x.1 ∈ ps_a := pk_a_map ▸ List.mem_map_of_mem hx
    exact (ps_a_primes x.1 this).two_le
  have hpb : ∀ x ∈ pk_b, 2 ≤ x.1 := fun x hx => by
    have : x.1 ∈ ps_b := pk_b_map ▸ List.mem_map_of_mem hx
    exact (ps_b_primes x.1 this).two_le
  constructor
  · have ha := hlow_list pk_a hpa pk_a_pow_low
    have hb := hlow_list pk_b hpb pk_b_pow_low
    have hna : (68424 : ℝ) ≤ ((pk_a.map (fun x => x.2 * 1000 / x.1)).sum : ℕ) := by
      exact_mod_cast pk_a_sum_low
    have hnb : (11577 : ℝ) ≤ ((pk_b.map (fun x => x.2 * 1000 / x.1)).sum : ℕ) := by
      exact_mod_cast pk_b_sum_low
    have hcomb : ((68424 + 11577 : ℝ) / 10000) * 0.6931471803 ≤
        (pk_a.map (fun x => Real.log x.1 / x.1)).sum +
        (pk_b.map (fun x => Real.log x.1 / x.1)).sum := by
      have hpos1 : (0 : ℝ) ≤ ((pk_a.map (fun x => x.2 * 1000 / x.1)).sum : ℕ) := Nat.cast_nonneg _
      have hpos2 : (0 : ℝ) ≤ ((pk_b.map (fun x => x.2 * 1000 / x.1)).sum : ℕ) := Nat.cast_nonneg _
      nlinarith
    linarith [show (5.5452 : ℝ) ≤ ((68424 + 11577 : ℝ) / 10000) * 0.6931471803 by norm_num]
  · have ha := hup_list pk_a hpa pk_a_pow_up
    have hb := hup_list pk_b hpb pk_b_pow_up
    have hna : (((pk_a.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum : ℕ) : ℝ) ≤ 70577 := by
      exact_mod_cast pk_a_sum_up
    have hnb : (((pk_b.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum : ℕ) : ℝ) ≤ 11785 := by
      exact_mod_cast pk_b_sum_up
    have hcomb : (pk_a.map (fun x => Real.log x.1 / x.1)).sum +
        (pk_b.map (fun x => Real.log x.1 / x.1)).sum ≤
        ((70577 + 11785 : ℝ) / 10000) * 0.6931471808 := by
      have hpos1 : (0 : ℝ) ≤ ((pk_a.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum : ℕ) :=
        Nat.cast_nonneg _
      have hpos2 : (0 : ℝ) ≤ ((pk_b.map (fun x => ((x.2 + 1) * 1000 + x.1 - 1) / x.1)).sum : ℕ) :=
        Nat.cast_nonneg _
      nlinarith
    linarith [show ((70577 + 11785 : ℝ) / 10000) * 0.6931471808 ≤ (5.7090 : ℝ) by norm_num]

lemma rpow_poly_step (k : ℝ) (hk : 0 ≤ k) :
    k ^ 3 * (4 * k + 7) ^ 4 ≤ (k + 1) ^ 3 * (4 * k + 4) ^ 4 := by
  have h : (k + 1) ^ 3 * (4 * k + 4) ^ 4 - k ^ 3 * (4 * k + 7) ^ 4 =
      256 + 1792 * k + 5376 * k ^ 2 + 6559 * k ^ 3 + 3472 * k ^ 4 + 672 * k ^ 5 := by ring
  have hnn : 0 ≤ 256 + 1792 * k + 5376 * k ^ 2 + 6559 * k ^ 3 + 3472 * k ^ 4 + 672 * k ^ 5 := by
    positivity
  linarith

lemma primePowerConst_le : OMALib.Mertens.primePowerConst ≤ 1.44 := by
  unfold OMALib.Mertens.primePowerConst
  have hs := OMALib.Mertens.summable_log_div_mul_sub_one
  rw [← hs.sum_add_tsum_nat_add 100]
  have hhead : ∑ n ∈ Finset.range 100, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1.26 := by
    have hsplit : ∑ n ∈ Finset.range 100, Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) =
        ∑ n ∈ (Finset.Ico 2 100 : Finset ℕ), Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) := by
      have h02 : (Finset.range 100 : Finset ℕ) = {0, 1} ∪ Finset.Ico 2 100 := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega
      rw [h02, Finset.sum_union (by decide)]
      simp
    rw [hsplit]
    have hsum_eq : ∑ n ∈ (Finset.Ico 2 100 : Finset ℕ), Real.log n / ((n : ℝ) * ((n : ℝ) - 1)) =
        (pp100.map (fun x => Real.log x.1 / ((x.1 : ℝ) * ((x.1 : ℝ) - 1)))).sum := by
      have hto : (pp100.map Prod.fst).toFinset = (Finset.Ico 2 100 : Finset ℕ) := by
        ext n
        simp only [List.mem_toFinset, Finset.mem_Ico]
        constructor
        · intro hn
          have hb := List.all_eq_true.mp pp100_bounds
          rw [List.mem_map] at hn
          obtain ⟨x, hx, rfl⟩ := hn
          have := hb x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact this
        · rintro ⟨hn2, hn100⟩
          have hm := List.all_eq_true.mp pp100_mem_all n (List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩)
          simpa [List.elem_eq_mem] using hm
      rw [← hto, List.sum_toFinset _ pp100_nodup, List.map_map]
      rfl
    rw [hsum_eq]
    have hup : ∀ (l : List (ℕ × ℕ)) (hpr : ∀ x ∈ l, 2 ≤ x.1) (hpow : ∀ x ∈ l, x.1 ^ 10 ≤ 2 ^ x.2),
        (l.map (fun x => Real.log x.1 / ((x.1 : ℝ) * ((x.1 : ℝ) - 1)))).sum ≤
          (((l.map (fun x => (x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1)))).sum : ℕ) : ℝ) /
            10000 * Real.log 2 := by
      intro l hpr hpow
      induction l with
      | nil => simp
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hx2 : 2 ≤ x.1 := hpr x (by simp)
        have hxden : 0 < x.1 * (x.1 - 1) := Nat.mul_pos (by omega) (by omega)
        have hxdenR : (0 : ℝ) < ((x.1 * (x.1 - 1) : ℕ) : ℝ) := by exact_mod_cast hxden
        have hxcast : ((x.1 * (x.1 - 1) : ℕ) : ℝ) = (x.1 : ℝ) * ((x.1 : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
        have hlog := log_bound_from_pow_up (by omega : 1 ≤ x.1) (hpow x (by simp))
        have hdiv : (x.2 : ℝ) * 1000 ≤
            ((x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1)) : ℕ) * ((x.1 * (x.1 - 1) : ℕ) : ℝ) := by
          have hnat : x.2 * 1000 ≤ ((x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1))) * (x.1 * (x.1 - 1)) := by
            have := Nat.lt_div_mul_add (a := x.2 * 1000 + x.1 * (x.1 - 1) - 1) hxden
            omega
          exact_mod_cast hnat
        have h1 : (x.2 : ℝ) / 10 / ((x.1 : ℝ) * ((x.1 : ℝ) - 1)) ≤
            ((x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1)) : ℕ) / 10000 := by
          rw [← hxcast, div_le_div_iff₀ hxdenR (by norm_num)]
          linarith
        have h2 : Real.log x.1 / ((x.1 : ℝ) * ((x.1 : ℝ) - 1)) ≤
            (x.2 : ℝ) / 10 / ((x.1 : ℝ) * ((x.1 : ℝ) - 1)) * Real.log 2 := by
          rw [← hxcast]
          calc Real.log x.1 / ((x.1 * (x.1 - 1) : ℕ) : ℝ)
              ≤ ((x.2 : ℝ) / 10 * Real.log 2) / ((x.1 * (x.1 - 1) : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hlog hxdenR.le
            _ = (x.2 : ℝ) / 10 / ((x.1 * (x.1 - 1) : ℕ) : ℝ) * Real.log 2 := by ring
        have hterm := h2.trans (mul_le_mul_of_nonneg_right h1 (Real.log_pos (by norm_num)).le)
        have iht := ih (fun y hy => hpr y (by simp [hy])) (fun y hy => hpow y (by simp [hy]))
        linarith
    have hmem : ∀ x ∈ pp100, 2 ≤ x.1 := fun x hx => by
      have := List.all_eq_true.mp pp100_bounds x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have h1 := hup pp100 hmem pp100_pow
    have h2 : (((pp100.map (fun x => (x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1)))).sum : ℕ) : ℝ) ≤ 18133 := by
      exact_mod_cast pp100_sum
    have hlog2 := Real.log_two_lt_d9
    have hpos_sum : (0 : ℝ) ≤ ((pp100.map (fun x => (x.2 * 1000 + x.1 * (x.1 - 1) - 1) / (x.1 * (x.1 - 1)))).sum : ℕ) :=
      Nat.cast_nonneg _
    nlinarith [show (18133 : ℝ) / 10000 * 0.6931471808 ≤ 1.26 by norm_num]
  have htail : ∑' k : ℕ, Real.log ((k + 100 : ℕ) : ℝ) / (((k + 100 : ℕ) : ℝ) * (((k + 100 : ℕ) : ℝ) - 1)) ≤ 0.18 := by
    have hstep : ∀ k : ℕ,
        Real.log ((k + 100 : ℕ) : ℝ) / (((k + 100 : ℕ) : ℝ) * (((k + 100 : ℕ) : ℝ) - 1)) ≤
          (1600 / 297 : ℝ) * (((k + 99 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - ((k + 100 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
      intro k
      set m : ℝ := ((k + 100 : ℕ) : ℝ)
      set n : ℝ := ((k + 99 : ℕ) : ℝ)
      have hn : (99 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast (by omega : 99 ≤ k + 99)
      have hm : m = n + 1 := by simp [m, n]; ring
      have hn_pos : 0 < n := by linarith
      have hm_pos : 0 < m := by linarith
      have hlog : Real.log m ≤ 4 * m ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hm_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have hden : (99 / 100 : ℝ) * m ^ 2 ≤ m * (m - 1) := by
        have hm100 : 100 ≤ m := by linarith
        nlinarith
      have hterm : Real.log m / (m * (m - 1)) ≤ (400 / 99 : ℝ) * m ^ (-(7 / 4 : ℝ)) := by
        have hm1 : 0 < m * (m - 1) := by nlinarith
        have hpow_eq : m ^ (1 / 4 : ℝ) / m ^ 2 = m ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast m 2, ← Real.rpow_sub hm_pos]
          norm_num
        calc Real.log m / (m * (m - 1))
            ≤ Real.log m / ((99 / 100 : ℝ) * m ^ 2) :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) hden
          _ ≤ (4 * m ^ (1 / 4 : ℝ)) / ((99 / 100 : ℝ) * m ^ 2) :=
              div_le_div_of_nonneg_right hlog (by positivity)
          _ = (400 / 99 : ℝ) * (m ^ (1 / 4 : ℝ) / m ^ 2) := by ring
          _ = (400 / 99 : ℝ) * m ^ (-(7 / 4 : ℝ)) := by rw [hpow_eq]
      have hdiff : (3 / 4 : ℝ) * m ^ (-(7 / 4 : ℝ)) ≤ n ^ (-(3 / 4 : ℝ)) - m ^ (-(3 / 4 : ℝ)) := by
        have hpoly := rpow_poly_step n hn_pos.le
        rw [← hm] at hpoly
        have h1 : (n ^ 3 * (4 * m + 3) ^ 4 : ℝ) ≤ m ^ 3 * (4 * n + 4) ^ 4 := by
          have : 4 * n + 7 = 4 * m + 3 := by rw [hm]; ring
          rwa [← this]
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast n 3, ← Real.rpow_natCast (4 * m + 3) 4,
          ← Real.rpow_natCast m 3, ← Real.rpow_natCast (4 * n + 4) 4,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        have h3 : n ^ (3 / 4 : ℝ) * (4 * m + 3) ≤ m ^ (3 / 4 : ℝ) * (4 * m) := by
          have : 4 * n + 4 = 4 * m := by rw [hm]; ring
          rwa [this] at h2
        have hpos_nm : 0 < m ^ (7 / 4 : ℝ) * n ^ (3 / 4 : ℝ) := by positivity
        have h4 : (3 / 4 : ℝ) * m ^ (-(7 / 4 : ℝ)) = 3 / (4 * m ^ (7 / 4 : ℝ)) := by
          rw [Real.rpow_neg hm_pos.le]; ring
        have h5 : n ^ (-(3 / 4 : ℝ)) - m ^ (-(3 / 4 : ℝ)) =
            (m ^ (3 / 4 : ℝ) - n ^ (3 / 4 : ℝ)) / (m ^ (3 / 4 : ℝ) * n ^ (3 / 4 : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hm_pos.le]
          have hnz1 : n ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          have hnz2 : m ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          field_simp
        rw [h4, h5, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_split : m ^ (7 / 4 : ℝ) = m * m ^ (3 / 4 : ℝ) := by
          calc m ^ (7 / 4 : ℝ) = m ^ (1 + 3 / 4 : ℝ) := by norm_num
            _ = m ^ (1 : ℝ) * m ^ (3 / 4 : ℝ) := Real.rpow_add hm_pos _ _
            _ = m * m ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
        rw [hm_split]
        nlinarith [Real.rpow_pos_of_pos hm_pos (3 / 4 : ℝ), Real.rpow_pos_of_pos hn_pos (3 / 4 : ℝ)]
      calc Real.log m / (m * (m - 1))
          ≤ (400 / 99 : ℝ) * m ^ (-(7 / 4 : ℝ)) := hterm
        _ ≤ (400 / 99 : ℝ) * ((4 / 3 : ℝ) * (n ^ (-(3 / 4 : ℝ)) - m ^ (-(3 / 4 : ℝ)))) := by
            gcongr; linarith
        _ = (1600 / 297 : ℝ) * (n ^ (-(3 / 4 : ℝ)) - m ^ (-(3 / 4 : ℝ))) := by ring
    have hsum_le : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, Real.log ((k + 100 : ℕ) : ℝ) /
          (((k + 100 : ℕ) : ℝ) * (((k + 100 : ℕ) : ℝ) - 1)) ≤ 0.18 := by
      intro N
      calc ∑ k ∈ Finset.range N, Real.log ((k + 100 : ℕ) : ℝ) /
              (((k + 100 : ℕ) : ℝ) * (((k + 100 : ℕ) : ℝ) - 1))
          ≤ ∑ k ∈ Finset.range N, (1600 / 297 : ℝ) *
              (((k + 99 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - ((k + 100 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = (1600 / 297 : ℝ) * ∑ k ∈ Finset.range N,
              (((k + 99 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - ((k + 100 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) :=
            (Finset.mul_sum _ _ _).symm
        _ = (1600 / 297 : ℝ) * ((99 : ℝ) ^ (-(3 / 4 : ℝ)) - ((N + 99 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
            congr 1
            have htele := Finset.sum_range_sub' (fun k : ℕ => ((k + 99 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) N
            simpa [Nat.add_assoc] using htele
        _ ≤ (1600 / 297 : ℝ) * (99 : ℝ) ^ (-(3 / 4 : ℝ)) := by
            have : 0 ≤ ((N + 99 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
            gcongr; linarith
        _ ≤ (1600 / 297 : ℝ) * (1 / 31 : ℝ) := by
            have h31 : (31 : ℝ) ^ 4 ≤ (99 : ℝ) ^ 3 := by norm_num
            have h31r : (31 : ℝ) ≤ (99 : ℝ) ^ (3 / 4 : ℝ) := by
              have h := Real.rpow_le_rpow (by positivity) h31 (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rw [← Real.rpow_natCast (31 : ℝ) 4, ← Real.rpow_natCast (99 : ℝ) 3,
                ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
              norm_num at h; exact h
            have hinv : (99 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 31 := by
              rw [Real.rpow_neg (by norm_num), one_div]
              exact inv_anti₀ (by norm_num) h31r
            gcongr
        _ ≤ 0.18 := by norm_num
    have hs100 : Summable (fun k : ℕ =>
        Real.log ((k + 100 : ℕ) : ℝ) / (((k + 100 : ℕ) : ℝ) * (((k + 100 : ℕ) : ℝ) - 1))) :=
      (summable_nat_add_iff 100).mpr hs
    exact le_of_tendsto_of_tendsto' hs100.hasSum.tendsto_sum_nat tendsto_const_nhds hsum_le
  linarith

lemma log_1000_bounds : 6.90374 < Real.log 1000 ∧ Real.log 1000 < 6.91068 := by
  have h1N : (2 ^ 249) ^ 4 < (1000 ^ 25) ^ 4 := by decide
  have h2N : (1000 ^ 25) ^ 4 < (2 ^ 199) ^ 4 * 2 ^ 201 := by decide
  have h1 : (((2 : ℝ) ^ 249) ^ 4) < (((1000 : ℝ) ^ 25) ^ 4) := by exact_mod_cast h1N
  have h2 : (((1000 : ℝ) ^ 25) ^ 4) < (((2 : ℝ) ^ 199) ^ 4 * (2 : ℝ) ^ 201) := by exact_mod_cast h2N
  have hl1 := Real.log_lt_log (by positivity) h1
  have hl2 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow] at hl2
  push_cast at hl1 hl2
  have hlog2_lo := Real.log_two_gt_d9
  have hlog2_hi := Real.log_two_lt_d9
  constructor <;> linarith

lemma exp_upper_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) + x ^ 5 / 100 := by
  have hb := Real.exp_bound (x := x) (n := 5) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  have habs : |x| = x := abs_of_nonneg hx0
  rw [habs] at hb
  have hle := (abs_le.mp hb).2
  norm_num at hle ⊢
  linarith

lemma mertensG_bounds_ge_1000 {N : ℕ} (hN : 1000 ≤ N) :
    OMALib.Mertens.mertensG N - OMALib.Mertens.mertensG 1000 ≤
        (Real.log 4 - 1 + 0.025) * (1 / Real.log 1000 - 1 / Real.log N) ∧
      (-1 - OMALib.Mertens.primePowerConst - 0.001) * (1 / Real.log 1000 - 1 / Real.log N) ≤
        OMALib.Mertens.mertensG N - OMALib.Mertens.mertensG 1000 := by
  have hG_step_sharp : ∀ t : ℕ, 1000 ≤ t →
      OMALib.Mertens.mertensG (t + 1) - OMALib.Mertens.mertensG t ≤
        (Real.log 4 - 1 + 0.025) * (1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ)) ∧
      (-1 - OMALib.Mertens.primePowerConst - 0.001) *
          (1 / Real.log t - 1 / Real.log ((t + 1 : ℕ) : ℝ)) ≤
        OMALib.Mertens.mertensG (t + 1) - OMALib.Mertens.mertensG t := by
    intro t ht
    set a := Real.log t
    set b := Real.log ((t + 1 : ℕ) : ℝ)
    have ht1000 : (1000 : ℝ) ≤ t := by exact_mod_cast ht
    have ha_pos : 0 < a := Real.log_pos (by linarith)
    have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
    have hb_pos : 0 < b := by linarith
    have hinv_nn : 0 ≤ 1 / a - 1 / b := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le ha_pos hab
    have hba_le : b - a ≤ 1 / 1000 := by
      have h1 : b - a = Real.log (((t + 1 : ℕ) : ℝ) / t) :=
        (Real.log_div (by positivity) (by positivity)).symm
      have h2 := Real.log_le_sub_one_of_pos (x := ((t + 1 : ℕ) : ℝ) / t) (by positivity)
      have h3 : ((t + 1 : ℕ) : ℝ) / t - 1 ≤ 1 / 1000 := by
        push_cast
        rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hrem_nonpos : (b - a) / b - (Real.log b - Real.log a) ≤ 0 := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne', inv_div] at h
      have : (b - a) / b = 1 - a / b := by field_simp
      linarith
    have hrem_lo : -0.001 * (1 / a - 1 / b) ≤ (b - a) / b - (Real.log b - Real.log a) := by
      have hq := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hq
      have he1 : (b - a) / b = 1 - a / b := by field_simp
      have he2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
      have he3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
      have h4 : (b - a) * ((b - a) / (a * b)) ≤ 0.001 * (1 / a - 1 / b) := by
        rw [← he2]
        exact mul_le_mul_of_nonneg_right (by linarith) hinv_nn
      linarith
    set S0 := ∑ p ∈ t.primesLE, Real.log p / p
    set S1 := ∑ p ∈ (t + 1).primesLE, Real.log p / p
    set F0 := ∑ p ∈ t.primesLE, (1 : ℝ) / p
    set F1 := ∑ p ∈ (t + 1).primesLE, (1 : ℝ) / p
    have hstep : F1 - F0 = (S1 - S0) / b := OMALib.Mertens.recip_step t
    have hdiff : OMALib.Mertens.mertensG (t + 1) - OMALib.Mertens.mertensG t =
        (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
      have e : OMALib.Mertens.mertensG (t + 1) - OMALib.Mertens.mertensG t =
          (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
        simp only [OMALib.Mertens.mertensG]; ring
      rw [e, hstep]; field_simp; ring
    have hS0_up := sum_log_div_le_sharp ht
    have hS0_lo := OMALib.Mertens.sum_log_div_ge_nat t
    rw [hdiff]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (show S0 - a ≤ Real.log 4 - 1 + 0.025 by linarith) hinv_nn
      linarith
    · have h1 := mul_le_mul_of_nonneg_right
        (show -1 - OMALib.Mertens.primePowerConst ≤ S0 - a by linarith) hinv_nn
      linarith
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hs := hG_step_sharp m hm
    have h1 : OMALib.Mertens.mertensG (m + 1) - OMALib.Mertens.mertensG 1000 =
        (OMALib.Mertens.mertensG (m + 1) - OMALib.Mertens.mertensG m) +
          (OMALib.Mertens.mertensG m - OMALib.Mertens.mertensG 1000) := by ring
    rw [h1]
    constructor
    · calc _ ≤ (Real.log 4 - 1 + 0.025) * (1 / Real.log m - 1 / Real.log ((m + 1 : ℕ) : ℝ)) +
            (Real.log 4 - 1 + 0.025) * (1 / Real.log 1000 - 1 / Real.log m) := add_le_add hs.1 ih.1
        _ = _ := by push_cast; ring
    · have hadd := add_le_add hs.2 ih.2
      have hring : (-1 - OMALib.Mertens.primePowerConst - 0.001) * (1 / Real.log 1000 - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
          (-1 - OMALib.Mertens.primePowerConst - 0.001) * (1 / Real.log m - 1 / Real.log ((m + 1 : ℕ) : ℝ)) +
          (-1 - OMALib.Mertens.primePowerConst - 0.001) * (1 / Real.log 1000 - 1 / Real.log m) := by
        ring
      push_cast at hring hadd ⊢
      linarith

lemma sum_inv_1000_bounds {N : ℕ} (hN : 1000 ≤ N) :
    Real.log (Real.log N / Real.log 1000) - 0.1810 ≤
        ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ ∧
      ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ ≤
        Real.log (Real.log N / Real.log 1000) + 0.2580 := by
  have hl1000_lo := log_1000_bounds.1
  have hl1000_hi := log_1000_bounds.2
  have hl1000_pos : 0 < Real.log 1000 := by linarith
  have hlN_ge : Real.log 1000 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlN_pos : 0 < Real.log N := by linarith
  have hG_bounds := mertensG_bounds_ge_1000 hN
  have hS1000 := S_log_1000_bounds
  have hSN_up := sum_log_div_le_sharp hN
  have hSN_lo := OMALib.Mertens.sum_log_div_ge_nat N
  have hpp := primePowerConst_le
  have hlog4_hi : Real.log 4 < 2 * 0.6931471808 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have heq : ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ -
        Real.log (Real.log N / Real.log 1000) =
      (OMALib.Mertens.mertensG N - OMALib.Mertens.mertensG 1000) +
      (∑ p ∈ N.primesLE, Real.log p / p - Real.log N) / Real.log N -
      (∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p - Real.log 1000) / Real.log 1000 := by
    rw [sum_inv_Ioc_eq 1000 N hN, Real.log_div hlN_pos.ne' hl1000_pos.ne']
    unfold OMALib.Mertens.mertensG
    ring
  have hinv_diff : 0 ≤ 1 / Real.log 1000 - 1 / Real.log N := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hl1000_pos hlN_ge
  constructor
  · have h1 : (-1 - OMALib.Mertens.primePowerConst) / Real.log N ≤
        (∑ p ∈ N.primesLE, Real.log p / p - Real.log N) / Real.log N :=
      div_le_div_of_nonneg_right (by linarith) hlN_pos.le
    have h2neg : (6.90374 - 5.7090) / Real.log 1000 ≤
        -((∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p - Real.log 1000) / Real.log 1000) := by
      rw [← neg_div]
      have : 6.90374 - 5.7090 ≤ -(∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p - Real.log 1000) := by
        linarith
      exact div_le_div_of_nonneg_right this hl1000_pos.le
    have h001 : -0.001 / Real.log 1000 ≤ -0.001 * (1 / Real.log 1000 - 1 / Real.log N) := by
      have hsub_le : 1 / Real.log 1000 - 1 / Real.log N ≤ 1 / Real.log 1000 := by
        have : 0 ≤ 1 / Real.log N := by positivity
        linarith
      have hmul := mul_le_mul_of_nonpos_left hsub_le (by norm_num : (-0.001 : ℝ) ≤ 0)
      linarith [show (-0.001 : ℝ) * (1 / Real.log 1000) = -0.001 / Real.log 1000 by ring]
    have hpp1 : (-1 - OMALib.Mertens.primePowerConst) * (1 / Real.log 1000 - 1 / Real.log N) +
        (-1 - OMALib.Mertens.primePowerConst) / Real.log N =
        (-1 - OMALib.Mertens.primePowerConst) / Real.log 1000 := by ring
    have hpp_bnd : (-1 - 1.44) / Real.log 1000 ≤ (-1 - OMALib.Mertens.primePowerConst) / Real.log 1000 :=
      div_le_div_of_nonneg_right (by linarith) hl1000_pos.le
    have hG2 : (-1 - OMALib.Mertens.primePowerConst) * (1 / Real.log 1000 - 1 / Real.log N) -
        0.001 * (1 / Real.log 1000 - 1 / Real.log N) ≤
        OMALib.Mertens.mertensG N - OMALib.Mertens.mertensG 1000 := by
      linarith [hG_bounds.2]
    have hcomb : (-1 - 1.44 - 0.001 + (6.90374 - 5.7090)) / Real.log 1000 ≤
        ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ -
          Real.log (Real.log N / Real.log 1000) := by
      have hsum_div : (-1 - 1.44 - 0.001 + (6.90374 - 5.7090)) / Real.log 1000 =
          (-1 - 1.44) / Real.log 1000 + (-0.001 / Real.log 1000) + (6.90374 - 5.7090) / Real.log 1000 := by
        ring
      rw [heq, hsum_div]
      linarith
    have hnum : -0.1810 * Real.log 1000 ≤ -1 - 1.44 - 0.001 + (6.90374 - 5.7090) := by nlinarith
    have hdiv : -0.1810 ≤ (-1 - 1.44 - 0.001 + (6.90374 - 5.7090)) / Real.log 1000 := by
      rw [le_div_iff₀ hl1000_pos]; linarith
    linarith
  · have h1 : (∑ p ∈ N.primesLE, Real.log p / p - Real.log N) / Real.log N ≤
        (Real.log 4 - 1 + 0.025) / Real.log N :=
      div_le_div_of_nonneg_right (by linarith) hlN_pos.le
    have h2 : -((∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p - Real.log 1000) / Real.log 1000) ≤
        (6.91068 - 5.5452) / Real.log 1000 := by
      rw [← neg_div]
      have : -(∑ p ∈ (1000 : ℕ).primesLE, Real.log p / p - Real.log 1000) ≤ 6.91068 - 5.5452 := by
        linarith
      exact div_le_div_of_nonneg_right this hl1000_pos.le
    have hG1 := hG_bounds.1
    have hcomb : ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ -
          Real.log (Real.log N / Real.log 1000) ≤
        (Real.log 4 - 1 + 0.025 + (6.91068 - 5.5452)) / Real.log 1000 := by
      have hsum_div : (Real.log 4 - 1 + 0.025 + (6.91068 - 5.5452)) / Real.log 1000 =
          (Real.log 4 - 1 + 0.025) * (1 / Real.log 1000 - 1 / Real.log N) +
          (Real.log 4 - 1 + 0.025) / Real.log N + (6.91068 - 5.5452) / Real.log 1000 := by ring
      rw [heq, hsum_div]
      linarith
    have hnum : (Real.log 4 - 1 + 0.025 + (6.91068 - 5.5452)) ≤ 0.2580 * Real.log 1000 := by
      nlinarith
    have hdiv : (Real.log 4 - 1 + 0.025 + (6.91068 - 5.5452)) / Real.log 1000 ≤ 0.2580 :=
      (div_le_iff₀ hl1000_pos).mpr hnum
    linarith

lemma tail_pp_le_1000 {N : ℕ} (hN : 1000 ≤ N) :
    ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 1000 := by
  have hsum_all : ∑ p ∈ Finset.Ioc 1000 N, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / p) =
      (1 : ℝ) / 1000 - (1 : ℝ) / N := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc 1000 (m + 1) = insert (m + 1) (Finset.Ioc 1000 m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp)]
      have hm1 : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by
        have : m + 1 - 1 = m := by omega
        rw [this]
      rw [hm1, ih]
      push_cast
      ring
  have h1 : ∀ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / p := by
    intro p hp
    have hp1000 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp1 : 1 ≤ p := by omega
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1]; simp
    rw [hcast]
    have : (0 : ℝ) < (p : ℝ) - 1 := by exact_mod_cast (by omega : 0 < p - 1)
    have : (0 : ℝ) < p := by positivity
    field_simp; ring_nf; rfl
  calc ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / p) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ p ∈ Finset.Ioc 1000 N, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => by
          have hp1000 := (Finset.mem_Ioc.mp hp).1
          have : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
          have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
          exact sub_nonneg.mpr (one_div_le_one_div_of_le this (by linarith)))
    _ = (1 : ℝ) / 1000 - (1 : ℝ) / N := hsum_all
    _ ≤ 1 / 1000 := sub_le_self _ (by positivity)

lemma V_bounds_ge_1000 {N : ℕ} (hN : 1000 ≤ N) :
    0.431 / Real.log N ≤ V N ∧ V N ≤ 0.671 / Real.log N := by
  have hl1000_lo := log_1000_bounds.1
  have hl1000_hi := log_1000_bounds.2
  have hl1000_pos : 0 < Real.log 1000 := by linarith
  have hlN_ge : Real.log 1000 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlN_pos : 0 < Real.log N := by linarith
  have hsum_inv := sum_inv_1000_bounds hN
  have hsub : (1000 : ℕ).primesLE ⊆ N.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hN, (Nat.mem_primesLE.mp hp).2⟩
  have hdiff : (Finset.Ioc 1000 N).filter Nat.Prime = N.primesLE \ (1000 : ℕ).primesLE := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h2, hp⟩, fun h => by omega⟩
    · rintro ⟨⟨h2, hp⟩, hnot⟩; refine ⟨⟨?_, h2⟩, hp⟩; by_contra hle; exact hnot ⟨by omega, hp⟩
  have hV_prod : V N = V 1000 * ∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    unfold V; rw [hdiff, mul_comm, Finset.prod_sdiff hsub]
  have hQ_pos : 0 < ∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  have hQ_ne : ∀ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
    intro h; linarith
  have hlogQ := Real.log_prod (s := (Finset.Ioc 1000 N).filter Nat.Prime)
    (f := fun p => (1 - (p : ℝ)⁻¹)) hQ_ne
  have hlogQ_up : Real.log (∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) ≤
      -∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ := by
    rw [hlogQ, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => by
      have := (OMALib.Mertens.log_one_sub_inv_bounds (Finset.mem_filter.mp hp).2).2
      rw [one_div] at this
      exact this
  have hlogQ_lo : -∑ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (p : ℝ)⁻¹ - 1 / 1000 ≤
      Real.log (∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) := by
    rw [hlogQ]
    have h1 : ∀ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime,
        -(p : ℝ)⁻¹ - (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ Real.log (1 - (p : ℝ)⁻¹) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
        linarith
      have hlo := Real.one_sub_inv_le_log_of_pos hpos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have heq : 1 - (1 - (p : ℝ)⁻¹)⁻¹ = -(p : ℝ)⁻¹ - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp; ring
      linarith
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum
    linarith [tail_pp_le_1000 hN]
  have hexp_split : ∀ t : ℝ, Real.exp t * Real.log 1000 / Real.log N =
      Real.exp (t - Real.log (Real.log N / Real.log 1000)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log (div_pos hlN_pos hl1000_pos)]
    field_simp
  have hV1000 := V_1000_bounds
  have hexp_259 : Real.exp 0.259 ≤ 1.296 := by
    have h := exp_upper_unit (by norm_num : (0 : ℝ) ≤ 0.259) (by norm_num : (0.259 : ℝ) ≤ 1)
    norm_num at h
    linarith
  have hexp_181 : Real.exp 0.181 ≤ 1.199 := by
    have h := exp_upper_unit (by norm_num : (0 : ℝ) ≤ 0.181) (by norm_num : (0.181 : ℝ) ≤ 1)
    norm_num at h
    linarith
  rw [hV_prod]
  constructor
  · have hQ_ge : Real.exp (-0.259) * Real.log 1000 / Real.log N ≤
        ∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
      rw [hexp_split, ← Real.exp_log hQ_pos]
      apply Real.exp_le_exp.mpr
      linarith [hsum_inv.2]
    have hprod_ge : (V 1000 * Real.log 1000) * Real.exp (-0.259) / Real.log N ≤
        V 1000 * ∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
      have := mul_le_mul_of_nonneg_left hQ_ge (V_pos 1000).le
      linarith [show V 1000 * (Real.exp (-0.259) * Real.log 1000 / Real.log N) =
        (V 1000 * Real.log 1000) * Real.exp (-0.259) / Real.log N by ring]
    have hexp_neg : 1 / 1.296 ≤ Real.exp (-0.259) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hexp_259
    have hnum_ge : 0.431 ≤ (V 1000 * Real.log 1000) * Real.exp (-0.259) := by
      have h1 : 0.080962 * 6.90374 ≤ V 1000 * Real.log 1000 := by nlinarith
      have h2 : (0.080962 * 6.90374) * (1 / 1.296) ≤ (V 1000 * Real.log 1000) * Real.exp (-0.259) := by
        nlinarith
      linarith [show (0.431 : ℝ) ≤ (0.080962 * 6.90374) * (1 / 1.296) by norm_num]
    exact (div_le_div_of_nonneg_right hnum_ge hlN_pos.le).trans hprod_ge
  · have hQ_le : ∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤
        Real.exp 0.181 * Real.log 1000 / Real.log N := by
      rw [hexp_split, ← Real.exp_log hQ_pos]
      apply Real.exp_le_exp.mpr
      linarith [hsum_inv.1]
    have hprod_le : V 1000 * ∏ p ∈ (Finset.Ioc 1000 N).filter Nat.Prime, (1 - (p : ℝ)⁻¹) ≤
        (V 1000 * Real.log 1000) * Real.exp 0.181 / Real.log N := by
      have := mul_le_mul_of_nonneg_left hQ_le (V_pos 1000).le
      linarith [show V 1000 * (Real.exp 0.181 * Real.log 1000 / Real.log N) =
        (V 1000 * Real.log 1000) * Real.exp 0.181 / Real.log N by ring]
    have hnum_le : (V 1000 * Real.log 1000) * Real.exp 0.181 ≤ 0.671 := by
      have h1 : V 1000 * Real.log 1000 ≤ 0.080973 * 6.91068 := by nlinarith
      have h2 : (V 1000 * Real.log 1000) * Real.exp 0.181 ≤ (0.080973 * 6.91068) * 1.199 := by
        nlinarith [Real.exp_pos 0.181]
      linarith [show (0.080973 * 6.91068) * 1.199 ≤ (0.671 : ℝ) by norm_num]
    exact hprod_le.trans (div_le_div_of_nonneg_right hnum_le hlN_pos.le)

end Erdos687LowerSieve


/-! ## Part 5: Buchstab + Selberg + Rankin + Two-Step Smooth Lower Bound -/

namespace Erdos687LowerSieve

lemma exp_lower_4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h
  norm_num at h
  linarith

lemma exp_lower_6_term {x : ℝ} (hx : 0 ≤ x) :
    x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  have hmem : 6 ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
  have hterm : x ^ 6 / (6 : ℕ).factorial ≤ ∑ i ∈ Finset.range 7, x ^ i / i.factorial :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
  rw [h6] at hterm
  exact hterm.trans h

lemma exp_nat_le_four_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Real.exp_add, mul_add, pow_add]
    have hexp1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 * 1) := by norm_num
    rw [← h4]
    exact mul_le_mul ih hexp1 (Real.exp_pos _).le (by positivity)

lemma log_two_lt_07 : Real.log 2 < 0.7 := by
  have h : (2 : ℝ) < Real.exp 0.7 := by
    have h1 := exp_lower_4 (by norm_num : (0 : ℝ) ≤ 0.7)
    linarith [show (2 : ℝ) < 1 + 0.7 + (0.7 : ℝ) ^ 2 / 2 + 0.7 ^ 3 / 6 + 0.7 ^ 4 / 24 by norm_num]
  rw [← Real.log_exp 0.7]
  exact Real.log_lt_log (by norm_num) h

lemma log_two_gt_05 : (0.5 : ℝ) ≤ Real.log 2 := by
  have hlog1000 := log_1000_bounds.1
  have h10 : Real.log 1000 < Real.log ((2 : ℝ) ^ 10) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h10
  norm_num at h10
  linarith

lemma log_one_add_le_self {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]

lemma exp_upper_247 : Real.exp 2.47 ≤ 11.95 := by
  have h1 := exp_upper_unit (by norm_num : (0 : ℝ) ≤ 2.47 / 3) (by norm_num : (2.47 : ℝ) / 3 ≤ 1)
  have h2 : Real.exp (2.47 / 3) ≤ 2.286 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h1
    norm_num at h1
    linarith
  have h3 : Real.exp 2.47 = (Real.exp (2.47 / 3)) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h3]
  have hpos : 0 ≤ Real.exp (2.47 / 3) := (Real.exp_pos _).le
  have hcub := pow_le_pow_left₀ hpos h2 3
  linarith [show (2.286 : ℝ) ^ 3 ≤ 11.95 by norm_num]

lemma exp_sub_one_le_of_le {M x : ℝ} (hM : 0 < M) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ ((Real.exp M - 1) / M) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ M)
    (sub_nonneg.mpr (div_le_one_of_le₀ hxM hM.le)) (div_nonneg hx0 hM.le)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [div_mul_cancel₀ x hM.ne'] at hconv
  have hrw : 1 - x / M + (x / M) * Real.exp M - 1 = ((Real.exp M - 1) / M) * x := by
    have : M ≠ 0 := hM.ne'
    field_simp; ring
  linarith

lemma log_upper_3 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * ((x - 1) / (x + 1) + ((x - 1) / (x + 1)) ^ 3 / (3 * (1 - ((x - 1) / (x + 1)) ^ 2))) := by
  let f : ℝ → ℝ := fun y =>
    2 * (y + y ^ 3 / (3 * (1 - y ^ 2))) - Real.log ((1 + y) / (1 - y))
  have hf_hasDeriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f
      (2 * (1 + ((3 * y ^ 2) * (3 * (1 - y ^ 2)) - y ^ 3 * (3 * (0 - 2 * y))) /
        (3 * (1 - y ^ 2)) ^ 2) -
        ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y))) y := by
    intro y hy
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have h1my : 1 - y ≠ 0 := by linarith [hy.2]
    have h1py : 1 + y ≠ 0 := by linarith [hy.1]
    have hpos : (1 + y) / (1 - y) ≠ 0 := div_ne_zero h1py h1my
    have hd_num : HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
      simpa using (hasDerivAt_pow 3 y)
    have hd_den : HasDerivAt (fun t : ℝ => 3 * (1 - t ^ 2)) (3 * (0 - 2 * y)) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 y)).const_mul 3
    have hd_rat : HasDerivAt (fun t : ℝ => t ^ 3 / (3 * (1 - t ^ 2)))
        (((3 * y ^ 2) * (3 * (1 - y ^ 2)) - y ^ 3 * (3 * (0 - 2 * y))) /
          (3 * (1 - y ^ 2)) ^ 2) y :=
      hd_num.div hd_den (mul_ne_zero (by norm_num) h1y)
    have hd_poly : HasDerivAt (fun t : ℝ => 2 * (t + t ^ 3 / (3 * (1 - t ^ 2))))
        (2 * (1 + ((3 * y ^ 2) * (3 * (1 - y ^ 2)) - y ^ 3 * (3 * (0 - 2 * y))) /
          (3 * (1 - y ^ 2)) ^ 2)) y :=
      ((hasDerivAt_id y).add hd_rat).const_mul 2
    have hd_quot : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
        (((0 + 1) * (1 - y) - (1 + y) * (0 - 1)) / (1 - y) ^ 2) y :=
      ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).div
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)) h1my
    have hd_quot' : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
        ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) y := by
      convert hd_quot using 1; ring
    have hd_log : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
        (((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y))) y :=
      hd_quot'.log hpos
    exact hd_poly.sub hd_log
  have hf_cont : ContinuousOn f (Set.Ico 0 1) := by
    intro y hy
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hpos : (1 + y) / (1 - y) ≠ 0 := by
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      exact (div_pos h1 h2).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact (ContinuousAt.mul continuousAt_const
      (continuousAt_id.add ((continuousAt_id.pow 3).div
        (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2)))
        (mul_ne_zero (by norm_num) h1y)))).sub
      (ContinuousAt.log ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by linarith [hy.2])) hpos)
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ico 0 1)) := by
    rw [interior_Ico]
    intro y hy
    exact (hf_hasDeriv y hy).differentiableAt.differentiableWithinAt
  have hf_nonneg : ∀ y ∈ interior (Set.Ico 0 1), 0 ≤ deriv f y := by
    rw [interior_Ico]
    intro y hy
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have h1my : 1 - y ≠ 0 := by linarith [hy.2]
    have h1py : 1 + y ≠ 0 := by linarith [hy.1]
    rw [(hf_hasDeriv y hy).deriv]
    have hsimp :
        2 * (1 + ((3 * y ^ 2) * (3 * (1 - y ^ 2)) - y ^ 3 * (3 * (0 - 2 * y))) /
          (3 * (1 - y ^ 2)) ^ 2) -
          ((1 * (1 - y) - (1 + y) * (-1)) / (1 - y) ^ 2) / ((1 + y) / (1 - y)) =
        4 * y ^ 4 / (3 * (1 - y ^ 2) ^ 2) := by
      have : (1 + y) * (1 - y) = 1 - y ^ 2 := by ring
      field_simp; ring
    rw [hsimp]
    positivity
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hf_cont hf_diff hf_nonneg
  let y : ℝ := (x - 1) / (x + 1)
  have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have hy1 : y < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hle : f 0 ≤ f y := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hy0, hy1⟩ hy0
  have hf0 : f 0 = 0 := by simp [f]
  have hx_eq : (1 + y) / (1 - y) = x := by
    dsimp [y]
    have hx1 : x + 1 ≠ 0 := by linarith
    have h1my : 1 - (x - 1) / (x + 1) ≠ 0 := by
      have : (x - 1) / (x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    field_simp; ring
  have hres : 0 ≤ f y := hf0 ▸ hle
  dsimp [f] at hres
  rw [hx_eq] at hres
  linarith

/-! ### Buchstab decomposition -/

noncomputable def sievedSet (y x : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter fun m => ∀ p ∈ x.primesLE, ¬ (m ≡ a p [MOD p])

noncomputable def sievedPivot (y p : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter fun m => m ≡ a p [MOD p] ∧ ∀ q ∈ (p - 1).primesLE, ¬ (m ≡ a q [MOD q])

lemma sievedSet_eq_forall_le (y x : ℕ) (a : ℕ → ℕ) :
    sievedSet y x a =
      (Finset.Icc 1 y).filter fun m => ∀ p ≤ x, p.Prime → ¬ (m ≡ a p [MOD p]) := by
  ext m
  simp only [sievedSet, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨hm, h⟩; exact ⟨hm, fun p hpx hp => h p ⟨hpx, hp⟩⟩
  · rintro ⟨hm, h⟩; exact ⟨hm, fun p ⟨hpx, hp⟩ => h p hpx hp⟩

lemma buchstab_card_le {w z y : ℕ} (hwz : w ≤ z) (a : ℕ → ℕ) :
    (sievedSet y w a).card ≤
      (sievedSet y z a).card + ∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, (sievedPivot y p a).card := by
  let Q := (Finset.Ioc w z).filter Nat.Prime
  have hsub : sievedSet y w a ⊆ sievedSet y z a ∪ Q.biUnion (fun p => sievedPivot y p a) := by
    intro m hm
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hmz : m ∈ sievedSet y z a
    · exact Or.inl hmz
    · right
      have hm' := Finset.mem_filter.mp hm
      have hm_icc : m ∈ Finset.Icc 1 y := hm'.1
      have hm_w : ∀ p ∈ w.primesLE, ¬ (m ≡ a p [MOD p]) := hm'.2
      have hnot : ¬ ∀ p ∈ z.primesLE, ¬ (m ≡ a p [MOD p]) :=
        fun h => hmz (Finset.mem_filter.mpr ⟨hm_icc, h⟩)
      push Not at hnot
      obtain ⟨p₀, hp₀_mem, hp₀_mod⟩ := hnot
      let P_m := Q.filter (fun p => m ≡ a p [MOD p])
      have hp₀_Q : p₀ ∈ Q := by
        rw [Nat.mem_primesLE] at hp₀_mem
        simp only [Q, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨?_, hp₀_mem.1⟩, hp₀_mem.2⟩
        by_contra hle
        exact hm_w p₀ (Nat.mem_primesLE.mpr ⟨by omega, hp₀_mem.2⟩) hp₀_mod
      have hPm_ne : P_m.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_Q, hp₀_mod⟩⟩
      let p := P_m.min' hPm_ne
      have hp_in : p ∈ P_m := Finset.min'_mem P_m hPm_ne
      have hp_Q : p ∈ Q := (Finset.mem_filter.mp hp_in).1
      have hp_mod : m ≡ a p [MOD p] := (Finset.mem_filter.mp hp_in).2
      refine ⟨p, hp_Q, ?_⟩
      simp only [sievedPivot, Finset.mem_filter]
      refine ⟨hm_icc, hp_mod, fun q hq => ?_⟩
      rw [Nat.mem_primesLE] at hq
      have hqp : q < p := by
        have hp_gt : w < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_Q).1).1
        omega
      by_cases hqw : q ≤ w
      · exact hm_w q (Nat.mem_primesLE.mpr ⟨hqw, hq.2⟩)
      · intro hmod
        have hq_Q : q ∈ Q := by
          have hp_le : p ≤ z := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_Q).1).2
          simp only [Q, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨by omega, by omega⟩, hq.2⟩
        have hq_Pm : q ∈ P_m := Finset.mem_filter.mpr ⟨hq_Q, hmod⟩
        have hp_le_q : p ≤ q := Finset.min'_le P_m q hq_Pm
        omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

/-! ### Selberg upper bound on `sievedPivot` -/

lemma omega_mod_shift_eq_one {p q r aq : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    OMALib.Sieve.omega (fun q' k => p * k + r ≡ aq [MOD q']) q = 1 := by
  unfold OMALib.Sieve.omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  let f : ℕ → ℕ := fun k => (p * k + r) % q
  have hinj : Set.InjOn f (Finset.range q) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have h1 : p * k₁ + r ≡ p * k₂ + r [MOD q] := heq
    have h2 : p * k₁ ≡ p * k₂ [MOD q] := Nat.ModEq.add_right_cancel' r h1
    have h3 : k₁ ≡ k₂ [MOD q] := h2.cancel_left_of_coprime hcop.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at h3
    exact h3
  have hmaps : Set.MapsTo f (Finset.range q) (Finset.range q) := by
    intro k _
    rw [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt _ hq.pos
  have hsurj : Set.SurjOn f (Finset.range q) (Finset.range q) :=
    Finset.surjOn_of_injOn_of_card_le f hmaps hinj le_rfl
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := hsurj (by
    rw [Finset.coe_range, Set.mem_Iio]
    exact Nat.mod_lt aq hq.pos)
  rw [Finset.card_eq_one]
  refine ⟨k₀, ?_⟩
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨Finset.mem_range.mp (Finset.mem_coe.mp hk₀_mem), hk₀_eq⟩, fun k hk => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk.1)) hk₀_mem (hk.2.trans hk₀_eq.symm)

lemma selberg_Sp_le {y p zS : ℕ} (hp : p.Prime) (hzS : 2 ≤ zS) (a : ℕ → ℕ) :
    ((sievedPivot y p a).card : ℝ) ≤
      ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
        (OMALib.Sieve.levelFamily (p - 1).primesLE zS) + 1 + (zS : ℝ) ^ 2 := by
  let r := a p % p
  let Np := y / p + 1
  let Q := (p - 1).primesLE
  let D := OMALib.Sieve.levelFamily Q zS
  let C : ℕ → ℕ → Prop := fun q k => p * k + r ≡ a q [MOD q]
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
  have hper : ∀ q n, C q n ↔ C q (n % q) := by
    intro q n
    simp only [C, Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have hp_pos : 0 < p := hp.pos
  have hω1_eq : ∀ q ∈ Q, OMALib.Sieve.omega C q = 1 := fun q hq =>
    omega_mod_shift_eq_one hp (hQ q hq) (by have h1 := (Nat.mem_primesLE.mp hq).1; omega)
  have hω0 : ∀ q ∈ Q, 0 < OMALib.Sieve.omega C q := fun q hq => by rw [hω1_eq q hq]; omega
  have hω1 : ∀ q ∈ Q, OMALib.Sieve.omega C q < q := fun q hq => by
    rw [hω1_eq q hq]; exact (hQ q hq).one_lt
  have hcard_le : (sievedPivot y p a).card ≤
      ((Finset.range Np).filter (fun k => ∀ q ∈ Q, ¬ C q k)).card := by
    refine Finset.card_le_card_of_injOn (fun m => m / p) (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ heq => ?_)
    · simp only [sievedPivot, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
      have hmr : m % p = r := hm.2.1
      have hdiv_lt : m / p < Np := Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)
      have hrecon : p * (m / p) + r = m := by rw [← hmr, Nat.div_add_mod]
      refine ⟨hdiv_lt, fun q hq => ?_⟩
      dsimp [C]
      rw [hrecon]
      exact hm.2.2 q hq
    · simp only [sievedPivot, Finset.coe_filter, Set.mem_ofPred_eq] at hm₁ hm₂
      have hr₁ : m₁ % p = r := hm₁.2.1
      have hr₂ : m₂ % p = r := hm₂.2.1
      have heq' : m₁ / p = m₂ / p := heq
      rw [← Nat.div_add_mod m₁ p, ← Nat.div_add_mod m₂ p, hr₁, hr₂, heq']
  have hsiev := OMALib.Sieve.selberg_residue Np Q hQ C hper hω0 hω1 D
    OMALib.Sieve.levelFamily_subset (OMALib.Sieve.levelFamily_down hQ)
    (OMALib.Sieve.empty_mem_levelFamily hzS)
  have hG_eq : OMALib.Sieve.selbergG (fun q : ℕ => (OMALib.Sieve.omega C q : ℝ) / q) D =
      OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D := by
    apply OMALib.Sieve.selbergG_congr OMALib.Sieve.levelFamily_subset
    intro q hq
    rw [hω1_eq q hq, Nat.cast_one, one_div]
  have hg0 : ∀ q ∈ Q, (0 : ℝ) < (q : ℝ)⁻¹ := fun q hq =>
    inv_pos.mpr (by exact_mod_cast (hQ q hq).pos)
  have hg1 : ∀ q ∈ Q, (q : ℝ)⁻¹ < 1 := fun q hq => by
    have : (1 : ℝ) < q := by exact_mod_cast (hQ q hq).one_lt
    exact inv_lt_one_of_one_lt₀ this
  have hG_ge1 : 1 ≤ OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D :=
    OMALib.Sieve.one_le_selbergG hg0 hg1 OMALib.Sieve.levelFamily_subset
      (OMALib.Sieve.empty_mem_levelFamily hzS)
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ q ∈ S₁ ∪ S₂, (OMALib.Sieve.omega C q : ℝ) ≤ (zS : ℝ) ^ 2 := by
    have hterm : ∀ S₁ ∈ D, ∀ S₂ ∈ D, ∏ q ∈ S₁ ∪ S₂, (OMALib.Sieve.omega C q : ℝ) = 1 := by
      intro S₁ h₁ S₂ h₂
      refine Finset.prod_eq_one fun q hq => ?_
      have hqQ : q ∈ Q := (Finset.union_subset (OMALib.Sieve.levelFamily_subset _ h₁)
        (OMALib.Sieve.levelFamily_subset _ h₂)) hq
      rw [hω1_eq q hqQ, Nat.cast_one]
    calc ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ q ∈ S₁ ∪ S₂, (OMALib.Sieve.omega C q : ℝ)
        = ∑ _S₁ ∈ D, ∑ _S₂ ∈ D, (1 : ℝ) :=
          Finset.sum_congr rfl fun S₁ h₁ => Finset.sum_congr rfl fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
      _ = (D.card : ℝ) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
      _ ≤ (zS : ℝ) ^ 2 := by
          have hcardD : (D.card : ℝ) ≤ zS := by exact_mod_cast OMALib.Sieve.card_levelFamily_le hQ zS
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardD 2
  have hNp_le : (Np : ℝ) ≤ (y : ℝ) / p + 1 := by
    dsimp [Np]; push_cast
    have hdiv : ((y / p : ℕ) : ℝ) ≤ (y : ℝ) / p := Nat.cast_div_le
    linarith
  have hdiv_le : (Np : ℝ) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D ≤
      ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D + 1 := by
    have hG_pos : 0 < OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D := by linarith
    have h1 : (Np : ℝ) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D ≤
        ((y : ℝ) / p + 1) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D :=
      div_le_div_of_nonneg_right hNp_le hG_pos.le
    have h2 : 1 / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D ≤ 1 :=
      div_le_one_of_le₀ hG_ge1 hG_pos.le
    rw [add_div] at h1
    linarith
  have hcast : ((sievedPivot y p a).card : ℝ) ≤
      (((Finset.range Np).filter (fun k => ∀ q ∈ Q, ¬ C q k)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hsiev2 : (((Finset.range Np).filter (fun k => ∀ q ∈ Q, ¬ C q k)).card : ℝ) ≤
      ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D + 1 + (zS : ℝ) ^ 2 := by
    have hsiev' : (((Finset.range Np).filter (fun k => ∀ q ∈ Q, ¬ C q k)).card : ℝ) ≤
        (Np : ℝ) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D +
          ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ q ∈ S₁ ∪ S₂, (OMALib.Sieve.omega C q : ℝ) := by
      rw [hG_eq] at hsiev
      convert hsiev
    exact hsiev'.trans (add_le_add hdiv_le hrem)
  exact hcast.trans hsiev2

/-! ### Rankin 8-block lower bound for `selbergG` -/

lemma mertens1Const_add_log2_le : OMALib.Mertens.mertens1Const + Real.log 2 ≤ 4.6 := by
  have hl2 := log_two_lt_07
  have hpp := primePowerConst_le
  have hm : OMALib.Mertens.mertens1Const = Real.log 4 + 1 + OMALib.Mertens.primePowerConst := rfl
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

lemma sum_C8_15_le :
    ∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp ((k : ℝ) * (3 / 2 : ℝ) / 8) - 1) / (k : ℝ) ≤ 2.46 := by
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) 8,
      (Real.exp ((k : ℝ) * (3 / 2 : ℝ) / 8) - 1) / (k : ℝ) ≤
        (((1 + ((k : ℝ) * 3 / 32) + ((k : ℝ) * 3 / 32) ^ 2 / 2 +
          ((k : ℝ) * 3 / 32) ^ 3 / 6 + ((k : ℝ) * 3 / 32) ^ 4 / 24 +
          ((k : ℝ) * 3 / 32) ^ 5 / 100) ^ 2 - 1) / (k : ℝ)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have harg0 : 0 ≤ (k : ℝ) * 3 / 32 := by positivity
    have harg1 : (k : ℝ) * 3 / 32 ≤ 1 := by linarith
    have hexp := exp_upper_unit harg0 harg1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hexp
    norm_num at hexp
    have hexp' : Real.exp ((k : ℝ) * 3 / 32) ≤
        1 + ((k : ℝ) * 3 / 32) + ((k : ℝ) * 3 / 32) ^ 2 / 2 +
          ((k : ℝ) * 3 / 32) ^ 3 / 6 + ((k : ℝ) * 3 / 32) ^ 4 / 24 +
          ((k : ℝ) * 3 / 32) ^ 5 / 100 := by linarith
    have hsq : Real.exp ((k : ℝ) * (3 / 2 : ℝ) / 8) = (Real.exp ((k : ℝ) * 3 / 32)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp' 2
    exact div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) (by linarith)
  have hsum := Finset.sum_le_sum hterm
  have hnum :
      (∑ k ∈ Finset.Icc (1 : ℕ) 8,
        (((1 + ((k : ℝ) * 3 / 32) + ((k : ℝ) * 3 / 32) ^ 2 / 2 +
          ((k : ℝ) * 3 / 32) ^ 3 / 6 + ((k : ℝ) * 3 / 32) ^ 4 / 24 +
          ((k : ℝ) * 3 / 32) ^ 5 / 100) ^ 2 - 1) / (k : ℝ))) ≤ 2.46 := by
    rw [show Finset.Icc (1 : ℕ) 8 = Finset.Ioc 0 8 by ext; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega,
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 7),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 6),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 5),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 4),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 3),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 2),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 1),
      Finset.sum_Ioc_succ_top (by omega : 0 ≤ 0),
      Finset.Ioc_self, Finset.sum_empty]
    norm_num
  exact hsum.trans hnum

lemma sum_C8_slope_le :
    ∑ k ∈ Finset.Icc (1 : ℕ) 8,
      (Real.exp ((k : ℝ) * (3 / 2 : ℝ) / 8) - 1) / ((k : ℝ) * (3 / 2 : ℝ) / 8) ≤ 14 := by
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) 8,
      (Real.exp ((k : ℝ) * (3 / 2 : ℝ) / 8) - 1) / ((k : ℝ) * (3 / 2 : ℝ) / 8) =
        (16 / 3 : ℝ) * ((Real.exp ((k : ℝ) * (3 / 2 : ℝ) / 8) - 1) / (k : ℝ)) := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)
    field_simp; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  linarith [sum_C8_15_le]

lemma selbergG_ge_rankin_window {p zS : ℕ} (hp : p.Prime) (hp_big : Real.exp 40000 ≤ (p : ℝ))
    (hzS : 2 ≤ zS) :
    (V (p - 1))⁻¹ * (1 - Real.exp (-(3 / 2 : ℝ) * (Real.log zS / Real.log p) + 2.47)) ≤
      OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
        (OMALib.Sieve.levelFamily (p - 1).primesLE zS) := by
  let Q := (p - 1).primesLE
  let g : ℕ → ℝ := fun q => (q : ℝ)⁻¹
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => (Nat.mem_primesLE.mp hq).2
  have hp_gt1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  have hlogp_big : 40000 ≤ Real.log p := by
    rw [← Real.log_exp 40000]
    exact Real.log_le_log (Real.exp_pos _) hp_big
  let lam : ℝ := 3 / 2
  let eps : ℝ := lam / Real.log p
  have heps_pos : 0 < eps := div_pos (by norm_num) hlogp_pos
  have hh : ∀ q ∈ Q, 0 ≤ OMALib.Sieve.hFun g q := by
    intro q hq
    unfold OMALib.Sieve.hFun g
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
    have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
    exact div_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)
  have hrankin := OMALib.Sieve.selbergG_ge_rankin g Q Q Subset.rfl hQ hh zS (by omega) heps_pos.le
  have hV_prod : ∏ q ∈ Q, (1 + OMALib.Sieve.hFun g q) = (V (p - 1))⁻¹ := by
    unfold V OMALib.Sieve.hFun g
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hqi : 1 - (q : ℝ)⁻¹ ≠ 0 := by
      have : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
      linarith
    field_simp; ring
  have hratio_prod : ∏ q ∈ Q, (1 + OMALib.Sieve.hFun g q * (q : ℝ) ^ eps) =
      (V (p - 1))⁻¹ * ∏ q ∈ Q, (1 + ((q : ℝ) ^ eps - 1) / q) := by
    rw [← hV_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    unfold OMALib.Sieve.hFun g
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq_inv : 1 - (q : ℝ)⁻¹ ≠ 0 := by
      have : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
      linarith
    field_simp; ring
  have hprod_exp : ∏ q ∈ Q, (1 + ((q : ℝ) ^ eps - 1) / q) ≤
      Real.exp (∑ q ∈ Q, ((q : ℝ) ^ eps - 1) / q) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro q hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).one_lt.le
      have hqeps : 1 ≤ (q : ℝ) ^ eps := Real.one_le_rpow hq1 heps_pos.le
      exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hqeps) (Nat.cast_nonneg q))
    · intro q _
      linarith [Real.add_one_le_exp (((q : ℝ) ^ eps - 1) / q)]
  let xcut : ℕ → ℝ := fun k => (p : ℝ) ^ ((k : ℝ) / 8)
  have hxcut_ge1 : ∀ k, 1 ≤ xcut k := fun k =>
    Real.one_le_rpow hp_gt1.le (div_nonneg (Nat.cast_nonneg k) (by norm_num))
  have hxcut_mono : ∀ k₁ k₂, k₁ ≤ k₂ → xcut k₁ ≤ xcut k₂ := fun k₁ k₂ hk =>
    Real.rpow_le_rpow_of_exponent_le hp_gt1.le
      (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by norm_num))
  let Qblk : ℕ → Finset ℕ := fun k => Q.filter (fun q => xcut (k - 1) < (q : ℝ) ∧ (q : ℝ) ≤ xcut k)
  have hQ_part : ∑ q ∈ Q, ((q : ℝ) ^ eps - 1) / q =
      ∑ k ∈ Finset.Icc (1 : ℕ) 8, ∑ q ∈ Qblk k, ((q : ℝ) ^ eps - 1) / q := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (1 : ℕ) 8 : Set ℕ) Qblk := by
      intro k₁ _ k₂ _ hne
      change Disjoint (Qblk k₁) (Qblk k₂)
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      have hb₁ := (Finset.mem_filter.mp hq₁).2
      have hb₂ := (Finset.mem_filter.mp hq₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hxcut_mono k₁ (k₂ - 1) (by omega); linarith
      · have := hxcut_mono k₂ (k₁ - 1) (by omega); linarith
    have hunion : (Finset.Icc (1 : ℕ) 8).biUnion Qblk = Q := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Qblk, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hq, _⟩; exact hq
      · intro hq
        have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
        have hq_lt_p : q < p := by
          have hp_pos : 0 < p := hp.pos
          have h1 := (Nat.mem_primesLE.mp hq).1
          omega
        have hq_lt_pR : (q : ℝ) < p := by exact_mod_cast hq_lt_p
        have h0 : xcut 0 < (q : ℝ) := by
          dsimp [xcut]; rw [Nat.cast_zero, zero_div, Real.rpow_zero]; linarith
        have h8 : (q : ℝ) ≤ xcut 8 := by
          dsimp [xcut]; rw [div_self (by norm_num), Real.rpow_one]; exact hq_lt_pR.le
        let S_k := (Finset.Icc (1 : ℕ) 8).filter (fun k => (q : ℝ) ≤ xcut k)
        have hSne : S_k.Nonempty := ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, h8⟩⟩
        let k := S_k.min' hSne
        have hk_mem := Finset.mem_filter.mp (S_k.min'_mem hSne)
        have hk_icc := Finset.mem_Icc.mp hk_mem.1
        refine ⟨k, hk_icc, hq, ?_, hk_mem.2⟩
        by_cases hk1 : k = 1
        · rw [hk1]; simpa using h0
        · by_contra hle
          push Not at hle
          have hk_pred : k - 1 ∈ S_k :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
          have := Finset.min'_le S_k (k - 1) hk_pred
          omega
    conv_lhs => rw [← hunion]
    exact Finset.sum_biUnion hdisj
  have hblk_bound : ∀ k ∈ Finset.Icc (1 : ℕ) 8,
      ∑ q ∈ Qblk k, ((q : ℝ) ^ eps - 1) / q ≤
        ((Real.exp ((k : ℝ) * lam / 8) - 1) / ((k : ℝ) * lam / 8)) *
          ((1 / 8 : ℝ) * lam + 2 * 4.6 * (lam / Real.log p)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    let Mk : ℝ := (k : ℝ) * lam / 8
    have hMk_pos : 0 < Mk := by dsimp [Mk, lam]; positivity
    have hterm : ∀ q ∈ Qblk k,
        ((q : ℝ) ^ eps - 1) / q ≤ ((Real.exp Mk - 1) / Mk) * eps * (Real.log q / q) := by
      intro q hq
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      have hq_le : (q : ℝ) ≤ xcut k := (Finset.mem_filter.mp hq).2.2
      have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (hQ q hqQ).one_lt
      have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt1
      have hq_pos : (0 : ℝ) < q := by linarith
      have hrw : (q : ℝ) ^ eps = Real.exp (eps * Real.log q) := by
        rw [Real.rpow_def_of_pos hq_pos]; ring_nf
      have hle_M : eps * Real.log q ≤ Mk := by
        have hlog_le : Real.log q ≤ ((k : ℝ) / 8) * Real.log p := by
          calc Real.log q ≤ Real.log (xcut k) := Real.log_le_log hq_pos hq_le
            _ = ((k : ℝ) / 8) * Real.log p := by
                dsimp [xcut]; rw [Real.log_rpow (by linarith : (0 : ℝ) < p)]
        calc eps * Real.log q ≤ eps * (((k : ℝ) / 8) * Real.log p) :=
              mul_le_mul_of_nonneg_left hlog_le heps_pos.le
          _ = Mk := by dsimp [eps, Mk]; have := hlogp_pos.ne'; field_simp
      have hconv := exp_sub_one_le_of_le hMk_pos (mul_nonneg heps_pos.le hlogq_pos.le) hle_M
      rw [hrw]
      calc (Real.exp (eps * Real.log q) - 1) / q
          ≤ (((Real.exp Mk - 1) / Mk) * (eps * Real.log q)) / q :=
            div_le_div_of_nonneg_right hconv hq_pos.le
        _ = ((Real.exp Mk - 1) / Mk) * eps * (Real.log q / q) := by ring
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsum_log : ∑ q ∈ Qblk k, Real.log q / q ≤ (1 / 8 : ℝ) * Real.log p + 2 * 4.6 := by
      have hsub_hi : Qblk k ⊆ Nat.primesLE ⌊xcut k⌋₊ := by
        intro q hq
        rw [Nat.mem_primesLE]
        have hqQ := (Finset.mem_filter.mp hq).1
        have hq_le := (Finset.mem_filter.mp hq).2.2
        exact ⟨Nat.le_floor hq_le, hQ q hqQ⟩
      have hdisj_lo : Disjoint (Qblk k) (Nat.primesLE ⌊xcut (k - 1)⌋₊) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have h1 : xcut (k - 1) < (q : ℝ) := (Finset.mem_filter.mp hq1).2.1
        have h2 : q ≤ ⌊xcut (k - 1)⌋₊ := (Nat.mem_primesLE.mp hq2).1
        have h3 : (q : ℝ) ≤ xcut (k - 1) := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith [hxcut_ge1 (k - 1)]))
        linarith
      have hunion_sub : Qblk k ∪ Nat.primesLE ⌊xcut (k - 1)⌋₊ ⊆ Nat.primesLE ⌊xcut k⌋₊ := by
        intro q hq
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact hsub_hi h1
        · rw [Nat.mem_primesLE] at h2 ⊢
          have h2' : (q : ℝ) ≤ xcut (k - 1) :=
            (Nat.cast_le.mpr h2.1).trans (Nat.floor_le (by linarith [hxcut_ge1 (k - 1)]))
          exact ⟨Nat.le_floor (h2'.trans (hxcut_mono (k - 1) k (by omega))), h2.2⟩
      have hnn : ∀ q ∈ Nat.primesLE ⌊xcut k⌋₊, 0 ≤ Real.log q / q := fun q hq =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt.le))
          (Nat.cast_nonneg q)
      have hle_diff := Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun q hq _ => hnn q hq)
      rw [Finset.sum_union hdisj_lo] at hle_diff
      have hm_hi := (abs_le.mp (OMALib.Mertens.abs_sum_log_div_sub_log_le (xcut k) (hxcut_ge1 k))).2
      have hm_lo := (abs_le.mp (OMALib.Mertens.abs_sum_log_div_sub_log_le (xcut (k - 1)) (hxcut_ge1 (k - 1)))).1
      have hlog_hi : Real.log (xcut k) = ((k : ℝ) / 8) * Real.log p := by
        dsimp [xcut]; rw [Real.log_rpow (by linarith)]
      have hlog_lo : Real.log (xcut (k - 1)) = (((k - 1 : ℕ) : ℝ) / 8) * Real.log p := by
        dsimp [xcut]; rw [Real.log_rpow (by linarith)]
      have hdiff_log : Real.log (xcut k) - Real.log (xcut (k - 1)) = (1 / 8 : ℝ) * Real.log p := by
        rw [hlog_hi, hlog_lo]
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (Finset.mem_Icc.mp hk).1, Nat.cast_one]
        rw [hk_cast]; ring
      have hc46 := mertens1Const_add_log2_le
      linarith
    have hcoeff_nn : 0 ≤ ((Real.exp Mk - 1) / Mk) * eps :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hMk_pos.le)) hMk_pos.le) heps_pos.le
    have hmul := hsum1.trans (mul_le_mul_of_nonneg_left hsum_log hcoeff_nn)
    have hrw_rhs : ((Real.exp Mk - 1) / Mk) * eps * ((1 / 8 : ℝ) * Real.log p + 2 * 4.6) =
        ((Real.exp Mk - 1) / Mk) * ((1 / 8 : ℝ) * lam + 2 * 4.6 * (lam / Real.log p)) := by
      dsimp [eps]; have := hlogp_pos.ne'; field_simp
    rw [hrw_rhs] at hmul
    exact hmul
  have hsum_all : ∑ q ∈ Q, ((q : ℝ) ^ eps - 1) / q ≤ 2.47 := by
    rw [hQ_part]
    have h1 := Finset.sum_le_sum hblk_bound
    rw [← Finset.sum_mul] at h1
    have hslope := sum_C8_slope_le
    have hC8 := sum_C8_15_le
    have herr_le : 2 * 4.6 * (lam / Real.log p) ≤ 2 * 4.6 * (lam / 40000) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ lam) (by norm_num) hlogp_big
    have hsplit : (∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp ((k : ℝ) * lam / 8) - 1) / ((k : ℝ) * lam / 8)) *
        ((1 / 8 : ℝ) * lam + 2 * 4.6 * (lam / Real.log p)) =
        (∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp ((k : ℝ) * lam / 8) - 1) / (k : ℝ)) +
        (∑ k ∈ Finset.Icc (1 : ℕ) 8, (Real.exp ((k : ℝ) * lam / 8) - 1) / ((k : ℝ) * lam / 8)) *
          (2 * 4.6 * (lam / Real.log p)) := by
      rw [mul_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)
      field_simp; ring
    have hslope_nn : 0 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 8,
        (Real.exp ((k : ℝ) * lam / 8) - 1) / ((k : ℝ) * lam / 8) :=
      Finset.sum_nonneg fun k hk => by
        have hk0 : 0 < (k : ℝ) * lam / 8 := by
          have : (0 : ℝ) < k := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
          dsimp [lam]; positivity
        exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hk0.le)) hk0.le
    have herr_prod : (∑ k ∈ Finset.Icc (1 : ℕ) 8,
          (Real.exp ((k : ℝ) * lam / 8) - 1) / ((k : ℝ) * lam / 8)) *
        (2 * 4.6 * (lam / Real.log p)) ≤ 14 * (2 * 4.6 * (lam / 40000)) :=
      mul_le_mul hslope herr_le (by positivity) (by norm_num)
    rw [hsplit] at h1
    dsimp [lam] at h1 herr_prod hC8
    linarith
  have hzS_pos : (0 : ℝ) < zS := by exact_mod_cast (by omega : 0 < zS)
  have hzS_rpow : (zS : ℝ) ^ (-eps) = Real.exp (-lam * (Real.log zS / Real.log p)) := by
    rw [Real.rpow_def_of_pos hzS_pos]
    congr 1
    dsimp [eps]; ring
  have hprod_bound : (zS : ℝ) ^ (-eps) * ∏ q ∈ Q, (1 + OMALib.Sieve.hFun g q * (q : ℝ) ^ eps) ≤
      (V (p - 1))⁻¹ * Real.exp (-lam * (Real.log zS / Real.log p) + 2.47) := by
    rw [hratio_prod, hzS_rpow]
    have hV_pos : 0 < (V (p - 1))⁻¹ := inv_pos.mpr (V_pos _)
    have hexp_le : Real.exp (∑ q ∈ Q, ((q : ℝ) ^ eps - 1) / q) ≤ Real.exp 2.47 :=
      Real.exp_le_exp.mpr hsum_all
    calc Real.exp (-lam * (Real.log zS / Real.log p)) *
          ((V (p - 1))⁻¹ * ∏ q ∈ Q, (1 + ((q : ℝ) ^ eps - 1) / q))
        ≤ Real.exp (-lam * (Real.log zS / Real.log p)) * ((V (p - 1))⁻¹ * Real.exp 2.47) := by
          gcongr
          exact hprod_exp.trans hexp_le
      _ = (V (p - 1))⁻¹ * (Real.exp (-lam * (Real.log zS / Real.log p)) * Real.exp 2.47) := by ring
      _ = (V (p - 1))⁻¹ * Real.exp (-lam * (Real.log zS / Real.log p) + 2.47) := by
          rw [← Real.exp_add]
  rw [hV_prod] at hrankin
  dsimp [lam, g, Q] at hprod_bound hrankin
  linarith

/-! ### Smooth reciprocal sum: upper bound by `selbergG` and two-step lower bound -/

noncomputable def smoothRecipSum (Z p : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 Z).filter (fun n => ∀ q ∈ n.primeFactors, q < p), (n : ℝ)⁻¹

lemma smoothRecipSum_mono {Z₁ Z₂ p₁ p₂ : ℕ} (hZ : Z₁ ≤ Z₂) (hp : p₁ ≤ p₂) :
    smoothRecipSum Z₁ p₁ ≤ smoothRecipSum Z₂ p₂ := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans_le hZ⟩, fun q hq => (hn.2 q hq).trans_le hp⟩
  · intro (n : ℕ) _ _
    positivity

lemma geom_tail_tel (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico 1 N, (((q : ℝ) ^ (k - 1))⁻¹ - ((q : ℝ) ^ k)⁻¹) =
      ((q : ℝ) ^ 0)⁻¹ - ((q : ℝ) ^ (N - 1))⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih, Nat.add_sub_cancel]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hm
    rw [ht, Nat.add_sub_cancel]
    ring

lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (g a) (s.biUnion g \ g a) := disjoint_sdiff_self_right
    have hu : g a ∪ s.biUnion g = g a ∪ (s.biUnion g \ g a) := (Finset.union_sdiff_self_eq_union).symm
    have h1 : ∑ b ∈ g a ∪ s.biUnion g, f b = (∑ b ∈ g a, f b) + ∑ b ∈ s.biUnion g \ g a, f b := by
      rw [hu, Finset.sum_union hdisj]
    have h2 : ∑ b ∈ s.biUnion g \ g a, f b ≤ ∑ b ∈ s.biUnion g, f b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b _ _ => hf b
    linarith

lemma geom_tail_le {q N : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Ico 1 N, ((q : ℝ) ^ k)⁻¹ ≤ ((q : ℝ) - 1)⁻¹ := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  rw [← one_div, le_div_iff₀ hq1]
  by_cases hN : N ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty, zero_mul]; norm_num
  · have hN1 : 1 ≤ N := by omega
    rw [Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.Ico 1 N,
        ((q : ℝ) ^ k)⁻¹ * ((q : ℝ) - 1) = ((q : ℝ) ^ (k - 1))⁻¹ - ((q : ℝ) ^ k)⁻¹ := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rw [Nat.add_sub_cancel, pow_succ]
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.sum_congr rfl hterm, geom_tail_tel q N hq hN1, pow_zero, inv_one]
    have : 0 ≤ ((q : ℝ) ^ (N - 1))⁻¹ := by positivity
    linarith

lemma sum_primeFactors_eq_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (Z : ℕ) :
    ∑ n ∈ (Finset.Ico 1 Z).filter (fun n => n.primeFactors = S), (n : ℝ)⁻¹ ≤
      ∏ q ∈ S, ((q : ℝ) - 1)⁻¹ := by
  induction S using Finset.induction_on generalizing Z with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Ico 1 Z).filter (fun n => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at hn ⊢
      have hn0 : n ≠ 0 := by omega
      have h1 := Nat.prod_factorization_pow_eq_self hn0
      have hsupp : n.factorization.support = ∅ := by rw [Nat.support_factorization]; exact hn.2
      rw [Finsupp.prod, hsupp, Finset.prod_empty] at h1
      exact h1.symm
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun (n : ℕ) _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
    simp only [Finset.sum_singleton, Nat.cast_one, inv_one] at hle
    exact hle
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let A := (Finset.Ico 1 Z).filter (fun n => n.primeFactors = insert p S)
    let B := (Finset.Ico 1 Z).biUnion (fun k =>
      ((Finset.Ico 1 Z).filter (fun m => m.primeFactors = S)).image (fun m => p ^ k * m))
    have hAB : A ⊆ B := by
      intro n hn
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := hn.1.1
      have hnZ : n < Z := hn.1.2
      have hn0 : n ≠ 0 := by omega
      have hp_mem : p ∈ n.primeFactors := hn.2 ▸ Finset.mem_insert_self p S
      let k := n.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ k
      have hm_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) hpk_dvd
      have hk_lt_Z : k < Z := by
        have h2k : k < 2 ^ k := Nat.lt_two_pow_self
        have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        omega
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_zero : m = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hm0)
        rw [hm_zero, mul_zero] at hm_eq
        rw [← hm_eq] at hn1
        exact absurd hn1 (by omega)
      have hm_lt_Z : m < Z := by
        have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have h2 : m ≤ p ^ k * m := Nat.le_mul_of_pos_left m h1
        omega
      have hcop : Nat.Coprime (p ^ k) m := by
        have hnot : ¬ p ∣ m := by
          intro hpm
          have hmul : p ^ (k + 1) ∣ p ^ k * m := by rw [pow_succ]; exact Nat.mul_dvd_mul_left (p ^ k) hpm
          rw [hm_eq] at hmul
          have hle_exp := (hp.pow_dvd_iff_le_factorization hn0).mp hmul
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left k
      have hm_pf : m.primeFactors = S := by
        have hpf_mul : n.primeFactors = (p ^ k).primeFactors ∪ m.primeFactors := by
          conv_lhs => rw [← hm_eq]
          exact Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega)
        have hpk_pf : (p ^ k).primeFactors = {p} := by
          rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
        rw [hn.2, hpk_pf] at hpf_mul
        have hp_not_m : p ∉ m.primeFactors := by
          intro hpm
          have : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
          exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left
            (dvd_pow_self p (by omega)) hcop)) this
        ext q
        have h1 := Finset.ext_iff.mp hpf_mul q
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at h1
        constructor
        · intro hq
          have : q = p ∨ q ∈ S := h1.mpr (Or.inr hq)
          rcases this with rfl | hqS
          · exact absurd hq hp_not_m
          · exact hqS
        · intro hq
          have hne : q ≠ p := fun h => hpS (h ▸ hq)
          rcases h1.mp (Or.inr hq) with hqp | hqm
          · exact absurd hqp hne
          · exact hqm
      simp only [B, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨k, ⟨hk1, hk_lt_Z⟩, m, ⟨⟨hm_pos, hm_lt_Z⟩, hm_pf⟩, hm_eq⟩
    have hsum1 := Finset.sum_le_sum_of_subset_of_nonneg hAB (fun (n : ℕ) _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
    have hsum2 : ∑ n ∈ B, (n : ℝ)⁻¹ ≤
        ∑ k ∈ Finset.Ico 1 Z, ∑ m ∈ (Finset.Ico 1 Z).filter (fun m => m.primeFactors = S),
          ((p ^ k * m : ℕ) : ℝ)⁻¹ := by
      refine (sum_biUnion_le_of_nonneg _ _ _ fun (n : ℕ) => inv_nonneg.mpr (Nat.cast_nonneg n)).trans
        (Finset.sum_le_sum fun k _ => ?_)
      exact sum_image_le_of_nonneg _ _ _ fun (n : ℕ) => inv_nonneg.mpr (Nat.cast_nonneg n)
    have hfact :
        (∑ k ∈ Finset.Ico 1 Z, ∑ m ∈ (Finset.Ico 1 Z).filter (fun m => m.primeFactors = S),
          ((p ^ k * m : ℕ) : ℝ)⁻¹) =
        (∑ k ∈ Finset.Ico 1 Z, ((p : ℝ) ^ k)⁻¹) *
          (∑ m ∈ (Finset.Ico 1 Z).filter (fun m => m.primeFactors = S), (m : ℝ)⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; rw [mul_inv]
    have hsum_final := hsum1.trans (hsum2.trans hfact.le)
    have hgeom : ∑ k ∈ Finset.Ico 1 Z, ((p : ℝ) ^ k)⁻¹ ≤ ((p : ℝ) - 1)⁻¹ := geom_tail_le hp.two_le
    have hih := ih hS' Z
    have hp_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      exact inv_nonneg.mpr (by linarith)
    have hm_nn : 0 ≤ ∑ m ∈ (Finset.Ico 1 Z).filter (fun m => m.primeFactors = S), (m : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact hsum_final.trans (mul_le_mul hgeom hih hm_nn hp_nn)

lemma smoothRecipSum_le_selbergG {Z p : ℕ} (hZ : 2 ≤ Z) :
    smoothRecipSum Z p ≤
      OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
        (OMALib.Sieve.levelFamily (p - 1).primesLE Z) := by
  let A := (Finset.Ico 1 Z).filter (fun n => ∀ q ∈ n.primeFactors, q < p)
  let Q := (p - 1).primesLE
  let D := OMALib.Sieve.levelFamily Q Z
  have hmaps : ∀ n ∈ A, n.primeFactors ∈ D := by
    intro n hn
    simp only [A, Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [D, OMALib.Sieve.levelFamily, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun q hq => Nat.mem_primesLE.mpr ⟨?_, Nat.prime_of_mem_primeFactors hq⟩, ?_⟩
    · have := hn.2 q hq; omega
    · have hdvd := Nat.prod_primeFactors_dvd n
      have hle : ∏ q ∈ n.primeFactors, q ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact hle.trans_lt hn.1.2
  have hfib := (Finset.sum_fiberwise_of_maps_to hmaps (fun n => (n : ℝ)⁻¹)).symm
  have hterm : ∀ S ∈ D,
      ∑ n ∈ A with n.primeFactors = S, (n : ℝ)⁻¹ ≤
        ∏ q ∈ S, OMALib.Sieve.hFun (fun q : ℕ => (q : ℝ)⁻¹) q := by
    intro S hS
    have hSQ : S ⊆ Q := OMALib.Sieve.levelFamily_subset S hS
    have hSpr : ∀ q ∈ S, q.Prime := fun q hq => (Nat.mem_primesLE.mp (hSQ hq)).2
    have hsub : A.filter (fun n => n.primeFactors = S) ⊆
        (Finset.Ico 1 Z).filter (fun n => n.primeFactors = S) := by
      intro n hn
      simp only [A, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.2⟩
    have hle1 : ∑ n ∈ A with n.primeFactors = S, (n : ℝ)⁻¹ ≤
        ∑ n ∈ (Finset.Ico 1 Z).filter (fun n => n.primeFactors = S), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun (n : ℕ) _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))
    have hle2 := sum_primeFactors_eq_le S hSpr Z
    have heq : ∏ q ∈ S, ((q : ℝ) - 1)⁻¹ =
        ∏ q ∈ S, OMALib.Sieve.hFun (fun q : ℕ => (q : ℝ)⁻¹) q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      unfold OMALib.Sieve.hFun
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hSpr q hq).two_le
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
      have hqi : 1 - (q : ℝ)⁻¹ ≠ 0 := by
        have : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq2
        linarith
      field_simp
    exact (hle1.trans hle2).trans heq.le
  calc smoothRecipSum Z p
      = ∑ n ∈ A, (n : ℝ)⁻¹ := rfl
    _ = ∑ S ∈ D, ∑ n ∈ A with n.primeFactors = S, (n : ℝ)⁻¹ := hfib
    _ ≤ ∑ S ∈ D, ∏ q ∈ S, OMALib.Sieve.hFun (fun q : ℕ => (q : ℝ)⁻¹) q := Finset.sum_le_sum hterm
    _ = OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹) D := rfl

lemma log_le_harmonic (N : ℕ) (hN : 1 ≤ N) :
    Real.log N ≤ ∑ n ∈ Finset.Ico 1 N, (n : ℝ)⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hstep : Real.log ((m + 1 : ℕ) : ℝ) - Real.log m ≤ (m : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      rw [← Real.log_div hpos.ne' hm_pos.ne']
      have hdiv : ((m + 1 : ℕ) : ℝ) / m = 1 + (m : ℝ)⁻¹ := by
        have : (m : ℝ) ≠ 0 := hm_pos.ne'
        push_cast; field_simp
      rw [hdiv]
      exact log_one_add_le_self (by linarith [show (0 : ℝ) ≤ (m : ℝ)⁻¹ by positivity])
    linarith

lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ico 1 (N + 1), (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
      have hdiv : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 + (-(((m + 1 : ℕ) : ℝ))⁻¹) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
      have harg : (-1 : ℝ) < -(((m + 1 : ℕ) : ℝ))⁻¹ := by
        have : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ m + 1))
        linarith
      have hlo := log_one_add_le_self harg
      rw [← hdiv, Real.log_div hm_pos.ne' hm1_pos.ne'] at hlo
      linarith
    linarith

lemma smoothRecipSum_ge_full {Z p : ℕ} (hZ : 1 ≤ Z) (hZp : Z ≤ p) :
    Real.log Z ≤ smoothRecipSum Z p := by
  have heq : (Finset.Ico 1 Z).filter (fun n => ∀ q ∈ n.primeFactors, q < p) = Finset.Ico 1 Z := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    intro hn q hq
    have hq_le : q ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
    omega
  rw [smoothRecipSum, heq]
  exact log_le_harmonic Z hZ

lemma smoothRecipSum_ge_two_step {Z p : ℕ} (hp : 1000 ≤ p) (hpZ : p < Z) (hZp2 : Z ≤ p ^ 2) :
    Real.log Z - Real.log Z * Real.log (Real.log Z / Real.log p) +
      (Real.log Z - Real.log p) - 45 ≤ smoothRecipSum Z p := by
  let A_sm := (Finset.Ico 1 Z).filter (fun n => ∀ q ∈ n.primeFactors, q < p)
  let Q_big := (Finset.Ico p Z).filter Nat.Prime
  have hcov : Finset.Ico 1 Z ⊆ A_sm ∪ Q_big.biUnion (fun q => (Finset.Ico 1 ((Z - 1) / q + 1)).image (fun m => q * m)) := by
    intro n hn
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hsm : n ∈ A_sm
    · exact Or.inl hsm
    · right
      have hn_ico := Finset.mem_Ico.mp hn
      have hn1 : 1 ≤ n := hn_ico.1
      have hnot : ¬ ∀ q ∈ n.primeFactors, q < p := fun h => hsm (Finset.mem_filter.mpr ⟨hn, h⟩)
      push Not at hnot
      obtain ⟨q, hq_mem, hqp⟩ := hnot
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
      have hq_lt_Z : q < Z := (Nat.le_of_dvd (by omega) hqdvd).trans_lt hn_ico.2
      have hq_Q : q ∈ Q_big := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hqp, hq_lt_Z⟩, hq_pr⟩
      let m := n / q
      have hqm : q * m = n := Nat.mul_div_cancel' hqdvd
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm_zero : m = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
        rw [hm_zero, mul_zero] at hqm
        rw [← hqm] at hn1
        exact absurd hn1 (by omega)
      have hm_le : m ≤ (Z - 1) / q := by
        rw [Nat.le_div_iff_mul_le hq_pr.pos, mul_comm, hqm]
        omega
      refine ⟨q, hq_Q, Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩, hqm⟩⟩
  have hsum_cov : ∑ n ∈ Finset.Ico 1 Z, (n : ℝ)⁻¹ ≤
      smoothRecipSum Z p +
        ∑ q ∈ Q_big, ∑ m ∈ Finset.Ico 1 ((Z - 1) / q + 1), ((q * m : ℕ) : ℝ)⁻¹ := by
    let B_set := Q_big.biUnion (fun q => (Finset.Ico 1 ((Z - 1) / q + 1)).image (fun m => q * m))
    have h1 : ∑ n ∈ Finset.Ico 1 Z, (n : ℝ)⁻¹ ≤ ∑ n ∈ A_sm ∪ B_set, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun (n : ℕ) _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
    have h2 : ∑ n ∈ A_sm ∪ B_set, (n : ℝ)⁻¹ ≤ smoothRecipSum Z p + ∑ n ∈ B_set, (n : ℝ)⁻¹ := by
      have hdisj : Disjoint A_sm (B_set \ A_sm) := disjoint_sdiff_self_right
      have hunion : A_sm ∪ B_set = A_sm ∪ (B_set \ A_sm) := (Finset.union_sdiff_self_eq_union).symm
      have hs1 : ∑ n ∈ A_sm ∪ B_set, (n : ℝ)⁻¹ = smoothRecipSum Z p + ∑ n ∈ B_set \ A_sm, (n : ℝ)⁻¹ := by
        rw [hunion, Finset.sum_union hdisj]; rfl
      have hs2 : ∑ n ∈ B_set \ A_sm, (n : ℝ)⁻¹ ≤ ∑ n ∈ B_set, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun (n : ℕ) _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
      linarith
    have h3 : ∑ n ∈ B_set, (n : ℝ)⁻¹ ≤
        ∑ q ∈ Q_big, ∑ m ∈ Finset.Ico 1 ((Z - 1) / q + 1), ((q * m : ℕ) : ℝ)⁻¹ := by
      refine (sum_biUnion_le_of_nonneg _ _ _ fun (n : ℕ) => inv_nonneg.mpr (Nat.cast_nonneg n)).trans
        (Finset.sum_le_sum fun q _ => ?_)
      exact sum_image_le_of_nonneg _ _ _ fun (n : ℕ) => inv_nonneg.mpr (Nat.cast_nonneg n)
    exact h1.trans (h2.trans (add_le_add le_rfl h3))
  have htail_bound :
      ∑ q ∈ Q_big, ∑ m ∈ Finset.Ico 1 ((Z - 1) / q + 1), ((q * m : ℕ) : ℝ)⁻¹ ≤
        ∑ q ∈ Q_big, (q : ℝ)⁻¹ * (1 + Real.log Z - Real.log q) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
    have hq_pr := (Finset.mem_filter.mp hq).2
    have hqm1 : 1 ≤ (Z - 1) / q := by
      rw [Nat.le_div_iff_mul_le hq_pr.pos]; omega
    have hharm := harmonic_le_one_add_log ((Z - 1) / q) hqm1
    have hlog_div : Real.log ((Z - 1) / q : ℕ) ≤ Real.log Z - Real.log q := by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pr.pos
      have hZ_pos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
      have hdiv_pos : (0 : ℝ) < ((Z - 1) / q : ℕ) := by exact_mod_cast hqm1
      rw [← Real.log_div hZ_pos.ne' hq_pos.ne']
      apply Real.log_le_log hdiv_pos
      calc (((Z - 1) / q : ℕ) : ℝ) ≤ ((Z - 1 : ℕ) : ℝ) / q := Nat.cast_div_le
        _ ≤ (Z : ℝ) / q := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : Z - 1 ≤ Z)) hq_pos.le
    have hfact : ∑ m ∈ Finset.Ico 1 ((Z - 1) / q + 1), ((q * m : ℕ) : ℝ)⁻¹ =
        (q : ℝ)⁻¹ * ∑ m ∈ Finset.Ico 1 ((Z - 1) / q + 1), (m : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; rw [mul_inv]
    rw [hfact]
    exact mul_le_mul_of_nonneg_left (hharm.trans (by linarith)) (by positivity)
  have hQ_eq : Q_big = (Finset.Ioc (p - 1) (Z - 1)).filter Nat.Prime := by
    ext q
    simp only [Q_big, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hq⟩; exact ⟨⟨by omega, by omega⟩, hq⟩
    · rintro ⟨⟨h1, h2⟩, hq⟩; exact ⟨⟨by omega, by omega⟩, hq⟩
  have hp1_ge : 2 ≤ p - 1 := by omega
  have hp1Z1 : p - 1 ≤ Z - 1 := by omega
  have hinv_b := sum_inv_Ioc_bounds hp1_ge hp1Z1
  have hsum_inv_hi : ∑ q ∈ Q_big, (q : ℝ)⁻¹ ≤
      Real.log (Real.log (Z - 1 : ℕ) / Real.log (p - 1 : ℕ)) +
        (3 * OMALib.Mertens.mertens1Const + 1) / Real.log (p - 1 : ℕ) := by
    have heq := sum_inv_Ioc_eq (p - 1) (Z - 1) hp1Z1
    have h1 := (abs_le.mp hinv_b).2
    have hinv_rw : ∑ q ∈ (Finset.Ioc (p - 1) (Z - 1)).filter Nat.Prime, (q : ℝ)⁻¹ =
        ∑ q ∈ (Z - 1).primesLE, 1 / (q : ℝ) - ∑ q ∈ (p - 1).primesLE, 1 / (q : ℝ) := by
      rw [← heq]
    rw [hQ_eq]
    linarith [h1, hinv_rw]
  have hp1_pos : 0 < Real.log (p - 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p - 1))
  have hp_pos : 0 < Real.log p :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hZ_pos : 0 < Real.log Z :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hZ1_pos : 0 < Real.log (Z - 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Z - 1))
  have hlogp_sub : Real.log p - Real.log (p - 1 : ℕ) ≤ 1 / 500 := by
    have h1 : p - 1 ≥ 999 := by omega
    have hpos : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
    rw [← Real.log_div (Nat.cast_pos.mpr (by omega : 0 < p)).ne' hpos.ne']
    have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (999 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast h1
      linarith
    have hdiv : (p : ℝ) / (p - 1 : ℕ) = 1 + ((p - 1 : ℕ) : ℝ)⁻¹ := by
      rw [hp1_cast]; field_simp; ring
    rw [hdiv]
    have hle := log_one_add_le_self (by linarith [show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ)⁻¹ by positivity])
    have hinv : (((p - 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 500 := by
      have : (500 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast (by omega : 500 ≤ p - 1)
      simpa using inv_anti₀ (by norm_num) this
    linarith
  have hlogp_ge6 : 6 ≤ Real.log p := by
    have h1 : (1000 : ℝ) ≤ p := by exact_mod_cast hp
    linarith [log_1000_bounds.1, Real.log_le_log (by norm_num) h1]
  have hlogp1_ge5 : 5 ≤ Real.log (p - 1 : ℕ) := by linarith
  have hlogZ_le_2p : Real.log Z ≤ 2 * Real.log p := by
    have h1 : (Z : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hZp2
    calc Real.log Z ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) h1
      _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
  have hratio_ge1 : 1 ≤ Real.log Z / Real.log p :=
    (one_le_div hp_pos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpZ.le))
  have hratio_le2 : Real.log Z / Real.log p ≤ 2 := (div_le_iff₀ hp_pos).mpr hlogZ_le_2p
  have hlog_ratio_diff :
      Real.log (Real.log (Z - 1 : ℕ) / Real.log (p - 1 : ℕ)) ≤
        Real.log (Real.log Z / Real.log p) + 1 / (500 * Real.log (p - 1 : ℕ)) := by
    have hZ1_le : Real.log (Z - 1 : ℕ) ≤ Real.log Z :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Z - 1)) (by exact_mod_cast (by omega : Z - 1 ≤ Z))
    have hsub1 : Real.log (Real.log (Z - 1 : ℕ) / Real.log (p - 1 : ℕ)) ≤
        Real.log (Real.log Z / Real.log (p - 1 : ℕ)) :=
      Real.log_le_log (div_pos hZ1_pos hp1_pos) (div_le_div_of_nonneg_right hZ1_le hp1_pos.le)
    have hsub2 : Real.log (Real.log Z / Real.log (p - 1 : ℕ)) - Real.log (Real.log Z / Real.log p) =
        Real.log (Real.log p / Real.log (p - 1 : ℕ)) := by
      rw [← Real.log_div (div_pos hZ_pos hp1_pos).ne' (div_pos hZ_pos hp_pos).ne']
      congr 1; field_simp
    have hsub3 : Real.log (Real.log p / Real.log (p - 1 : ℕ)) ≤ 1 / (500 * Real.log (p - 1 : ℕ)) := by
      have hdiv : Real.log p / Real.log (p - 1 : ℕ) =
          1 + (Real.log p - Real.log (p - 1 : ℕ)) / Real.log (p - 1 : ℕ) := by
        field_simp; ring
      rw [hdiv]
      have hnn : 0 ≤ (Real.log p - Real.log (p - 1 : ℕ)) / Real.log (p - 1 : ℕ) :=
        div_nonneg (sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < p - 1))
          (by exact_mod_cast (by omega : p - 1 ≤ p)))) hp1_pos.le
      have hle := log_one_add_le_self (by linarith)
      have hd : (Real.log p - Real.log (p - 1 : ℕ)) / Real.log (p - 1 : ℕ) ≤
          (1 / 500) / Real.log (p - 1 : ℕ) :=
        div_le_div_of_nonneg_right hlogp_sub hp1_pos.le
      linarith [show (1 / 500 : ℝ) / Real.log (p - 1 : ℕ) = 1 / (500 * Real.log (p - 1 : ℕ)) by ring]
    linarith
  have hsum_log_lo :
      Real.log Z - Real.log p - 2 * 4.6 - 1 ≤ ∑ q ∈ Q_big, Real.log q / q := by
    have hsub1 : (Z - 1 : ℕ).primesLE = Q_big ∪ (p - 1 : ℕ).primesLE := by
      ext q
      simp only [Finset.mem_union, Nat.mem_primesLE, hQ_eq, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hq1, hq2⟩
        by_cases hqp : q ≤ p - 1
        · exact Or.inr ⟨hqp, hq2⟩
        · exact Or.inl ⟨⟨by omega, hq1⟩, hq2⟩
      · rintro (⟨⟨_, hq1⟩, hq2⟩ | ⟨hq1, hq2⟩)
        · exact ⟨hq1, hq2⟩
        · exact ⟨hq1.trans hp1Z1, hq2⟩
    have hdisj : Disjoint Q_big (p - 1 : ℕ).primesLE := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [hQ_eq] at hq1
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1
      have h2 := (Nat.mem_primesLE.mp hq2).1
      omega
    have hsum_split : ∑ q ∈ (Z - 1 : ℕ).primesLE, Real.log q / q =
        (∑ q ∈ Q_big, Real.log q / q) + ∑ q ∈ (p - 1 : ℕ).primesLE, Real.log q / q := by
      rw [hsub1, Finset.sum_union hdisj]
    have hm1 := (abs_le.mp (OMALib.Mertens.abs_sum_log_div_sub_log_le_nat (Z - 1))).1
    have hm2 := (abs_le.mp (OMALib.Mertens.abs_sum_log_div_sub_log_le_nat (p - 1))).2
    have hm1_le : OMALib.Mertens.mertens1Const ≤ 4.6 := by
      have := mertens1Const_add_log2_le
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    have hlog_Z1 : Real.log Z - 1 / 500 ≤ Real.log (Z - 1 : ℕ) := by
      have hZ_ge : 1000 ≤ Z := by omega
      have hpos : (0 : ℝ) < (Z - 1 : ℕ) := by exact_mod_cast (by omega : 0 < Z - 1)
      have hsub : Real.log Z - Real.log (Z - 1 : ℕ) = Real.log ((Z : ℝ) / (Z - 1 : ℕ)) := by
        rw [Real.log_div (Nat.cast_pos.mpr (by omega : 0 < Z)).ne' hpos.ne']
      have hZ1_cast : ((Z - 1 : ℕ) : ℝ) = (Z : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Z), Nat.cast_one]
      have hZ1_ne : (Z : ℝ) - 1 ≠ 0 := by
        have : (999 : ℝ) ≤ (Z - 1 : ℕ) := by exact_mod_cast (by omega : 999 ≤ Z - 1)
        linarith
      have hdiv : (Z : ℝ) / (Z - 1 : ℕ) = 1 + ((Z - 1 : ℕ) : ℝ)⁻¹ := by
        rw [hZ1_cast]; field_simp; ring
      have hle := log_one_add_le_self (by linarith [show (0 : ℝ) ≤ ((Z - 1 : ℕ) : ℝ)⁻¹ by positivity])
      have hinv : (((Z - 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 500 := by
        have : (500 : ℝ) ≤ (Z - 1 : ℕ) := by exact_mod_cast (by omega : 500 ≤ Z - 1)
        simpa using inv_anti₀ (by norm_num) this
      rw [← hdiv, ← hsub] at hle
      linarith
    have hlog_p1 : Real.log (p - 1 : ℕ) ≤ Real.log p :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p - 1)) (by exact_mod_cast (by omega : p - 1 ≤ p))
    linarith
  have hQ_tail_expand :
      ∑ q ∈ Q_big, (q : ℝ)⁻¹ * (1 + Real.log Z - Real.log q) =
        (1 + Real.log Z) * (∑ q ∈ Q_big, (q : ℝ)⁻¹) - ∑ q ∈ Q_big, Real.log q / q := by
    have hterm : ∀ q ∈ Q_big, (q : ℝ)⁻¹ * (1 + Real.log Z - Real.log q) =
        (1 + Real.log Z) * (q : ℝ)⁻¹ - Real.log q / q := fun q _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hharm_lo : Real.log Z ≤ ∑ n ∈ Finset.Ico 1 Z, (n : ℝ)⁻¹ := log_le_harmonic Z (by omega)
  have hc1 : 3 * OMALib.Mertens.mertens1Const + 1 ≤ 15 := by
    have := mertens1Const_add_log2_le
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hinv_simpler : ∑ q ∈ Q_big, (q : ℝ)⁻¹ ≤
      Real.log (Real.log Z / Real.log p) + 15.1 / Real.log (p - 1 : ℕ) := by
    have h1 := hsum_inv_hi.trans (add_le_add hlog_ratio_diff
      (div_le_div_of_nonneg_right hc1 hp1_pos.le))
    linarith [show 1 / (500 * Real.log (p - 1 : ℕ)) + 15 / Real.log (p - 1 : ℕ) =
      (1 / 500 + 15) / Real.log (p - 1 : ℕ) by ring,
      show ((1 / 500 + 15 : ℝ)) / Real.log (p - 1 : ℕ) ≤ 15.1 / Real.log (p - 1 : ℕ) by
        exact div_le_div_of_nonneg_right (by norm_num) hp1_pos.le]
  have hmul_1Z : (1 + Real.log Z) * (∑ q ∈ Q_big, (q : ℝ)⁻¹) ≤
      Real.log Z * Real.log (Real.log Z / Real.log p) + Real.log 2 +
        (1 + 2 * Real.log p) * (15.1 / Real.log (p - 1 : ℕ)) := by
    have h1Z_pos : 0 ≤ 1 + Real.log Z := by linarith
    have hprod := mul_le_mul_of_nonneg_left hinv_simpler h1Z_pos
    have hlog_ratio_le2 : Real.log (Real.log Z / Real.log p) ≤ Real.log 2 :=
      Real.log_le_log (by linarith) hratio_le2
    have h2 : (1 + Real.log Z) * (15.1 / Real.log (p - 1 : ℕ)) ≤
        (1 + 2 * Real.log p) * (15.1 / Real.log (p - 1 : ℕ)) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by norm_num) hp1_pos.le)
    linarith [mul_add (1 + Real.log Z) (Real.log (Real.log Z / Real.log p)) (15.1 / Real.log (p - 1 : ℕ))]
  have herr_num : (1 + 2 * Real.log p) * (15.1 / Real.log (p - 1 : ℕ)) ≤ 34 := by
    have hratio_p : Real.log p / Real.log (p - 1 : ℕ) ≤ 1.001 := by
      rw [div_le_iff₀ hp1_pos]; linarith
    have h1 : (1 + 2 * Real.log p) / Real.log (p - 1 : ℕ) =
        1 / Real.log (p - 1 : ℕ) + 2 * (Real.log p / Real.log (p - 1 : ℕ)) := by ring
    have h2 : 1 / Real.log (p - 1 : ℕ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) hlogp1_ge5
    have h3 : (1 + 2 * Real.log p) * (15.1 / Real.log (p - 1 : ℕ)) =
        15.1 * ((1 + 2 * Real.log p) / Real.log (p - 1 : ℕ)) := by ring
    rw [h3, h1]
    linarith
  have hl2 := log_two_lt_07
  linarith

/-! ### Finite `ℕ` Riemann table verification -/

def midTable : List (ℕ × ℕ) := [(10, 15), (11, 19), (12, 23), (13, 27), (14, 32), (15, 37), (16, 43), (17, 50), (18, 57), (19, 66), (20, 75), (21, 85), (22, 96), (23, 108), (24, 122), (25, 136), (26, 152), (27, 170), (28, 188), (29, 208), (30, 230), (31, 254), (32, 279), (33, 307), (34, 336), (35, 368), (36, 402), (37, 438), (38, 477), (39, 519), (40, 564), (41, 612), (42, 663), (43, 719), (44, 779), (45, 844), (46, 914)]

def hiTable : List (ℕ × ℕ) := [(47, 2792), (48, 2677), (49, 2570), (50, 2469), (51, 2373), (52, 2283), (53, 2198), (54, 2118), (55, 2042), (56, 1970), (57, 1902), (58, 1837), (59, 1776), (60, 1725), (61, 1683), (62, 1643), (63, 1606), (64, 1571), (65, 1537), (66, 1506), (67, 1476), (68, 1447), (69, 1421), (70, 1395), (71, 1371), (72, 1348), (73, 1326), (74, 1305), (75, 1286), (76, 1267), (77, 1249), (78, 1232), (79, 1216), (80, 1201), (81, 1186), (82, 1172), (83, 1159), (84, 1146), (85, 1134), (86, 1123), (87, 1112), (88, 1101), (89, 1092), (90, 1082), (91, 1074), (92, 1065), (93, 1058), (94, 1050), (95, 1043), (96, 1037), (97, 1031), (98, 1025), (99, 1020)]

def checkMidRow (row : ℕ × ℕ) : Bool :=
  let k := row.1
  let mk := row.2
  let P := 21953 - 322 * k
  let Q := 100 * (k + 1)
  decide (10 * 1001 * 672 * 24 * Q ^ 4 ≤
    mk * k ^ 2 * (24 * P * Q ^ 3 + 12 * P ^ 2 * Q ^ 2 + 4 * P ^ 3 * Q + P ^ 4))

def checkHiRow (row : ℕ × ℕ) : Bool :=
  let k := row.1
  let mk := row.2
  let cS := min (4 * k) (297 - k)
  let Lnum := 2 * (12 * k * (k + 1) + 1)
  let Lden := 12 * k * (k + 1) * (2 * k + 1)
  if cS ≤ 2 * k then
    decide (100000 * 1002 * Lnum * 200 ≤ mk * 998 * Lden * cS)
  else
    let r := cS - 2 * k
    let s := cS + 2 * k
    let gnum := 12 * k * s * (2 * cS - 2 * k) - (24 * k * cS * r + r ^ 3)
    let gden := 2400 * k * s
    decide (100000 * 1002 * Lnum * gden ≤ mk * 998 * Lden * gnum)

lemma midTable_keys : midTable.map Prod.fst = List.range' 10 37 := by decide
lemma hiTable_keys : hiTable.map Prod.fst = List.range' 47 53 := by decide
lemma midTable_check : midTable.all checkMidRow = true := by decide
lemma hiTable_check : hiTable.all checkHiRow = true := by decide
lemma table_sum_le :
    (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum + 60 ≤ 90100 := by decide

lemma midRow_spec {k mk : ℕ} (hk10 : 10 ≤ k) (hk46 : k ≤ 46)
    (hrow : checkMidRow (k, mk) = true) :
    let a : ℝ := (k : ℝ) / 100
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / 100
    let cS : ℝ := ((297 - (k + 1) : ℕ) : ℝ) / 200
    let x : ℝ := (3 / 2 : ℝ) * (cS / b) - 2.47
    0 < x ∧
      (1.001 / (k : ℝ)) * (0.672 / a) *
        (Real.exp (-x) / (1 - Real.exp (-x))) ≤ (mk : ℝ) / 100000 := by
  intro a b cS x
  have hP_pos : 0 < 21953 - 322 * k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  let P : ℝ := ((21953 - 322 * k : ℕ) : ℝ)
  let Q : ℝ := ((100 * (k + 1) : ℕ) : ℝ)
  have hP_eq : P = 21953 - 322 * (k : ℝ) := by
    dsimp [P]; rw [Nat.cast_sub (by omega : 322 * k ≤ 21953)]; push_cast; ring
  have hQ_eq : Q = 100 * ((k : ℝ) + 1) := by dsimp [Q]; push_cast; ring
  have hx_eq : x = P / Q := by
    dsimp [x, cS, b]
    have h297 : ((297 - (k + 1) : ℕ) : ℝ) = 296 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k + 1 ≤ 297)]; push_cast; ring
    rw [h297, hP_eq, hQ_eq]
    push_cast; field_simp; ring
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hP_posR : 0 < P := by dsimp [P]; exact_mod_cast hP_pos
  have hx_pos : 0 < x := by rw [hx_eq]; exact div_pos hP_posR hQ_pos
  refine ⟨hx_pos, ?_⟩
  have hexp4 := exp_lower_4 hx_pos.le
  let S_poly : ℝ := 24 * P * Q ^ 3 + 12 * P ^ 2 * Q ^ 2 + 4 * P ^ 3 * Q + P ^ 4
  have hS_pos : 0 < S_poly := by positivity
  have hexp_ge : (24 * Q ^ 4 + S_poly) / (24 * Q ^ 4) ≤ Real.exp x := by
    have hrw : (24 * Q ^ 4 + S_poly) / (24 * Q ^ 4) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      rw [hx_eq]; dsimp [S_poly]; field_simp; ring
    rw [hrw]; exact hexp4
  have hE_le : Real.exp (-x) ≤ (24 * Q ^ 4) / (24 * Q ^ 4 + S_poly) := by
    rw [Real.exp_neg, ← one_div]
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < (24 * Q ^ 4 + S_poly) / (24 * Q ^ 4)) hexp_ge
    rwa [one_div_div] at h1
  have hE_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_frac_le : Real.exp (-x) / (1 - Real.exp (-x)) ≤ (24 * Q ^ 4) / S_poly := by
    have h1m : 1 - Real.exp (-x) ≥ S_poly / (24 * Q ^ 4 + S_poly) := by
      have : 1 - (24 * Q ^ 4) / (24 * Q ^ 4 + S_poly) = S_poly / (24 * Q ^ 4 + S_poly) := by
        field_simp; ring
      linarith
    have hnum_le : Real.exp (-x) * S_poly ≤ (24 * Q ^ 4) * (1 - Real.exp (-x)) := by
      have hsub : (24 * Q ^ 4) / (24 * Q ^ 4 + S_poly) * S_poly =
          (24 * Q ^ 4) * (S_poly / (24 * Q ^ 4 + S_poly)) := by ring
      calc Real.exp (-x) * S_poly ≤ (24 * Q ^ 4) / (24 * Q ^ 4 + S_poly) * S_poly :=
            mul_le_mul_of_nonneg_right hE_le hS_pos.le
        _ = (24 * Q ^ 4) * (S_poly / (24 * Q ^ 4 + S_poly)) := hsub
        _ ≤ (24 * Q ^ 4) * (1 - Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left h1m (by positivity)
    exact (div_le_div_iff₀ (by linarith) hS_pos).mpr hnum_le
  have hdec : 10 * 1001 * 672 * 24 * (100 * (k + 1)) ^ 4 ≤
      mk * k ^ 2 * (24 * (21953 - 322 * k) * (100 * (k + 1)) ^ 3 +
        12 * (21953 - 322 * k) ^ 2 * (100 * (k + 1)) ^ 2 +
        4 * (21953 - 322 * k) ^ 3 * (100 * (k + 1)) + (21953 - 322 * k) ^ 4) := by
    simpa [checkMidRow] using hrow
  have hdecR : (10 : ℝ) * 1001 * 672 * 24 * Q ^ 4 ≤ (mk : ℝ) * (k : ℝ) ^ 2 * S_poly := by
    have hnat : ((10 * 1001 * 672 * 24 * (100 * (k + 1)) ^ 4 : ℕ) : ℝ) ≤
        ((mk * k ^ 2 * (24 * (21953 - 322 * k) * (100 * (k + 1)) ^ 3 +
          12 * (21953 - 322 * k) ^ 2 * (100 * (k + 1)) ^ 2 +
          4 * (21953 - 322 * k) ^ 3 * (100 * (k + 1)) + (21953 - 322 * k) ^ 4) : ℕ) : ℝ) := by
      exact_mod_cast hdec
    dsimp [S_poly, P, Q]
    push_cast at hnat ⊢
    linarith [hnat]
  have hterm_le : (1.001 / (k : ℝ)) * (0.672 / a) * ((24 * Q ^ 4) / S_poly) ≤ (mk : ℝ) / 100000 := by
    have hrw : (1.001 / (k : ℝ)) * (0.672 / a) * ((24 * Q ^ 4) / S_poly) =
        ((10 : ℝ) * 1001 * 672 * 24 * Q ^ 4) / (100000 * ((k : ℝ) ^ 2 * S_poly)) := by
      dsimp [a]; field_simp; ring
    rw [hrw, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpre_nn : 0 ≤ (1.001 / (k : ℝ)) * (0.672 / a) := by dsimp [a]; positivity
  exact (mul_le_mul_of_nonneg_left h_frac_le hpre_nn).trans hterm_le

lemma hiRow_spec {k mk : ℕ} (hk47 : 47 ≤ k) (hk99 : k ≤ 99)
    (hrow : checkHiRow (k, mk) = true) :
    let a : ℝ := (k : ℝ) / 100
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / 100
    let cS : ℝ := ((min (4 * k) (297 - k) : ℕ) : ℝ) / 200
    let yba : ℝ := (b / a - 1) / (b / a + 1)
    let log_ba : ℝ := 2 * (yba + yba ^ 3 / (3 * (1 - yba ^ 2)))
    let g : ℝ := if cS ≤ a then cS
      else
        let yca : ℝ := (cS / a - 1) / (cS / a + 1)
        cS - (cS * (2 * (yca + yca ^ 3 / (3 * (1 - yca ^ 2)))) - (cS - a))
    0 < g ∧ (1.002 * log_ba) / (0.998 * g) ≤ (mk : ℝ) / 100000 := by
  intro a b cS yba log_ba g
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  let Lnum : ℝ := ((2 * (12 * k * (k + 1) + 1) : ℕ) : ℝ)
  let Lden : ℝ := ((12 * k * (k + 1) * (2 * k + 1) : ℕ) : ℝ)
  have hLden_pos : 0 < Lden := by dsimp [Lden]; positivity
  have hlog_eq : log_ba = Lnum / Lden := by
    have hyba : yba = 1 / (2 * (k : ℝ) + 1) := by
      dsimp [yba, a, b]; push_cast; field_simp; ring
    have h1my2 : 1 - (1 / (2 * (k : ℝ) + 1)) ^ 2 ≠ 0 := by
      have : 1 / (2 * (k : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have : 0 < 1 / (2 * (k : ℝ) + 1) := by positivity
      nlinarith
    have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
    have hLden_eq : Lden = 12 * (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
      dsimp [Lden]; push_cast; ring
    have hLnum_eq : Lnum = 2 * (12 * (k : ℝ) * ((k : ℝ) + 1) + 1) := by
      dsimp [Lnum]; push_cast; ring
    have hsub_eq : 1 - (1 / (2 * (k : ℝ) + 1)) ^ 2 =
        (4 * (k : ℝ) * ((k : ℝ) + 1)) / (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp; ring
    have h4k_ne : 4 * (k : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    dsimp [log_ba]
    rw [hyba, hsub_eq, hLnum_eq, hLden_eq]
    field_simp; ring
  let cSn : ℕ := min (4 * k) (297 - k)
  have hcSn_pos : 0 < cSn := by dsimp [cSn]; omega
  by_cases hle : cSn ≤ 2 * k
  · have hca : cS ≤ a := by
      dsimp [cS, a]
      have h1 : (cSn : ℝ) ≤ (2 * k : ℕ) := by exact_mod_cast hle
      push_cast at h1; linarith
    have hg_eq : g = (cSn : ℝ) / 200 := by dsimp [g]; rw [if_pos hca]
    have hg_pos : 0 < g := by rw [hg_eq]; exact div_pos (by exact_mod_cast hcSn_pos) (by norm_num)
    refine ⟨hg_pos, ?_⟩
    have hdec : checkHiRow (k, mk) = true := hrow
    simp only [checkHiRow] at hdec
    rw [if_pos hle] at hdec
    have hdec' : 100000 * 1002 * (2 * (12 * k * (k + 1) + 1)) * 200 ≤
        mk * 998 * (12 * k * (k + 1) * (2 * k + 1)) * cSn := by
      simpa [cSn] using hdec
    have hdecR : (100000 : ℝ) * 1002 * Lnum * 200 ≤ (mk : ℝ) * 998 * Lden * (cSn : ℝ) := by
      have hnat : ((100000 * 1002 * (2 * (12 * k * (k + 1) + 1)) * 200 : ℕ) : ℝ) ≤
          ((mk * 998 * (12 * k * (k + 1) * (2 * k + 1)) * cSn : ℕ) : ℝ) := by
        exact_mod_cast hdec'
      push_cast at hnat
      dsimp [Lnum, Lden]
      push_cast
      linarith
    rw [hlog_eq, hg_eq]
    have hrw : (1.002 * (Lnum / Lden)) / (0.998 * ((cSn : ℝ) / 200)) =
        (1002 * Lnum * 200) / (998 * Lden * (cSn : ℝ)) := by field_simp; ring
    rw [hrw, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hgt : 2 * k < cSn := by omega
    have hca : ¬ (cS ≤ a) := by
      dsimp [cS, a]
      have h1 : ((2 * k : ℕ) : ℝ) < (cSn : ℝ) := by exact_mod_cast hgt
      push_cast at h1; linarith
    let r : ℕ := cSn - 2 * k
    let s : ℕ := cSn + 2 * k
    have hr_pos : 0 < r := by omega
    have hs_pos : 0 < s := by omega
    have hrR : (r : ℝ) = (cSn : ℝ) - 2 * (k : ℝ) := by
      dsimp [r]; rw [Nat.cast_sub (by omega : 2 * k ≤ cSn)]; push_cast; ring
    have hsR : (s : ℝ) = (cSn : ℝ) + 2 * (k : ℝ) := by
      dsimp [s]; push_cast; ring
    have hcSn_le_250 : cSn ≤ 250 := by dsimp [cSn]; omega
    have hdec : checkHiRow (k, mk) = true := hrow
    simp only [checkHiRow] at hdec
    rw [if_neg hle] at hdec
    let gnum_n : ℕ := 12 * k * s * (2 * cSn - 2 * k) - (24 * k * cSn * r + r ^ 3)
    let gden_n : ℕ := 2400 * k * s
    have hpos_diff : 24 * k * cSn * r + r ^ 3 < 12 * k * s * (2 * cSn - 2 * k) := by
      have hs_eq : s = cSn + 2 * k := rfl
      have hr_eq : cSn = r + 2 * k := by omega
      have h47 : 47 ≤ k := hk47
      have h156 : r ≤ 156 := by omega
      have hsub1 : 24 * k * cSn * r + 24 * k * k * r + 24 * k * cSn * (2 * k) ≤ 12 * k * s * (2 * cSn - 2 * k) := by
        have h2c : 2 * cSn - 2 * k = 2 * r + 2 * k := by omega
        rw [h2c, hs_eq, hr_eq]
        nlinarith
      have h2 : r ^ 3 < 24 * k * cSn * (2 * k) := by
        have hr3 : r ^ 3 ≤ 156 ^ 3 := Nat.pow_le_pow_left h156 3
        have hc188 : 188 ≤ cSn := by dsimp [cSn]; omega
        have hmul1 : 24 * 47 * 188 ≤ 24 * k * cSn :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 24 hk47) hc188
        have hlhs : 24 * 47 * 188 * (2 * 47) ≤ 24 * k * cSn * (2 * k) :=
          Nat.mul_le_mul hmul1 (by omega)
        omega
      omega
    have hgnum_pos : 0 < gnum_n := Nat.sub_pos_of_lt hpos_diff
    have hgnumR : (gnum_n : ℝ) =
        12 * (k : ℝ) * (s : ℝ) * (2 * (cSn : ℝ) - 2 * (k : ℝ)) -
          (24 * (k : ℝ) * (cSn : ℝ) * (r : ℝ) + (r : ℝ) ^ 3) := by
      dsimp [gnum_n]
      rw [Nat.cast_sub hpos_diff.le]
      push_cast; rw [Nat.cast_sub (by omega : 2 * k ≤ 2 * cSn)]; push_cast; ring
    have hgdenR : (gden_n : ℝ) = 2400 * (k : ℝ) * (s : ℝ) := by dsimp [gden_n]; push_cast; ring
    have hg_eq : g = (gnum_n : ℝ) / (gden_n : ℝ) := by
      dsimp [g]; rw [if_neg hca]
      have hyca : (cS / a - 1) / (cS / a + 1) = (r : ℝ) / (s : ℝ) := by
        dsimp [cS, a]; rw [hrR, hsR]; field_simp; ring
      rw [hyca]
      have hcS_eq : cS = (cSn : ℝ) / 200 := rfl
      have ha_eq : a = 2 * (k : ℝ) / 200 := by dsimp [a]; ring
      rw [hcS_eq, ha_eq, hgnumR, hgdenR]
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      have hcSn0 : (cSn : ℝ) ≠ 0 := by exact_mod_cast hcSn_pos.ne'
      have hsr0 : 1 - ((r : ℝ) / (s : ℝ)) ^ 2 ≠ 0 := by
        have hlt : (r : ℝ) < (s : ℝ) := by rw [hrR, hsR]; linarith
        have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
        have : ((r : ℝ) / (s : ℝ)) ^ 2 < 1 := by
          rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (div_nonneg hr0 (by positivity)),
            div_lt_one (by exact_mod_cast hs_pos)]
          exact hlt
        linarith
      have h8k : (s : ℝ) ^ 2 - (r : ℝ) ^ 2 ≠ 0 := by
        rw [hsR, hrR]; have : (cSn : ℝ) > 0 := by exact_mod_cast hcSn_pos
        nlinarith
      field_simp
      rw [hrR, hsR]
      ring
    have hg_pos : 0 < g := by rw [hg_eq]; exact div_pos (by exact_mod_cast hgnum_pos) (by positivity)
    refine ⟨hg_pos, ?_⟩
    have hdec' : 100000 * 1002 * (2 * (12 * k * (k + 1) + 1)) * gden_n ≤
        mk * 998 * (12 * k * (k + 1) * (2 * k + 1)) * gnum_n := by
      simpa [cSn, r, s, gnum_n, gden_n] using hdec
    have hdecR : (100000 : ℝ) * 1002 * Lnum * (gden_n : ℝ) ≤ (mk : ℝ) * 998 * Lden * (gnum_n : ℝ) := by
      have hnat : ((100000 * 1002 * (2 * (12 * k * (k + 1) + 1)) * gden_n : ℕ) : ℝ) ≤
          ((mk * 998 * (12 * k * (k + 1) * (2 * k + 1)) * gnum_n : ℕ) : ℝ) := by
        exact_mod_cast hdec'
      push_cast at hnat
      dsimp [Lnum, Lden]
      push_cast
      linarith
    rw [hlog_eq, hg_eq]
    have hrw : (1.002 * (Lnum / Lden)) / (0.998 * ((gnum_n : ℝ) / (gden_n : ℝ))) =
        (1002 * Lnum * (gden_n : ℝ)) / (998 * Lden * (gnum_n : ℝ)) := by field_simp; ring
    rw [hrw, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-! ### Helper lemmas for the three regimes -/

lemma rem_bound_le {j : ℕ} (hj : 10000000 ≤ j) :
    let z : ℕ := 2 ^ (2 * j)
    let y : ℕ := z ^ 3
    let Rem : ℝ := (2 ^ (596 * j / 100) : ℕ)
    200 * (Rem + z) ≤ 0.0001 * (y : ℝ) / Real.log z := by
  intro z y Rem
  have hlogz_pos : 0 < Real.log z :=
    Real.log_pos (by exact_mod_cast (by
      have : 2 ^ 1 ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega : 1 < z))
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogz_le_2j : Real.log z ≤ 2 * (j : ℝ) := by
    rw [hlogz_eq]; nlinarith [log_two_lt_07]
  have hy_eq : y = 2 ^ (6 * j) := by dsimp [y, z]; rw [← pow_mul]; ring_nf
  have h25 : 2 ^ (596 * j / 100) * 2 ^ (j / 25) ≤ y := by
    rw [← pow_add, hy_eq]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hj_pow : (8000000 : ℝ) * (j : ℝ) ≤ (2 ^ (j / 25) : ℕ) := by
    have hsub1 : (2 ^ (j / 100)) ^ 3 ≤ 2 ^ (j / 25) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : j / 100 < 2 ^ (j / 100) := Nat.lt_two_pow_self
    have h1 : (j / 100) ^ 3 ≤ 2 ^ (j / 25) := (Nat.pow_le_pow_left hlt.le 3).trans hsub1
    have hj100_ge : 100000 ≤ j / 100 := by omega
    have h_nat : 8000000 * j ≤ (j / 100) ^ 3 := by
      have hm1 : (j / 100) * (j / 100) ≥ 100000 * 100000 := Nat.mul_le_mul hj100_ge hj100_ge
      have hm2 : 100 * (j / 100) ≥ j - 99 := by
        have := Nat.div_add_mod j 100
        have := Nat.mod_lt j (by omega : 0 < 100)
        omega
      have h100_ge : (j / 100) ^ 3 ≥ 10000000000 * (j / 100) := by
        calc (j / 100) ^ 3 = ((j / 100) * (j / 100)) * (j / 100) := by ring
          _ ≥ (100000 * 100000) * (j / 100) := Nat.mul_le_mul_right _ hm1
          _ = 10000000000 * (j / 100) := by norm_num
      have h8 : 8000000 * j ≤ 100000000 * (100 * (j / 100)) := by omega
      linarith [h100_ge, show 10000000000 * (j / 100) = 100000000 * (100 * (j / 100)) by ring]
    exact_mod_cast h_nat.trans h1
  have hRem_div : Rem * ((2 ^ (j / 25) : ℕ) : ℝ) ≤ (y : ℝ) := by
    dsimp [Rem]; exact_mod_cast h25
  have hz_le_Rem : (z : ℝ) ≤ Rem := by
    dsimp [z, Rem]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (200 * (Rem + z)) * Real.log z ≤ (400 * Rem) * (2 * (j : ℝ)) := by
    have h1 : 200 * (Rem + z) ≤ 400 * Rem := by linarith
    exact mul_le_mul h1 hlogz_le_2j hlogz_pos.le (by positivity)
  have hmul2 : (400 * Rem) * (2 * (j : ℝ)) ≤ 0.0001 * (Rem * ((2 ^ (j / 25) : ℕ) : ℝ)) := by
    have hRem0 : 0 ≤ Rem := Nat.cast_nonneg _
    have h1 : (800 : ℝ) * (j : ℝ) ≤ 0.0001 * ((2 ^ (j / 25) : ℕ) : ℝ) := by linarith [hj_pow]
    calc (400 * Rem) * (2 * (j : ℝ))
        = Rem * ((800 : ℝ) * (j : ℝ)) := by ring
      _ ≤ Rem * (0.0001 * ((2 ^ (j / 25) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hRem0
      _ = 0.0001 * (Rem * ((2 ^ (j / 25) : ℕ) : ℝ)) := by ring
  rw [le_div_iff₀ hlogz_pos]
  exact hmul.trans (hmul2.trans (mul_le_mul_of_nonneg_left hRem_div (by norm_num)))

lemma grid_log_bounds (j k : ℕ) :
    let z : ℕ := 2 ^ (2 * j)
    let X : ℕ := 2 ^ (2 * k * j / 100)
    ((k : ℝ) / 100) * Real.log z - Real.log 2 ≤ Real.log X ∧
      Real.log X ≤ ((k : ℝ) / 100) * Real.log z := by
  intro z X
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  dsimp [X]; push_cast; rw [Real.log_pow]
  have hdiv_le : ((2 * k * j / 100 : ℕ) : ℝ) ≤ (2 * (k : ℝ) * j) / 100 := by
    have h := (Nat.cast_div_le : ((2 * k * j / 100 : ℕ) : ℝ) ≤ ((2 * k * j : ℕ) : ℝ) / 100)
    push_cast at h; exact h
  have hdiv_ge : (2 * (k : ℝ) * j) / 100 - 1 ≤ ((2 * k * j / 100 : ℕ) : ℝ) := by
    have hrem : 2 * k * j < 100 * (2 * k * j / 100) + 100 := by
      have := Nat.div_add_mod (2 * k * j) 100
      have := Nat.mod_lt (2 * k * j) (by omega : 0 < 100)
      omega
    have hremR : (2 * (k : ℝ) * j) < 100 * ((2 * k * j / 100 : ℕ) : ℝ) + 100 := by exact_mod_cast hrem
    linarith
  rw [hlogz_eq]
  constructor <;> nlinarith [hlog2_pos]

lemma tiny_regime_bound {j w₀ : ℕ} (hj : 10000000 ≤ j) (hw₀_ge : 1000 ≤ w₀)
    (hw₀_exp : Real.exp 40000 ≤ (w₀ : ℝ)) (hw₀_le : w₀ ≤ 2 ^ (2 * 10 * j / 100))
    (a : ℕ → ℕ) :
    let z : ℕ := 2 ^ (2 * j)
    let y : ℕ := z ^ 3
    let X10 : ℕ := 2 ^ (2 * 10 * j / 100)
    let Rem : ℝ := (2 ^ (596 * j / 100) : ℕ)
    ∑ p ∈ (Finset.Ioc w₀ X10).filter Nat.Prime, ((sievedPivot y p a).card : ℝ) ≤
      (y : ℝ) * (V w₀ - V X10) + (y : ℝ) * ((60 : ℝ) / 100000 / Real.log z) + (Rem + z) := by
  intro z y X10 Rem
  let Q_tiny := (Finset.Ioc w₀ X10).filter Nat.Prime
  let zS_tiny : ℕ := 2 ^ (288 * j / 100)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogz_pos : 0 < Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hlogz_ge : 10000000 ≤ Real.log z := by
    rw [hlogz_eq]
    have h1 : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [log_two_gt_05]
  have hzS_tiny_ge : 2 ≤ zS_tiny := by
    have : 1 ≤ 288 * j / 100 := by omega
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
  have hlog_zS_tiny : 1.43 * Real.log z ≤ Real.log zS_tiny := by
    dsimp [zS_tiny]; push_cast; rw [Real.log_pow]
    have hrem : (288 * (j : ℝ)) / 100 - 1 ≤ ((288 * j / 100 : ℕ) : ℝ) := by
      have := Nat.div_add_mod (288 * j) 100
      have := Nat.mod_lt (288 * j) (by omega : 0 < 100)
      have hR : (288 * (j : ℝ)) < 100 * ((288 * j / 100 : ℕ) : ℝ) + 100 := by
        exact_mod_cast (by omega : 288 * j < 100 * (288 * j / 100) + 100)
      linarith
    rw [hlogz_eq]
    have hjR : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [hlog2_pos]
  have htiny_rem : ∑ p ∈ Q_tiny, (1 + (zS_tiny : ℝ) ^ 2) ≤ Rem + z := by
    have hxle : X10 ≤ z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : ∑ p ∈ Q_tiny, (1 : ℝ) ≤ z := by
      have hsub : Q_tiny ⊆ Finset.Ioc w₀ X10 := Finset.filter_subset _ _
      have hc : Q_tiny.card ≤ X10 := (Finset.card_le_card hsub).trans (by simp)
      simpa using (by exact_mod_cast (hc.trans hxle) : (Q_tiny.card : ℝ) ≤ z)
    have h2 : ∑ p ∈ Q_tiny, (zS_tiny : ℝ) ^ 2 ≤ Rem := by
      have hsub : Q_tiny ⊆ Finset.Ioc 0 X10 := fun p hp =>
        Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega,
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
      have hc : Q_tiny.card ≤ X10 := (Finset.card_le_card hsub).trans (by simp)
      have hmul_nat : X10 * zS_tiny ^ 2 ≤ 2 ^ (596 * j / 100) := by
        dsimp [X10, zS_tiny]
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc ∑ _p ∈ Q_tiny, (zS_tiny : ℝ) ^ 2
          = (Q_tiny.card : ℝ) * (zS_tiny : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X10 : ℝ) * (zS_tiny : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ ≤ Rem := by dsimp [Rem]; exact_mod_cast hmul_nat
    rw [Finset.sum_add_distrib]
    linarith
  have hV_tel : V w₀ - V X10 = ∑ p ∈ Q_tiny, (p : ℝ)⁻¹ * V (p - 1) := V_sub_V_eq hw₀_le
  have hterm : ∀ p ∈ Q_tiny,
      ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
          (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny) ≤
        (y : ℝ) * ((p : ℝ)⁻¹ * V (p - 1)) +
        (y : ℝ) * (0.00595 * (Real.log p / p) / (Real.log z) ^ 2) := by
    intro p hp
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hp_ico := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp_big : Real.exp 40000 ≤ (p : ℝ) := hw₀_exp.trans (by exact_mod_cast hp_ico.1.le)
    have hG_ge := selbergG_ge_rankin_window hp_pr hp_big hzS_tiny_ge
    have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    have hlogp_le : Real.log p ≤ 0.1 * Real.log z := by
      have h1 : Real.log p ≤ Real.log X10 :=
        Real.log_le_log (by exact_mod_cast hp_pr.pos) (by exact_mod_cast hp_ico.2)
      have h2 := (grid_log_bounds j 10).2
      linarith
    let t : ℝ := (3 / 2 : ℝ) * (Real.log zS_tiny / Real.log p)
    have ht_ge : t ≥ 21.45 := by
      dsimp [t]
      have h1 : 1.43 * Real.log z / Real.log p ≤ Real.log zS_tiny / Real.log p :=
        div_le_div_of_nonneg_right hlog_zS_tiny hlogp_pos.le
      have h2 : 10 ≤ Real.log z / Real.log p := by rw [le_div_iff₀ hlogp_pos]; linarith
      have h0 : 1.43 * (Real.log z / Real.log p) = 1.43 * Real.log z / Real.log p := by ring
      nlinarith
    have hE_le : Real.exp (-t + 2.47) ≤ 11.95 * (720 / t ^ 6) := by
      rw [Real.exp_add, Real.exp_neg, mul_comm]
      have h6 := exp_lower_6_term (by linarith : 0 ≤ t)
      have hinv : (Real.exp t)⁻¹ ≤ 720 / t ^ 6 := by
        rw [← one_div]
        have := one_div_le_one_div_of_le (by positivity : 0 < t ^ 6 / 720) h6
        rwa [one_div_div] at this
      exact mul_le_mul exp_upper_247 hinv (by positivity) (by norm_num)
    have hE_lt : Real.exp (-t + 2.47) ≤ 0.0001 := by
      have h1 : Real.exp (-t + 2.47) ≤ Real.exp (-18) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-18) ≤ 1 / ((18 : ℝ) ^ 6 / 720) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) (exp_lower_6_term (by norm_num : (0 : ℝ) ≤ 18))
      have h3 : 1 / ((18 : ℝ) ^ 6 / 720) ≤ 0.0001 := by norm_num
      linarith
    have h1mE : 0.9999 ≤ 1 - Real.exp (-t + 2.47) := by linarith
    have hV_pos : 0 < V (p - 1) := V_pos _
    have hG_pos : 0 < (V (p - 1))⁻¹ * (1 - Real.exp (-t + 2.47)) :=
      mul_pos (inv_pos.mpr hV_pos) (by linarith)
    have hG_inv : (OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
          (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny))⁻¹ ≤
        V (p - 1) / (1 - Real.exp (-t + 2.47)) := by
      rw [← one_div]
      have hG_ge' : (V (p - 1))⁻¹ * (1 - Real.exp (-t + 2.47)) ≤
          OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny) := by
        rw [show -t + 2.47 = -(3 / 2 : ℝ) * (Real.log zS_tiny / Real.log p) + 2.47 by dsimp [t]; ring]
        exact hG_ge
      have h1 := one_div_le_one_div_of_le hG_pos hG_ge'
      have h2 : 1 / ((V (p - 1))⁻¹ * (1 - Real.exp (-t + 2.47))) =
          V (p - 1) / (1 - Real.exp (-t + 2.47)) := by field_simp
      linarith
    have hfrac_split : V (p - 1) / (1 - Real.exp (-t + 2.47)) =
        V (p - 1) + V (p - 1) * (Real.exp (-t + 2.47) / (1 - Real.exp (-t + 2.47))) := by
      have : 1 - Real.exp (-t + 2.47) ≠ 0 := by linarith
      field_simp; ring
    have hp1_ge : 1000 ≤ p - 1 := by omega
    have hVp_up : V (p - 1) ≤ 0.672 / Real.log p := by
      have hVb := (V_bounds_ge_1000 hp1_ge).2
      have hlogp_sub : Real.log p - Real.log (p - 1 : ℕ) ≤ 1 / 500 := by
        have hpos : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
        rw [← Real.log_div (Nat.cast_pos.mpr hp_pr.pos).ne' hpos.ne']
        have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (1000 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast hp1_ge
          linarith
        have hdiv : (p : ℝ) / (p - 1 : ℕ) = 1 + ((p - 1 : ℕ) : ℝ)⁻¹ := by
          rw [hp1_cast]; field_simp; ring
        rw [hdiv]
        have hle := log_one_add_le_self (by linarith [show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ)⁻¹ by positivity])
        have hinv : (((p - 1 : ℕ) : ℝ))⁻¹ ≤ 1 / 500 := by
          have : (500 : ℝ) ≤ (p - 1 : ℕ) := by exact_mod_cast (by omega : 500 ≤ p - 1)
          simpa using inv_anti₀ (by norm_num) this
        linarith
      have hlogp_ge6 : 6 ≤ Real.log p := by
        have h1 : (1000 : ℝ) ≤ p := by exact_mod_cast (by omega : 1000 ≤ p)
        linarith [log_1000_bounds.1, Real.log_le_log (by norm_num) h1]
      have hlogp1_ge : 0.999 * Real.log p ≤ Real.log (p - 1 : ℕ) := by linarith
      have h1 : 0.671 / Real.log (p - 1 : ℕ) ≤ 0.671 / (0.999 * Real.log p) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogp1_ge
      have h2 : 0.671 / (0.999 * Real.log p) ≤ 0.672 / Real.log p := by
        rw [div_le_div_iff₀ (by positivity) hlogp_pos]; linarith
      linarith
    have ht_lo2 : (2.145 * Real.log z) / Real.log p ≤ t := by
      dsimp [t]
      have h1 : 2.145 * Real.log z ≤ (3 / 2 : ℝ) * Real.log zS_tiny := by linarith [hlog_zS_tiny]
      rw [show (3 / 2 : ℝ) * (Real.log zS_tiny / Real.log p) = ((3 / 2 : ℝ) * Real.log zS_tiny) / Real.log p by ring]
      exact div_le_div_of_nonneg_right h1 hlogp_pos.le
    have h720_le : 720 / t ^ 6 ≤ (720 / 2.145 ^ 6) * (Real.log p) ^ 6 / (Real.log z) ^ 6 := by
      have ht6 : ((2.145 * Real.log z) / Real.log p) ^ 6 ≤ t ^ 6 :=
        pow_le_pow_left₀ (by positivity) ht_lo2 6
      have h1 : 720 / t ^ 6 ≤ 720 / ((2.145 * Real.log z) / Real.log p) ^ 6 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) ht6
      have h2 : 720 / ((2.145 * Real.log z) / Real.log p) ^ 6 =
          (720 / 2.145 ^ 6) * (Real.log p) ^ 6 / (Real.log z) ^ 6 := by
        have := hlogp_pos.ne'; have := hlogz_pos.ne'; field_simp
      linarith
    have hlogp_pow : (Real.log p) ^ 6 ≤ (0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2 := by
      have h4 : (Real.log p) ^ 4 ≤ (0.1 * Real.log z) ^ 4 :=
        pow_le_pow_left₀ hlogp_pos.le hlogp_le 4
      calc (Real.log p) ^ 6 = (Real.log p) ^ 4 * (Real.log p) ^ 2 := by ring
        _ ≤ (0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have hEp_clean : V (p - 1) * (Real.exp (-t + 2.47) / (1 - Real.exp (-t + 2.47))) ≤
        0.00595 * Real.log p / (Real.log z) ^ 2 := by
      have hE_ratio : Real.exp (-t + 2.47) / (1 - Real.exp (-t + 2.47)) ≤
          Real.exp (-t + 2.47) / 0.9999 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h1mE
      have hE_poly : Real.exp (-t + 2.47) / 0.9999 ≤
          (11.95 / 0.9999) * (720 / 2.145 ^ 6) * (0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2 / (Real.log z) ^ 6 := by
        have h1 := hE_le.trans (mul_le_mul_of_nonneg_left h720_le (by norm_num))
        have h2 : (11.95 : ℝ) * ((720 / 2.145 ^ 6) * (Real.log p) ^ 6 / (Real.log z) ^ 6) ≤
            (11.95 : ℝ) * ((720 / 2.145 ^ 6) * ((0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2) / (Real.log z) ^ 6) := by
          gcongr
        have h3 := div_le_div_of_nonneg_right (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 0.9999)
        linarith [show (11.95 : ℝ) * ((720 / 2.145 ^ 6) * ((0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2) / (Real.log z) ^ 6) / 0.9999 =
          (11.95 / 0.9999) * (720 / 2.145 ^ 6) * (0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2 / (Real.log z) ^ 6 by ring]
      have hprod1 : V (p - 1) * (Real.exp (-t + 2.47) / (1 - Real.exp (-t + 2.47))) ≤
          (0.672 / Real.log p) * ((11.95 / 0.9999) * (720 / 2.145 ^ 6) * (0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2 / (Real.log z) ^ 6) :=
        mul_le_mul hVp_up (hE_ratio.trans hE_poly) (div_nonneg (Real.exp_pos _).le (by linarith)) (by positivity)
      have hsimp : (0.672 / Real.log p) * ((11.95 / 0.9999) * (720 / 2.145 ^ 6) * (0.1 * Real.log z) ^ 4 * (Real.log p) ^ 2 / (Real.log z) ^ 6) =
          (0.672 * (11.95 / 0.9999) * (720 / 2.145 ^ 6) * 0.1 ^ 4) * Real.log p / (Real.log z) ^ 2 := by
        have := hlogp_pos.ne'; have := hlogz_pos.ne'; field_simp
      rw [hsimp] at hprod1
      have hnum : (0.672 * (11.95 / 0.9999) * (720 / 2.145 ^ 6) * (0.1 : ℝ) ^ 4) ≤ 0.00595 := by norm_num
      have hprod2 : (0.672 * (11.95 / 0.9999) * (720 / 2.145 ^ 6) * 0.1 ^ 4) * Real.log p / (Real.log z) ^ 2 ≤
          0.00595 * Real.log p / (Real.log z) ^ 2 := by gcongr
      exact hprod1.trans hprod2
    have hy_div_p_nn : 0 ≤ (y : ℝ) / p := by positivity
    calc ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny)
        = ((y : ℝ) / p) * (OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((y : ℝ) / p) * (V (p - 1) + V (p - 1) * (Real.exp (-t + 2.47) / (1 - Real.exp (-t + 2.47)))) := by
          apply mul_le_mul_of_nonneg_left _ hy_div_p_nn
          rw [← hfrac_split]; exact hG_inv
      _ ≤ ((y : ℝ) / p) * (V (p - 1) + 0.00595 * Real.log p / (Real.log z) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (add_le_add le_rfl hEp_clean) hy_div_p_nn
      _ = (y : ℝ) * ((p : ℝ)⁻¹ * V (p - 1)) +
            (y : ℝ) * (0.00595 * (Real.log p / p) / (Real.log z) ^ 2) := by ring
  have hsum_tiny := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hV_tel] at hsum_tiny
  have hsum_logp : ∑ p ∈ Q_tiny, Real.log p / p ≤ 0.1 * Real.log z + 5 := by
    have hsub : Q_tiny ⊆ X10.primesLE := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
    have h1 : ∑ p ∈ Q_tiny, Real.log p / p ≤ ∑ p ∈ X10.primesLE, Real.log p / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)) (Nat.cast_nonneg _)
    have h2 := (abs_le.mp (OMALib.Mertens.abs_sum_log_div_sub_log_le_nat X10)).2
    have h3 : Real.log X10 ≤ 0.1 * Real.log z := by linarith [(grid_log_bounds j 10).2]
    have hm1 : OMALib.Mertens.mertens1Const ≤ 4.6 := by
      have := mertens1Const_add_log2_le
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    linarith
  have herr_final : ∑ p ∈ Q_tiny, 0.00595 * (Real.log p / p) / (Real.log z) ^ 2 ≤
      60 / 100000 / Real.log z := by
    have hrew : ∑ p ∈ Q_tiny, 0.00595 * (Real.log p / p) / (Real.log z) ^ 2 =
        (0.00595 / (Real.log z) ^ 2) * ∑ p ∈ Q_tiny, Real.log p / p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew]
    have h1 : (0.00595 / (Real.log z) ^ 2) * ∑ p ∈ Q_tiny, Real.log p / p ≤
        (0.00595 / (Real.log z) ^ 2) * (0.1 * Real.log z + 5) :=
      mul_le_mul_of_nonneg_left hsum_logp (by positivity)
    have h2 : 0.1 * Real.log z + 5 ≤ 0.10001 * Real.log z := by linarith [hlogz_ge]
    have h3 : (0.00595 / (Real.log z) ^ 2) * (0.10001 * Real.log z) ≤ (60 : ℝ) / 100000 / Real.log z := by
      have hnz : Real.log z ≠ 0 := hlogz_pos.ne'
      rw [show (0.00595 / (Real.log z) ^ 2) * (0.10001 * Real.log z) = (0.00595 * 0.10001) / Real.log z by field_simp]
      exact div_le_div_of_nonneg_right (by norm_num) hlogz_pos.le
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3)
  have hsp := Finset.sum_le_sum fun p (hp : p ∈ Q_tiny) =>
    selberg_Sp_le (y := y) (Finset.mem_filter.mp hp).2 hzS_tiny_ge a
  have hrw : ∀ p ∈ Q_tiny,
      ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
          (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny) + 1 + (zS_tiny : ℝ) ^ 2 =
      ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
          (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny) + (1 + (zS_tiny : ℝ) ^ 2) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib] at hsp
  have htiny_main := hsum_tiny.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_final (Nat.cast_nonneg _)))
  have htiny_main' : ∑ p ∈ Q_tiny, ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
      (OMALib.Sieve.levelFamily (p - 1).primesLE zS_tiny) ≤
      (y : ℝ) * (V w₀ - V X10) + (y : ℝ) * (60 / 100000 / Real.log z) := htiny_main
  exact hsp.trans (add_le_add htiny_main' htiny_rem)

lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h hd (List.mem_cons_self)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma mid_regime_bound {j w₀ : ℕ} (hj : 10000000 ≤ j)
    (hw₀_exp : Real.exp 40000 ≤ (w₀ : ℝ)) (hw₀_le : w₀ ≤ 2 ^ (2 * 10 * j / 100))
    (a : ℕ → ℕ) :
    let z : ℕ := 2 ^ (2 * j)
    let y : ℕ := z ^ 3
    let X : ℕ → ℕ := fun k => 2 ^ (2 * k * j / 100)
    let Rem : ℝ := (2 ^ (596 * j / 100) : ℕ)
    ∑ k ∈ Finset.Ico 10 47, ∑ p ∈ (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime,
        ((sievedPivot y p a).card : ℝ) ≤
      (y : ℝ) * (V (X 10) - V (X 47)) +
        (y : ℝ) * (((midTable.map Prod.snd).sum : ℝ) / 100000 / Real.log z) +
        37 * (Rem + z) := by
  intro z y X Rem
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogz_pos : 0 < Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hlogz_ge : 10000000 ≤ Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [log_two_gt_05]
  have hX_mono : ∀ k₁ k₂, k₁ ≤ k₂ → X k₁ ≤ X k₂ := fun k₁ k₂ hk =>
    Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hk)))
  have hX100 : X 100 = z := by dsimp [X, z]; congr 1; omega
  have hX_ge_1000 : ∀ k, 10 ≤ k → 1000 ≤ X k := fun k hk => by
    have h2 : 2 * 10 * j / 100 ≥ 10 := by omega
    have h10 : 2 ^ 10 ≤ X 10 := Nat.pow_le_pow_right (by norm_num) h2
    have hle : X 10 ≤ X k := hX_mono 10 k hk
    omega
  let Q_blk : ℕ → Finset ℕ := fun k => (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime
  have hblk_bound : ∀ row ∈ midTable,
      ∑ p ∈ Q_blk row.1, ((sievedPivot y p a).card : ℝ) ≤
        (y : ℝ) * (V (X row.1) - V (X (row.1 + 1))) +
          (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z) := by
    intro row hrow
    have hrow_chk : checkMidRow row = true := List.all_eq_true.mp midTable_check _ hrow
    have hk_mem : row.1 ∈ List.range' 10 37 := by
      rw [← midTable_keys, List.mem_map]; exact ⟨row, hrow, rfl⟩
    rcases List.mem_range'.mp hk_mem with ⟨i_k, hi_k, hrow1⟩
    have hk10 : 10 ≤ row.1 := by omega
    have hk46 : row.1 ≤ 46 := by omega
    let k := row.1
    let mk := row.2
    let zS_k : ℕ := 2 ^ ((298 - (k + 1)) * j / 100)
    have hzS_k_ge : 2 ≤ zS_k := by
      have hc1 : 1 ≤ 298 - (k + 1) := by omega
      have hc2 : 100 ≤ (298 - (k + 1)) * j := by nlinarith
      have : 1 ≤ (298 - (k + 1)) * j / 100 := (Nat.le_div_iff_mul_le (by omega : 0 < 100)).mpr (by omega)
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
    have hsp := Finset.sum_le_sum fun p (hp : p ∈ Q_blk k) =>
      selberg_Sp_le (y := y) (Finset.mem_filter.mp hp).2 hzS_k_ge a
    have hrw : ∀ p ∈ Q_blk k,
        ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k) + 1 + (zS_k : ℝ) ^ 2 =
        ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k) + (1 + (zS_k : ℝ) ^ 2) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib] at hsp
    have hrem_k : ∑ p ∈ Q_blk k, (1 + (zS_k : ℝ) ^ 2) ≤ Rem + z := by
      have h1 : ∑ p ∈ Q_blk k, (1 : ℝ) ≤ z := by
        have hsub : Q_blk k ⊆ Finset.Ioc (X k) (X (k + 1)) := Finset.filter_subset _ _
        have hc : (Q_blk k).card ≤ X (k + 1) := (Finset.card_le_card hsub).trans (by simp)
        have hxle : X (k + 1) ≤ z := (hX_mono (k + 1) 100 (by omega)).trans hX100.le
        simpa using (by exact_mod_cast (hc.trans hxle) : ((Q_blk k).card : ℝ) ≤ z)
      have h2 : ∑ p ∈ Q_blk k, (zS_k : ℝ) ^ 2 ≤ Rem := by
        have hsub : Q_blk k ⊆ Finset.Ioc 0 (X (k + 1)) := fun p hp =>
          Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega,
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
        have hc : (Q_blk k).card ≤ X (k + 1) := (Finset.card_le_card hsub).trans (by simp)
        have hmul_nat : X (k + 1) * zS_k ^ 2 ≤ 2 ^ (596 * j / 100) := by
          dsimp [X, zS_k]
          rw [← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by norm_num)
          have hdiv1 : 2 * (k + 1) * j / 100 * 100 ≤ 2 * (k + 1) * j := Nat.div_mul_le_self _ _
          have hdiv2 : ((298 - (k + 1)) * j / 100) * 100 ≤ (298 - (k + 1)) * j := Nat.div_mul_le_self _ _
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 100)]
          nlinarith [show 2 * (k + 1) * j + 2 * ((298 - (k + 1)) * j) = 596 * j by
            have : k + 1 ≤ 298 := by omega
            zify [this]; ring]
        calc ∑ _p ∈ Q_blk k, (zS_k : ℝ) ^ 2
            = ((Q_blk k).card : ℝ) * (zS_k : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X (k + 1) : ℝ) * (zS_k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ ≤ Rem := by dsimp [Rem]; exact_mod_cast hmul_nat
      rw [Finset.sum_add_distrib]; linarith
    have hV_tel_k : V (X k) - V (X (k + 1)) = ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ * V (p - 1) :=
      V_sub_V_eq (hX_mono k (k + 1) (by omega))
    have hspec := midRow_spec hk10 hk46 hrow_chk
    let a_k : ℝ := (k : ℝ) / 100
    let b_k : ℝ := ((k + 1 : ℕ) : ℝ) / 100
    let cS_k : ℝ := ((297 - (k + 1) : ℕ) : ℝ) / 200
    let x_k : ℝ := (3 / 2 : ℝ) * (cS_k / b_k) - 2.47
    have hterm_k : ∀ p ∈ Q_blk k,
        ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k) ≤
          (y : ℝ) * ((p : ℝ)⁻¹ * V (p - 1)) +
          (y : ℝ) * ((p : ℝ)⁻¹ * (0.672 / (a_k * Real.log z)) *
            (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) := by
      intro p hp
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp_ico := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hp_gt_w0 : w₀ < p := (hw₀_le.trans (hX_mono 10 k hk10)).trans_lt hp_ico.1
      have hp_big : Real.exp 40000 ≤ (p : ℝ) := hw₀_exp.trans (by exact_mod_cast hp_gt_w0.le)
      have hG_ge := selbergG_ge_rankin_window hp_pr hp_big hzS_k_ge
      have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
      have hlogp_up : Real.log p ≤ b_k * Real.log z := by
        have h1 : Real.log p ≤ Real.log (X (k + 1)) :=
          Real.log_le_log (by exact_mod_cast hp_pr.pos) (by exact_mod_cast hp_ico.2)
        exact h1.trans (grid_log_bounds j (k + 1)).2
      have hlogzS_lo : cS_k * Real.log z ≤ Real.log zS_k := by
        have h298_sub : 298 - (k + 1) = 297 - k := by omega
        dsimp [zS_k]
        rw [h298_sub]
        push_cast; rw [Real.log_pow]
        let m : ℕ := 297 - k
        have hm_eq : (m : ℝ) = ((297 - (k + 1) : ℕ) : ℝ) + 1 := by
          dsimp [m]
          rw [Nat.cast_sub (by omega : k ≤ 297), Nat.cast_sub (by omega : k + 1 ≤ 297)]
          push_cast; ring
        have hrem : (m : ℝ) * (j : ℝ) / 100 - 1 ≤ ((m * j / 100 : ℕ) : ℝ) := by
          have := Nat.div_add_mod (m * j) 100
          have := Nat.mod_lt (m * j) (by omega : 0 < 100)
          have hR : (m : ℝ) * (j : ℝ) < 100 * ((m * j / 100 : ℕ) : ℝ) + 100 := by
            exact_mod_cast (by omega : m * j < 100 * (m * j / 100) + 100)
          rw [div_sub_one (by norm_num), div_le_iff₀ (by norm_num)]
          linarith
        have hlog2_le : Real.log 2 ≤ 0.005 * (2 * (j : ℝ) * Real.log 2) := by
          have hjR : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
          nlinarith
        have hlogzS_ge : ((m : ℝ) * (j : ℝ) / 100 - 1) * Real.log 2 ≤ ((m * j / 100 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hrem hlog2_pos.le
        have hmul_eq : ((m : ℝ) * (j : ℝ) / 100 - 1) * Real.log 2 =
            (((297 - (k + 1) : ℕ) : ℝ) / 200) * (2 * (j : ℝ) * Real.log 2) +
              (0.005 * (2 * (j : ℝ) * Real.log 2) - Real.log 2) := by
          rw [hm_eq]; ring
        dsimp [cS_k]
        rw [hlogz_eq]
        dsimp [m] at hlogzS_ge hmul_eq
        linarith [hlogzS_ge, hmul_eq, hlog2_le]
      have hratio_ge : cS_k / b_k ≤ Real.log zS_k / Real.log p := by
        have hb_pos : 0 < b_k := by dsimp [b_k]; positivity
        have hc_nn : 0 ≤ cS_k := by dsimp [cS_k]; positivity
        rw [div_le_div_iff₀ hb_pos hlogp_pos]
        calc cS_k * Real.log p ≤ cS_k * (b_k * Real.log z) := mul_le_mul_of_nonneg_left hlogp_up hc_nn
          _ = (cS_k * Real.log z) * b_k := by ring
          _ ≤ Real.log zS_k * b_k := mul_le_mul_of_nonneg_right hlogzS_lo hb_pos.le
      have hexp_le : Real.exp (-(3 / 2 : ℝ) * (Real.log zS_k / Real.log p) + 2.47) ≤ Real.exp (-x_k) :=
        Real.exp_le_exp.mpr (by dsimp [x_k]; linarith)
      have hx_pos : 0 < x_k := hspec.1
      have hE_lt1 : Real.exp (-x_k) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hx_pos])
      have h1m_pos : 0 < 1 - Real.exp (-x_k) := by linarith
      have hG_inv : (OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k))⁻¹ ≤
          V (p - 1) / (1 - Real.exp (-x_k)) := by
        have hG_lo2 : (V (p - 1))⁻¹ * (1 - Real.exp (-x_k)) ≤
            OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
              (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k) := by
          refine le_trans ?_ hG_ge
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_le 1) (inv_pos.mpr (V_pos _)).le
        have hpos2 : 0 < (V (p - 1))⁻¹ * (1 - Real.exp (-x_k)) :=
          mul_pos (inv_pos.mpr (V_pos _)) h1m_pos
        rw [← one_div]
        have h1 := one_div_le_one_div_of_le hpos2 hG_lo2
        have h2 : 1 / ((V (p - 1))⁻¹ * (1 - Real.exp (-x_k))) = V (p - 1) / (1 - Real.exp (-x_k)) := by
          field_simp
        linarith
      have hVp_up : V (p - 1) ≤ 0.672 / (a_k * Real.log z) := by
        have hp1_ge_Xk : X k ≤ p - 1 := by omega
        have hXk_ge : 1000 ≤ X k := hX_ge_1000 k hk10
        have hVb := (V_bounds_ge_1000 (by omega : 1000 ≤ p - 1)).2
        have hlog_p1 : Real.log (X k) ≤ Real.log (p - 1 : ℕ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < X k)) (by exact_mod_cast hp1_ge_Xk)
        have hlog_Xk_lo : 0.999 * (a_k * Real.log z) ≤ Real.log (X k) := by
          have h1 : a_k * Real.log z - Real.log 2 ≤ Real.log (X k) := (grid_log_bounds j k).1
          have ha_ge : (0.1 : ℝ) ≤ a_k := by
            dsimp [a_k]
            have h10 : (10 : ℝ) / 100 ≤ (k : ℝ) / 100 :=
              div_le_div_of_nonneg_right (by exact_mod_cast hk10) (by norm_num)
            linarith
          have hge : 0.001 * (a_k * Real.log z) ≥ Real.log 2 := by
            have hprod : 0.1 * (10000000 : ℝ) ≤ a_k * Real.log z :=
              mul_le_mul ha_ge hlogz_ge (by norm_num) (by linarith)
            linarith only [hprod, log_two_lt_07]
          linarith only [h1, hge]
        have ha_pos : 0 < a_k * Real.log z := mul_pos (by dsimp [a_k]; positivity) hlogz_pos
        have h1 : 0.671 / Real.log (p - 1 : ℕ) ≤ 0.671 / (0.999 * (a_k * Real.log z)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (hlog_Xk_lo.trans hlog_p1)
        have h2 : 0.671 / (0.999 * (a_k * Real.log z)) ≤ 0.672 / (a_k * Real.log z) := by
          rw [div_le_div_iff₀ (by positivity) ha_pos]; linarith
        linarith
      have hsplit : V (p - 1) / (1 - Real.exp (-x_k)) =
          V (p - 1) + V (p - 1) * (Real.exp (-x_k) / (1 - Real.exp (-x_k))) := by
        have : 1 - Real.exp (-x_k) ≠ 0 := h1m_pos.ne'
        field_simp; ring
      have hEp_up : V (p - 1) * (Real.exp (-x_k) / (1 - Real.exp (-x_k))) ≤
          (0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k))) :=
        mul_le_mul_of_nonneg_right hVp_up (div_nonneg (Real.exp_pos _).le h1m_pos.le)
      have hy_div_p_nn : 0 ≤ (y : ℝ) / p := by positivity
      calc ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
              (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k)
          = ((y : ℝ) / p) * (OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
              (OMALib.Sieve.levelFamily (p - 1).primesLE zS_k))⁻¹ := div_eq_mul_inv _ _
        _ ≤ ((y : ℝ) / p) * (V (p - 1) / (1 - Real.exp (-x_k))) :=
            mul_le_mul_of_nonneg_left hG_inv hy_div_p_nn
        _ ≤ ((y : ℝ) / p) * (V (p - 1) + (0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) := by
            rw [hsplit]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hEp_up) hy_div_p_nn
        _ = (y : ℝ) * ((p : ℝ)⁻¹ * V (p - 1)) +
            (y : ℝ) * ((p : ℝ)⁻¹ * (0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) := by ring
    have hsum_inv_k : ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ ≤ 1.001 / (k : ℝ) := by
      have hinv := (abs_le.mp (sum_inv_Ioc_bounds (le_trans (by norm_num) (hX_ge_1000 k hk10))
        (hX_mono k (k + 1) (by omega)))).2
      have heq := sum_inv_Ioc_eq (X k) (X (k + 1)) (hX_mono k (k + 1) (by omega))
      have hinv_rw : ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ =
          ∑ p ∈ (X (k + 1)).primesLE, 1 / (p : ℝ) - ∑ p ∈ (X k).primesLE, 1 / (p : ℝ) := by
        dsimp [Q_blk]; exact heq
      have hlogXk_pos : 0 < Real.log (X k) :=
        Real.log_pos (by exact_mod_cast (by have := hX_ge_1000 k hk10; omega : 1 < X k))
      have hlogXk_lo : 0.999999 * (a_k * Real.log z) ≤ Real.log (X k) := by
        have h1 : a_k * Real.log z - Real.log 2 ≤ Real.log (X k) := (grid_log_bounds j k).1
        have ha_ge : (0.1 : ℝ) ≤ a_k := by
          dsimp [a_k]
          have h10 : (10 : ℝ) / 100 ≤ (k : ℝ) / 100 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hk10) (by norm_num)
          linarith only [h10]
        have hge : 0.000001 * (a_k * Real.log z) ≥ Real.log 2 := by
          have hprod : 0.1 * (10000000 : ℝ) ≤ a_k * Real.log z :=
            mul_le_mul ha_ge hlogz_ge (by norm_num) (by linarith only [ha_ge])
          linarith only [hprod, log_two_lt_07]
        linarith only [h1, hge]
      have hlogXk1_up : Real.log (X (k + 1)) ≤ b_k * Real.log z := (grid_log_bounds j (k + 1)).2
      have hratio_up : Real.log (X (k + 1)) / Real.log (X k) ≤ 1 + 1.0002 / (k : ℝ) := by
        have h1 : Real.log (X (k + 1)) / Real.log (X k) ≤ (b_k * Real.log z) / (0.999999 * (a_k * Real.log z)) :=
          div_le_div₀ (by dsimp [b_k]; positivity) hlogXk1_up (by dsimp [a_k]; positivity) hlogXk_lo
        have h2 : (b_k * Real.log z) / (0.999999 * (a_k * Real.log z)) = ((k : ℝ) + 1) / (0.999999 * (k : ℝ)) := by
          have hk0R : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hlogz_ne : Real.log z ≠ 0 := hlogz_pos.ne'
          dsimp [a_k, b_k]; push_cast; field_simp
        have h3 : ((k : ℝ) + 1) / (0.999999 * (k : ℝ)) ≤ 1 + 1.0002 / (k : ℝ) := by
          have hk10R : (10 : ℝ) ≤ k := by exact_mod_cast hk10
          have hk46R : (k : ℝ) ≤ 46 := by exact_mod_cast hk46
          have hk0R : (k : ℝ) ≠ 0 := by linarith only [hk10R]
          have heq_mul : (1 + 1.0002 / (k : ℝ)) * (0.999999 * (k : ℝ)) = 0.999999 * (k : ℝ) + 1.0002 * 0.999999 := by
            field_simp
          rw [div_le_iff₀ (by positivity)]
          linarith only [hk46R, heq_mul]
        linarith only [h1, h2, h3]
      have hlog_ratio : Real.log (Real.log (X (k + 1)) / Real.log (X k)) ≤ 1.0002 / (k : ℝ) := by
        have hpos : 0 < Real.log (X (k + 1)) / Real.log (X k) :=
          div_pos (Real.log_pos (by exact_mod_cast (by have := hX_ge_1000 k hk10; have := hX_mono k (k + 1) (by omega); omega : 1 < X (k + 1)))) hlogXk_pos
        exact (Real.log_le_log hpos hratio_up).trans (log_one_add_le_self (by linarith only [show (0 : ℝ) ≤ 1.0002 / (k : ℝ) by positivity]))
      have hc_err : (3 * OMALib.Mertens.mertens1Const + 1) / Real.log (X k) ≤ 0.0005 / (k : ℝ) := by
        have hc1 : 3 * OMALib.Mertens.mertens1Const + 1 ≤ 15 := by
          have := mertens1Const_add_log2_le
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
          linarith
        have h1 : (3 * OMALib.Mertens.mertens1Const + 1) / Real.log (X k) ≤ 15 / (0.999999 * (a_k * Real.log z)) :=
          div_le_div₀ (by norm_num) hc1 (by dsimp [a_k]; positivity) hlogXk_lo
        have h2 : 15 / (0.999999 * (a_k * Real.log z)) ≤ 0.0005 / (k : ℝ) := by
          have hk_posR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          rw [div_le_div_iff₀ (by dsimp [a_k]; positivity) hk_posR]
          dsimp [a_k]
          have h15 : (k : ℝ) * 15 ≤ 0.0005 * (0.999999 * ((k : ℝ) / 100 * Real.log z)) := by
            have hk0nn : 0 ≤ (k : ℝ) := hk_posR.le
            have hprod : (k : ℝ) * 10000000 ≤ (k : ℝ) * Real.log z := mul_le_mul_of_nonneg_left hlogz_ge hk0nn
            have h_eq : 0.0005 * (0.999999 * ((k : ℝ) / 100 * Real.log z)) = (0.0005 * 0.999999 / 100) * ((k : ℝ) * Real.log z) := by ring
            linarith only [hprod, h_eq]
          linarith only [h15]
        exact h1.trans h2
      have hinv' : ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ - Real.log (Real.log (X (k + 1)) / Real.log (X k)) ≤
          (3 * OMALib.Mertens.mertens1Const + 1) / Real.log (X k) := hinv
      have hk_posR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hsum1 : ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ ≤ (1.0002 + 0.0005) / (k : ℝ) := by
        rw [add_div]
        linarith only [hinv', hlog_ratio, hc_err]
      exact hsum1.trans (div_le_div_of_nonneg_right (by norm_num) hk_posR.le)
    have hsum_k := Finset.sum_le_sum hterm_k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hV_tel_k] at hsum_k
    have hcoeff_nn : 0 ≤ (y : ℝ) * ((0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) := by
      have hx_pos : 0 < x_k := hspec.1
      have : Real.exp (-x_k) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hx_pos])
      dsimp [a_k]; positivity
    have hrw_s : ∑ p ∈ Q_blk k, (y : ℝ) * ((p : ℝ)⁻¹ * (0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) =
        (y : ℝ) * ((0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) * ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrw_s] at hsum_k
    have h2 := hsum_k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_inv_k hcoeff_nn))
    have h3 : (y : ℝ) * ((0.672 / (a_k * Real.log z)) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) * (1.001 / (k : ℝ)) =
        (y : ℝ) * (((1.001 / (k : ℝ)) * (0.672 / a_k) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) / Real.log z) := by ring
    rw [h3] at h2
    have h4 : (1.001 / (k : ℝ)) * (0.672 / a_k) * (Real.exp (-x_k) / (1 - Real.exp (-x_k))) ≤ (mk : ℝ) / 100000 := hspec.2
    have h5 : (y : ℝ) * (((1.001 / (k : ℝ)) * (0.672 / a_k) * (Real.exp (-x_k) / (1 - Real.exp (-x_k)))) / Real.log z) ≤
        (y : ℝ) * ((mk : ℝ) / 100000 / Real.log z) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hlogz_pos.le) (Nat.cast_nonneg _)
    linarith only [hsp, hrem_k, h2, h5]
  have hsum_mid_eq :
      ∑ k ∈ Finset.Ico 10 47, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ) =
        (midTable.map (fun row => ∑ p ∈ Q_blk row.1, ((sievedPivot y p a).card : ℝ))).sum := by
    have h1 : ∑ k ∈ Finset.Ico 10 47, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ) =
        ((List.range' 10 37).map (fun k => ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ))).sum := by
      have hnodup : (List.range' 10 37).Nodup := List.nodup_range'
      have heq : (List.range' 10 37).toFinset = Finset.Ico 10 47 := by
        ext k; simp only [List.mem_toFinset, List.mem_range', Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, he⟩ => by omega, fun hk => ⟨k - 10, by omega, by omega⟩⟩
      rw [← heq, List.sum_toFinset _ hnodup]
    rw [h1, ← midTable_keys, List.map_map]
    rfl
  have hsum_rows :
      (midTable.map (fun row => ∑ p ∈ Q_blk row.1, ((sievedPivot y p a).card : ℝ))).sum ≤
        (midTable.map (fun row => (y : ℝ) * (V (X row.1) - V (X (row.1 + 1))) +
          (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z))).sum :=
    list_sum_map_le midTable _ _ hblk_bound
  have hsum_rhs_eq :
      (midTable.map (fun row => (y : ℝ) * (V (X row.1) - V (X (row.1 + 1))) +
        (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z))).sum =
      (y : ℝ) * (V (X 10) - V (X 47)) +
        (y : ℝ) * (((midTable.map Prod.snd).sum : ℝ) / 100000 / Real.log z) + 37 * (Rem + z) := by
    have htel_mid :
        (midTable.map (fun row => V (X row.1) - V (X (row.1 + 1)))).sum = V (X 10) - V (X 47) := by
      have h1 : (midTable.map (fun row => V (X row.1) - V (X (row.1 + 1)))).sum =
          ((List.range' 10 37).map (fun k => V (X k) - V (X (k + 1)))).sum := by
        rw [← midTable_keys, List.map_map]; rfl
      rw [h1]
      have htel : ∀ n a₀, ((List.range' a₀ n).map (fun k => V (X k) - V (X (k + 1)))).sum =
          V (X a₀) - V (X (a₀ + n)) := by
        intro n
        induction n with
        | zero => intro a₀; simp
        | succ m ihm =>
          intro a₀
          rw [List.range'_succ, List.map_cons, List.sum_cons, ihm (a₀ + 1)]
          ring_nf
      rw [htel 37 10]
    have hlen : midTable.length = 37 := by
      have := congrArg List.length midTable_keys; simpa using this
    have hsplit : ∀ l : List (ℕ × ℕ),
        (l.map (fun row => (y : ℝ) * (V (X row.1) - V (X (row.1 + 1))) +
          (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z))).sum =
        (y : ℝ) * (l.map (fun row => V (X row.1) - V (X (row.1 + 1)))).sum +
          (y : ℝ) * (((l.map Prod.snd).sum : ℝ) / 100000 / Real.log z) +
          (l.length : ℝ) * (Rem + z) := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [iht]; ring
    rw [hsplit midTable, htel_mid, hlen]; norm_num
  linarith [hsum_mid_eq, hsum_rows, hsum_rhs_eq]

lemma hi_g_ge_045 {a cS : ℝ} (ha : 0.47 ≤ a) (hca : a ≤ cS) (hca2 : cS ≤ 2 * a) :
    0.45 ≤ cS - (cS * (2 * (((cS / a - 1) / (cS / a + 1)) +
      ((cS / a - 1) / (cS / a + 1)) ^ 3 /
        (3 * (1 - ((cS / a - 1) / (cS / a + 1)) ^ 2)))) - (cS - a)) := by
  have ha_pos : 0 < a := by linarith
  have hca_ge1 : 1 ≤ cS / a := (one_le_div ha_pos).mpr hca
  have hca_le2 : cS / a ≤ 2 := (div_le_iff₀ ha_pos).mpr hca2
  set yca := (cS / a - 1) / (cS / a + 1)
  have hyca_le : yca ≤ 1 / 3 := by
    dsimp [yca]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hyca_nn : 0 ≤ yca := by
    dsimp [yca]; exact div_nonneg (by linarith) (by linarith)
  have hy3_le : yca ^ 3 / (3 * (1 - yca ^ 2)) ≤ yca / 24 := by
    have hy2 : yca ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hyca_nn hyca_le 2
    have hden : 8 / 3 ≤ 3 * (1 - yca ^ 2) := by linarith
    have hnum : yca ^ 3 ≤ yca * (1 / 9 : ℝ) := by
      calc yca ^ 3 = yca * yca ^ 2 := by ring
        _ ≤ yca * (1 / 3 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hy2 hyca_nn
        _ = yca * (1 / 9 : ℝ) := by ring
    have hdiv1 : yca ^ 3 / (3 * (1 - yca ^ 2)) ≤ (yca * (1 / 9 : ℝ)) / (8 / 3 : ℝ) :=
      div_le_div₀ (mul_nonneg hyca_nn (by norm_num)) hnum (by norm_num) hden
    linarith
  have hyca_eq : yca = (cS - a) / (cS + a) := by
    have ha0 : a ≠ 0 := ha_pos.ne'
    have hadd0 : cS / a + 1 ≠ 0 := by linarith
    have hca0 : cS + a ≠ 0 := by linarith
    dsimp [yca]; field_simp
  have hc_ratio : cS / (cS + a) ≤ 2 / 3 := by
    have hca_pos : 0 < cS + a := by linarith
    rw [div_le_div_iff₀ hca_pos (by norm_num)]; linarith
  have hc_nn : 0 ≤ cS := by linarith
  have hca_nn : 0 ≤ cS - a := by linarith
  have h2_le : 2 * (yca + yca ^ 3 / (3 * (1 - yca ^ 2))) ≤ (25 / 12 : ℝ) * yca := by linarith
  have hmul1 : cS * (2 * (yca + yca ^ 3 / (3 * (1 - yca ^ 2)))) ≤ cS * ((25 / 12 : ℝ) * yca) :=
    mul_le_mul_of_nonneg_left h2_le hc_nn
  have hmul_eq : cS * ((25 / 12 : ℝ) * yca) = (25 / 12 : ℝ) * (cS / (cS + a)) * (cS - a) := by
    rw [hyca_eq]; ring
  have hmul2 : (25 / 12 : ℝ) * (cS / (cS + a)) * (cS - a) ≤ (25 / 12 : ℝ) * (2 / 3 : ℝ) * (cS - a) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ratio (by norm_num)) hca_nn
  linarith

lemma hi_block_G_ge {j k : ℕ} (hj : 10000000 ≤ j) (hk47 : 47 ≤ k) (hk99 : k ≤ 99) :
    let z : ℕ := 2 ^ (2 * j)
    let X : ℕ → ℕ := fun k => 2 ^ (2 * k * j / 100)
    let zS_cap : ℕ := 2 ^ ((298 - (k + 1)) * j / 100)
    let zS_p : ℕ → ℕ := fun p => min (p ^ 2) zS_cap
    let a_k : ℝ := (k : ℝ) / 100
    let cSn : ℕ := min (4 * k) (297 - k)
    let cS_k : ℝ := (cSn : ℝ) / 200
    let g_k : ℝ := if cS_k ≤ a_k then cS_k
      else
        let yca : ℝ := (cS_k / a_k - 1) / (cS_k / a_k + 1)
        cS_k - (cS_k * (2 * (yca + yca ^ 3 / (3 * (1 - yca ^ 2)))) - (cS_k - a_k))
    ∀ p ∈ (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime,
      0.998 * g_k * Real.log z ≤
        OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
          (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p)) := by
  intro z X zS_cap zS_p a_k cSn cS_k g_k
  let Z_k : ℕ := min ((X k) ^ 2) zS_cap
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogz_pos : 0 < Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hlogz_ge : 10000000 ≤ Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [log_two_gt_05]
  have hX_mono : ∀ k₁ k₂, k₁ ≤ k₂ → X k₁ ≤ X k₂ := fun k₁ k₂ hk =>
    Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hk)))
  have hXk_ge : 1000 ≤ X k := by
    have h2 : 2 * 10 * j / 100 ≥ 10 := by omega
    have h10 : 2 ^ 10 ≤ X 10 := Nat.pow_le_pow_right (by norm_num) h2
    have hle : X 10 ≤ X k := hX_mono 10 k (by omega)
    omega
  have hzS_cap_ge : 2 ≤ zS_cap := by
    have hc1 : 1 ≤ 298 - (k + 1) := by omega
    have hc2 : 100 ≤ (298 - (k + 1)) * j := by nlinarith
    have : 1 ≤ (298 - (k + 1)) * j / 100 := (Nat.le_div_iff_mul_le (by omega : 0 < 100)).mpr (by omega)
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
  have hZ_k_ge : 2 ≤ Z_k := le_min (by nlinarith) hzS_cap_ge
  have hZk_log_lo : cS_k * Real.log z - 2 * Real.log 2 ≤ Real.log Z_k := by
    have h1 : cS_k * Real.log z - 2 * Real.log 2 ≤ Real.log (((X k) ^ 2 : ℕ) : ℝ) := by
      push_cast; rw [Real.log_pow]
      have hc : cS_k ≤ 2 * a_k := by
        have hc1 : cSn ≤ 4 * k := min_le_left _ _
        have hc2 : (cSn : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hc1
        dsimp [cS_k, a_k]; linarith
      have hgb : a_k * Real.log z - Real.log 2 ≤ Real.log (X k) := (grid_log_bounds j k).1
      have hmul : cS_k * Real.log z ≤ 2 * a_k * Real.log z :=
        mul_le_mul_of_nonneg_right hc hlogz_pos.le
      push_cast; linarith [hgb, hmul]
    have h2 : cS_k * Real.log z - 2 * Real.log 2 ≤ Real.log zS_cap := by
      have h298_sub : 298 - (k + 1) = 297 - k := by omega
      dsimp [zS_cap]; rw [h298_sub]; push_cast; rw [Real.log_pow]
      let m : ℕ := 297 - k
      have hc : cS_k ≤ (m : ℝ) / 200 := by
        dsimp [cS_k, cSn, m]
        exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_right (4 * k) (297 - k)) (by norm_num)
      have hrem : (m : ℝ) * (j : ℝ) / 100 - 1 ≤ ((m * j / 100 : ℕ) : ℝ) := by
        have := Nat.div_add_mod (m * j) 100
        have := Nat.mod_lt (m * j) (by omega : 0 < 100)
        have hR : (m : ℝ) * (j : ℝ) < 100 * ((m * j / 100 : ℕ) : ℝ) + 100 := by
          exact_mod_cast (by omega : m * j < 100 * (m * j / 100) + 100)
        rw [div_sub_one (by norm_num), div_le_iff₀ (by norm_num)]
        linarith
      rw [hlogz_eq]
      have hmul : cS_k * (2 * (j : ℝ) * Real.log 2) ≤
          ((m : ℝ) * (j : ℝ) / 100) * Real.log 2 := by
        have hmul1 : cS_k * (2 * (j : ℝ)) ≤ (m : ℝ) * (j : ℝ) / 100 := by
          have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
          nlinarith [hc]
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 hlog2_pos.le
        linarith
      have hlogzS_ge : ((m : ℝ) * (j : ℝ) / 100 - 1) * Real.log 2 ≤ ((m * j / 100 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hrem hlog2_pos.le
      have hsub_mul : ((m : ℝ) * (j : ℝ) / 100 - 1) * Real.log 2 =
          ((m : ℝ) * (j : ℝ) / 100) * Real.log 2 - Real.log 2 := by ring
      dsimp [m] at hlogzS_ge hmul hsub_mul
      linarith [hlogzS_ge, hmul, hsub_mul, hlog2_pos]
    dsimp [Z_k]
    by_cases hmin : (X k) ^ 2 ≤ zS_cap
    · rw [min_eq_left hmin]; exact h1
    · rw [min_eq_right (le_of_not_ge hmin)]; exact h2
  have hZk_log_up : Real.log Z_k ≤ cS_k * Real.log z := by
    have h1 : Real.log Z_k ≤ Real.log ((X k) ^ 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Z_k)) (by exact_mod_cast min_le_left _ _)
    have h2 : Real.log Z_k ≤ Real.log zS_cap :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Z_k)) (by exact_mod_cast min_le_right _ _)
    have h1' : Real.log ((X k) ^ 2) ≤ 2 * a_k * Real.log z := by
      have hgb : Real.log (X k) ≤ a_k * Real.log z := (grid_log_bounds j k).2
      push_cast; rw [Real.log_pow]; push_cast; linarith
    have h2' : Real.log zS_cap ≤ ((297 - k : ℕ) : ℝ) / 200 * Real.log z := by
      dsimp [zS_cap]; rw [show 298 - (k + 1) = 297 - k by omega]; push_cast; rw [Real.log_pow]
      let m : ℕ := 297 - k
      have hdiv_le : ((m * j / 100 : ℕ) : ℝ) ≤ (m : ℝ) * (j : ℝ) / 100 := by
        have h := (Nat.cast_div_le : ((m * j / 100 : ℕ) : ℝ) ≤ ((m * j : ℕ) : ℝ) / 100)
        rw [Nat.cast_mul] at h; exact h
      dsimp [m] at hdiv_le
      have hmul := mul_le_mul_of_nonneg_right hdiv_le hlog2_pos.le
      have hrw_mul : (((297 - k : ℕ) : ℝ) * (j : ℝ) / 100) * Real.log 2 =
          ((297 - k : ℕ) : ℝ) / 200 * (2 * (j : ℝ) * Real.log 2) := by ring
      rw [hlogz_eq]
      linarith [hmul, hrw_mul]
    dsimp [cS_k, cSn]
    by_cases hle' : 4 * k ≤ 297 - k
    · rw [min_eq_left hle']
      have hrw : ((4 * k : ℕ) : ℝ) / 200 = 2 * a_k := by dsimp [a_k]; push_cast; ring
      rw [hrw]; exact h1.trans h1'
    · rw [min_eq_right (le_of_not_ge hle')]
      exact h2.trans h2'
  have hsmo_Zk : 0.998 * g_k * Real.log z ≤ smoothRecipSum Z_k (X k) := by
    by_cases hle : cS_k ≤ a_k
    · have hcSn_le : cSn ≤ 2 * k := by
        dsimp [cS_k, a_k] at hle
        have : (cSn : ℝ) ≤ 2 * (k : ℝ) := by linarith
        exact_mod_cast this
      have hZk_le_Xk : Z_k ≤ X k := by
        have hcSn_eq : cSn = 297 - k := by dsimp [cSn] at *; omega
        have h298 : 298 - (k + 1) = 297 - k := by omega
        have hzS_le : zS_cap ≤ X k := by
          dsimp [zS_cap, X]; apply Nat.pow_le_pow_right (by norm_num)
          apply Nat.div_le_div_right; rw [h298, ← hcSn_eq]; exact Nat.mul_le_mul_right j hcSn_le
        exact (min_le_right _ _).trans hzS_le
      have hfull := smoothRecipSum_ge_full (by omega : 1 ≤ Z_k) hZk_le_Xk
      have hg_eq : g_k = cS_k := by dsimp [g_k]; rw [if_pos hle]
      rw [hg_eq]
      have hge_const : 0.45 ≤ cS_k := by
        dsimp [cS_k, cSn]; have : 90 ≤ min (4 * k) (297 - k) := by omega
        have : (90 : ℝ) ≤ (min (4 * k) (297 - k) : ℕ) := by exact_mod_cast this
        linarith
      have : 0.002 * cS_k * Real.log z ≥ 2 * Real.log 2 := by nlinarith [hlogz_ge, log_two_lt_07]
      linarith
    · have hcSn_gt : 2 * k < cSn := by
        dsimp [cS_k, a_k] at hle
        by_contra hcon; apply hle
        have : (cSn : ℝ) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : cSn ≤ 2 * k)
        push_cast at this; linarith
      have h298 : 298 - (k + 1) = 297 - k := by omega
      have hXk_lt_Zk : X k < Z_k := by
        dsimp [Z_k]
        apply lt_min
        · have : 1 < X k := by omega
          nlinarith
        · dsimp [zS_cap, X]
          apply Nat.pow_lt_pow_right (by norm_num)
          rw [h298]
          have hsub : (297 - k) * j - 2 * k * j ≥ 100 := by
            have hc : 2 * k + 1 ≤ 297 - k := by omega
            have hj100 : (2 * k + 1) * j ≤ (297 - k) * j := Nat.mul_le_mul_right j hc
            have hexp : (2 * k + 1) * j = 2 * k * j + j := by ring
            omega
          have hdiv1 := Nat.div_add_mod (2 * k * j) 100
          have hmod1 := Nat.mod_lt (2 * k * j) (by omega : 0 < 100)
          have hdiv2 := Nat.div_add_mod ((297 - k) * j) 100
          have hmod2 := Nat.mod_lt ((297 - k) * j) (by omega : 0 < 100)
          omega
      have hZk_le_Xk2 : Z_k ≤ (X k) ^ 2 := min_le_left _ _
      have htwo := smoothRecipSum_ge_two_step hXk_ge hXk_lt_Zk hZk_le_Xk2
      have hg_eq : g_k = cS_k - (cS_k * (2 * ((cS_k / a_k - 1) / (cS_k / a_k + 1) +
          ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 3 /
            (3 * (1 - ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 2)))) - (cS_k - a_k)) := by
        dsimp [g_k]; rw [if_neg hle]
      have hlogXk_lo : 0.9999 * (a_k * Real.log z) ≤ Real.log (X k) := by
        have h1 : a_k * Real.log z - Real.log 2 ≤ Real.log (X k) := (grid_log_bounds j k).1
        have ha_ge : (0.47 : ℝ) ≤ a_k := by
          dsimp [a_k]
          have h47 : (47 : ℝ) / 100 ≤ (k : ℝ) / 100 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hk47) (by norm_num)
          linarith
        have hge : 0.0001 * (a_k * Real.log z) ≥ Real.log 2 := by
          have hprod : 0.47 * (10000000 : ℝ) ≤ a_k * Real.log z :=
            mul_le_mul ha_ge hlogz_ge (by norm_num) (by linarith)
          linarith only [hprod, log_two_lt_07]
        linarith only [h1, hge]
      have hlogXk_up : Real.log (X k) ≤ a_k * Real.log z := (grid_log_bounds j k).2
      have hlogXk_pos : 0 < Real.log (X k) := Real.log_pos (by exact_mod_cast (by omega : 1 < X k))
      have hratio_up : Real.log Z_k / Real.log (X k) ≤ (cS_k / a_k) / 0.9999 := by
        have ha_pos : 0 < a_k := by dsimp [a_k]; positivity
        calc Real.log Z_k / Real.log (X k)
            ≤ (cS_k * Real.log z) / (0.9999 * (a_k * Real.log z)) :=
              div_le_div₀ (by dsimp [cS_k]; positivity) hZk_log_up (by positivity) hlogXk_lo
          _ = (cS_k / a_k) / 0.9999 := by have := hlogz_pos.ne'; field_simp
      have hca_ge1 : 1 ≤ cS_k / a_k := by
        have ha_pos : 0 < a_k := by dsimp [a_k]; positivity
        exact (one_le_div ha_pos).mpr (by linarith)
      have hlog_ca_up : Real.log (Real.log Z_k / Real.log (X k)) ≤
          Real.log (cS_k / a_k) + 0.0002 := by
        have hr_pos : 0 < Real.log Z_k / Real.log (X k) :=
          div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < Z_k))) hlogXk_pos
        have h1 := Real.log_le_log hr_pos hratio_up
        have hdiv : (cS_k / a_k) / 0.9999 = (cS_k / a_k) * (1 + (1 / 9999 : ℝ)) := by ring
        rw [hdiv, Real.log_mul (by linarith) (by norm_num)] at h1
        have h2 := log_one_add_le_self (by norm_num : (-1 : ℝ) < 1 / 9999)
        linarith
      have hlog_up3 := log_upper_3 hca_ge1
      have hcS_le2 : cS_k ≤ 2 := by
        have hcSn : cSn ≤ 250 := by dsimp [cSn]; omega
        have hcSnR : (cSn : ℝ) ≤ 250 := by exact_mod_cast hcSn
        dsimp [cS_k]; linarith
      have hprod_log : Real.log Z_k * Real.log (Real.log Z_k / Real.log (X k)) ≤
          (cS_k * Real.log z) * (Real.log (cS_k / a_k) + 0.0002) := by
        exact mul_le_mul hZk_log_up hlog_ca_up (Real.log_nonneg ((one_le_div hlogXk_pos).mpr
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < X k)) (by exact_mod_cast hXk_lt_Zk.le))))
          (by positivity)
      have hmul_ca : cS_k * Real.log (cS_k / a_k) ≤
          cS_k * (2 * ((cS_k / a_k - 1) / (cS_k / a_k + 1) +
            ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 3 /
              (3 * (1 - ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 2)))) :=
        mul_le_mul_of_nonneg_left hlog_up3 (by dsimp [cS_k]; positivity)
      have hmain_lo : g_k * Real.log z - 0.0004 * Real.log z - 4 * Real.log 2 - 45 ≤
          smoothRecipSum Z_k (X k) := by
        have hcS_log_lo : 2 * Real.log Z_k - Real.log (X k) ≥
            (2 * cS_k - a_k) * Real.log z - 4 * Real.log 2 := by linarith [hZk_log_lo, hlogXk_up]
        have hprod2 : Real.log Z_k * Real.log (Real.log Z_k / Real.log (X k)) ≤
            (cS_k * (2 * ((cS_k / a_k - 1) / (cS_k / a_k + 1) +
              ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 3 /
                (3 * (1 - ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 2))))) * Real.log z +
              0.0004 * Real.log z := by
          have h1 : (cS_k * Real.log z) * 0.0002 ≤ 0.0004 * Real.log z := by
            calc (cS_k * Real.log z) * 0.0002 ≤ (2 * Real.log z) * 0.0002 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcS_le2 hlogz_pos.le) (by norm_num)
              _ = 0.0004 * Real.log z := by ring
          have h2 : (cS_k * Real.log z) * Real.log (cS_k / a_k) ≤
              (cS_k * (2 * ((cS_k / a_k - 1) / (cS_k / a_k + 1) +
                ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 3 /
                  (3 * (1 - ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 2))))) * Real.log z := by
            have := mul_le_mul_of_nonneg_right hmul_ca hlogz_pos.le
            linarith
          linarith [mul_add (cS_k * Real.log z) (Real.log (cS_k / a_k)) 0.0002]
        rw [hg_eq]
        have hmain_eq : (cS_k - (cS_k * (2 * ((cS_k / a_k - 1) / (cS_k / a_k + 1) +
            ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 3 /
              (3 * (1 - ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 2)))) - (cS_k - a_k))) * Real.log z =
            (2 * cS_k - a_k) * Real.log z -
            (cS_k * (2 * ((cS_k / a_k - 1) / (cS_k / a_k + 1) +
              ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 3 /
                (3 * (1 - ((cS_k / a_k - 1) / (cS_k / a_k + 1)) ^ 2))))) * Real.log z := by ring
        linarith only [htwo, hcS_log_lo, hprod2, hmain_eq]
      have hg_ge_045 : 0.45 ≤ g_k := by
        have ha_ge : (0.47 : ℝ) ≤ a_k := by
          dsimp [a_k]
          have h47 : (47 : ℝ) / 100 ≤ (k : ℝ) / 100 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hk47) (by norm_num)
          linarith only [h47]
        have hca2 : cS_k ≤ 2 * a_k := by
          have hc1 : cSn ≤ 4 * k := min_le_left _ _
          have hc2 : (cSn : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hc1
          dsimp [cS_k, a_k]; linarith only [hc2]
        rw [hg_eq]
        exact hi_g_ge_045 ha_ge (by linarith only [hle]) hca2
      have hgap_ge : 0.002 * g_k * Real.log z ≥ 0.0004 * Real.log z + 4 * Real.log 2 + 45 := by
        have h09 : 0.0009 * Real.log z ≤ 0.002 * g_k * Real.log z := by
          have h1 : 0.0009 ≤ 0.002 * g_k := by linarith only [hg_ge_045]
          exact mul_le_mul_of_nonneg_right h1 hlogz_pos.le
        linarith only [h09, hlogz_ge, log_two_lt_07]
      linarith only [hmain_lo, hgap_ge]
  intro p hp
  have hp_ico := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hZ_k_le : Z_k ≤ zS_p p := min_le_min (Nat.pow_le_pow_left hp_ico.1.le 2) le_rfl
  exact hsmo_Zk.trans ((smoothRecipSum_mono hZ_k_le hp_ico.1.le).trans
    (smoothRecipSum_le_selbergG (hZ_k_ge.trans hZ_k_le)))

lemma hi_block_sum_inv {j k : ℕ} (hj : 10000000 ≤ j) (hk47 : 47 ≤ k) (hk99 : k ≤ 99) :
    let z : ℕ := 2 ^ (2 * j)
    let X : ℕ → ℕ := fun k => 2 ^ (2 * k * j / 100)
    let a_k : ℝ := (k : ℝ) / 100
    let b_k : ℝ := ((k + 1 : ℕ) : ℝ) / 100
    let yba : ℝ := (b_k / a_k - 1) / (b_k / a_k + 1)
    let log_ba : ℝ := 2 * (yba + yba ^ 3 / (3 * (1 - yba ^ 2)))
    ∑ p ∈ (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime, (p : ℝ)⁻¹ ≤ 1.002 * log_ba := by
  intro z X a_k b_k yba log_ba
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogz_pos : 0 < Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hlogz_ge : 10000000 ≤ Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [log_two_gt_05]
  have hX_mono : ∀ k₁ k₂, k₁ ≤ k₂ → X k₁ ≤ X k₂ := fun k₁ k₂ hk =>
    Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hk)))
  have hXk_ge : 1000 ≤ X k := by
    have h2 : 2 * 10 * j / 100 ≥ 10 := by omega
    have h10 : 2 ^ 10 ≤ X 10 := Nat.pow_le_pow_right (by norm_num) h2
    have hle : X 10 ≤ X k := hX_mono 10 k (by omega)
    omega
  have hinv := (abs_le.mp (sum_inv_Ioc_bounds (le_trans (by norm_num) hXk_ge)
    (hX_mono k (k + 1) (by omega)))).2
  have hlogXk_pos : 0 < Real.log (X k) := Real.log_pos (by exact_mod_cast (by omega : 1 < X k))
  have hlogXk_lo : 0.99999 * (a_k * Real.log z) ≤ Real.log (X k) := by
    have h1 : a_k * Real.log z - Real.log 2 ≤ Real.log (X k) := (grid_log_bounds j k).1
    have ha_ge : (0.47 : ℝ) ≤ a_k := by
      dsimp [a_k]
      have h47 : (47 : ℝ) / 100 ≤ (k : ℝ) / 100 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hk47) (by norm_num)
      linarith only [h47]
    have hge : 0.00001 * (a_k * Real.log z) ≥ Real.log 2 := by
      have hprod : 0.47 * (10000000 : ℝ) ≤ a_k * Real.log z :=
        mul_le_mul ha_ge hlogz_ge (by norm_num) (by linarith only [ha_ge])
      linarith only [hprod, log_two_lt_07]
    linarith only [h1, hge]
  have hlogXk1_up : Real.log (X (k + 1)) ≤ b_k * Real.log z := (grid_log_bounds j (k + 1)).2
  have hratio_up : Real.log (X (k + 1)) / Real.log (X k) ≤ (b_k / a_k) / 0.99999 := by
    have ha_pos : 0 < a_k := by dsimp [a_k]; positivity
    have hb_nn : 0 ≤ b_k := by dsimp [b_k]; positivity
    calc Real.log (X (k + 1)) / Real.log (X k)
        ≤ (b_k * Real.log z) / Real.log (X k) := div_le_div_of_nonneg_right hlogXk1_up hlogXk_pos.le
      _ ≤ (b_k * Real.log z) / (0.99999 * (a_k * Real.log z)) :=
          div_le_div_of_nonneg_left (mul_nonneg hb_nn hlogz_pos.le)
            (mul_pos (by norm_num) (mul_pos ha_pos hlogz_pos)) hlogXk_lo
      _ = (b_k / a_k) / 0.99999 := by have := hlogz_pos.ne'; field_simp
  have hba_ge1 : 1 ≤ b_k / a_k := by
    dsimp [a_k, b_k]; rw [div_div_div_cancel_right₀ (by norm_num : (100 : ℝ) ≠ 0)]
    rw [one_le_div (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast (by omega : k ≤ k + 1)
  have hlog_ratio : Real.log (Real.log (X (k + 1)) / Real.log (X k)) ≤ log_ba + 0.0000101 := by
    have hpos : 0 < Real.log (X (k + 1)) / Real.log (X k) :=
      div_pos (Real.log_pos (by exact_mod_cast (by have := hX_mono k (k + 1) (by omega); omega : 1 < X (k + 1)))) hlogXk_pos
    have h1 := Real.log_le_log hpos hratio_up
    have hdiv : (b_k / a_k) / 0.99999 = (b_k / a_k) * (1 + (1 / 99999 : ℝ)) := by ring
    rw [hdiv, Real.log_mul (by linarith only [hba_ge1]) (by norm_num)] at h1
    have h2 := log_one_add_le_self (by norm_num : (-1 : ℝ) < 1 / 99999)
    have h3 : Real.log (b_k / a_k) ≤ log_ba := log_upper_3 hba_ge1
    linarith only [h1, h2, h3]
  have hlog_ba_ge : 0.01005 ≤ log_ba := by
    have hyba_eq : yba = 1 / (2 * (k : ℝ) + 1) := by
      have hk0R : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      dsimp [yba, a_k, b_k]; push_cast; field_simp; ring
    have hyba_ge : 1 / 199 ≤ yba := by
      rw [hyba_eq]
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 2 * k + 1))
        (by exact_mod_cast (by omega : 2 * k + 1 ≤ 199))
    have h3_nn : 0 ≤ yba ^ 3 / (3 * (1 - yba ^ 2)) := by
      have h2k1_pos : 0 < 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : 0 < 2 * k + 1)
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hyba_lt : yba < 1 := by
        rw [hyba_eq, div_lt_one h2k1_pos]; linarith only [hk1R]
      have hyba_nn : 0 ≤ yba := by linarith only [hyba_ge]
      have hden_pos : 0 < 1 - yba ^ 2 := by nlinarith only [hyba_lt, hyba_nn]
      exact div_nonneg (pow_nonneg hyba_nn 3) (mul_nonneg (by norm_num) hden_pos.le)
    dsimp [log_ba]; linarith only [hyba_ge, h3_nn]
  have hc_err : (3 * OMALib.Mertens.mertens1Const + 1) / Real.log (X k) ≤ 0.0000032 := by
    have hc1 : 3 * OMALib.Mertens.mertens1Const + 1 ≤ 15 := by
      have hm46 := mertens1Const_add_log2_le
      have hl2nn := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith only [hm46, hl2nn]
    have h1 : (3 * OMALib.Mertens.mertens1Const + 1) / Real.log (X k) ≤ 15 / (0.99999 * (0.47 * Real.log z)) := by
      apply div_le_div₀ (by norm_num) hc1 (mul_pos (by norm_num) (mul_pos (by norm_num) hlogz_pos))
      have ha_ge : (0.47 : ℝ) ≤ a_k := by
        dsimp [a_k]
        have h47 : (47 : ℝ) / 100 ≤ (k : ℝ) / 100 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hk47) (by norm_num)
        linarith only [h47]
      have hmul : 0.99999 * (0.47 * Real.log z) ≤ 0.99999 * (a_k * Real.log z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_ge hlogz_pos.le) (by norm_num)
      linarith only [hmul, hlogXk_lo]
    have h3 : 15 / (0.99999 * (0.47 * Real.log z)) ≤ 0.0000032 := by
      have h15 : 15 ≤ 0.0000032 * (0.99999 * (0.47 * Real.log z)) := by linarith only [hlogz_ge]
      exact (div_le_iff₀ (mul_pos (by norm_num) (mul_pos (by norm_num) hlogz_pos))).mpr h15
    exact h1.trans h3
  linarith only [hinv, hlog_ratio, hc_err, hlog_ba_ge]

lemma hi_regime_bound {j : ℕ} (hj : 10000000 ≤ j) (a : ℕ → ℕ) :
    let z : ℕ := 2 ^ (2 * j)
    let y : ℕ := z ^ 3
    let X : ℕ → ℕ := fun k => 2 ^ (2 * k * j / 100)
    let Rem : ℝ := (2 ^ (596 * j / 100) : ℕ)
    ∑ k ∈ Finset.Ico 47 100, ∑ p ∈ (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime,
        ((sievedPivot y p a).card : ℝ) ≤
      (y : ℝ) * (((hiTable.map Prod.snd).sum : ℝ) / 100000 / Real.log z) + 53 * (Rem + z) := by
  intro z y X Rem
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogz_pos : 0 < Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hlogz_ge : 10000000 ≤ Real.log z := by
    rw [hlogz_eq]; have : (10000000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [log_two_gt_05]
  have hX_mono : ∀ k₁ k₂, k₁ ≤ k₂ → X k₁ ≤ X k₂ := fun k₁ k₂ hk =>
    Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hk)))
  have hX100 : X 100 = z := by dsimp [X, z]; congr 1; omega
  have hX_ge_1000 : ∀ k, 10 ≤ k → 1000 ≤ X k := fun k hk => by
    have h2 : 2 * 10 * j / 100 ≥ 10 := by omega
    have h10 : 2 ^ 10 ≤ X 10 := Nat.pow_le_pow_right (by norm_num) h2
    have hle : X 10 ≤ X k := hX_mono 10 k hk
    omega
  let Q_blk : ℕ → Finset ℕ := fun k => (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime
  have hblk_bound : ∀ row ∈ hiTable,
      ∑ p ∈ Q_blk row.1, ((sievedPivot y p a).card : ℝ) ≤
        (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z) := by
    intro row hrow
    have hrow_chk : checkHiRow row = true := List.all_eq_true.mp hiTable_check _ hrow
    have hk_mem : row.1 ∈ List.range' 47 53 := by
      rw [← hiTable_keys, List.mem_map]; exact ⟨row, hrow, rfl⟩
    rcases List.mem_range'.mp hk_mem with ⟨i_k, hi_k, hrow1⟩
    have hk47 : 47 ≤ row.1 := by omega
    have hk99 : row.1 ≤ 99 := by omega
    let k := row.1
    let mk := row.2
    let zS_cap : ℕ := 2 ^ ((298 - (k + 1)) * j / 100)
    let zS_p : ℕ → ℕ := fun p => min (p ^ 2) zS_cap
    let Z_k : ℕ := min ((X k) ^ 2) zS_cap
    have hzS_cap_ge : 2 ≤ zS_cap := by
      have hc1 : 1 ≤ 298 - (k + 1) := by omega
      have hc2 : 100 ≤ (298 - (k + 1)) * j := by nlinarith
      have : 1 ≤ (298 - (k + 1)) * j / 100 := (Nat.le_div_iff_mul_le (by omega : 0 < 100)).mpr (by omega)
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
    have hXk_ge : 1000 ≤ X k := hX_ge_1000 k (by omega)
    have hZ_k_ge : 2 ≤ Z_k := le_min (by nlinarith) hzS_cap_ge
    have hsp := Finset.sum_le_sum fun p (hp : p ∈ Q_blk k) =>
      selberg_Sp_le (y := y) (zS := zS_p p) (Finset.mem_filter.mp hp).2
        (le_min (by have := (Finset.mem_filter.mp hp).2.two_le; nlinarith) hzS_cap_ge) a
    have hrw : ∀ p ∈ Q_blk k,
        ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p)) + 1 + (zS_p p : ℝ) ^ 2 =
        ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p)) + (1 + (zS_p p : ℝ) ^ 2) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib] at hsp
    have hrem_k : ∑ p ∈ Q_blk k, (1 + (zS_p p : ℝ) ^ 2) ≤ Rem + z := by
      have h1 : ∑ p ∈ Q_blk k, (1 : ℝ) ≤ z := by
        have hsub : Q_blk k ⊆ Finset.Ioc (X k) (X (k + 1)) := Finset.filter_subset _ _
        have hc : (Q_blk k).card ≤ X (k + 1) := (Finset.card_le_card hsub).trans (by simp)
        have hxle : X (k + 1) ≤ z := (hX_mono (k + 1) 100 (by omega)).trans hX100.le
        simpa using (by exact_mod_cast (hc.trans hxle) : ((Q_blk k).card : ℝ) ≤ z)
      have h2 : ∑ p ∈ Q_blk k, (zS_p p : ℝ) ^ 2 ≤ Rem := by
        have hsub : Q_blk k ⊆ Finset.Ioc 0 (X (k + 1)) := fun p hp =>
          Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega,
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
        have hc : (Q_blk k).card ≤ X (k + 1) := (Finset.card_le_card hsub).trans (by simp)
        have hterm_le : ∀ p ∈ Q_blk k, (zS_p p : ℝ) ^ 2 ≤ (zS_cap : ℝ) ^ 2 := fun p _ =>
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast min_le_right _ _) 2
        have hmul_nat : X (k + 1) * zS_cap ^ 2 ≤ 2 ^ (596 * j / 100) := by
          dsimp [X, zS_cap]
          rw [← pow_mul, ← pow_add]
          apply Nat.pow_le_pow_right (by norm_num)
          have hdiv1 : 2 * (k + 1) * j / 100 * 100 ≤ 2 * (k + 1) * j := Nat.div_mul_le_self _ _
          have hdiv2 : ((298 - (k + 1)) * j / 100) * 100 ≤ (298 - (k + 1)) * j := Nat.div_mul_le_self _ _
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 100)]
          nlinarith [show 2 * (k + 1) * j + 2 * ((298 - (k + 1)) * j) = 596 * j by
            have : k + 1 ≤ 298 := by omega
            zify [this]; ring]
        calc ∑ p ∈ Q_blk k, (zS_p p : ℝ) ^ 2
            ≤ ∑ _p ∈ Q_blk k, (zS_cap : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
          _ = ((Q_blk k).card : ℝ) * (zS_cap : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (X (k + 1) : ℝ) * (zS_cap : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ ≤ Rem := by dsimp [Rem]; exact_mod_cast hmul_nat
      rw [Finset.sum_add_distrib]; linarith
    have hspec := hiRow_spec hk47 hk99 hrow_chk
    let a_k : ℝ := (k : ℝ) / 100
    let b_k : ℝ := ((k + 1 : ℕ) : ℝ) / 100
    let cSn : ℕ := min (4 * k) (297 - k)
    let cS_k : ℝ := (cSn : ℝ) / 200
    let yba : ℝ := (b_k / a_k - 1) / (b_k / a_k + 1)
    let log_ba : ℝ := 2 * (yba + yba ^ 3 / (3 * (1 - yba ^ 2)))
    let g_k : ℝ := if cS_k ≤ a_k then cS_k
      else
        let yca : ℝ := (cS_k / a_k - 1) / (cS_k / a_k + 1)
        cS_k - (cS_k * (2 * (yca + yca ^ 3 / (3 * (1 - yca ^ 2)))) - (cS_k - a_k))
    have hg_pos : 0 < g_k := hspec.1
    have hG_ge_k : ∀ p ∈ Q_blk k,
        0.998 * g_k * Real.log z ≤
          OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p)) :=
      hi_block_G_ge hj hk47 hk99
    have hsum_inv_k : ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ ≤ 1.002 * log_ba :=
      hi_block_sum_inv hj hk47 hk99
    have hden_pos : 0 < 0.998 * g_k * Real.log z := mul_pos (mul_pos (by norm_num) hg_pos) hlogz_pos
    have hterm_k : ∀ p ∈ Q_blk k,
        ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p)) ≤
          ((y : ℝ) / (0.998 * g_k * Real.log z)) * (p : ℝ)⁻¹ := by
      intro p hp
      have h1 := div_le_div_of_nonneg_left (div_nonneg (Nat.cast_nonneg y) (Nat.cast_nonneg p))
        hden_pos (hG_ge_k p hp)
      have hrw1 : ((y : ℝ) / p) / (0.998 * g_k * Real.log z) =
          ((y : ℝ) / (0.998 * g_k * Real.log z)) * (p : ℝ)⁻¹ := by ring
      linarith only [h1, hrw1]
    have hsum_k :
        ∑ p ∈ Q_blk k, ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
            (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p)) ≤
          ((y : ℝ) / (0.998 * g_k * Real.log z)) * (1.002 * log_ba) := by
      calc ∑ p ∈ Q_blk k, ((y : ℝ) / p) / OMALib.Sieve.selbergG (fun q : ℕ => (q : ℝ)⁻¹)
              (OMALib.Sieve.levelFamily (p - 1).primesLE (zS_p p))
          ≤ ∑ p ∈ Q_blk k, ((y : ℝ) / (0.998 * g_k * Real.log z)) * (p : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm_k
        _ = ((y : ℝ) / (0.998 * g_k * Real.log z)) * ∑ p ∈ Q_blk k, (p : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
        _ ≤ ((y : ℝ) / (0.998 * g_k * Real.log z)) * (1.002 * log_ba) :=
            mul_le_mul_of_nonneg_left hsum_inv_k (div_nonneg (Nat.cast_nonneg y) hden_pos.le)
    have h2 : ((y : ℝ) / (0.998 * g_k * Real.log z)) * (1.002 * log_ba) =
        (y : ℝ) * (((1.002 * log_ba) / (0.998 * g_k)) / Real.log z) := by ring
    rw [h2] at hsum_k
    have h3 : (y : ℝ) * (((1.002 * log_ba) / (0.998 * g_k)) / Real.log z) ≤
        (y : ℝ) * ((mk : ℝ) / 100000 / Real.log z) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hspec.2 hlogz_pos.le) (Nat.cast_nonneg y)
    linarith [hsp, hrem_k, hsum_k, h3]
  have hsum_hi_eq :
      ∑ k ∈ Finset.Ico 47 100, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ) =
        (hiTable.map (fun row => ∑ p ∈ Q_blk row.1, ((sievedPivot y p a).card : ℝ))).sum := by
    have h1 : ∑ k ∈ Finset.Ico 47 100, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ) =
        ((List.range' 47 53).map (fun k => ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ))).sum := by
      have hnodup : (List.range' 47 53).Nodup := List.nodup_range'
      have heq : (List.range' 47 53).toFinset = Finset.Ico 47 100 := by
        ext k; simp only [List.mem_toFinset, List.mem_range', Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, he⟩ => by omega, fun hk => ⟨k - 47, by omega, by omega⟩⟩
      rw [← heq, List.sum_toFinset _ hnodup]
    rw [h1, ← hiTable_keys, List.map_map]; rfl
  have hsum_rows :
      (hiTable.map (fun row => ∑ p ∈ Q_blk row.1, ((sievedPivot y p a).card : ℝ))).sum ≤
        (hiTable.map (fun row => (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z))).sum :=
    list_sum_map_le hiTable _ _ hblk_bound
  have hsum_rhs_eq :
      (hiTable.map (fun row => (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z))).sum =
      (y : ℝ) * (((hiTable.map Prod.snd).sum : ℝ) / 100000 / Real.log z) + 53 * (Rem + z) := by
    have hlen : hiTable.length = 53 := by
      have := congrArg List.length hiTable_keys; simpa using this
    have hsplit : ∀ l : List (ℕ × ℕ),
        (l.map (fun row => (y : ℝ) * ((row.2 : ℝ) / 100000 / Real.log z) + (Rem + z))).sum =
        (y : ℝ) * (((l.map Prod.snd).sum : ℝ) / 100000 / Real.log z) + (l.length : ℝ) * (Rem + z) := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [iht]; ring
    rw [hsplit hiTable, hlen]; norm_num
  linarith [hsum_hi_eq, hsum_rows, hsum_rhs_eq]

/-! ### Main lower bound for `S(z^3, z)` and `OMA.solution` -/

lemma exp_40000_le_two_pow {k : ℕ} (hk : 80000 ≤ k) : Real.exp 40000 ≤ ((2 ^ k : ℕ) : ℝ) := by
  have hexp : Real.exp (40000 : ℝ) ≤ (2 : ℝ) ^ (2 * 40000) := exp_nat_le_four_pow 40000
  have hnat : 2 ^ (2 * 40000) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hreal : ((2 ^ (2 * 40000) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_pow, Nat.cast_ofNat] at hreal
  exact hexp.trans hreal

set_option maxRecDepth 4096 in
lemma S_card_Q_all_sum {j w₀ : ℕ} (hj_big : 10000000 ≤ j) (hw₀_ge_1000 : 1000 ≤ w₀)
    (hw₀_exp_big : Real.exp 40000 ≤ (w₀ : ℝ))
    (hw₀_le_X10 : w₀ ≤ 2 ^ (2 * 10 * j / 100)) (a : ℕ → ℕ) :
    let z : ℕ := 2 ^ (2 * j)
    let y : ℕ := z ^ 3
    let X47 : ℕ := 2 ^ (2 * 47 * j / 100)
    ∑ p ∈ (Finset.Ioc w₀ z).filter Nat.Prime, ((sievedPivot y p a).card : ℝ) ≤
      (y : ℝ) * (V w₀ - V X47) + (y : ℝ) * (0.901 / Real.log z) +
        0.0001 * (y : ℝ) / Real.log z := by
  intro z y X47
  let X : ℕ → ℕ := fun k => 2 ^ (2 * k * j / 100)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz_pos : 0 < Real.log z :=
    Real.log_pos (by exact_mod_cast (by
      have : 2 ^ 1 ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega : 1 < z))
  have hX_mono : ∀ k₁ k₂, k₁ ≤ k₂ → X k₁ ≤ X k₂ := fun k₁ k₂ hk =>
    Nat.pow_le_pow_right (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right j (Nat.mul_le_mul_left 2 hk)))
  have hX100 : X 100 = z := by dsimp [X, z]; congr 1; omega
  have hX_ge_1000 : ∀ k, 10 ≤ k → 1000 ≤ X k := fun k hk => by
    have h2 : 2 * 10 * j / 100 ≥ 10 := by omega
    have h10 : 2 ^ 10 ≤ X 10 := Nat.pow_le_pow_right (by norm_num) h2
    have hle : X 10 ≤ X k := hX_mono 10 k hk
    omega
  let Q_all := (Finset.Ioc w₀ z).filter Nat.Prime
  let Q_tiny := (Finset.Ioc w₀ (X 10)).filter Nat.Prime
  let Q_blk : ℕ → Finset ℕ := fun k => (Finset.Ioc (X k) (X (k + 1))).filter Nat.Prime
  have hQ_part : Q_all = Q_tiny ∪ (Finset.Ico 10 100).biUnion Q_blk := by
    ext p
    simp only [Q_all, Q_tiny, Q_blk, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_Ioc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hpw, hpz⟩, hp⟩
      by_cases hp10 : p ≤ X 10
      · exact Or.inl ⟨⟨hpw, hp10⟩, hp⟩
      · right
        rw [← hX100] at hpz
        let S_k := (Finset.Ico 10 100).filter (fun k => p ≤ X (k + 1))
        have hSne : S_k.Nonempty := ⟨99, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpz⟩⟩
        let k := S_k.min' hSne
        have hk_mem := Finset.mem_filter.mp (S_k.min'_mem hSne)
        have hk_ico := Finset.mem_Ico.mp hk_mem.1
        refine ⟨k, hk_ico, ⟨?_, hk_mem.2⟩, hp⟩
        by_cases hk10 : k = 10
        · rw [hk10]; omega
        · by_contra hle
          push Not at hle
          have hk_pred : k - 1 ∈ S_k :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
              have : k - 1 + 1 = k := by omega
              rw [this]; exact hle⟩
          have := Finset.min'_le S_k (k - 1) hk_pred
          omega
    · rintro (⟨⟨hpw, hp10⟩, hp⟩ | ⟨k, hk, ⟨hpk, hpk1⟩, hp⟩)
      · exact ⟨⟨hpw, hp10.trans ((hX_mono 10 100 (by omega)).trans hX100.le)⟩, hp⟩
      · have h10k : X 10 ≤ X k := hX_mono 10 k hk.1
        have hk100 : X (k + 1) ≤ z := (hX_mono (k + 1) 100 hk.2).trans hX100.le
        exact ⟨⟨lt_of_le_of_lt (hw₀_le_X10.trans h10k) hpk, hpk1.trans hk100⟩, hp⟩
  have hQ_disj_tiny : Disjoint Q_tiny ((Finset.Ico 10 100).biUnion Q_blk) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Q_tiny, Q_blk, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hp1 hp2
    obtain ⟨k, hk, ⟨hpk, _⟩, _⟩ := hp2
    have := hX_mono 10 k hk.1
    omega
  have hQ_blk_disj : Set.PairwiseDisjoint (Finset.Ico 10 100 : Set ℕ) Q_blk := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Q_blk k₁) (Q_blk k₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hX_mono (k₁ + 1) k₂ (by omega); omega
    · have := hX_mono (k₂ + 1) k₁ (by omega); omega
  have hsum_Sp_split :
      ∑ p ∈ Q_all, ((sievedPivot y p a).card : ℝ) =
        (∑ p ∈ Q_tiny, ((sievedPivot y p a).card : ℝ)) +
        ∑ k ∈ Finset.Ico 10 100, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ) := by
    rw [hQ_part, Finset.sum_union hQ_disj_tiny, Finset.sum_biUnion hQ_blk_disj]
  let Rem : ℝ := (2 ^ (596 * j / 100) : ℕ)
  have htiny := tiny_regime_bound hj_big hw₀_ge_1000 hw₀_exp_big hw₀_le_X10 a
  have hmid := mid_regime_bound hj_big hw₀_exp_big hw₀_le_X10 a
  have hhi := hi_regime_bound hj_big a
  have hrem := rem_bound_le hj_big
  have hsplit_ico : ∑ k ∈ Finset.Ico 10 100, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ) =
      (∑ k ∈ Finset.Ico 10 47, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ)) +
      (∑ k ∈ Finset.Ico 47 100, ∑ p ∈ Q_blk k, ((sievedPivot y p a).card : ℝ)) := by
    have hd : Disjoint (Finset.Ico 10 47) (Finset.Ico 47 100) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    have hu : Finset.Ico 10 100 = Finset.Ico 10 47 ∪ Finset.Ico 47 100 := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    rw [hu, Finset.sum_union hd]
  have hQ_all_sum :
      ∑ p ∈ Q_all, ((sievedPivot y p a).card : ℝ) ≤
        (y : ℝ) * (V w₀ - V (X 47)) +
          (y : ℝ) * (((60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum : ℕ) : ℝ) / 100000 / Real.log z) +
          91 * (Rem + z) := by
    have hsum_cast : ((60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum : ℕ) : ℝ) =
        60 + ((midTable.map Prod.snd).sum : ℝ) + ((hiTable.map Prod.snd).sum : ℝ) := by
      push_cast; ring
    rw [hsum_cast, hsum_Sp_split, hsplit_ico]
    have hadd := add_le_add htiny (add_le_add hmid hhi)
    linarith [show (y : ℝ) * (V w₀ - V (X 10)) + (y : ℝ) * (60 / 100000 / Real.log z) + (Rem + z) +
        ((y : ℝ) * (V (X 10) - V (X 47)) + (y : ℝ) * (↑(midTable.map Prod.snd).sum / 100000 / Real.log z) + 37 * (Rem + z) +
        ((y : ℝ) * (↑(hiTable.map Prod.snd).sum / 100000 / Real.log z) + 53 * (Rem + z))) =
      (y : ℝ) * (V w₀ - V (X 47)) +
        (y : ℝ) * ((60 + ↑(midTable.map Prod.snd).sum + ↑(hiTable.map Prod.snd).sum) / 100000 / Real.log z) +
        91 * (Rem + z) by ring]
  have htab_le : (((60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum : ℕ) : ℝ) / 100000 / Real.log z) ≤
      0.901 / Real.log z := by
    have h1 : ((60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum : ℕ) : ℝ) ≤ 90100 := by
      exact_mod_cast (by have := table_sum_le; omega :
        60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum ≤ 90100)
    calc ((60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum : ℕ) : ℝ) / 100000 / Real.log z
        ≤ 90100 / 100000 / Real.log z := by gcongr
      _ = 0.901 / Real.log z := by ring
  have hRem91 : 91 * (Rem + z) ≤ 0.0001 * (y : ℝ) / Real.log z := by
    have h1 : 91 * (Rem + z) ≤ 200 * (Rem + z) := by
      have : 0 ≤ Rem + (z : ℝ) := by positivity
      linarith
    exact h1.trans hrem
  have hy_nn : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have h2 : (y : ℝ) * (((60 + (midTable.map Prod.snd).sum + (hiTable.map Prod.snd).sum : ℕ) : ℝ) / 100000 / Real.log z) ≤
      (y : ℝ) * (0.901 / Real.log z) := mul_le_mul_of_nonneg_left htab_le hy_nn
  change ∑ p ∈ Q_all, ((sievedPivot y p a).card : ℝ) ≤
      (y : ℝ) * (V w₀ - V (X 47)) + (y : ℝ) * (0.901 / Real.log z) + 0.0001 * (y : ℝ) / Real.log z
  linarith [hQ_all_sum, h2, hRem91]

lemma S_card_ge_linear_div_log :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ a : ℕ → ℕ,
      let z : ℕ := 2 ^ (2 * j)
      (0.015 : ℝ) * ((z ^ 3 : ℕ) : ℝ) / Real.log z ≤ ((sievedSet (z ^ 3) z a).card : ℝ) := by
  obtain ⟨s, hs100, hs2, hbrun⟩ := BrunLower.brun_lower_fundamental 1 zero_lt_one 100
  rw [Filter.eventually_atTop] at hbrun
  obtain ⟨Z_brun, hZ_brun⟩ := hbrun
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let J_need : ℕ := max Z_brun 1000 + 20000
  let J₀ : ℕ := max (s * J_need) 10000000
  rw [Filter.eventually_atTop]
  refine ⟨J₀, fun j hj a => ?_⟩
  let z : ℕ := 2 ^ (2 * j)
  let y : ℕ := z ^ 3
  have hj_big : 10000000 ≤ j := (le_max_right _ _).trans hj
  have hj_s : s * J_need ≤ j := (le_max_left _ _).trans hj
  have hy_eq : y = 2 ^ (6 * j) := by dsimp [y, z]; rw [← pow_mul]; ring_nf
  have hlogz_pos : 0 < Real.log z :=
    Real.log_pos (by exact_mod_cast (by
      have : 2 ^ 1 ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega : 1 < z))
  have hlogz_eq : Real.log z = (2 * (j : ℝ)) * Real.log 2 := by
    dsimp [z]; push_cast; rw [Real.log_pow]; push_cast; ring
  let X10 : ℕ := 2 ^ (2 * 10 * j / 100)
  let X47 : ℕ := 2 ^ (2 * 47 * j / 100)
  have hX10_le_z : X10 ≤ z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX47_ge_1000 : 1000 ≤ X47 := by
    have h2 : 10 ≤ 2 * 47 * j / 100 := by omega
    have h10 : 2 ^ 10 ≤ X47 := Nat.pow_le_pow_right (by norm_num) h2
    omega
  let w₀ : ℕ := 2 ^ (6 * j / s)
  have hJ_ge_20000 : 20000 ≤ J_need := by omega
  have hw₀_exp_ge : 80000 ≤ 6 * j / s := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < s)]
    have h1 : 80000 * s ≤ 6 * (s * 20000) := by omega
    have h2 : s * 20000 ≤ s * J_need := Nat.mul_le_mul_left s hJ_ge_20000
    have h3 : 6 * (s * 20000) ≤ 6 * j := Nat.mul_le_mul_left 6 (h2.trans hj_s)
    exact h1.trans h3
  have hw₀_ge_J : J_need ≤ w₀ := by
    have h1 : J_need ≤ 6 * j / s := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < s)]
      have h_mul : J_need * s ≤ 6 * (s * J_need) := by rw [mul_comm J_need s]; omega
      exact h_mul.trans (Nat.mul_le_mul_left 6 hj_s)
    exact h1.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hw₀_ge_Z : Z_brun ≤ w₀ := by dsimp [J_need] at hw₀_ge_J; omega
  have hw₀_ge_1000 : 1000 ≤ w₀ := by dsimp [J_need] at hw₀_ge_J; omega
  have hw₀_exp_big : Real.exp 40000 ≤ (w₀ : ℝ) := exp_40000_le_two_pow hw₀_exp_ge
  have hw₀_pow_le_y : w₀ ^ s ≤ y := by
    dsimp [w₀]; rw [← pow_mul, hy_eq]
    apply Nat.pow_le_pow_right (by norm_num)
    exact Nat.div_mul_le_self (6 * j) s
  have hw₀_le_X10 : w₀ ≤ X10 := by
    dsimp [w₀, X10]; apply Nat.pow_le_pow_right (by norm_num)
    have hdiv1 : 6 * j / s ≤ 6 * j / 100 := Nat.div_le_div_left hs100 (by omega)
    have hdiv2 : 6 * j / 100 ≤ 2 * 10 * j / 100 := Nat.div_le_div_right (by omega)
    omega
  have hw₀_le_z : w₀ ≤ z := hw₀_le_X10.trans hX10_le_z
  have hlogw₀_ge : ((6 * (j : ℝ) / s) - 1) * Real.log 2 ≤ Real.log w₀ := by
    dsimp [w₀]; push_cast; rw [Real.log_pow]
    have hdiv_ge : (6 * (j : ℝ)) / s - 1 ≤ ((6 * j / s : ℕ) : ℝ) := by
      have hrem : 6 * j < s * (6 * j / s) + s := by
        have := Nat.div_add_mod (6 * j) s
        have := Nat.mod_lt (6 * j) (by omega : 0 < s)
        omega
      have hremR : (6 * (j : ℝ)) < (s : ℝ) * ((6 * j / s : ℕ) : ℝ) + s := by exact_mod_cast hrem
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      rw [div_sub_one hs_pos.ne', div_le_iff₀ hs_pos]
      linarith
    exact mul_le_mul_of_nonneg_right hdiv_ge hlog2_pos.le
  have hlogw₀_ge_half : (2 / (s : ℝ)) * Real.log z ≤ Real.log w₀ := by
    have h1 : Real.log 2 ≤ (1 / (s : ℝ)) * Real.log z := by
      rw [hlogz_eq, show (1 / (s : ℝ)) * (2 * (j : ℝ) * Real.log 2) = (2 * (j : ℝ) * Real.log 2) / s by ring]
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have hs_le_j : (s : ℝ) ≤ j := by
        have : s * 1 ≤ j := le_trans (Nat.mul_le_mul_left s (by dsimp [J_need]; omega)) hj_s
        exact_mod_cast (by omega : s ≤ j)
      rw [le_div_iff₀ hs_pos]
      have hmul : (s : ℝ) * Real.log 2 ≤ (2 * (j : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) hlog2_pos.le
      linarith [hmul]
    have h2 : (3 / (s : ℝ)) * Real.log z - Real.log 2 = ((6 * (j : ℝ) / s) - 1) * Real.log 2 := by
      rw [hlogz_eq]; ring
    have hs_sub : (2 / (s : ℝ)) * Real.log z = (3 / (s : ℝ)) * Real.log z - (1 / (s : ℝ)) * Real.log z := by ring
    linarith [hlogw₀_ge, h1, h2, hs_sub]
  have hbrun_w₀ := hZ_brun w₀ hw₀_ge_Z y hw₀_pow_le_y a
  rw [← sievedSet_eq_forall_le] at hbrun_w₀
  have hprod_eq_V : ∏ p ∈ (Finset.range (w₀ + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) = V w₀ := by
    unfold V; rfl
  rw [hprod_eq_V] at hbrun_w₀
  have hbuch := buchstab_card_le (y := y) hw₀_le_z a
  have hbuchR : ((sievedSet y w₀ a).card : ℝ) ≤
      ((sievedSet y z a).card : ℝ) +
        ∑ p ∈ (Finset.Ioc w₀ z).filter Nat.Prime, ((sievedPivot y p a).card : ℝ) := by
    exact_mod_cast hbuch
  have hQ_all_sum := S_card_Q_all_sum hj_big hw₀_ge_1000 hw₀_exp_big hw₀_le_X10 a
  have hVX47_lo : 0.91702 / Real.log z ≤ V X47 := by
    have hVb := (V_bounds_ge_1000 hX47_ge_1000).1
    have hlog47_up : Real.log X47 ≤ 0.47 * Real.log z := by
      have h : Real.log X47 ≤ ((47 : ℝ) / 100) * Real.log z := (grid_log_bounds j 47).2
      linarith
    have hlog47_pos : 0 < Real.log X47 :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X47))
    have h1 : 0.431 / (0.47 * Real.log z) ≤ 0.431 / Real.log X47 :=
      div_le_div_of_nonneg_left (by norm_num) hlog47_pos hlog47_up
    have h2 : 0.91702 / Real.log z ≤ 0.431 / (0.47 * Real.log z) := by
      rw [div_le_div_iff₀ hlogz_pos (by positivity)]; linarith
    exact h2.trans (h1.trans hVb)
  have hVw0_err : (1 / (s : ℝ) ^ 3) * V w₀ ≤ 0.0001 / Real.log z := by
    have hVb := (V_bounds_ge_1000 hw₀_ge_1000).2
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have h1 : V w₀ ≤ 0.671 / ((2 / (s : ℝ)) * Real.log z) :=
      hVb.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogw₀_ge_half)
    have h2 : (1 / (s : ℝ) ^ 3) * (0.671 / ((2 / (s : ℝ)) * Real.log z)) =
        (0.671 / (2 * (s : ℝ) ^ 2)) / Real.log z := by
      have : (s : ℝ) ≠ 0 := hs_pos.ne'
      have : Real.log z ≠ 0 := hlogz_pos.ne'
      field_simp
    have hs100R : (100 : ℝ) ≤ s := by exact_mod_cast hs100
    have h3 : 0.671 / (2 * (s : ℝ) ^ 2) ≤ 0.0001 := by
      have hs2_ge : (10000 : ℝ) ≤ (s : ℝ) ^ 2 := by
        calc (10000 : ℝ) = (100 : ℝ) ^ 2 := by norm_num
          _ ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hs100R 2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (s : ℝ) ^ 3)).trans h2.le
    exact h4.trans (div_le_div_of_nonneg_right h3 hlogz_pos.le)
  have hy_nn : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hbrun_split : (y : ℝ) * V w₀ - (y : ℝ) * (0.0001 / Real.log z) ≤ ((sievedSet y w₀ a).card : ℝ) := by
    have hmul : (y : ℝ) * ((1 / (s : ℝ) ^ 3) * V w₀) ≤ (y : ℝ) * (0.0001 / Real.log z) :=
      mul_le_mul_of_nonneg_left hVw0_err hy_nn
    linarith [hbrun_w₀, show (1 - 1 / (s : ℝ) ^ 3) * (y : ℝ) * V w₀ =
      (y : ℝ) * V w₀ - (y : ℝ) * ((1 / (s : ℝ) ^ 3) * V w₀) by ring]
  have hQ_all_clean : ∑ p ∈ (Finset.Ioc w₀ z).filter Nat.Prime, ((sievedPivot y p a).card : ℝ) ≤
      (y : ℝ) * V w₀ - (y : ℝ) * (0.91702 / Real.log z) + (y : ℝ) * (0.901 / Real.log z) +
        0.0001 * (y : ℝ) / Real.log z := by
    have h1 : (y : ℝ) * (V w₀ - V X47) ≤ (y : ℝ) * V w₀ - (y : ℝ) * (0.91702 / Real.log z) := by
      rw [mul_sub]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left hVX47_lo hy_nn) _
    linarith [hQ_all_sum, h1]
  have hfinal_R : (0.015 : ℝ) * (y : ℝ) / Real.log z ≤ ((sievedSet y z a).card : ℝ) := by
    have h1 : (y : ℝ) * (0.91702 / Real.log z - 0.901 / Real.log z - 0.0001 / Real.log z) -
        0.0001 * (y : ℝ) / Real.log z ≤ ((sievedSet y z a).card : ℝ) := by
      linarith [hbrun_split, hbuchR, hQ_all_clean]
    have h2 : (0.015 : ℝ) * (y : ℝ) / Real.log z ≤
        (y : ℝ) * (0.91702 / Real.log z - 0.901 / Real.log z - 0.0001 / Real.log z) -
          0.0001 * (y : ℝ) / Real.log z := by
      have hsub : (y : ℝ) * (0.91702 / Real.log z - 0.901 / Real.log z - 0.0001 / Real.log z) -
          0.0001 * (y : ℝ) / Real.log z = (0.01582 : ℝ) * (y : ℝ) / Real.log z := by ring
      rw [hsub]
      gcongr; norm_num
    exact h2.trans h1
  exact hfinal_R

theorem H1_from_S_card :
    ∀ η : ℝ, 0 < η → ∃ J : ℕ, ∀ j ≥ J, ∀ a : ℕ → ℕ,
      let z : ℕ := 2 ^ (2 * j)
      let S := (Finset.Icc 1 (z ^ 3)).filter fun m => ∀ p ∈ z.primesLE, ¬ m ≡ a p [MOD p]
      ((2 ^ j : ℕ) : ℝ) * ((2 * z ^ 2 : ℕ) : ℝ) < η * (S.card : ℝ) := by
  intro η hη
  have hS := S_card_ge_linear_div_log
  rw [Filter.eventually_atTop] at hS
  obtain ⟨J₁, hJ₁⟩ := hS
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (1000 / η)
  refine ⟨max J₁ (max K 100), fun j hj a => ?_⟩
  let z : ℕ := 2 ^ (2 * j)
  have hj₁ : J₁ ≤ j := (le_max_left _ _).trans hj
  have hjK : K ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have hj100 : 100 ≤ j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hcard := hJ₁ j hj₁ a
  dsimp only at hcard
  have hlogz_pos : 0 < Real.log z := by
    have hz1 : 1 < z := by
      dsimp [z]
      have h2le : 2 ^ 1 ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Real.log_pos (by exact_mod_cast hz1)
  have hlogz_le : Real.log z ≤ 2 * (j : ℝ) := by
    dsimp [z]
    push_cast
    rw [Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := by linarith [log_two_lt_07]
    push_cast
    nlinarith
  have hj_pow : 4 * (j : ℝ) ^ 2 < ((2 ^ j : ℕ) : ℝ) := by
    have h4 : 25 ≤ j / 4 := by omega
    have hlt1 : j / 4 < 2 ^ (j / 4) := Nat.lt_two_pow_self
    have hpow : (2 ^ (j / 4)) ^ 4 ≤ 2 ^ j := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    let q : ℝ := ((j / 4 : ℕ) : ℝ)
    have hq_ge : (25 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast h4
    have hjR : (j : ℝ) ≤ 4 * q + 3 := by
      dsimp [q]; exact_mod_cast (by omega : j ≤ 4 * (j / 4) + 3)
    have h1R : q + 1 ≤ ((2 ^ (j / 4) : ℕ) : ℝ) := by
      dsimp [q]; exact_mod_cast hlt1
    have h2R : ((2 ^ (j / 4) : ℕ) : ℝ) ^ 4 ≤ ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast hpow
    have h1_pow : (q + 1) ^ 4 ≤ ((2 ^ j : ℕ) : ℝ) :=
      (pow_le_pow_left₀ (by positivity) h1R 4).trans h2R
    have hq2 : 625 ≤ q ^ 2 := by nlinarith
    have hq4 : 625 * q ^ 2 ≤ q ^ 4 := by
      calc 625 * q ^ 2 ≤ q ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
        _ = q ^ 4 := by ring
    have hq4_le : q ^ 4 ≤ (q + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h4j2 : 4 * (j : ℝ) ^ 2 ≤ 4 * (4 * q + 3) ^ 2 := by
      have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hquad : 4 * (4 * q + 3) ^ 2 < 625 * q ^ 2 := by nlinarith
    linarith
  have hK_lt : 1000 / η < (j : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hjK)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have h4j_lt : 4 * (j : ℝ) < η * (0.015 * ((2 ^ j : ℕ) : ℝ)) := by
    have h1000 : 1000 < (j : ℝ) * η := (div_lt_iff₀ hη).mp hK_lt
    have h1000' : 1000 < η * (j : ℝ) := by linarith
    have hprod := mul_lt_mul'' h1000' hj_pow (by norm_num) (by positivity)
    have h4000 : (4000 * (j : ℝ)) * (j : ℝ) < (η * ((2 ^ j : ℕ) : ℝ)) * (j : ℝ) := by linarith [hprod]
    have h4000' : 4000 * (j : ℝ) < η * ((2 ^ j : ℕ) : ℝ) := lt_of_mul_lt_mul_right h4000 hj_pos.le
    linarith
  have hdiv_lt : 2 * Real.log z < η * (0.015 * ((2 ^ j : ℕ) : ℝ)) := by linarith [hlogz_le, h4j_lt]
  have hz_eq : ((2 ^ j : ℕ) : ℝ) ^ 2 = (z : ℝ) := by
    dsimp [z]
    push_cast
    rw [← pow_mul, mul_comm j 2]
  have hrhs_lt : ((2 ^ j : ℕ) : ℝ) * ((2 * z ^ 2 : ℕ) : ℝ) <
      η * ((0.015 : ℝ) * ((z ^ 3 : ℕ) : ℝ) / Real.log z) := by
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hz2_pos : (0 : ℝ) < ((z ^ 2 : ℕ) : ℝ) := by positivity
    have hfactor := mul_lt_mul_of_pos_right hdiv_lt (mul_pos h2j_pos hz2_pos)
    have hlhs_gt : ((2 ^ j : ℕ) : ℝ) * ((2 * z ^ 2 : ℕ) : ℝ) * Real.log z =
        2 * Real.log z * (((2 ^ j : ℕ) : ℝ) * ((z ^ 2 : ℕ) : ℝ)) := by
      push_cast; ring
    have hrhs_gt : η * ((0.015 : ℝ) * ((z ^ 3 : ℕ) : ℝ) / Real.log z) * Real.log z =
        η * (0.015 * ((2 ^ j : ℕ) : ℝ)) * (((2 ^ j : ℕ) : ℝ) * ((z ^ 2 : ℕ) : ℝ)) := by
      have hnz : Real.log z ≠ 0 := hlogz_pos.ne'
      have hz2_eq : ((z ^ 3 : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) ^ 2 * ((z ^ 2 : ℕ) : ℝ) := by
        rw [show z ^ 3 = z * z ^ 2 by ring, Nat.cast_mul, ← hz_eq]
      rw [hz2_eq]
      field_simp
    refine lt_of_mul_lt_mul_right ?_ hlogz_pos.le
    rw [hlhs_gt, hrhs_gt]
    exact hfactor
  change ((2 ^ j : ℕ) : ℝ) * ((2 * z ^ 2 : ℕ) : ℝ) < η * ((sievedSet (z ^ 3) z a).card : ℝ)
  exact hrhs_lt.trans_le (mul_le_mul_of_nonneg_left hcard hη.le)

end Erdos687LowerSieve

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H1_R1_H1_R1_H2_R1.H1 :=
  Erdos687LowerSieve.H1_from_S_card
