import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Elementary Chebyshev and 3/2-geometric level sieve proof of the low-and-huge-prime
runs in the exponent 63/25 to 21/8 range. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

open Finset Filter
open scoped Topology BigOperators

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg (fun b _ => hf b)
    linarith [ih]

private lemma prime_block_card (b : ℕ) :
    ((Nat.primesLE (2 ^ (b + 1))).filter (fun p => 2 ^ b ≤ p)).card * b ≤ 4 * 2 ^ b := by
  let B := (Nat.primesLE (2 ^ (b + 1))).filter (fun p => 2 ^ b ≤ p)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (B.card * b) = ∏ _p ∈ B, 2 ^ b := by rw [prod_const, ← pow_mul, mul_comm]
    _ ≤ ∏ p ∈ B, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ ∏ p ∈ Nat.primesLE (2 ^ (b + 1)), p :=
      prod_le_prod_of_subset_of_one_le' (filter_subset ..)
        (fun _ hp _ => (Nat.mem_primesLE.mp hp).2.one_le)
    _ = primorial (2 ^ (b + 1)) := rfl
    _ ≤ 4 ^ (2 ^ (b + 1)) := primorial_le_four_pow _
    _ = 2 ^ (4 * 2 ^ b) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ 2 b]
      congr 1; ring

private lemma sum_two_pow_range (n : ℕ) :
    ∑ b ∈ range n, (2 : ℝ) ^ b = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private lemma sum_half_pow_range_le_two (n : ℕ) :
    ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have hval : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [hval]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
  linarith

private lemma sq_lt_two_pow : ∀ k : ℕ, 5 ≤ k → k * k < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k * k := by nlinarith
    have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma prime_count_two_pow_le (M : ℕ) (hM : 10 ≤ M) :
    (((Icc 1 (2 ^ M)).filter Nat.Prime).card : ℝ) ≤ 13 * (2 : ℝ) ^ M / (M : ℝ) := by
  classical
  set Pset := (Icc 1 (2 ^ M)).filter Nat.Prime
  set h := M / 2
  set Low := Pset.filter (fun p => p < 2 ^ h)
  set High := Pset.filter (fun p => ¬ p < 2 ^ h)
  have hsum_card : Pset.card = Low.card + High.card := by
    have := card_filter_add_card_filter_not (s := Pset) (p := fun p => p < 2 ^ h)
    simpa only [Low, High] using this.symm
  have hLow_card : Low.card ≤ 2 ^ h := by
    have hsub : Low ⊆ range (2 ^ h) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hHigh_sub : High ⊆ (Ico h M).biUnion (fun b =>
      (Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpP, hpge⟩
    push Not at hpge
    rcases mem_filter.mp hpP with ⟨hpIcc, hp_pr⟩
    have hp_le : p ≤ 2 ^ M := (mem_Icc.mp hpIcc).2
    have hp_ne : p ≠ 2 ^ M := by
      intro heq
      have h2dvd : 2 ∣ p := by
        rw [heq]
        exact dvd_pow_self 2 (by omega)
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h2dvd).symm
      have hpow4 : 4 ≤ 2 ^ M := le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hp_lt : p < 2 ^ M := lt_of_le_of_ne hp_le hp_ne
    set b := Nat.log 2 p
    have hb_ge : h ≤ b := by
      have h1 := Nat.log_mono_right (b := 2) hpge
      rwa [Nat.log_pow (by decide : 1 < 2)] at h1
    have hb_lt : b < M := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hp_pr.ne_zero).mpr hp_lt
    have hp_lo : 2 ^ b ≤ p := Nat.pow_log_le_self 2 hp_pr.ne_zero
    have hp_hi : p ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    exact mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb_ge, hb_lt⟩,
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_hi, hp_pr⟩, hp_lo⟩⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hHigh_bound : (High.card : ℝ) ≤ 12 * (2 : ℝ) ^ M / (M : ℝ) := by
    have h1 : High.card ≤ ∑ b ∈ Ico h M,
        ((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card :=
      (card_le_card hHigh_sub).trans card_biUnion_le
    have h2 : (High.card : ℝ) ≤ ∑ b ∈ Ico h M, 12 * (2 : ℝ) ^ b / (M : ℝ) := by
      calc (High.card : ℝ)
          ≤ ∑ b ∈ Ico h M,
              (((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ b ∈ Ico h M, 12 * (2 : ℝ) ^ b / (M : ℝ) := by
            apply sum_le_sum
            intro b hb
            have hbh : h ≤ b := (mem_Ico.mp hb).1
            have hM3b : M ≤ 3 * b := by omega
            have hnat : ((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card * M ≤
                12 * 2 ^ b := by
              calc ((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card * M
                  ≤ ((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card * (3 * b) :=
                    Nat.mul_le_mul_left _ hM3b
                _ = 3 * (((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card * b) := by
                    ring
                _ ≤ 3 * (4 * 2 ^ b) := Nat.mul_le_mul_left 3 (prime_block_card b)
                _ = 12 * 2 ^ b := by ring
            have hreal : (((Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)).card : ℝ) *
                (M : ℝ) ≤ 12 * (2 : ℝ) ^ b := by exact_mod_cast hnat
            exact (le_div_iff₀ hM_pos).mpr hreal
    have hsub_ico : Ico h M ⊆ range M := fun b hb => mem_range.mpr (mem_Ico.mp hb).2
    have hsum_pow : ∑ b ∈ Ico h M, (2 : ℝ) ^ b ≤ (2 : ℝ) ^ M := by
      calc ∑ b ∈ Ico h M, (2 : ℝ) ^ b
          ≤ ∑ b ∈ range M, (2 : ℝ) ^ b :=
            sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ => by positivity)
        _ = (2 : ℝ) ^ M - 1 := sum_two_pow_range M
        _ ≤ (2 : ℝ) ^ M := by linarith
    calc (High.card : ℝ)
        ≤ ∑ b ∈ Ico h M, 12 * (2 : ℝ) ^ b / (M : ℝ) := h2
      _ = (12 / (M : ℝ)) * ∑ b ∈ Ico h M, (2 : ℝ) ^ b := by
          rw [mul_sum]; apply sum_congr rfl; intro b _; ring
      _ ≤ (12 / (M : ℝ)) * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
      _ = 12 * (2 : ℝ) ^ M / (M : ℝ) := by ring
  have hLow_bound : (Low.card : ℝ) ≤ (2 : ℝ) ^ M / (M : ℝ) := by
    have hdiff_ge : 5 ≤ M - h := by omega
    have hM2 : M ≤ 2 * (M - h) := by omega
    have hM_le_sq : M ≤ (M - h) * (M - h) := by nlinarith
    have hM_lt_pow : M < 2 ^ (M - h) := lt_of_le_of_lt hM_le_sq (sq_lt_two_pow (M - h) hdiff_ge)
    have hnat : Low.card * M ≤ 2 ^ M := by
      calc Low.card * M ≤ 2 ^ h * 2 ^ (M - h) := Nat.mul_le_mul hLow_card hM_lt_pow.le
        _ = 2 ^ (h + (M - h)) := (pow_add 2 h (M - h)).symm
        _ = 2 ^ M := by rw [Nat.add_sub_of_le (by omega)]
    have hreal : (Low.card : ℝ) * (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hnat
    exact (le_div_iff₀ hM_pos).mpr hreal
  have hcast : (Pset.card : ℝ) = (Low.card : ℝ) + (High.card : ℝ) := by exact_mod_cast hsum_card
  have hadd : (2 : ℝ) ^ M / (M : ℝ) + 12 * (2 : ℝ) ^ M / (M : ℝ) = 13 * (2 : ℝ) ^ M / (M : ℝ) := by
    ring
  linarith

private lemma sum_prime_inv_sq_Ioc_two_pow_le (M B : ℕ) (hM : 1 ≤ M) :
    ∑ p ∈ (Ioc (2 ^ M) B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      8 / ((M : ℝ) * (2 : ℝ) ^ M) := by
  classical
  set Q := (Ioc (2 ^ M) B).filter Nat.Prime
  set K := max M (Nat.log 2 B + 1)
  have hQ_sub : Q ⊆ (Ico M K).biUnion (fun b =>
      (Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpIoc, hp_pr⟩
    rcases mem_Ioc.mp hpIoc with ⟨hp_gt, hp_le⟩
    set b := Nat.log 2 p
    have hb_ge : M ≤ b := by
      have h1 := Nat.log_mono_right (b := 2) hp_gt.le
      rwa [Nat.log_pow (by decide : 1 < 2)] at h1
    have hb_le : b ≤ Nat.log 2 B := Nat.log_mono_right hp_le
    have hb_lt : b < K := lt_of_le_of_lt hb_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have hp_lo : 2 ^ b ≤ p := Nat.pow_log_le_self 2 hp_pr.ne_zero
    have hp_hi : p ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    exact mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb_ge, hb_lt⟩,
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_hi, hp_pr⟩, hp_lo⟩⟩
  have hblock : ∀ b ∈ Ico M K,
      ∑ p ∈ (Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q), (1 : ℝ) / (p : ℝ) ^ 2 ≤
        4 / ((M : ℝ) * (2 : ℝ) ^ b) := by
    intro b hb
    have hMb : M ≤ b := (mem_Ico.mp hb).1
    set Bb := (Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)
    have h1 : ∑ p ∈ Bb, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (Bb.card : ℝ) / ((2 : ℝ) ^ b) ^ 2 := by
      calc ∑ p ∈ Bb, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ _p ∈ Bb, (1 : ℝ) / ((2 : ℝ) ^ b) ^ 2 := by
            apply sum_le_sum
            intro p hp
            have hle : (2 : ℝ) ^ b ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
            have hsq : ((2 : ℝ) ^ b) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
            exact one_div_le_one_div_of_le (by positivity) hsq
        _ = (Bb.card : ℝ) / ((2 : ℝ) ^ b) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]; ring
    have hcard_nat : Bb.card * M ≤ 4 * 2 ^ b :=
      (Nat.mul_le_mul_left _ hMb).trans (prime_block_card b)
    have hcard_real : (Bb.card : ℝ) * (M : ℝ) ≤ 4 * (2 : ℝ) ^ b := by exact_mod_cast hcard_nat
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have h2bpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have h2 : (Bb.card : ℝ) / ((2 : ℝ) ^ b) ^ 2 ≤ 4 / ((M : ℝ) * (2 : ℝ) ^ b) := by
      rw [div_le_div_iff₀ (pow_pos h2bpos 2) (mul_pos hMpos h2bpos)]
      nlinarith
    exact h1.trans h2
  have hsum1 : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      ∑ b ∈ Ico M K, 4 / ((M : ℝ) * (2 : ℝ) ^ b) := by
    calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ (Ico M K).biUnion (fun b =>
            (Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q)), (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hQ_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ b ∈ Ico M K, ∑ p ∈ (Nat.primesLE (2 ^ (b + 1))).filter (fun q => 2 ^ b ≤ q),
            (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ b ∈ Ico M K, 4 / ((M : ℝ) * (2 : ℝ) ^ b) := sum_le_sum hblock
  have hD : M ≤ K := le_max_left _ _
  set D := K - M
  have hIco_eq : Ico M K = (range D).image (fun i => M + i) := by
    ext b
    simp only [mem_Ico, mem_image, mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨b - M, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have hsum2 : ∑ b ∈ Ico M K, 4 / ((M : ℝ) * (2 : ℝ) ^ b) ≤ 8 / ((M : ℝ) * (2 : ℝ) ^ M) := by
    rw [hIco_eq, sum_image (fun a _ b _ hab => by omega)]
    have hfactor : ∑ i ∈ range D, 4 / ((M : ℝ) * (2 : ℝ) ^ (M + i)) =
        (4 / ((M : ℝ) * (2 : ℝ) ^ M)) * ∑ i ∈ range D, (1 / 2 : ℝ) ^ i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add, one_div_pow]
      ring
    rw [hfactor]
    have hgeom := sum_half_pow_range_le_two D
    have hpos : (0 : ℝ) ≤ 4 / ((M : ℝ) * (2 : ℝ) ^ M) := by positivity
    calc (4 / ((M : ℝ) * (2 : ℝ) ^ M)) * ∑ i ∈ range D, (1 / 2 : ℝ) ^ i
        ≤ (4 / ((M : ℝ) * (2 : ℝ) ^ M)) * 2 := mul_le_mul_of_nonneg_left hgeom hpos
      _ = 8 / ((M : ℝ) * (2 : ℝ) ^ M) := by ring
  exact hsum1.trans hsum2

private lemma sum_inv_sq_Ioc_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ d ∈ Ioc A B, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (A : ℝ) := by
  by_cases hAB : B ≤ A
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  · push Not at hAB
    have hstep : ∀ d ∈ Ioc A B,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      have hdA : A < d := (mem_Ioc.mp hd).1
      have hd2 : 2 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := by positivity
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < d - 1)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      rw [hcast] at hd1_pos ⊢
      rw [div_sub_div _ _ (ne_of_gt hd1_pos) (ne_of_gt hd_pos)]
      rw [div_le_div_iff₀ (pow_pos hd_pos 2) (mul_pos hd1_pos hd_pos)]
      nlinarith
    have hle := sum_le_sum hstep
    have htele : ∀ n : ℕ, A ≤ n →
        ∑ d ∈ Ioc A n, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) = 1 / (A : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIoc : Ioc A (k + 1) = insert (k + 1) (Ioc A k) := by
          ext x
          simp only [mem_Ioc, mem_insert]
          omega
        rw [hIoc, sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have h1 := hle.trans_eq (htele B hAB.le)
    have hBpos : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith

private lemma sum_inv_sq_Icc_two_le (y : ℕ) :
    ∑ d ∈ Icc 2 y, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 25 / 36 := by
  by_cases hy2 : y < 2
  · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
  · by_cases hy3 : y = 2
    · subst hy3; norm_num
    · by_cases hy4 : y = 3
      · subst hy4
        have : Icc 2 3 = {2, 3} := by decide
        rw [this]; norm_num
      · have hsplit : Icc 2 y = insert 2 (insert 3 (Ioc 3 y)) := by
          ext d; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
        rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
        have htail := sum_inv_sq_Ioc_le 3 y (by omega)
        norm_num at htail ⊢
        linarith

private lemma card_filter_dvd_Icc_le (v m q : ℕ) (_hq : 0 < q) :
    ((Icc 1 m).filter (fun j => q ∣ v + j)).card ≤ m / q + 1 := by
  set T := (Icc 1 m).filter (fun j => q ∣ v + j)
  rcases T.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty]; exact Nat.zero_le _
  · set j0 := T.min' hne
    have hj0_mem : j0 ∈ T := min'_mem T hne
    have hj0_le : ∀ j ∈ T, j0 ≤ j := fun j hj => min'_le T j hj
    have hj0_dvd : q ∣ v + j0 := (mem_filter.mp hj0_mem).2
    have hcard : T.card ≤ (range (m / q + 1)).card := by
      apply card_le_card_of_injOn (fun j => (j - j0) / q)
      · intro j hj
        have hj_m : j ≤ m := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hj_sub : j - j0 ≤ m := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj_sub))
      · intro j1 hj1 j2 hj2 heq
        have h1 : j0 ≤ j1 := hj0_le j1 hj1
        have h2 : j0 ≤ j2 := hj0_le j2 hj2
        have hd1 : q ∣ j1 - j0 := by
          have := Nat.dvd_sub (mem_filter.mp hj1).2 hj0_dvd
          rwa [show v + j1 - (v + j0) = j1 - j0 by omega] at this
        have hd2 : q ∣ j2 - j0 := by
          have := Nat.dvd_sub (mem_filter.mp hj2).2 hj0_dvd
          rwa [show v + j2 - (v + j0) = j2 - j0 by omega] at this
        have hs1 : q * ((j1 - j0) / q) = j1 - j0 := Nat.mul_div_cancel' hd1
        have hs2 : q * ((j2 - j0) / q) = j2 - j0 := Nat.mul_div_cancel' hd2
        dsimp only at heq
        rw [heq] at hs1
        omega
    simpa only [card_range] using hcard

private lemma card_filter_dvd_range_le (N j q : ℕ) (hj : 1 ≤ j) (_hq : 0 < q) :
    ((range N).filter (fun v => q ∣ v + j)).card ≤ (N + j) / q := by
  set T := (range N).filter (fun v => q ∣ v + j)
  have hpos_of_dvd : ∀ v, q ∣ v + j → 1 ≤ (v + j) / q := by
    intro v hdv
    by_contra h0
    have heq0 : (v + j) / q = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
    have := Nat.mul_div_cancel' hdv
    rw [heq0, mul_zero] at this
    omega
  have hcard : T.card ≤ (range ((N + j) / q)).card := by
    apply card_le_card_of_injOn (fun v => (v + j) / q - 1)
    · intro v hv
      have hvN : v < N := mem_range.mp (mem_filter.mp hv).1
      have hdv : q ∣ v + j := (mem_filter.mp hv).2
      have hpos : 1 ≤ (v + j) / q := hpos_of_dvd v hdv
      have hle : (v + j) / q ≤ (N + j) / q := Nat.div_le_div_right (by omega)
      show (v + j) / q - 1 ∈ range ((N + j) / q)
      exact mem_range.mpr (Nat.sub_lt_left_of_lt_add hpos (by omega))
    · intro v1 hv1 v2 hv2 heq
      dsimp only at heq
      have hd1 : q ∣ v1 + j := (mem_filter.mp hv1).2
      have hd2 : q ∣ v2 + j := (mem_filter.mp hv2).2
      have hp1 : 1 ≤ (v1 + j) / q := hpos_of_dvd v1 hd1
      have hp2 : 1 ≤ (v2 + j) / q := hpos_of_dvd v2 hd2
      have hqeq : (v1 + j) / q = (v2 + j) / q := by omega
      have hs1 : q * ((v1 + j) / q) = v1 + j := Nat.mul_div_cancel' hd1
      have hs2 : q * ((v2 + j) / q) = v2 + j := Nat.mul_div_cancel' hd2
      rw [hqeq] at hs1
      omega
  simpa only [card_range] using hcard

private lemma exists_prime_sq_dvd_of_not_squarefree {z : ℕ} (hns : ¬ Squarefree z) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ z := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  rcases hns with ⟨p, hp, hdvd⟩
  refine ⟨p, hp, ?_⟩
  simpa [sq] using hdvd

private lemma exists_many_large_primes {v m : ℕ} (hy_sq : m < (m / 10) * (m / 10))
    (hcov : ∀ j ∈ Icc 1 m, ¬ Squarefree (v + j)) :
    ∃ Pv : Finset ℕ, m / 5 ≤ Pv.card ∧
      ∀ p ∈ Pv, p.Prime ∧ m / 10 < p ∧ ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j := by
  classical
  set y := m / 10
  set Small := (Icc 1 m).filter (fun j => ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j)
  set Big := (Icc 1 m).filter (fun j => ¬ ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j)
  have hsub_small : Small ⊆ (Icc 2 y).biUnion (fun d => (Icc 1 m).filter (fun j => d ^ 2 ∣ v + j)) := by
    intro j hj
    rcases mem_filter.mp hj with ⟨hjIcc, d, hdIcc, hdvd⟩
    exact mem_biUnion.mpr ⟨d, hdIcc, mem_filter.mpr ⟨hjIcc, hdvd⟩⟩
  have hsmall_card : (Small.card : ℝ) ≤ (25 / 36 : ℝ) * m + y := by
    have h1 : Small.card ≤ ∑ d ∈ Icc 2 y, ((Icc 1 m).filter (fun j => d ^ 2 ∣ v + j)).card :=
      (card_le_card hsub_small).trans card_biUnion_le
    have h2 : ∑ d ∈ Icc 2 y, ((Icc 1 m).filter (fun j => d ^ 2 ∣ v + j)).card ≤
        ∑ d ∈ Icc 2 y, (m / d ^ 2 + 1) := by
      apply sum_le_sum
      intro d hd
      have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
      exact card_filter_dvd_Icc_le v m (d ^ 2) (by positivity)
    have h3 : (Small.card : ℝ) ≤ ∑ d ∈ Icc 2 y, ((m : ℝ) / (d : ℝ) ^ 2 + 1) := by
      calc (Small.card : ℝ)
          ≤ ((∑ d ∈ Icc 2 y, (m / d ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
        _ = ∑ d ∈ Icc 2 y, (((m / d ^ 2 : ℕ) : ℝ) + 1) := by push_cast; rfl
        _ ≤ ∑ d ∈ Icc 2 y, ((m : ℝ) / (d : ℝ) ^ 2 + 1) := by
            apply sum_le_sum
            intro d _
            have := Nat.cast_div_le (m := m) (n := d ^ 2) (α := ℝ)
            push_cast at this
            linarith
    have h4 : ∑ d ∈ Icc 2 y, ((m : ℝ) / (d : ℝ) ^ 2 + 1) =
        (m : ℝ) * (∑ d ∈ Icc 2 y, (1 : ℝ) / (d : ℝ) ^ 2) + ((Icc 2 y).card : ℝ) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      · apply sum_congr rfl; intro d _; ring
      · simp
    have hcard_Icc : ((Icc 2 y).card : ℝ) ≤ (y : ℝ) := by
      have : (Icc 2 y).card ≤ y := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hsum := sum_inv_sq_Icc_two_le y
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hsum_sb : Small.card + Big.card = m := by
    have := card_filter_add_card_filter_not (s := Icc 1 m)
      (p := fun j => ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j)
    simpa [Small, Big, Nat.card_Icc] using this
  have hbig_card : m / 5 ≤ Big.card := by
    have hy_le : (y : ℝ) ≤ (m : ℝ) / 10 := by
      have : 10 * y ≤ m := Nat.mul_div_le m 10
      have : (10 : ℝ) * y ≤ m := by exact_mod_cast this
      linarith
    have hbig_real : (m : ℝ) / 5 ≤ (Big.card : ℝ) := by
      have hcast : (Small.card : ℝ) + (Big.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum_sb
      linarith
    have hdiv_le : ((m / 5 : ℕ) : ℝ) ≤ (m : ℝ) / 5 := by
      have : 5 * (m / 5) ≤ m := Nat.mul_div_le m 5
      have : (5 : ℝ) * (m / 5 : ℕ) ≤ m := by exact_mod_cast this
      linarith
    exact_mod_cast hdiv_le.trans hbig_real
  have hex : ∀ j ∈ Big, ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ∣ v + j := by
    intro j hj
    have hjIcc : j ∈ Icc 1 m := (mem_filter.mp hj).1
    have hj_not : ¬ ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j := (mem_filter.mp hj).2
    obtain ⟨p, hp, hdvd⟩ := exists_prime_sq_dvd_of_not_squarefree (hcov j hjIcc)
    have hpy : y < p := by
      by_contra hle
      push Not at hle
      exact hj_not ⟨p, mem_Icc.mpr ⟨hp.two_le, hle⟩, hdvd⟩
    exact ⟨p, hp, hpy, hdvd⟩
  let pick : ℕ → ℕ := fun j => if h : j ∈ Big then Classical.choose (hex j h) else 0
  have hpick_spec : ∀ j (h : j ∈ Big),
      (pick j).Prime ∧ y < pick j ∧ (pick j) ^ 2 ∣ v + j := by
    intro j h
    simpa only [pick, dif_pos h] using Classical.choose_spec (hex j h)
  have hinj : Set.InjOn pick (Big : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    set p := pick j1
    have hp_gt : y < p := (hpick_spec j1 hj1).2.1
    have hd1 : p ^ 2 ∣ v + j1 := (hpick_spec j1 hj1).2.2
    have hd2 : p ^ 2 ∣ v + j2 := by
      have := (hpick_spec j2 hj2).2.2
      rwa [← heq] at this
    have hp2_gt : m < p ^ 2 := by
      calc m < y * y := hy_sq
        _ ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        _ = p ^ 2 := by ring
    have hj1m : 1 ≤ j1 ∧ j1 ≤ m := mem_Icc.mp (mem_filter.mp hj1).1
    have hj2m : 1 ≤ j2 ∧ j2 ≤ m := mem_Icc.mp (mem_filter.mp hj2).1
    rcases le_total j1 j2 with hle | hle
    · have hsub : p ^ 2 ∣ j2 - j1 := by
        have := Nat.dvd_sub hd2 hd1
        rwa [show v + j2 - (v + j1) = j2 - j1 by omega] at this
      have h0 : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
      omega
    · have hsub : p ^ 2 ∣ j1 - j2 := by
        have := Nat.dvd_sub hd1 hd2
        rwa [show v + j1 - (v + j2) = j1 - j2 by omega] at this
      have h0 : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt hsub (by omega)
      omega
  refine ⟨Big.image pick, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact hbig_card
  · intro p hp
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    have hs := hpick_spec j hj
    exact ⟨hs.1, hs.2.1, j, (mem_filter.mp hj).1, hs.2.2⟩

private lemma prod_dvd_of_nat_coprime {U : Finset ℕ} {g : ℕ → ℕ} {a : ℕ}
    (hcop : (U : Set ℕ).Pairwise (fun p q => Nat.Coprime (g p) (g q)))
    (hdvd : ∀ p ∈ U, g p ∣ a) : (∏ p ∈ U, g p) ∣ a := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [prod_insert hp]
    have hcop_ps : Nat.Coprime (g p) (∏ q ∈ s, g q) :=
      Nat.Coprime.prod_right (fun q hq => hcop (mem_insert_self p s) (mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq)))
    have hcop_s : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (g x) (g y)) :=
      hcop.mono (fun x hx => mem_insert_of_mem hx)
    exact hcop_ps.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih hcop_s (fun q hq => hdvd q (mem_insert_of_mem hq)))

private lemma card_filter_all_dvd_range_le (N : ℕ) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime) (f : ℕ → ℕ) :
    ((range N).filter (fun v => ∀ p ∈ U, p ^ 2 ∣ v + f p)).card ≤
      N / (∏ p ∈ U, p ^ 2) + 1 := by
  set Q := ∏ p ∈ U, p ^ 2
  have hQpos : 0 < Q := prod_pos (fun p hp => pow_pos (hU p hp).pos 2)
  set T := (range N).filter (fun v => ∀ p ∈ U, p ^ 2 ∣ v + f p)
  rcases T.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty]; exact Nat.zero_le _
  · set v0 := T.min' hne
    have hv0_mem : v0 ∈ T := min'_mem T hne
    have hv0_le : ∀ v ∈ T, v0 ≤ v := fun v hv => min'_le T v hv
    have hv0_dvd : ∀ p ∈ U, p ^ 2 ∣ v0 + f p := (mem_filter.mp hv0_mem).2
    have hcard : T.card ≤ (range (N / Q + 1)).card := by
      apply card_le_card_of_injOn (fun v => (v - v0) / Q)
      · intro v hv
        have hvN : v < N := mem_range.mp (mem_filter.mp hv).1
        have hsub : v - v0 ≤ N := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have h1 : v0 ≤ v1 := hv0_le v1 hv1
        have h2 : v0 ≤ v2 := hv0_le v2 hv2
        have hcop : (U : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (hU p hp) (hU q hq)).2 hpq).pow 2 2
        have hQ1 : Q ∣ v1 - v0 := by
          apply prod_dvd_of_nat_coprime hcop
          intro p hp
          have := Nat.dvd_sub ((mem_filter.mp hv1).2 p hp) (hv0_dvd p hp)
          rwa [show v1 + f p - (v0 + f p) = v1 - v0 by omega] at this
        have hQ2 : Q ∣ v2 - v0 := by
          apply prod_dvd_of_nat_coprime hcop
          intro p hp
          have := Nat.dvd_sub ((mem_filter.mp hv2).2 p hp) (hv0_dvd p hp)
          rwa [show v2 + f p - (v0 + f p) = v2 - v0 by omega] at this
        have hs1 : Q * ((v1 - v0) / Q) = v1 - v0 := Nat.mul_div_cancel' hQ1
        have hs2 : Q * ((v2 - v0) / Q) = v2 - v0 := Nat.mul_div_cancel' hQ2
        rw [heq] at hs1
        omega
    simpa only [card_range] using hcard

private lemma factorial_mul_sum_powersetCard_prod_le (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    ∀ t : ℕ, (t.factorial : ℝ) * ∑ U ∈ S.powersetCard t, ∏ p ∈ U, w p ≤
      (∑ p ∈ S, w p) ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p ≤
        (∑ q ∈ S, w q) * ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p := by
      have h1 : ((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p =
          ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ U, w q * ∏ p ∈ U.erase q, w p := by
        rw [mul_sum]
        apply sum_congr rfl
        intro U hU
        have hcard : U.card = t + 1 := (mem_powersetCard.mp hU).2
        have hsum_const : ∑ _q ∈ U, ∏ p ∈ U, w p = ((t + 1 : ℕ) : ℝ) * ∏ p ∈ U, w p := by
          rw [sum_const, hcard, nsmul_eq_mul]
        rw [← hsum_const]
        apply sum_congr rfl
        intro q hq
        exact (mul_prod_erase U w hq).symm
      rw [h1]
      have h2 : ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ U, w q * ∏ p ∈ U.erase q, w p =
          ∑ q ∈ S, w q * ∑ U ∈ (S.powersetCard (t + 1)).filter (fun U => q ∈ U),
            ∏ p ∈ U.erase q, w p := by
        have hswap :
            ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ S,
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) =
            ∑ q ∈ S, ∑ U ∈ S.powersetCard (t + 1),
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) := sum_comm
        have hlhs : ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ U, w q * ∏ p ∈ U.erase q, w p =
            ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ S,
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) := by
          apply sum_congr rfl
          intro U hU
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hU).1]
        have hrhs : ∑ q ∈ S, ∑ U ∈ S.powersetCard (t + 1),
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) =
            ∑ q ∈ S, w q * ∑ U ∈ (S.powersetCard (t + 1)).filter (fun U => q ∈ U),
              ∏ p ∈ U.erase q, w p := by
          apply sum_congr rfl
          intro q _
          rw [← sum_filter, mul_sum]
        rw [hlhs, hswap, hrhs]
      rw [h2, sum_mul]
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hw q hq)
      set F := (S.powersetCard (t + 1)).filter (fun U => q ∈ U)
      have hinj : Set.InjOn (fun U : Finset ℕ => U.erase q) (F : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 heq
        dsimp only at heq
        have hq1 : q ∈ U1 := (mem_filter.mp hU1).2
        have hq2 : q ∈ U2 := (mem_filter.mp hU2).2
        calc U1 = insert q (U1.erase q) := (insert_erase hq1).symm
          _ = insert q (U2.erase q) := by rw [heq]
          _ = U2 := insert_erase hq2
      have hsub : F.image (fun U => U.erase q) ⊆ S.powersetCard t := by
        intro V hV
        rcases mem_image.mp hV with ⟨U, hU, rfl⟩
        rcases mem_filter.mp hU with ⟨hUp, hqU⟩
        rcases mem_powersetCard.mp hUp with ⟨hUS, hUc⟩
        exact mem_powersetCard.mpr ⟨(erase_subset q U).trans hUS,
          by rw [card_erase_of_mem hqU, hUc]; omega⟩
      calc ∑ U ∈ F, ∏ p ∈ U.erase q, w p
          = ∑ V ∈ F.image (fun U => U.erase q), ∏ p ∈ V, w p :=
            (sum_image (f := fun V => ∏ p ∈ V, w p) hinj).symm
        _ ≤ ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro V hV _
            exact prod_nonneg (fun p hp => hw p ((mem_powersetCard.mp hV).1 hp))
    have hfac : ((t + 1).factorial : ℝ) = (t.factorial : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_nonneg : 0 ≤ ∑ q ∈ S, w q := sum_nonneg hw
    calc ((t + 1).factorial : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p
        = (t.factorial : ℝ) * (((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p) := by
            rw [hfac]; ring
      _ ≤ (t.factorial : ℝ) * ((∑ q ∈ S, w q) * ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ q ∈ S, w q) * ((t.factorial : ℝ) * ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p) := by ring
      _ ≤ (∑ q ∈ S, w q) * (∑ q ∈ S, w q) ^ t :=
            mul_le_mul_of_nonneg_left ih hsum_nonneg
      _ = (∑ q ∈ S, w q) ^ (t + 1) := by ring

private lemma pow_le_factorial_mul_three_pow (t : ℕ) :
    (t : ℝ) ^ t ≤ (t.factorial : ℝ) * (3 : ℝ) ^ t := by
  have h1 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤
      ∑ k ∈ range (t + 1), (t : ℝ) ^ k / (k.factorial : ℝ) :=
    single_le_sum (f := fun k => (t : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (Nat.lt_succ_self t))
  have h2 : ∑ k ∈ range (t + 1), (t : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (t : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp (t : ℝ) ≤ (3 : ℝ) ^ t := by
    calc Real.exp (t : ℝ) = Real.exp ((t : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ t := Real.exp_nat_mul 1 t
      _ ≤ (3 : ℝ) ^ t := pow_le_pow_left₀ (Real.exp_pos 1).le he3 t
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  exact (div_le_iff₀ hfac_pos).mp (h1.trans (h2.trans h3)) |> fun h => by linarith

private lemma self_le_exp_div_exp_one (a : ℝ) :
    a ≤ Real.exp (a / Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : a / Real.exp 1 ≤ Real.exp (a / Real.exp 1 - 1) := by
    linarith [Real.add_one_le_exp (a / Real.exp 1 - 1)]
  rw [Real.exp_sub] at h1
  exact (div_le_div_iff_of_pos_right he).mp h1

private lemma sum_half_pow_Icc_le_one (L : ℕ) :
    ∑ l ∈ Icc 1 L, (1 / 2 : ℝ) ^ l ≤ 1 := by
  have hval : ∀ n : ℕ, ∑ l ∈ Icc 1 n, (1 / 2 : ℝ) ^ l = 1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ihk =>
      have hIcc' : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc', sum_insert (by simp), ihk, pow_succ]
      ring
  rw [hval L]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
  linarith

private lemma mem_Ioc_antitone_partition (f : ℕ → ℕ) (L p : ℕ)
    (hanti : ∀ l, 1 ≤ l → l ≤ L → f l ≤ f (l - 1))
    (hlo : f L < p) (hhi : p ≤ f 0) :
    ∃ l ∈ Icc 1 L, p ∈ Ioc (f l) (f (l - 1)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hp : p ≤ f L
    · exact ⟨L + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, mem_Ioc.mpr ⟨hlo, by simpa using hp⟩⟩
    · push Not at hp
      obtain ⟨l, hl, hmem⟩ := ih (fun i hi1 hiL => hanti i hi1 (by omega)) hp
      have hl2 := (mem_Icc.mp hl).2
      exact ⟨l, mem_Icc.mpr ⟨(mem_Icc.mp hl).1, by omega⟩, hmem⟩

private lemma card_level_bound_of_card (N m t : ℕ) (S : Finset ℕ) (Plow Phigh Bcard : ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ Plow < (p : ℝ) ∧ (p : ℝ) ≤ Phigh)
    (hPlow : 2 ≤ Plow) (hPhigh : 0 ≤ Phigh)
    (hBcard : (S.card : ℝ) ≤ Bcard) :
    (((range N).filter (fun v =>
      ∃ U ∈ S.powersetCard t, ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
      (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / Plow) ^ t +
      (t.factorial : ℝ)⁻¹ * ((m : ℝ) * Bcard) ^ t := by
  set Lev := (range N).filter (fun v =>
    ∃ U ∈ S.powersetCard t, ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)
  have hsub : Lev ⊆ (S.powersetCard t).biUnion (fun U =>
      (range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)) := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hvN, U, hU, hall⟩
    exact mem_biUnion.mpr ⟨U, hU, mem_filter.mpr ⟨hvN, hall⟩⟩
  have hU_bound : ∀ U ∈ S.powersetCard t,
      (((range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
        (m : ℝ) ^ t * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := by
    intro U hU
    rcases mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
    let Fset := Fintype.piFinset (fun _ : U => Icc 1 m)
    have hsubU : (range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j) ⊆
        Fset.biUnion (fun f => (range N).filter (fun v =>
          ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))) := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvN, hall⟩
      let f : U → ℕ := fun p => Classical.choose (hall p.1 p.2)
      have hf_mem : f ∈ Fset := by
        rw [Fintype.mem_piFinset]
        intro p
        exact (Classical.choose_spec (hall p.1 p.2)).1
      refine mem_biUnion.mpr ⟨f, hf_mem, mem_filter.mpr ⟨hvN, ?_⟩⟩
      intro p hp
      simpa only [dif_pos hp, f] using (Classical.choose_spec (hall p hp)).2
    have hUprime : ∀ p ∈ U, p.Prime := fun p hp => (hS p (hUS hp)).1
    have hcard_f : ∀ f ∈ Fset,
        (((range N).filter (fun v =>
          ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℝ) ≤
        (N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1 := by
      intro f _
      have hnat := card_filter_all_dvd_range_le N U hUprime
        (fun p => if hp : p ∈ U then f ⟨p, hp⟩ else 0)
      have hreal : (((range N).filter (fun v =>
          ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℝ) ≤
          ((N / (∏ p ∈ U, p ^ 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have hdiv : ((N / (∏ p ∈ U, p ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((∏ p ∈ U, p ^ 2 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hprod : (N : ℝ) / ((∏ p ∈ U, p ^ 2 : ℕ) : ℝ) =
          (N : ℝ) * ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2 := by
        push_cast
        rw [div_eq_mul_inv, prod_div_distrib, prod_const_one, one_div]
      linarith
    have hFcard : (Fset.card : ℝ) = (m : ℝ) ^ t := by
      have h1 : Fset.card = ∏ _p : U, (Icc 1 m).card := Fintype.card_piFinset _
      rw [h1, prod_const, card_univ, Fintype.card_coe, hUcard, Nat.card_Icc]
      have : m + 1 - 1 = m := by omega
      rw [this]
      push_cast; rfl
    calc (((range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ)
        ≤ ((∑ f ∈ Fset, ((range N).filter (fun v =>
            ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card hsubU).trans card_biUnion_le
      _ = ∑ f ∈ Fset, (((range N).filter (fun v =>
            ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _f ∈ Fset, ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := sum_le_sum hcard_f
      _ = (Fset.card : ℝ) * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := by
          rw [sum_const, nsmul_eq_mul]
      _ = (m : ℝ) ^ t * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := by rw [hFcard]
  have hlev_le : (Lev.card : ℝ) ≤
      (N : ℝ) * (m : ℝ) ^ t * (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) +
      (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ) := by
    have h1 : (Lev.card : ℝ) ≤ ∑ U ∈ S.powersetCard t,
        (((range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) := by
      have := (card_le_card hsub).trans card_biUnion_le
      exact_mod_cast this
    have h2 := h1.trans (sum_le_sum hU_bound)
    have h3 : ∑ U ∈ S.powersetCard t, (m : ℝ) ^ t * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) =
        (N : ℝ) * (m : ℝ) ^ t * (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) +
        (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    linarith
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hA1 : 1 ≤ ⌊Plow⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hS_sub : S ⊆ Ioc ⌊Plow⌋₊ ⌊Phigh⌋₊ := by
    intro p hp
    have hsp := hS p hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hsp.2.1,
      (Nat.le_floor_iff hPhigh).mpr hsp.2.2⟩
  have hsum_w : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / Plow := by
    have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ d ∈ Ioc ⌊Plow⌋₊ ⌊Phigh⌋₊, (1 : ℝ) / (d : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
    have h2 := h1.trans (sum_inv_sq_Ioc_le ⌊Plow⌋₊ ⌊Phigh⌋₊ hA1)
    have hfl : Plow / 2 ≤ (⌊Plow⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one Plow
      linarith
    have h3 : (1 : ℝ) / (⌊Plow⌋₊ : ℝ) ≤ 2 / Plow := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    exact h2.trans h3
  have hmain_sum : ∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (t.factorial : ℝ)⁻¹ * (2 / Plow) ^ t := by
    have hf := factorial_mul_sum_powersetCard_prod_le S (fun p => (1 : ℝ) / (p : ℝ) ^ 2)
      (fun _ _ => by positivity) t
    have hpow : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ t ≤ (2 / Plow) ^ t :=
      pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hsum_w t
    have hcomb := hf.trans hpow
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hfac_pos).mpr (by linarith)
  have herr_card : ((S.powersetCard t).card : ℝ) ≤ (t.factorial : ℝ)⁻¹ * Bcard ^ t := by
    have hch : (t.factorial : ℝ) * ((S.powersetCard t).card : ℝ) ≤ (S.card : ℝ) ^ t := by
      rw [card_powersetCard]
      have hnat : t.factorial * S.card.choose t ≤ S.card ^ t := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow S.card t
      have hcast : ((t.factorial * S.card.choose t : ℕ) : ℝ) ≤ ((S.card ^ t : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hpow : (S.card : ℝ) ^ t ≤ Bcard ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hBcard t
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hfac_pos).mpr (by linarith)
  have hterm1 : (N : ℝ) * (m : ℝ) ^ t *
      (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / Plow) ^ t := by
    have h1 := mul_le_mul_of_nonneg_left hmain_sum
      (show (0 : ℝ) ≤ (N : ℝ) * (m : ℝ) ^ t by positivity)
    calc (N : ℝ) * (m : ℝ) ^ t * (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2)
        ≤ (N : ℝ) * (m : ℝ) ^ t * ((t.factorial : ℝ)⁻¹ * (2 / Plow) ^ t) := h1
      _ = (N : ℝ) * (t.factorial : ℝ)⁻¹ * ((m : ℝ) * (2 / Plow)) ^ t := by rw [mul_pow]; ring
      _ = (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / Plow) ^ t := by congr 2; ring
  have hterm2 : (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ) ≤
      (t.factorial : ℝ)⁻¹ * ((m : ℝ) * Bcard) ^ t := by
    have h1 := mul_le_mul_of_nonneg_left herr_card (show (0 : ℝ) ≤ (m : ℝ) ^ t by positivity)
    calc (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ)
        ≤ (m : ℝ) ^ t * ((t.factorial : ℝ)⁻¹ * Bcard ^ t) := h1
      _ = (t.factorial : ℝ)⁻¹ * ((m : ℝ) * Bcard) ^ t := by rw [mul_pow]; ring
  linarith

private def tseq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | l + 2 => 3 * tseq (l + 1) / 2

private lemma tseq_ge_two (l : ℕ) (hl : 1 ≤ l) : 2 ≤ tseq l := by
  induction l, hl using Nat.le_induction with
  | base => simp [tseq]
  | succ k hk ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [tseq]
      omega

private lemma tseq_lt_succ (l : ℕ) : tseq l < tseq (l + 1) := by
  cases l with
  | zero => simp [tseq]
  | succ k =>
    have h2 : 2 ≤ tseq (k + 1) := tseq_ge_two (k + 1) (by omega)
    simp only [tseq]
    omega

private lemma tseq_mono {a b : ℕ} (h : a ≤ b) : tseq a ≤ tseq b :=
  (strictMono_nat_of_lt_succ tseq_lt_succ).monotone h

private lemma succ_le_tseq (l : ℕ) : l + 1 ≤ tseq l := by
  induction l with
  | zero => simp [tseq]
  | succ k ih =>
    have hlt := tseq_lt_succ k
    omega

private lemma two_mul_tseq_le_three_mul (l : ℕ) (hl : 2 ≤ l) :
    2 * tseq l ≤ 3 * tseq (l - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show k + 2 - 1 = k + 1 by omega]
  simp only [tseq]
  omega

private lemma two_mul_tseq_le_add_two (l : ℕ) (hl : 1 ≤ l) :
    2 * tseq l ≤ tseq (l + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show k + 1 + 2 = k + 3 by omega]
  have h2 : 2 ≤ tseq (k + 1) := tseq_ge_two (k + 1) (by omega)
  have h1 : tseq (k + 2) = 3 * tseq (k + 1) / 2 := rfl
  have h3 : tseq (k + 3) = 3 * tseq (k + 2) / 2 := rfl
  omega

private lemma sum_tseq_Icc_le_aux (L : ℕ) (hL : 1 ≤ L) :
    ∑ l ∈ Icc 1 L, tseq l ≤ 2 * tseq L + 2 * tseq (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base =>
    have : Icc 1 1 = {1} := by decide
    rw [this]; simp [tseq]
  | succ k hk ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    by_cases hk1 : k = 1
    · subst hk1
      have : Icc 1 1 = {1} := by decide
      rw [this]; simp [tseq]
    · have hk2 : 2 ≤ k := by omega
      have hstep := two_mul_tseq_le_add_two (k - 1) (by omega)
      have heq : k - 1 + 2 = k + 1 := by omega
      rw [heq] at hstep
      omega

private lemma sum_tseq_sub_one_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ l ∈ Icc 1 L, (tseq l - 1) ≤ 4 * tseq L := by
  have h1 : ∑ l ∈ Icc 1 L, (tseq l - 1) ≤ ∑ l ∈ Icc 1 L, tseq l :=
    sum_le_sum (fun l _ => Nat.sub_le _ _)
  have h2 := sum_tseq_Icc_le_aux L hL
  have h3 : tseq (L - 1) ≤ tseq L := tseq_mono (by omega)
  omega

private lemma exists_cutoff_L (r : ℕ) (hr : 16 ≤ r) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ r ∧ tseq L ≤ r / 8 ∧ r ≤ 12 * tseq L := by
  classical
  set S := (range (r + 1)).filter (fun l => 1 ≤ l ∧ tseq l ≤ r / 8)
  have h1mem : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by simp [tseq]; omega⟩
  have hne : S.Nonempty := ⟨1, h1mem⟩
  set L := S.max' hne
  have hLmem : L ∈ S := max'_mem S hne
  rcases mem_filter.mp hLmem with ⟨_, hL1, hLt⟩
  have hL_le_t : L ≤ tseq L := by have := succ_le_tseq L; omega
  have hL_le_r : L ≤ r := by omega
  have hnot : L + 1 ∉ S := fun hmem => by
    have := le_max' S (L + 1) hmem
    omega
  have hnext_gt : r / 8 < tseq (L + 1) := by
    by_contra hle
    push Not at hle
    exact hnot (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hle⟩)
  have hratio := two_mul_tseq_le_three_mul (L + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hratio
  exact ⟨L, hL1, hL_le_r, hLt, by omega⟩



private noncomputable def cutoffP (M m l : ℕ) : ℝ :=
  if l = 0 then (2 : ℝ) ^ (3 * M / 4)
  else (12 * (m : ℝ) / (tseq l : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / (tseq l : ℝ))

private lemma cutoffP_one_le_zero (M m : ℕ) (hM : 200000 ≤ M) (hm : m = M / 1000) :
    cutoffP M m 1 ≤ cutoffP M m 0 := by
  have hP0 : cutoffP M m 0 = (2 : ℝ) ^ (3 * M / 4) := by simp [cutoffP]
  have hP1 : cutoffP M m 1 = 6 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2) := by
    simp only [cutoffP, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, tseq, Nat.cast_ofNat]
    ring
  rw [hP0, hP1]
  have hsq_rpow : ((2 : ℝ) ^ ((M : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ M := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (M : ℝ) / 2 * ((2 : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
  set d := 2 * (3 * M / 4) - M
  have hd_ge : M / 3 ≤ d := by omega
  have hd_add : d + M = 2 * (3 * M / 4) := by omega
  have h36 : 36 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := by
    have h6m : 6 * m ≤ M / 3 := by omega
    have hnat : 36 * m * m ≤ (M / 3) * (M / 3) := by nlinarith
    have hlt := sq_lt_two_pow (M / 3) (by omega)
    have hpow : 2 ^ (M / 3) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_ge
    have hcomb : 36 * m * m ≤ 2 ^ d := le_trans (le_trans hnat hlt.le) hpow
    have hcast : ((36 * m * m : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hcomb
    push_cast at hcast
    linarith [sq (m : ℝ)]
  have hsq_le : (6 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2)) ^ 2 ≤ ((2 : ℝ) ^ (3 * M / 4)) ^ 2 := by
    calc (6 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2)) ^ 2
        = 36 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ ((M : ℝ) / 2)) ^ 2 := by ring
      _ = 36 * (m : ℝ) ^ 2 * (2 : ℝ) ^ M := by rw [hsq_rpow]
      _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ M := mul_le_mul_of_nonneg_right h36 (by positivity)
      _ = (2 : ℝ) ^ (d + M) := (pow_add (2 : ℝ) d M).symm
      _ = (2 : ℝ) ^ (2 * (3 * M / 4)) := by rw [hd_add]
      _ = ((2 : ℝ) ^ (3 * M / 4)) ^ 2 := by rw [← pow_mul]; congr 1; ring
  nlinarith [show (0 : ℝ) ≤ 6 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2) by positivity,
    show (0 : ℝ) ≤ (2 : ℝ) ^ (3 * M / 4) by positivity]

private lemma cutoffP_anti (M m : ℕ) (hM : 200000 ≤ M) (hm : m = M / 1000)
    (l1 l2 : ℕ) (h12 : l1 ≤ l2) : cutoffP M m l2 ≤ cutoffP M m l1 := by
  by_cases h1 : l1 = 0
  · subst h1
    by_cases h2 : l2 = 0
    · subst h2; exact le_rfl
    · have hge1 : 1 ≤ l2 := by omega
      have hstep : cutoffP M m l2 ≤ cutoffP M m 1 := by
        simp only [cutoffP, show l2 ≠ 0 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have ht : (tseq 1 : ℝ) ≤ (tseq l2 : ℝ) := by exact_mod_cast tseq_mono hge1
        have ht1pos : (0 : ℝ) < (tseq 1 : ℝ) := by simp [tseq]
        have hdiv1 : 12 * (m : ℝ) / (tseq l2 : ℝ) ≤ 12 * (m : ℝ) / (tseq 1 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) ht1pos ht
        have hdiv2 : (M : ℝ) / (tseq l2 : ℝ) ≤ (M : ℝ) / (tseq 1 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) ht1pos ht
        exact mul_le_mul hdiv1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv2)
          (by positivity) (by positivity)
      exact hstep.trans (cutoffP_one_le_zero M m hM hm)
  · have h2 : l2 ≠ 0 := by omega
    simp only [cutoffP, h1, h2, ↓reduceIte]
    have ht : (tseq l1 : ℝ) ≤ (tseq l2 : ℝ) := by exact_mod_cast tseq_mono h12
    have ht1pos : (0 : ℝ) < (tseq l1 : ℝ) := by
      have := tseq_ge_two l1 (by omega)
      exact_mod_cast (by omega : 0 < tseq l1)
    have hdiv1 : 12 * (m : ℝ) / (tseq l2 : ℝ) ≤ 12 * (m : ℝ) / (tseq l1 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) ht1pos ht
    have hdiv2 : (M : ℝ) / (tseq l2 : ℝ) ≤ (M : ℝ) / (tseq l1 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) ht1pos ht
    exact mul_le_mul hdiv1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv2)
      (by positivity) (by positivity)

private lemma exists_big_K0 :
    ∃ K0 : ℕ, 200000 ≤ K0 ∧ ∀ M m y r L : ℕ,
      K0 ≤ M → m = M / 1000 → y = m / 10 → r = m / 10 →
      1 ≤ L → r ≤ 12 * tseq L →
      cutoffP M m L ≤ (y : ℝ) := by
  refine ⟨2 ^ 132200, ?_, ?_⟩
  · exact le_trans (by decide : 200000 ≤ 2 ^ 18) (Nat.pow_le_pow_right (by decide) (by decide))
  · intro M m y r L hM_big hm hy hr hL1 hrL
    have hM_200000 : 200000 ≤ M :=
      le_trans (by decide : 200000 ≤ 2 ^ 18)
        (le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hM_big)
    have hM_le_1001m : M ≤ 1001 * m := by omega
    have hm_le_11r : m ≤ 11 * r := by omega
    have hm_le_11y : m ≤ 11 * y := by omega
    have hm_le_132t : m ≤ 132 * tseq L := by omega
    have hM_le_132132t : M ≤ 132132 * tseq L := by nlinarith
    have htpos : (0 : ℝ) < (tseq L : ℝ) := by
      have := tseq_ge_two L hL1
      exact_mod_cast (by omega : 0 < tseq L)
    have h1 : 12 * (m : ℝ) / (tseq L : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
      rw [div_le_iff₀ htpos]
      have hmc : (m : ℝ) ≤ 132 * (tseq L : ℝ) := by exact_mod_cast hm_le_132t
      nlinarith [htpos]
    have h2 : (2 : ℝ) ^ ((M : ℝ) / (tseq L : ℝ)) ≤ (2 : ℝ) ^ (132132 : ℕ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 132132]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_le_iff₀ htpos]
      exact_mod_cast hM_le_132132t
    have hPL_le : cutoffP M m L ≤ (2 : ℝ) ^ (132143 : ℕ) := by
      simp only [cutoffP, show L ≠ 0 by omega, ↓reduceIte]
      calc (12 * (m : ℝ) / (tseq L : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / (tseq L : ℝ))
          ≤ (2 : ℝ) ^ (11 : ℕ) * (2 : ℝ) ^ (132132 : ℕ) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) 11)
        _ = (2 : ℝ) ^ (132143 : ℕ) := by rw [← pow_add]
    have hy_ge : 2 ^ 132143 ≤ y := by
      have hM_le_16384y : M ≤ 2 ^ 14 * y := by
        have : 2 ^ 14 = 16384 := by decide
        omega
      have hmul : 2 ^ 14 * 2 ^ 132143 ≤ 2 ^ 14 * y := by
        calc 2 ^ 14 * 2 ^ 132143 = 2 ^ 132157 := by rw [← pow_add]
          _ ≤ 2 ^ 132200 := Nat.pow_le_pow_right (by decide) (by decide)
          _ ≤ M := hM_big
          _ ≤ 2 ^ 14 * y := hM_le_16384y
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
    exact hPL_le.trans (by exact_mod_cast hy_ge)

private lemma level0_card_bound (N M m : ℕ) (x : ℝ) (hM : 1000 ≤ M) (hm : m = M / 1000)
    (hNm_le : (N : ℝ) + (m : ℝ) ≤ 4 * x) :
    (2 : ℝ) ^ M * (((range N).filter (fun v =>
      ∃ j ∈ Icc 1 m, ∃ p ∈ Ioc (2 ^ M) (N + m), p.Prime ∧ p ^ 2 ∣ v + j)).card : ℝ) ≤
      x := by
  classical
  set Level0 := (range N).filter (fun v =>
    ∃ j ∈ Icc 1 m, ∃ p ∈ Ioc (2 ^ M) (N + m), p.Prime ∧ p ^ 2 ∣ v + j)
  set Qp := (Ioc (2 ^ M) (N + m)).filter Nat.Prime
  have hsub0 : Level0 ⊆ (Icc 1 m).biUnion (fun j =>
      Qp.biUnion (fun p => (range N).filter (fun v => p ^ 2 ∣ v + j))) := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hvN, j, hj, p, hpIoc, hp_pr, hdvd⟩
    exact mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpIoc, hp_pr⟩,
      mem_filter.mpr ⟨hvN, hdvd⟩⟩⟩
  have h1 : Level0.card ≤ ∑ j ∈ Icc 1 m,
      ∑ p ∈ Qp, ((range N).filter (fun v => p ^ 2 ∣ v + j)).card := by
    calc Level0.card
        ≤ ∑ j ∈ Icc 1 m, (Qp.biUnion
            (fun p => (range N).filter (fun v => p ^ 2 ∣ v + j))).card :=
          (card_le_card hsub0).trans card_biUnion_le
      _ ≤ _ := sum_le_sum (fun _ _ => card_biUnion_le)
  have h2 : (Level0.card : ℝ) ≤ ∑ j ∈ Icc 1 m,
      ∑ p ∈ Qp, ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
    calc (Level0.card : ℝ)
        ≤ ∑ j ∈ Icc 1 m, ∑ p ∈ Qp,
            (((range N).filter (fun v => p ^ 2 ∣ v + j)).card : ℝ) := by exact_mod_cast h1
      _ ≤ _ := by
          apply sum_le_sum; intro j hj
          apply sum_le_sum; intro p hp
          have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
          have hle1 := card_filter_dvd_range_le N j (p ^ 2) (mem_Icc.mp hj).1 (by positivity)
          have hle2 : (N + j) / p ^ 2 ≤ (N + m) / p ^ 2 :=
            Nat.div_le_div_right (by have := (mem_Icc.mp hj).2; omega)
          have hle3 : (((N + m) / p ^ 2 : ℕ) : ℝ) ≤ ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
            have := Nat.cast_div_le (m := N + m) (n := p ^ 2) (α := ℝ)
            simpa using this
          exact (Nat.cast_le.mpr (hle1.trans hle2)).trans hle3
  have h3 : ∑ p ∈ Qp, ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 ≤
      ((N + m : ℕ) : ℝ) * (8 / ((M : ℝ) * (2 : ℝ) ^ M)) := by
    have hpull : ∑ p ∈ Qp, ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 =
        ((N + m : ℕ) : ℝ) * ∑ p ∈ Qp, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (sum_prime_inv_sq_Ioc_two_pow_le M (N + m) (by omega))
      (by positivity)
  have hcard0 : (Level0.card : ℝ) ≤
      (m : ℝ) * ((N + m : ℕ) : ℝ) * (8 / ((M : ℝ) * (2 : ℝ) ^ M)) := by
    calc (Level0.card : ℝ)
        ≤ ∑ _j ∈ Icc 1 m, ((N + m : ℕ) : ℝ) * (8 / ((M : ℝ) * (2 : ℝ) ^ M)) :=
          h2.trans (sum_le_sum (fun _ _ => h3))
      _ = (m : ℝ) * (((N + m : ℕ) : ℝ) * (8 / ((M : ℝ) * (2 : ℝ) ^ M))) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : m + 1 - 1 = m := by omega
          rw [this]
      _ = (m : ℝ) * ((N + m : ℕ) : ℝ) * (8 / ((M : ℝ) * (2 : ℝ) ^ M)) := by ring
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2M0 : (2 : ℝ) ^ M ≠ 0 := by positivity
  have hm_le : (m : ℝ) ≤ (M : ℝ) / 100 := by
    have : 100 * m ≤ M := by omega
    have : (100 : ℝ) * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  have hNm_cast : ((N + m : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
  have hmul : (2 : ℝ) ^ M * ((m : ℝ) * ((N + m : ℕ) : ℝ) * (8 / ((M : ℝ) * (2 : ℝ) ^ M))) =
      8 * ((m : ℝ) / (M : ℝ)) * ((N + m : ℕ) : ℝ) := by
    field_simp
  have hfrac : (m : ℝ) / (M : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 100)]
    linarith
  have hstep1 := mul_le_mul_of_nonneg_left hcard0 (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
  rw [hmul] at hstep1
  nlinarith [show (0 : ℝ) ≤ ((N + m : ℕ) : ℝ) by positivity]

private lemma level1_card_bound (N M m : ℕ) (hM : 200000 ≤ M) (hm : m = M / 1000)
    (hP1_ge12 : 12 ≤ cutoffP M m 1) :
    let S1 := (Ioc ⌊cutoffP M m 1⌋₊ ⌊cutoffP M m 0⌋₊).filter Nat.Prime
    (((range N).filter (fun v =>
      ∃ U ∈ S1.powersetCard (tseq 1), ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ 1 * ((2 : ℝ) ^ M)⁻¹ + (2 : ℝ) ^ (2 * (3 * M / 4)) := by
  intro S1
  set M0 := 3 * M / 4
  have hP0_eq : cutoffP M m 0 = (2 : ℝ) ^ M0 := by simp [cutoffP, M0]
  have hP0_fl : ⌊cutoffP M m 0⌋₊ = 2 ^ M0 := by
    rw [hP0_eq]
    have : (2 : ℝ) ^ M0 = ((2 ^ M0 : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Nat.floor_natCast]
  have hS1_spec : ∀ p ∈ S1, p.Prime ∧ cutoffP M m 1 < (p : ℝ) ∧ (p : ℝ) ≤ cutoffP M m 0 := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hIoc, hpr⟩
    rcases mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact ⟨hpr, (Nat.floor_lt (by linarith)).mp hlo,
      (Nat.le_floor_iff (by rw [hP0_eq]; positivity)).mp hhi⟩
  have hS1_sub : S1 ⊆ (Icc 1 (2 ^ M0)).filter Nat.Prime := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hIoc, hpr⟩
    rw [hP0_fl] at hIoc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, (mem_Ioc.mp hIoc).2⟩, hpr⟩
  have hS1_card : (S1.card : ℝ) ≤ 13 * (2 : ℝ) ^ M0 / (M0 : ℝ) := by
    have h1 : (S1.card : ℝ) ≤ (((Icc 1 (2 ^ M0)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast card_le_card hS1_sub
    exact h1.trans (prime_count_two_pow_le M0 (by omega))
  have hbase := card_level_bound_of_card N m (tseq 1) S1 (cutoffP M m 1) (cutoffP M m 0)
    (13 * (2 : ℝ) ^ M0 / (M0 : ℝ)) hS1_spec (by linarith) (by rw [hP0_eq]; positivity) hS1_card
  have ht1 : tseq 1 = 2 := rfl
  rw [ht1] at hbase ⊢
  have hP1_eq : cutoffP M m 1 = 6 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2) := by
    simp only [cutoffP, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, tseq, Nat.cast_ofNat]
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hsq_rpow : ((2 : ℝ) ^ ((M : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ M := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (M : ℝ) / 2 * ((2 : ℕ) : ℝ) = (M : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
  have hmain1 : (N : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m 1) ^ 2 ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ 1 * ((2 : ℝ) ^ M)⁻¹ := by
    rw [hP1_eq]
    have hfrac : 2 * (m : ℝ) / (6 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / 2)) =
        (1 / 3 : ℝ) / (2 : ℝ) ^ ((M : ℝ) / 2) := by
      have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hr0 : (2 : ℝ) ^ ((M : ℝ) / 2) ≠ 0 := by positivity
      field_simp; ring
    rw [hfrac, div_pow, hsq_rpow]
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac2]
    have h2Mpos : (0 : ℝ) ≤ ((2 : ℝ) ^ M)⁻¹ := by positivity
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hsimp : (N : ℝ) * (2 : ℝ)⁻¹ * ((1 / 3 : ℝ) ^ 2 / (2 : ℝ) ^ M) =
        (N : ℝ) * (1 / 18 : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
      rw [div_eq_mul_inv]; ring
    rw [hsimp]
    nlinarith [mul_nonneg hN0 h2Mpos]
  have herr1 : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * ((m : ℝ) * (13 * (2 : ℝ) ^ M0 / (M0 : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ (2 * M0) := by
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac2]
    have hM0pos : (0 : ℝ) < (M0 : ℝ) := by
      have : 0 < M0 := by omega
      exact_mod_cast this
    have hmM0 : (m : ℝ) / (M0 : ℝ) ≤ 1 / 80 := by
      have hnat : 80 * m ≤ M0 := by omega
      have hreal : (80 : ℝ) * (m : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hM0pos (by norm_num : (0 : ℝ) < 80)]
      linarith
    have hpow2 : ((2 : ℝ) ^ M0) ^ 2 = (2 : ℝ) ^ (2 * M0) := by
      rw [← pow_mul]; congr 1; ring
    have hrew : (2 : ℝ)⁻¹ * ((m : ℝ) * (13 * (2 : ℝ) ^ M0 / (M0 : ℝ))) ^ 2 =
        (169 / 2 : ℝ) * ((m : ℝ) / (M0 : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * M0) := by
      rw [← hpow2]; ring
    rw [hrew]
    have hsq : ((m : ℝ) / (M0 : ℝ)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmM0 2
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * M0) by positivity]
  exact hbase.trans (add_le_add hmain1 herr1)

private lemma level_l_card_bound (N M m l : ℕ) (hm_pos : 0 < m) (hl2 : 2 ≤ l)
    (hPl_ge12 : 12 ≤ cutoffP M m l) (hPlm_ge12 : 12 ≤ cutoffP M m (l - 1)) :
    let Sl := (Ioc ⌊cutoffP M m l⌋₊ ⌊cutoffP M m (l - 1)⌋₊).filter Nat.Prime
    (((range N).filter (fun v =>
      ∃ U ∈ Sl.powersetCard (tseq l), ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ +
      Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
  intro Sl
  set t := tseq l
  set s := tseq (l - 1)
  have ht_ge : 2 ≤ t := tseq_ge_two l (by omega)
  have hs_ge : 2 ≤ s := tseq_ge_two (l - 1) (by omega)
  have hS_spec : ∀ p ∈ Sl, p.Prime ∧ cutoffP M m l < (p : ℝ) ∧ (p : ℝ) ≤ cutoffP M m (l - 1) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hIoc, hpr⟩
    rcases mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact ⟨hpr, (Nat.floor_lt (by linarith)).mp hlo, (Nat.le_floor_iff (by linarith)).mp hhi⟩
  have hScard : (Sl.card : ℝ) ≤ cutoffP M m (l - 1) := by
    have hsub2 : Sl ⊆ Icc 1 ⌊cutoffP M m (l - 1)⌋₊ := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hIoc, hpr⟩
      exact mem_Icc.mpr ⟨hpr.one_le, (mem_Ioc.mp hIoc).2⟩
    have hle : Sl.card ≤ ⌊cutoffP M m (l - 1)⌋₊ := by
      have := card_le_card hsub2
      rw [Nat.card_Icc] at this
      omega
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
  have hbase := card_level_bound_of_card N m t Sl (cutoffP M m l) (cutoffP M m (l - 1))
    (cutoffP M m (l - 1)) hS_spec (by linarith) (by linarith) hScard
  have hfac_inv : (t.factorial : ℝ)⁻¹ ≤ (3 / (t : ℝ)) ^ t := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    rw [div_pow, le_div_iff₀ (pow_pos ht_pos t), inv_mul_eq_div, div_le_iff₀ hfac_pos]
    linarith [pow_le_factorial_mul_three_pow t]
  have hPl_eq : cutoffP M m l =
      (12 * (m : ℝ) / (t : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / (t : ℝ)) := by
    simp [cutoffP, show l ≠ 0 by omega, t]
  have hPlm_eq : cutoffP M m (l - 1) =
      (12 * (m : ℝ) / (s : ℝ)) * (2 : ℝ) ^ ((M : ℝ) / (s : ℝ)) := by
    simp [cutoffP, show l - 1 ≠ 0 by omega, s]
  have hmain_l : (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by
    have hstep1 : (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t ≤
        (6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l)) ^ t := by
      calc (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t
          ≤ (3 / (t : ℝ)) ^ t * (2 * (m : ℝ) / cutoffP M m l) ^ t :=
            mul_le_mul_of_nonneg_right hfac_inv (by positivity)
        _ = (3 / (t : ℝ) * (2 * (m : ℝ) / cutoffP M m l)) ^ t := (mul_pow _ _ _).symm
        _ = (6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l)) ^ t := by congr 1; ring
    have htPl : (t : ℝ) * cutoffP M m l = 12 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / (t : ℝ)) := by
      rw [hPl_eq]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp
    have hfrac : 6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ ((M : ℝ) / (t : ℝ)))⁻¹ := by
      rw [htPl]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hr0 : (2 : ℝ) ^ ((M : ℝ) / (t : ℝ)) ≠ 0 := by positivity
      field_simp; ring
    have hrpow_t : ((2 : ℝ) ^ ((M : ℝ) / (t : ℝ))) ^ t = (2 : ℝ) ^ M := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ ht0, Real.rpow_natCast]
    have hstep2 : (6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l)) ^ t =
        (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ M)⁻¹ := by
      rw [hfrac, mul_pow, inv_pow, hrpow_t]
    have hl_le_t : l ≤ t := by have := succ_le_tseq l; omega
    have hhalf_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hl_le_t
    have hcomb : (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t ≤
        (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by
      calc _ ≤ (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ M)⁻¹ := hstep1.trans_eq hstep2
        _ ≤ (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
    calc (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t
        = (N : ℝ) * ((t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t) := by ring
      _ ≤ (N : ℝ) * ((1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹) :=
        mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg N)
      _ = (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by ring
  have herr_l : (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t ≤
      Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
    have hratio_nat : 2 * t ≤ 3 * s := two_mul_tseq_le_three_mul l hl2
    have hratio : (t : ℝ) / (s : ℝ) ≤ 3 / 2 := by
      have hspos : (0 : ℝ) < (s : ℝ) := by positivity
      have hreal : 2 * (t : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hratio_nat
      rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hstep1 : (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t ≤
        ((8 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / (s : ℝ))) ^ t := by
      calc (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t
          ≤ (3 / (t : ℝ)) ^ t * ((m : ℝ) * cutoffP M m (l - 1)) ^ t :=
            mul_le_mul_of_nonneg_right hfac_inv (by positivity)
        _ = (3 / (t : ℝ) * ((m : ℝ) * cutoffP M m (l - 1))) ^ t := (mul_pow _ _ _).symm
        _ ≤ ((8 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / (s : ℝ))) ^ t := by
            apply pow_le_pow_left₀ (by positivity)
            rw [hPlm_eq]
            have hcoeff : 3 / (t : ℝ) * ((m : ℝ) * (12 * (m : ℝ) / (s : ℝ))) ≤
                (8 * (m : ℝ) / (t : ℝ)) ^ 2 := by
              have htpos : (0 : ℝ) < (t : ℝ) := by positivity
              have hspos : (0 : ℝ) < (s : ℝ) := by positivity
              have hts : 36 / ((t : ℝ) * (s : ℝ)) ≤ 64 / (t : ℝ) ^ 2 := by
                rw [div_le_div_iff₀ (mul_pos htpos hspos) (pow_pos htpos 2)]
                have hreal : 2 * (t : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast hratio_nat
                nlinarith [htpos]
              have hrew1 : 3 / (t : ℝ) * ((m : ℝ) * (12 * (m : ℝ) / (s : ℝ))) =
                  (m : ℝ) ^ 2 * (36 / ((t : ℝ) * (s : ℝ))) := by ring
              have hrew2 : (8 * (m : ℝ) / (t : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (64 / (t : ℝ) ^ 2) := by
                ring
              rw [hrew1, hrew2]
              exact mul_le_mul_of_nonneg_left hts (by positivity)
            calc 3 / (t : ℝ) * ((m : ℝ) * ((12 * (m : ℝ) / (s : ℝ)) *
                  (2 : ℝ) ^ ((M : ℝ) / (s : ℝ))))
                = (3 / (t : ℝ) * ((m : ℝ) * (12 * (m : ℝ) / (s : ℝ)))) *
                  (2 : ℝ) ^ ((M : ℝ) / (s : ℝ)) := by ring
              _ ≤ (8 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / (s : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hrpow_bound : ((2 : ℝ) ^ ((M : ℝ) / (s : ℝ))) ^ t ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hrew : (M : ℝ) / (s : ℝ) * (t : ℝ) = ((t : ℝ) / (s : ℝ)) * (M : ℝ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg M)
    have hexp_bound : ((8 * (m : ℝ) / (t : ℝ)) ^ 2) ^ t ≤ Real.exp (8 * (m : ℝ)) := by
      have h1 : 8 * (m : ℝ) / (t : ℝ) ≤ Real.exp (8 * (m : ℝ) / (t : ℝ) / Real.exp 1) :=
        self_le_exp_div_exp_one _
      rw [← pow_mul]
      calc (8 * (m : ℝ) / (t : ℝ)) ^ (2 * t)
          ≤ (Real.exp (8 * (m : ℝ) / (t : ℝ) / Real.exp 1)) ^ (2 * t) :=
            pow_le_pow_left₀ (by positivity) h1 (2 * t)
        _ = Real.exp (((2 * t : ℕ) : ℝ) * (8 * (m : ℝ) / (t : ℝ) / Real.exp 1)) :=
            (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (8 * (m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have ht0 : (t : ℝ) ≠ 0 := by positivity
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
            have hsimp : ((2 * t : ℕ) : ℝ) * (8 * (m : ℝ) / (t : ℝ) / Real.exp 1) =
                16 * (m : ℝ) / Real.exp 1 := by
              push_cast; field_simp; ring
            rw [hsimp, div_le_iff₀ he_pos]
            nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    calc (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t
        ≤ ((8 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ ((M : ℝ) / (s : ℝ))) ^ t := hstep1
      _ = ((8 * (m : ℝ) / (t : ℝ)) ^ 2) ^ t * ((2 : ℝ) ^ ((M : ℝ) / (s : ℝ))) ^ t :=
          mul_pow _ _ _
      _ ≤ Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) :=
          mul_le_mul hexp_bound hrpow_bound (by positivity) (by positivity)
  exact hbase.trans (add_le_add hmain_l herr_l)


private lemma level1_err_le_x (M : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hxpow : (2 : ℝ) ^ (63 * M) ≤ x ^ 25) :
    (2 : ℝ) ^ M * (2 : ℝ) ^ (2 * (3 * M / 4)) ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : 25 ≠ 0) hx0
  have h1 : ((2 : ℝ) ^ M * (2 : ℝ) ^ (2 * (3 * M / 4))) ^ 25 =
      (2 : ℝ) ^ (25 * M + 50 * (3 * M / 4)) := by
    rw [← pow_add, ← pow_mul]
    congr 1; ring
  rw [h1]
  have hexp : 25 * M + 50 * (3 * M / 4) ≤ 63 * M := by omega
  exact (pow_le_pow_right₀ (by norm_num) hexp).trans hxpow

private lemma tail_err_le_x (M m L : ℕ) (x : ℝ) (hx0 : 0 ≤ x)
    (hm5 : 5 ≤ m) (hmM : 675 * m ≤ M) (hLm : L ≤ m)
    (hxpow : (2 : ℝ) ^ (63 * M) ≤ x ^ 25) :
    (2 : ℝ) ^ M * ((L : ℝ) * Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ))) ≤ x := by
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp50 : (Real.exp (8 * (m : ℝ))) ^ 50 ≤ (2 : ℝ) ^ (650 * m) := by
    have h1 : (Real.exp (8 * (m : ℝ))) ^ 50 = (Real.exp 1) ^ (400 * m) := by
      have h8 : 8 * (m : ℝ) = ((8 * m : ℕ) : ℝ) * (1 : ℝ) := by push_cast; ring
      rw [h8, Real.exp_nat_mul, ← pow_mul]
      congr 1; ring
    rw [h1]
    calc (Real.exp 1) ^ (400 * m)
        ≤ (3 : ℝ) ^ (400 * m) := pow_le_pow_left₀ (Real.exp_pos 1).le he3 _
      _ = ((3 : ℝ) ^ 16) ^ (25 * m) := by rw [← pow_mul]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ 26) ^ (25 * m) := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (2 : ℝ) ^ (650 * m) := by rw [← pow_mul]; congr 1; ring
  have hL_sq : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
    have h1 : L * L ≤ m * m := Nat.mul_le_mul hLm hLm
    have h2 : m * m < 2 ^ m := sq_lt_two_pow m hm5
    have h3 : L * L ≤ 2 ^ m := le_trans h1 h2.le
    have h4 : ((L * L : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith [sq (L : ℝ)]
  have hL50 : (L : ℝ) ^ 50 ≤ (2 : ℝ) ^ (25 * m) := by
    calc (L : ℝ) ^ 50 = ((L : ℝ) ^ 2) ^ 25 := by ring
      _ ≤ ((2 : ℝ) ^ m) ^ 25 := pow_le_pow_left₀ (by positivity) hL_sq 25
      _ = (2 : ℝ) ^ (25 * m) := by rw [← pow_mul]; congr 1; ring
  have hLexp50 : ((L : ℝ) * Real.exp (8 * (m : ℝ))) ^ 50 ≤ (2 : ℝ) ^ M := by
    calc ((L : ℝ) * Real.exp (8 * (m : ℝ))) ^ 50
        = (L : ℝ) ^ 50 * (Real.exp (8 * (m : ℝ))) ^ 50 := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (25 * m) * (2 : ℝ) ^ (650 * m) :=
          mul_le_mul hL50 hexp50 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (675 * m) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
  have hrpow50 : ((2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ))) ^ 50 = (2 : ℝ) ^ (75 * M) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : (3 : ℝ) / 2 * (M : ℝ) * ((50 : ℕ) : ℝ) = ((75 * M : ℕ) : ℝ) := by push_cast; ring
    rw [h3, Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (by decide : 50 ≠ 0) hx0
  calc ((2 : ℝ) ^ M * ((L : ℝ) * Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)))) ^ 50
      = ((2 : ℝ) ^ M) ^ 50 * ((L : ℝ) * Real.exp (8 * (m : ℝ))) ^ 50 *
          ((2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ))) ^ 50 := by ring
    _ = (2 : ℝ) ^ (50 * M) * ((L : ℝ) * Real.exp (8 * (m : ℝ))) ^ 50 * (2 : ℝ) ^ (75 * M) := by
        rw [hrpow50, ← pow_mul]; congr 2; ring
    _ ≤ (2 : ℝ) ^ (50 * M) * (2 : ℝ) ^ M * (2 : ℝ) ^ (75 * M) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hLexp50 (by positivity)
    _ = ((2 : ℝ) ^ (63 * M)) ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; ring
    _ ≤ (x ^ 25) ^ 2 := pow_le_pow_left₀ (by positivity) hxpow 2
    _ = x ^ 50 := by ring

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  open Finset Filter OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1 in
  classical
  intro n hn
  obtain ⟨K0, hK0_200000, hK0_PL⟩ := exists_big_K0
  refine ⟨max (4 * n + 5) K0, 6, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5
  intro k hk hxk _hxk21
  set M := n * k
  set N := 2 * ⌊x⌋₊ + 5
  set m := M / 1000
  set y := m / 10
  set r := m / 10
  have hk_4n : 4 * n + 5 ≤ k := le_trans (le_max_left _ _) hk
  have hk_big : K0 ≤ k := le_trans (le_max_right _ _) hk
  have hM_big : K0 ≤ M := by
    calc K0 ≤ k := hk_big
      _ ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
  have hM_200000 : 200000 ≤ M := le_trans hK0_200000 hM_big
  have hm_ge : 200 ≤ m := by omega
  have hr_ge : 20 ≤ r := by omega
  have hy_ge : 20 ≤ y := by omega
  have hm_le_11y : m ≤ 11 * y := by omega
  have hy_sq : m < y * y := by nlinarith
  obtain ⟨L, hL1, hLr, htL_le, hr_le_12t⟩ := exists_cutoff_L r (by omega)
  have hL_le_m : L ≤ m := by omega
  have hm_lt_half : m < 2 ^ k / 2 := by
    have hsq : k * k < 2 ^ k := sq_lt_two_pow k (by omega)
    have h1 : 4 * M ≤ k * k := by dsimp [M]; nlinarith
    omega
  have hx_pow : (2 : ℝ) ^ (63 * M) ≤ x ^ 25 := by
    have h1 : (((2 : ℝ) ^ n) ^ k) ^ 63 = (2 : ℝ) ^ (63 * M) := by
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    rwa [h1] at hxk
  have hN_le : (N : ℝ) ≤ 3 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hcast : (N : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 := by push_cast [N]; ring
    linarith
  have hm_le_x : (m : ℝ) ≤ x := by
    have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m ≤ M by omega)
    have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h3 : ((2 : ℝ) ^ M) ^ 25 ≤ x ^ 25 := by
      have h3a : ((2 : ℝ) ^ M) ^ 25 = (2 : ℝ) ^ (25 * M) := by rw [← pow_mul]; congr 1; ring
      rw [h3a]
      exact (pow_le_pow_right₀ (by norm_num) (by omega : 25 * M ≤ 63 * M)).trans hx_pow
    have h4 : (2 : ℝ) ^ M ≤ x := le_of_pow_le_pow_left₀ (by decide : 25 ≠ 0) (by linarith) h3
    linarith
  have hP_ge12 : ∀ l, l ≤ L → 12 ≤ cutoffP M m l := by
    intro l hl
    by_cases hl0 : l = 0
    · subst hl0
      simp only [cutoffP, ↓reduceIte]
      have h12 : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      exact h12.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · simp only [cutoffP, hl0, ↓reduceIte]
      have htl_le_m : (tseq l : ℝ) ≤ (m : ℝ) := by
        have h1 : tseq l ≤ tseq L := tseq_mono hl
        exact_mod_cast (show tseq l ≤ m by omega)
      have htl_pos : (0 : ℝ) < (tseq l : ℝ) := by
        have := tseq_ge_two l (by omega)
        exact_mod_cast (by omega : 0 < tseq l)
      have h1 : 12 ≤ 12 * (m : ℝ) / (tseq l : ℝ) := by
        rw [le_div_iff₀ htl_pos]
        linarith
      have h2 : 1 ≤ (2 : ℝ) ^ ((M : ℝ) / (tseq l : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith
  have hPL_le_y : cutoffP M m L ≤ (y : ℝ) :=
    hK0_PL M m y r L hM_big rfl rfl rfl hL1 hr_le_12t
  have hP0_fl : ⌊cutoffP M m 0⌋₊ = 2 ^ (3 * M / 4) := by
    have : cutoffP M m 0 = ((2 ^ (3 * M / 4) : ℕ) : ℝ) := by simp [cutoffP]
    rw [this, Nat.floor_natCast]
  set bad := (range N).filter (fun v => ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j))
  set badLow := bad.filter (fun v =>
    ¬ (m / 10 ≤ ((Ioc (2 ^ (3 * M / 4)) (2 ^ M)).filter fun p =>
      p.Prime ∧ ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j).card))
  let Level0 := (range N).filter (fun v =>
    ∃ j ∈ Icc 1 m, ∃ p ∈ Ioc (2 ^ M) (N + m), p.Prime ∧ p ^ 2 ∣ v + j)
  let S : ℕ → Finset ℕ := fun l =>
    (Ioc ⌊cutoffP M m l⌋₊ ⌊cutoffP M m (l - 1)⌋₊).filter Nat.Prime
  let Level : ℕ → Finset ℕ := fun l => (range N).filter (fun v =>
    ∃ U ∈ (S l).powersetCard (tseq l), ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)
  have hbad_sub : badLow ⊆ Level0 ∪ (Icc 1 L).biUnion Level := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hv_bad, hv_low⟩
    rcases mem_filter.mp hv_bad with ⟨hvN, hcov_all⟩
    have hcov_m : ∀ j ∈ Icc 1 m, ¬ Squarefree (v + j) := by
      intro j hj
      apply hcov_all j
      rcases mem_Icc.mp hj with ⟨h1, h2⟩
      exact mem_Ioo.mpr ⟨by omega, by omega⟩
    obtain ⟨Pv, hPv_card, hPv_spec⟩ := exists_many_large_primes hy_sq hcov_m
    by_contra hnot
    rw [mem_union, mem_biUnion] at hnot
    push Not at hnot
    rcases hnot with ⟨hnot0, hnotL⟩
    have hPv_le_2M : ∀ p ∈ Pv, p ≤ 2 ^ M := by
      intro p hp
      by_contra hgt
      push Not at hgt
      rcases hPv_spec p hp with ⟨hp_pr, _, j, hj, hdvd⟩
      have hp_le_Nm : p ≤ N + m := by
        have h1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
        have h2 : p ^ 2 ≤ v + j := Nat.le_of_dvd (by have := (mem_Icc.mp hj).1; omega) hdvd
        have h3 : v < N := mem_range.mp hvN
        have h4 : j ≤ m := (mem_Icc.mp hj).2
        omega
      exact hnot0 (mem_filter.mpr ⟨hvN, j, hj, p, mem_Ioc.mpr ⟨hgt, hp_le_Nm⟩, hp_pr, hdvd⟩)
    set Pv_hi := Pv.filter (fun p => 2 ^ (3 * M / 4) < p)
    set Pv_lo := Pv.filter (fun p => ¬ 2 ^ (3 * M / 4) < p)
    have hPv_hi_sub : Pv_hi ⊆ (Ioc (2 ^ (3 * M / 4)) (2 ^ M)).filter
        (fun p => p.Prime ∧ ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpPv, hp_gt⟩
      rcases hPv_spec p hpPv with ⟨hp_pr, _, j, hj, hdvd⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, hPv_le_2M p hpPv⟩, hp_pr, j, hj, hdvd⟩
    have hPv_hi_lt : Pv_hi.card < m / 10 := by
      have h1 : Pv_hi.card ≤ ((Ioc (2 ^ (3 * M / 4)) (2 ^ M)).filter
          (fun p => p.Prime ∧ ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card :=
        card_le_card hPv_hi_sub
      omega
    have hPv_split : Pv_hi.card + Pv_lo.card = Pv.card :=
      card_filter_add_card_filter_not (s := Pv) (p := fun p => 2 ^ (3 * M / 4) < p)
    have hPv_lo_card : r ≤ Pv_lo.card := by omega
    have hPv_lo_le_P0 : ∀ p ∈ Pv_lo, p ≤ ⌊cutoffP M m 0⌋₊ := by
      intro p hp
      rw [hP0_fl]
      have := (mem_filter.mp hp).2
      omega
    have hPv_lo_gt_PL : ∀ p ∈ Pv_lo, ⌊cutoffP M m L⌋₊ < p := by
      intro p hp
      have hpy : y < p := (hPv_spec p (mem_filter.mp hp).1).2.1
      have h1 : ⌊cutoffP M m L⌋₊ ≤ y := Nat.floor_le_of_le hPL_le_y
      omega
    have hPv_lo_sub : Pv_lo ⊆ (Icc 1 L).biUnion (fun l => Pv_lo ∩ S l) := by
      intro p hp
      have hanti_fl : ∀ l, 1 ≤ l → l ≤ L → ⌊cutoffP M m l⌋₊ ≤ ⌊cutoffP M m (l - 1)⌋₊ := by
        intro l hl1 _
        exact Nat.floor_mono (cutoffP_anti M m hM_200000 rfl (l - 1) l (by omega))
      obtain ⟨l, hl, hmem⟩ := mem_Ioc_antitone_partition (fun l => ⌊cutoffP M m l⌋₊) L p
        hanti_fl (hPv_lo_gt_PL p hp) (hPv_lo_le_P0 p hp)
      exact mem_biUnion.mpr ⟨l, hl,
        mem_inter.mpr ⟨hp, mem_filter.mpr ⟨hmem, (hPv_spec p (mem_filter.mp hp).1).1⟩⟩⟩
    have hcap : ∀ l ∈ Icc 1 L, (Pv_lo ∩ S l).card ≤ tseq l - 1 := by
      intro l hl
      by_contra hge
      push Not at hge
      have hge' : tseq l ≤ (Pv_lo ∩ S l).card := by omega
      obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hge'
      have hUmem : U ∈ (S l).powersetCard (tseq l) :=
        mem_powersetCard.mpr ⟨hUsub.trans inter_subset_right, hUcard⟩
      have hvin : v ∈ Level l := by
        refine mem_filter.mpr ⟨hvN, U, hUmem, ?_⟩
        intro p hpU
        exact (hPv_spec p (mem_filter.mp ((hUsub.trans inter_subset_left) hpU)).1).2.2
      exact hnotL l hl hvin
    have htot : Pv_lo.card ≤ ∑ l ∈ Icc 1 L, (tseq l - 1) :=
      ((card_le_card hPv_lo_sub).trans card_biUnion_le).trans (sum_le_sum hcap)
    have hsum_le : ∑ l ∈ Icc 1 L, (tseq l - 1) ≤ 4 * tseq L := sum_tseq_sub_one_le L hL1
    omega
  have hLev0_bound : (2 : ℝ) ^ M * (Level0.card : ℝ) ≤ x :=
    level0_card_bound N M m x (by omega) rfl (by linarith)
  have hLev1_bound : ((Level 1).card : ℝ) ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ 1 * ((2 : ℝ) ^ M)⁻¹ + (2 : ℝ) ^ (2 * (3 * M / 4)) :=
    level1_card_bound N M m hM_200000 rfl (hP_ge12 1 hL1)
  have hLev_tail : ∀ l ∈ Icc 2 L,
      ((Level l).card : ℝ) ≤
        (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ +
        Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
    intro l hl
    rcases mem_Icc.mp hl with ⟨hl2, hlL⟩
    exact level_l_card_bound N M m l (by omega) hl2 (hP_ge12 l hlL) (hP_ge12 (l - 1) (by omega))
  have hIcc_split : Icc 1 L = insert 1 (Icc 2 L) := by
    ext l; simp only [mem_Icc, mem_insert]; omega
  have hsum_levels : (2 : ℝ) ^ M * ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) ≤ 5 * x := by
    have hsplit_sum : ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) =
        ((Level 1).card : ℝ) + ∑ l ∈ Icc 2 L, ((Level l).card : ℝ) := by
      rw [hIcc_split, sum_insert (by simp)]
    have htail_sum : ∑ l ∈ Icc 2 L, ((Level l).card : ℝ) ≤
        (∑ l ∈ Icc 2 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹) +
        (L : ℝ) * Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
      have h1 := sum_le_sum hLev_tail
      rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
      have hcard_le : ((Icc 2 L).card : ℝ) ≤ (L : ℝ) := by
        have : (Icc 2 L).card ≤ L := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      have herr_le : ((Icc 2 L).card : ℝ) * (Real.exp (8 * (m : ℝ)) *
          (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ))) ≤
          (L : ℝ) * Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      linarith
    have hmain_comb : (N : ℝ) * (1 / 2 : ℝ) ^ 1 * ((2 : ℝ) ^ M)⁻¹ +
        ∑ l ∈ Icc 2 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ ≤
        (N : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
      have hjoin : (N : ℝ) * (1 / 2 : ℝ) ^ 1 * ((2 : ℝ) ^ M)⁻¹ +
          ∑ l ∈ Icc 2 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ =
          ∑ l ∈ Icc 1 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by
        rw [hIcc_split, sum_insert (by simp)]
      rw [hjoin]
      have hfactor : ∑ l ∈ Icc 1 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ =
          (N : ℝ) * ((2 : ℝ) ^ M)⁻¹ * ∑ l ∈ Icc 1 L, (1 / 2 : ℝ) ^ l := by
        rw [mul_sum]; apply sum_congr rfl; intro l _; ring
      rw [hfactor]
      exact mul_le_of_le_one_right (by positivity) (sum_half_pow_Icc_le_one L)
    have hcomb1 : ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) ≤
        (N : ℝ) * ((2 : ℝ) ^ M)⁻¹ + (2 : ℝ) ^ (2 * (3 * M / 4)) +
        (L : ℝ) * Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ)) := by
      linarith
    have hcomb2 := mul_le_mul_of_nonneg_left hcomb1 (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
    have hcancel : (2 : ℝ) ^ M * ((N : ℝ) * ((2 : ℝ) ^ M)⁻¹) = (N : ℝ) := by
      have h2M0 : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp
    have herr1_le : (2 : ℝ) ^ M * (2 : ℝ) ^ (2 * (3 * M / 4)) ≤ x :=
      level1_err_le_x M x (by linarith) hx_pow
    have herr_tail_le :
        (2 : ℝ) ^ M * ((L : ℝ) * Real.exp (8 * (m : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 2 * (M : ℝ))) ≤ x :=
      tail_err_le_x M m L x (by linarith) (by omega) (by omega) hL_le_m hx_pow
    rw [mul_add, mul_add, hcancel] at hcomb2
    linarith
  have hbad_card : (badLow.card : ℝ) ≤ (Level0.card : ℝ) + ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) := by
    have hnat : badLow.card ≤ Level0.card + ∑ l ∈ Icc 1 L, (Level l).card := by
      calc badLow.card
          ≤ (Level0 ∪ (Icc 1 L).biUnion Level).card := card_le_card hbad_sub
        _ ≤ Level0.card + ((Icc 1 L).biUnion Level).card := card_union_le _ _
        _ ≤ Level0.card + ∑ l ∈ Icc 1 L, (Level l).card := Nat.add_le_add_left card_biUnion_le _
    exact_mod_cast hnat
  have hgoal_eq : ((2 : ℝ) ^ n) ^ k = (2 : ℝ) ^ M := by rw [← pow_mul]
  have hfinal := mul_le_mul_of_nonneg_left hbad_card (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
  rw [mul_add] at hfinal
  have hmain : ((2 : ℝ) ^ n) ^ k * (badLow.card : ℝ) ≤ 6 * x := by
    rw [hgoal_eq]
    linarith
  convert hmain using 2
