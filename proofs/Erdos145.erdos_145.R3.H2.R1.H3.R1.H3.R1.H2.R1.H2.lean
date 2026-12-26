import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Proof of H2: small-prime sieve (p <= H / 4), witness prime and cofactor injectivity,
cube-root lower bound H^3 <= 100 * v, very-large-prime removal (p^2 * H > 256 * v),
and elementary Chebyshev upper bound on pi(2^10 * H) via central binomial coefficients.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2

open Filter Finset Classical
open scoped Topology BigOperators

/-- Number of multiples of `d` in `(v, v + H]` is at most `H / d + 1`. -/
private lemma multiples_card_le (v H d : ℕ) (hd : 0 < d) :
    ((Ioc v (v + H)).filter (fun u => d ∣ u)).card ≤ H / d + 1 := by
  let f : ℕ → ℕ := fun u => (u - (v + 1)) / d
  have hmaps : ∀ u ∈ (Ioc v (v + H)).filter (fun u => d ∣ u), f u ∈ range (H / d + 1) := by
    intro u hu
    rw [mem_filter, mem_Ioc] at hu
    rw [mem_range]
    have hle : u - (v + 1) ≤ H := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  have hinj : Set.InjOn f ((Ioc v (v + H)).filter (fun u => d ∣ u)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_coe, mem_filter, mem_Ioc] at hu₁ hu₂
    obtain ⟨a, rfl⟩ := hu₁.2
    obtain ⟨b, rfl⟩ := hu₂.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hab : a + 1 ≤ b := by
        by_contra h
        have hba : b ≤ a := by omega
        have : d * b ≤ d * a := Nat.mul_le_mul_left d hba
        omega
      have hstep : d * a - (v + 1) + d ≤ d * b - (v + 1) := by
        have hmul : d * a + d ≤ d * b := by
          calc
            d * a + d = d * (a + 1) := by ring
            _ ≤ d * b := Nat.mul_le_mul_left d hab
        omega
      have hdiv : (d * a - (v + 1)) / d + 1 ≤ (d * b - (v + 1)) / d := by
        calc
          (d * a - (v + 1)) / d + 1 = (d * a - (v + 1) + d) / d := by
            rw [Nat.add_div_right _ hd]
          _ ≤ (d * b - (v + 1)) / d := Nat.div_le_div_right hstep
      dsimp only [f] at heq
      omega
    · have hba : b + 1 ≤ a := by
        by_contra h
        have hab : a ≤ b := by omega
        have : d * a ≤ d * b := Nat.mul_le_mul_left d hab
        omega
      have hstep : d * b - (v + 1) + d ≤ d * a - (v + 1) := by
        have hmul : d * b + d ≤ d * a := by
          calc
            d * b + d = d * (b + 1) := by ring
            _ ≤ d * a := Nat.mul_le_mul_left d hba
        omega
      have hdiv : (d * b - (v + 1)) / d + 1 ≤ (d * a - (v + 1)) / d := by
        calc
          (d * b - (v + 1)) / d + 1 = (d * b - (v + 1) + d) / d := by
            rw [Nat.add_div_right _ hd]
          _ ≤ (d * a - (v + 1)) / d := Nat.div_le_div_right hstep
      dsimp only [f] at heq
      omega
  calc
    ((Ioc v (v + H)).filter (fun u => d ∣ u)).card
        ≤ (range (H / d + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = H / d + 1 := Finset.card_range _

/-- Telescoping upper bound for sums of reciprocals of odd squares starting at 9. -/
private lemma sum_inv_sq_odd_le (n : ℕ) :
    ∑ i ∈ range n, (1 : ℝ) / ((2 * (i + 4) + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / 14 - 1 / (2 * ((2 * (n + 3) + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (2 * (k + 3) + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (2 * (k + 4) + 1 : ℕ) := by positivity
    have hstep :
        (1 : ℝ) / ((2 * (k + 4) + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (2 * ((2 * (k + 3) + 1 : ℕ) : ℝ)) -
            1 / (2 * ((2 * (k + 4) + 1 : ℕ) : ℝ)) := by
      have hdiff :
          1 / (2 * ((2 * (k + 3) + 1 : ℕ) : ℝ)) -
            1 / (2 * ((2 * (k + 4) + 1 : ℕ) : ℝ)) =
            1 / (((2 * (k + 3) + 1 : ℕ) : ℝ) * ((2 * (k + 4) + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff]
      apply one_div_le_one_div_of_le (mul_pos hpos1 hpos2)
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ hpos2.le
      exact_mod_cast (show 2 * (k + 3) + 1 ≤ 2 * (k + 4) + 1 by omega)
    linarith only [ih, hstep]

/-- Elementary upper bound `sum_{p <= B} 1 / p^2 <= 1 / 2`. -/
private lemma sum_inv_sq_primes_le (B : ℕ) :
    ∑ p ∈ (range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
  let S1 : Finset ℕ := {2, 3, 5, 7}
  let S2 : Finset ℕ := (range B).image (fun i => 2 * (i + 4) + 1)
  have hsub : (range (B + 1)).filter Nat.Prime ⊆ S1 ∪ S2 := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases h2 : p = 2
    · left; simp [S1, h2]
    by_cases h3 : p = 3
    · left; simp [S1, h3]
    by_cases h5 : p = 5
    · left; simp [S1, h5]
    by_cases h7 : p = 7
    · left; simp [S1, h7]
    right
    rw [mem_image]
    have hp2 : 2 ≤ p := hp.2.two_le
    have hodd : p % 2 = 1 := by
      rcases hp.2.eq_two_or_odd with rfl | h
      · exact absurd rfl h2
      · exact h
    have hge9 : 9 ≤ p := by
      by_contra hlt
      have : p = 4 ∨ p = 6 ∨ p = 8 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    refine ⟨(p - 9) / 2, mem_range.mpr (by omega), ?_⟩
    omega
  have h1 :
      ∑ p ∈ (range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 :
      ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 := by
    have hui := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)
    have hnn : 0 ≤ ∑ p ∈ S1 ∩ S2, (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith only [hui, hnn]
  have hS1 : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ^ 2 = 1 / 4 + 1 / 9 + 1 / 25 + 1 / 49 := by
    simp only [S1]
    norm_num
  have hS2 : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 14 := by
    have himg :
        ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 =
          ∑ i ∈ range B, (1 : ℝ) / ((2 * (i + 4) + 1 : ℕ) : ℝ) ^ 2 := by
      apply Finset.sum_image
      intro a _ b _ hab
      dsimp only at hab
      omega
    rw [himg]
    have hodd := sum_inv_sq_odd_le B
    have hpos : (0 : ℝ) ≤ 1 / (2 * ((2 * (B + 3) + 1 : ℕ) : ℝ)) := by positivity
    linarith only [hodd, hpos]
  linarith only [h1, h2, hS1, hS2]

/-- Crude prime counting bound `pi(B) <= B / 2 + 2` via odd integers. -/
private lemma card_primes_le (B : ℕ) :
    ((range (B + 1)).filter Nat.Prime).card ≤ B / 2 + 2 := by
  let S : Finset ℕ := insert 2 ((range (B / 2 + 1)).image (fun i => 2 * i + 1))
  have hsub : (range (B + 1)).filter Nat.Prime ⊆ S := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_insert]
    rcases hp.2.eq_two_or_odd with rfl | hodd
    · left; rfl
    · right
      rw [mem_image]
      refine ⟨p / 2, mem_range.mpr (by omega), by omega⟩
  calc
    ((range (B + 1)).filter Nat.Prime).card ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((range (B / 2 + 1)).image (fun i => 2 * i + 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (range (B / 2 + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = B / 2 + 2 := by rw [Finset.card_range]

/-- At most `(3/4) * H` elements of `(v, v + H]` are divisible by `p^2` for a prime `p <= H / 4`. -/
private lemma card_small_primes_covered (v H : ℕ) (hH : 16 ≤ H) :
    (((Ioc v (v + H)).filter
      (fun u => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ u)).card : ℝ) ≤
        (3 / 4 : ℝ) * (H : ℝ) := by
  let Pset := (range (H / 4 + 1)).filter Nat.Prime
  let small := (Ioc v (v + H)).filter (fun u => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ u)
  have hsub : small ⊆ Pset.biUnion (fun p => (Ioc v (v + H)).filter (fun u => p ^ 2 ∣ u)) := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨huI, p, hp, hple, hdvd⟩ := hu
    rw [mem_biUnion]
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, mem_filter.mpr ⟨huI, hdvd⟩⟩
  have hcard : small.card ≤ ∑ p ∈ Pset, (H / p ^ 2 + 1) := by
    calc
      small.card ≤ (Pset.biUnion (fun p => (Ioc v (v + H)).filter (fun u => p ^ 2 ∣ u))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Pset, ((Ioc v (v + H)).filter (fun u => p ^ 2 ∣ u)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Pset, (H / p ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp_pos : 0 < p ^ 2 := pow_pos (mem_filter.mp hp).2.pos 2
        exact multiples_card_le v H (p ^ 2) hp_pos
  have hreal : (small.card : ℝ) ≤ ∑ p ∈ Pset, ((H : ℝ) / (p : ℝ) ^ 2 + 1) := by
    have hc : (small.card : ℝ) ≤ ∑ p ∈ Pset, ((H / p ^ 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    refine hc.trans (Finset.sum_le_sum fun p hp => ?_)
    push_cast
    have hdiv : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) ^ 2 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
        have := (mem_filter.mp hp).2.pos
        positivity
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self H (p ^ 2)
    linarith only [hdiv]
  have hsum :
      ∑ p ∈ Pset, ((H : ℝ) / (p : ℝ) ^ 2 + 1) =
        (H : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) + (Pset.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hinv := sum_inv_sq_primes_le (H / 4)
  have hcnt : (Pset.card : ℝ) ≤ (H : ℝ) / 8 + 2 := by
    have hc := card_primes_le (H / 4)
    have hcr : (Pset.card : ℝ) ≤ ((H / 4 / 2 + 2 : ℕ) : ℝ) := by exact_mod_cast hc
    have h8 : ((H / 4 / 2 : ℕ) : ℝ) ≤ (H : ℝ) / 8 := by
      rw [Nat.div_div_eq_div_mul]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast Nat.div_mul_le_self H 8
    push_cast at hcr
    linarith only [hcr, h8]
  have hH16 : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := by linarith only [hH16]
  have hmul : (H : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) ≤ (H : ℝ) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hinv hH0
  linarith only [hreal, hsum, hcnt, hH16, hmul]

/-- Every prime in `(m, 2*m]` divides `choose (2*m) m`. -/
private lemma prime_dvd_centralBinom {m p : ℕ} (hp : p.Prime) (hgt : m < p) (hle : p ≤ 2 * m) :
    p ∣ Nat.choose (2 * m) m := by
  have hfac : Nat.choose (2 * m) m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    exact h
  have hdvd_2m : p ∣ (2 * m).factorial := hp.dvd_factorial.mpr hle
  have hndvd_m : ¬ p ∣ m.factorial := by
    rw [hp.dvd_factorial]
    omega
  rw [← hfac] at hdvd_2m
  rcases hp.dvd_mul.mp hdvd_2m with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact h3
    · exact absurd h4 hndvd_m
  · exact absurd h2 hndvd_m

/-- Dyadic Chebyshev prime counting bound: `j * pi(2^j, 2^(j+1)] <= 2^(j+1)`. -/
private lemma dyadic_primes_card_bound (j : ℕ) :
    j * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  let S : Finset ℕ := (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * 2 ^ j) (2 ^ j) := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_filter.mp hp).2.prime
    · intro p hp
      rw [mem_filter, mem_Ioc] at hp
      have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rw [h2] at hp
      exact prime_dvd_centralBinom hp.2 hp.1.1 hp.1.2
  have hchoose_pos : 0 < Nat.choose (2 * 2 ^ j) (2 ^ j) :=
    Nat.choose_pos (by omega)
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ (2 * 2 ^ j) := by
    have h1 : ∏ p ∈ S, p ≤ Nat.choose (2 * 2 ^ j) (2 ^ j) :=
      Nat.le_of_dvd hchoose_pos hdvd
    have h2 : Nat.choose (2 * 2 ^ j) (2 ^ j) ≤ ∑ k ∈ range (2 * 2 ^ j + 1), Nat.choose (2 * 2 ^ j) k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at h2
    exact h1.trans h2
  have hpow_le : (2 ^ j) ^ S.card ≤ ∏ p ∈ S, p := by
    calc
      (2 ^ j) ^ S.card = ∏ _p ∈ S, 2 ^ j := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hpow2 : 2 ^ (j * S.card) ≤ 2 ^ (2 ^ (j + 1)) := by
    have h1 : 2 ^ (j * S.card) = (2 ^ j) ^ S.card := by rw [pow_mul]
    have h2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [h1, ← h2]
    exact hpow_le.trans hprod_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2

/-- Elementary sum of powers of 2: `sum_{j < n} 2^(j+1) <= 2^(n+1)`. -/
private lemma sum_two_pow_succ_le (n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega

/-- Chebyshev upper bound on `pi(2^10 * H)` when `2^20 <= Nat.log 2 H`. -/
private lemma chebyshev_prime_upper (H : ℕ) (hlogH : 2 ^ 20 ≤ Nat.log 2 H) :
    32 * ((range (2 ^ 10 * H + 1)).filter Nat.Prime).card ≤ H := by
  have hH_pos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    rw [hH0, Nat.log_zero_right] at hlogH
    omega
  let Y : ℕ := 2 ^ 10 * H
  let K : ℕ := Nat.log 2 Y
  have hY_pos : 0 < Y := Nat.mul_pos (by decide) hH_pos
  have h2K_le : 2 ^ K ≤ Y := Nat.pow_log_le_self 2 hY_pos.ne'
  have hY_lt : Y < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Y
  have hK_ge : 2 ^ 20 ≤ K :=
    hlogH.trans (Nat.log_mono_right (Nat.le_mul_of_pos_left H (by decide)))
  let half : ℕ := K / 2
  have hhalf_ge : 2 ^ 19 ≤ half := by omega
  let P_all : Finset ℕ := (range (Y + 1)).filter Nat.Prime
  let P_lo : Finset ℕ := range (2 ^ half + 1)
  let J : Finset ℕ := Ico half (K + 1)
  have hsub : P_all ⊆ P_lo ∪ J.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases hle : p ≤ 2 ^ half
    · left; exact mem_range.mpr (by omega)
    · right
      have hp_gt : 2 ^ half < p := Nat.lt_of_not_le hle
      have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp_gt
      let j : ℕ := Nat.log 2 (p - 1)
      have hp1_pos : 0 < p - 1 := by
        have h1 : 1 ≤ 2 ^ half := Nat.one_le_pow _ _ (by decide)
        omega
      have hj_le : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos.ne'
      have hj_lt : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
      have hj_ge_half : half ≤ j :=
        Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
      have hj_lt_K1 : j < K + 1 := by
        have hp_le_Y : p - 1 < 2 ^ (K + 1) := by omega
        by_contra hge
        have hK1_le : K + 1 ≤ j := by omega
        have : 2 ^ (K + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hK1_le
        omega
      rw [mem_biUnion]
      exact ⟨j, mem_Ico.mpr ⟨hj_ge_half, hj_lt_K1⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp.2⟩⟩
  have hcard : P_all.card ≤ (2 ^ half + 1) +
      ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
    calc
      P_all.card ≤ (P_lo ∪ J.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_le_card hsub
      _ ≤ P_lo.card + (J.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)).card :=
        Finset.card_union_le _ _
      _ ≤ (2 ^ half + 1) + ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_hi : half * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (K + 2) := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ J, half * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
          ≤ ∑ j ∈ J, j * ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card := by
            apply Finset.sum_le_sum
            intro j hj
            exact Nat.mul_le_mul_right _ (mem_Ico.mp hj).1
      _ ≤ ∑ j ∈ J, 2 ^ (j + 1) := by
            apply Finset.sum_le_sum
            intro j _
            exact dyadic_primes_card_bound j
      _ ≤ ∑ j ∈ range (K + 1), 2 ^ (j + 1) := by
            apply Finset.sum_le_sum_of_subset
            intro j hj
            exact mem_range.mpr (mem_Ico.mp hj).2
      _ ≤ 2 ^ (K + 2) := sum_two_pow_succ_le (K + 1)
  have hhi_bound : 64 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ H := by
    have h1 : 2 ^ 19 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 4 * Y := by
      have h2K4 : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_succ, pow_succ]; ring
      calc
        2 ^ 19 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card
            ≤ half * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
              Nat.mul_le_mul_right _ hhalf_ge
        _ ≤ 2 ^ (K + 2) := hsum_hi
        _ = 4 * 2 ^ K := h2K4
        _ ≤ 4 * Y := Nat.mul_le_mul_left 4 h2K_le
    have h4Y : 4 * Y = 2 ^ 12 * H := by dsimp only [Y]; ring
    rw [h4Y] at h1
    have h19 : 2 ^ 19 = 2 ^ 12 * 128 := by norm_num
    rw [h19] at h1
    have h128 : 128 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ H := by
      have : 2 ^ 12 * (128 * ∑ j ∈ J, ((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) ≤ 2 ^ 12 * H := by
        linarith only [h1]
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    omega
  have hlo_bound : 64 * (2 ^ half + 1) ≤ H := by
    have hsub_exp : half + 17 ≤ K := by omega
    have hpow : 2 ^ (half + 17) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hsub_exp
    have hpow2 : 2 ^ (half + 17) = 2 ^ 17 * 2 ^ half := by rw [pow_add]; ring
    have hleY : 2 ^ 17 * 2 ^ half ≤ 2 ^ 10 * H := by
      calc
        2 ^ 17 * 2 ^ half = 2 ^ (half + 17) := hpow2.symm
        _ ≤ 2 ^ K := hpow
        _ ≤ Y := h2K_le
    have h128 : 128 * 2 ^ half ≤ H := by
      have h17 : 2 ^ 17 = 2 ^ 10 * 128 := by norm_num
      rw [h17] at hleY
      have : 2 ^ 10 * (128 * 2 ^ half) ≤ 2 ^ 10 * H := by linarith only [hleY]
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hhalf_pos : 1 ≤ 2 ^ half := Nat.one_le_pow _ _ (by decide)
    omega
  change 32 * P_all.card ≤ H
  linarith only [hcard, hhi_bound, hlo_bound]

/-- Main extraction theorem proving H2. -/
private lemma extract_witness_primes {v H : ℕ} (hlogH : 2 ^ 20 ≤ Nat.log 2 H)
    (hcov : ∀ u ∈ Ioc v (v + H), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u) :
    let witnessPrimes := (range (v + H + 1)).filter
      (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
    H ^ 3 ≤ 100 * v ∧
      H ≤ 6 * (witnessPrimes.filter (fun p => 2 ^ 10 * H < p ∧ p ^ 2 * H ≤ 256 * v)).card := by
  have hH_pos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    rw [hH0, Nat.log_zero_right] at hlogH
    omega
  have hH100 : 100 ≤ H := by
    have h7 : 7 ≤ Nat.log 2 H := by omega
    have h1 : 2 ^ 7 ≤ 2 ^ Nat.log 2 H := Nat.pow_le_pow_right (by decide) h7
    have h2 : 2 ^ Nat.log 2 H ≤ H := Nat.pow_log_le_self 2 hH_pos.ne'
    have h3 : 100 ≤ 2 ^ 7 := by decide
    omega
  have hH16 : 16 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  let smallPred : ℕ → Prop := fun u => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ u
  let S : Finset ℕ := (Ioc v (v + H)).filter (fun u => ¬ smallPred u)
  let small : Finset ℕ := (Ioc v (v + H)).filter smallPred
  have hsplit : small.card + S.card = H := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Ioc v (v + H)) (p := smallPred)
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h1
    exact h1
  have hS_card : (H : ℝ) / 4 ≤ (S.card : ℝ) := by
    have hsm := card_small_primes_covered v H hH16
    have hsum : (small.card : ℝ) + (S.card : ℝ) = (H : ℝ) := by exact_mod_cast hsplit
    linarith only [hsm, hsum]
  have hbig : ∀ u ∈ S, ∃ p : ℕ, p.Prime ∧ H / 4 < p ∧ p ^ 2 ∣ u := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨p, hp, hdvd⟩ := hcov u hu.1
    refine ⟨p, hp, ?_, hdvd⟩
    by_contra hle
    exact hu.2 ⟨p, hp, by omega, hdvd⟩
  let p : ℕ → ℕ := fun u => if hu : u ∈ S then Classical.choose (hbig u hu) else 0
  let q : ℕ → ℕ := fun u => u / (p u) ^ 2
  have hp_spec : ∀ u ∈ S, (p u).Prime ∧ H / 4 < p u ∧ (p u) ^ 2 ∣ u := by
    intro u hu
    simpa [p, hu] using Classical.choose_spec (hbig u hu)
  have hu_eq : ∀ u ∈ S, u = (p u) ^ 2 * q u := by
    intro u hu
    exact (Nat.mul_div_cancel' (hp_spec u hu).2.2).symm
  have hq_pos : ∀ u ∈ S, 1 ≤ q u := by
    intro u hu
    have hu_pos : 0 < u := by
      have := (mem_Ioc.mp (mem_filter.mp hu).1).1
      omega
    have heq := hu_eq u hu
    by_contra h0
    have : q u = 0 := by omega
    rw [this, mul_zero] at heq
    omega
  have hp_inj : Set.InjOn p S := by
    intro u1 hu1 u2 hu2 heq
    rw [mem_coe] at hu1 hu2
    have h1 := hp_spec u1 hu1
    have h2 := hp_spec u2 hu2
    have hI1 := mem_Ioc.mp (mem_filter.mp hu1).1
    have hI2 := mem_Ioc.mp (mem_filter.mp hu2).1
    have hd1 : (p u1) ^ 2 ∣ u1 := h1.2.2
    have hd2 : (p u1) ^ 2 ∣ u2 := by rw [heq]; exact h2.2.2
    have hp_sq_gt : H < (p u1) ^ 2 := by
      have h4 : H < 4 * p u1 := by omega
      have hp4 : 4 < p u1 := by omega
      nlinarith only [h4, hp4]
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hab : a + 1 ≤ b := by
        by_contra h
        have hba : b ≤ a := by omega
        have : (p u1) ^ 2 * b ≤ (p u1) ^ 2 * a := Nat.mul_le_mul_left _ hba
        omega
      have : u1 + (p u1) ^ 2 ≤ u2 := by
        have := Nat.mul_le_mul_left ((p u1) ^ 2) hab
        nlinarith only [ha, hb, this]
      omega
    · have hba : b + 1 ≤ a := by
        by_contra h
        have hab : a ≤ b := by omega
        have : (p u1) ^ 2 * a ≤ (p u1) ^ 2 * b := Nat.mul_le_mul_left _ hab
        omega
      have : u2 + (p u1) ^ 2 ≤ u1 := by
        have := Nat.mul_le_mul_left ((p u1) ^ 2) hba
        nlinarith only [ha, hb, this]
      omega
  have hq_inj : Set.InjOn q S := by
    intro u1 hu1 u2 hu2 heq
    rw [mem_coe] at hu1 hu2
    have h1 := hp_spec u1 hu1
    have h2 := hp_spec u2 hu2
    have hI1 := mem_Ioc.mp (mem_filter.mp hu1).1
    have hI2 := mem_Ioc.mp (mem_filter.mp hu2).1
    have hq1 := hq_pos u1 hu1
    have hu1_eq := hu_eq u1 hu1
    have hu2_eq := hu_eq u2 hu2
    by_contra hne
    have hpne : p u1 ≠ p u2 := by
      intro hp_eq
      rw [hu1_eq, hu2_eq, hp_eq, heq] at hne
      exact hne rfl
    have hodd1 : p u1 % 2 = 1 := by
      rcases h1.1.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    have hodd2 : p u2 % 2 = 1 := by
      rcases h2.1.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · have hgap : p u1 + 2 ≤ p u2 := by omega
      have hsq : (p u1) ^ 2 + (4 * p u1 + 4) ≤ (p u2) ^ 2 := by nlinarith only [hgap]
      have hmul : (p u1) ^ 2 * q u1 + (4 * p u1 + 4) * q u1 ≤ (p u2) ^ 2 * q u2 := by
        rw [← heq, ← Nat.add_mul]
        exact Nat.mul_le_mul_right (q u1) hsq
      have hstep : 4 * p u1 + 4 ≤ (4 * p u1 + 4) * q u1 := Nat.le_mul_of_pos_right _ hq1
      omega
    · have hgap : p u2 + 2 ≤ p u1 := by omega
      have hsq : (p u2) ^ 2 + (4 * p u2 + 4) ≤ (p u1) ^ 2 := by nlinarith only [hgap]
      have hmul : (p u2) ^ 2 * q u2 + (4 * p u2 + 4) * q u2 ≤ (p u1) ^ 2 * q u1 := by
        rw [heq, ← Nat.add_mul]
        exact Nat.mul_le_mul_right (q u2) hsq
      have hq2 : 1 ≤ q u2 := by omega
      have hstep : 4 * p u2 + 4 ≤ (4 * p u2 + 4) * q u2 := Nat.le_mul_of_pos_right _ hq2
      omega
  have hv_lo_nat : H ^ 3 ≤ 100 * v := by
    let Qmax := (v + H) / (H / 4 + 1) ^ 2
    have hmaps : ∀ u ∈ S, q u ∈ Icc 1 Qmax := by
      intro u hu
      rw [mem_Icc]
      refine ⟨hq_pos u hu, ?_⟩
      have h1 := hp_spec u hu
      have hI := mem_Ioc.mp (mem_filter.mp hu).1
      have hmul : (H / 4 + 1) ^ 2 * q u ≤ v + H := by
        have hpge : (H / 4 + 1) ^ 2 ≤ (p u) ^ 2 := Nat.pow_le_pow_left h1.2.1 2
        calc
          (H / 4 + 1) ^ 2 * q u ≤ (p u) ^ 2 * q u := Nat.mul_le_mul_right _ hpge
          _ = u := (hu_eq u hu).symm
          _ ≤ v + H := hI.2
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have hSc : S.card ≤ Qmax := by
      calc
        S.card ≤ (Icc 1 Qmax).card := Finset.card_le_card_of_injOn q hmaps hq_inj
        _ = Qmax := by simp
    have hQreal : (Qmax : ℝ) ≤ 16 * ((v : ℝ) + (H : ℝ)) / (H : ℝ) ^ 2 := by
      have hdiv : (Qmax : ℝ) ≤ ((v + H : ℕ) : ℝ) / ((H / 4 + 1 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (v + H) ((H / 4 + 1) ^ 2)
      have hden : (H : ℝ) / 4 ≤ ((H / 4 + 1 : ℕ) : ℝ) := by
        have hnat : H ≤ 4 * (H / 4 + 1) := by omega
        have : (H : ℝ) ≤ 4 * ((H / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [this]
      have hden_sq : (H : ℝ) ^ 2 / 16 ≤ ((H / 4 + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith only [hden, hHpos]
      calc
        (Qmax : ℝ) ≤ ((v : ℝ) + (H : ℝ)) / ((H / 4 + 1 : ℕ) : ℝ) ^ 2 := by
          simpa [Nat.cast_add] using hdiv
        _ ≤ ((v : ℝ) + (H : ℝ)) / ((H : ℝ) ^ 2 / 16) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
        _ = 16 * ((v : ℝ) + (H : ℝ)) / (H : ℝ) ^ 2 := by field_simp
    have hSc_real : (H : ℝ) / 4 ≤ 16 * ((v : ℝ) + (H : ℝ)) / (H : ℝ) ^ 2 :=
      hS_card.trans ((by exact_mod_cast hSc : (S.card : ℝ) ≤ (Qmax : ℝ)).trans hQreal)
    have h64 : (H : ℝ) ^ 3 ≤ 64 * ((v : ℝ) + (H : ℝ)) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) ^ 2)).mp hSc_real
      linarith only [this, show (H : ℝ) / 4 * (H : ℝ) ^ 2 = (H : ℝ) ^ 3 / 4 by ring]
    have hH100_r : (100 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH100
    have hHsq : (10000 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH100_r]
    have h64H : 64 * (H : ℝ) ≤ (H : ℝ) ^ 3 / 4 := by nlinarith only [hHsq, hHpos]
    have hv_r : (H : ℝ) ^ 3 ≤ 100 * (v : ℝ) := by linarith only [h64, h64H]
    exact_mod_cast hv_r
  refine ⟨hv_lo_nat, ?_⟩
  have hH_le_v : H ≤ v := by
    have hsq : 100 ≤ H * H := by nlinarith only [hH100]
    have h1 : 100 * H ≤ H ^ 3 := by nlinarith only [hsq, hH100]
    omega
  let Slarge : Finset ℕ := S.filter (fun u => 256 * v < (p u) ^ 2 * H)
  let Smid : Finset ℕ := S.filter (fun u => (p u) ^ 2 * H ≤ 256 * v)
  have hSlarge_card : Slarge.card ≤ H / 128 := by
    have hmaps : ∀ u ∈ Slarge, q u ∈ Icc 1 (H / 128) := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_Icc]
      refine ⟨hq_pos u hu.1, ?_⟩
      have hI := mem_Ioc.mp (mem_filter.mp hu.1).1
      have hu2v : u ≤ 2 * v := by omega
      have hfac := hu_eq u hu.1
      have hmul : (p u) ^ 2 * H * (128 * q u) < (p u) ^ 2 * H * H := by
        calc
          (p u) ^ 2 * H * (128 * q u) = 128 * H * ((p u) ^ 2 * q u) := by ring
          _ = 128 * H * u := by rw [← hfac]
          _ ≤ 128 * H * (2 * v) := Nat.mul_le_mul_left _ hu2v
          _ = (256 * v) * H := by ring
          _ < ((p u) ^ 2 * H) * H := Nat.mul_lt_mul_of_pos_right hu.2 (by omega)
      have hpH_pos : 0 < (p u) ^ 2 * H := by
        have := (hp_spec u hu.1).1.pos
        positivity
      have hq128 : 128 * q u < H := Nat.lt_of_mul_lt_mul_left hmul
      omega
    have hinj : Set.InjOn q Slarge := hq_inj.mono (by intro u hu; exact (mem_filter.mp hu).1)
    calc
      Slarge.card ≤ (Icc 1 (H / 128)).card := Finset.card_le_card_of_injOn q hmaps hinj
      _ = H / 128 := by simp
  let witnessPrimes : Finset ℕ := (range (v + H + 1)).filter
    (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
  let P_cheb : Finset ℕ := (range (2 ^ 10 * H + 1)).filter Nat.Prime
  let P_good : Finset ℕ := witnessPrimes.filter (fun p => 2 ^ 10 * H < p ∧ p ^ 2 * H ≤ 256 * v)
  have himg_sub : Smid.image p ⊆ P_cheb ∪ P_good := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [mem_filter] at hu
    have hsp := hp_spec u hu.1
    have hI := mem_Ioc.mp (mem_filter.mp hu.1).1
    have hp_le_u : p u ≤ u := by
      have hu_pos : 0 < u := by omega
      have h1 : p u ≤ (p u) ^ 2 := Nat.le_self_pow (by decide) (p u)
      have h2 : (p u) ^ 2 ≤ u := Nat.le_of_dvd hu_pos hsp.2.2
      omega
    have hpW : p u ∈ witnessPrimes := by
      rw [mem_filter, mem_range]
      exact ⟨by omega, hsp.1, u, (mem_filter.mp hu.1).1, hsp.2.2⟩
    rw [mem_union]
    by_cases hle : p u ≤ 2 ^ 10 * H
    · left; exact mem_filter.mpr ⟨mem_range.mpr (by omega), hsp.1⟩
    · right; exact mem_filter.mpr ⟨hpW, Nat.lt_of_not_le hle, hu.2⟩
  have hSmid_eq : (Smid.image p).card = Smid.card :=
    Finset.card_image_of_injOn (hp_inj.mono (by intro u hu; exact (mem_filter.mp hu).1))
  have hS_split : Smid.card + Slarge.card = S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => (p u) ^ 2 * H ≤ 256 * v)
    have h2 : S.filter (fun u => ¬ (p u) ^ 2 * H ≤ 256 * v) = Slarge := by
      ext u
      simp only [Slarge, mem_filter, not_le]
    rw [h2] at h1
    exact h1
  have hSmid_le : Smid.card ≤ P_cheb.card + P_good.card := by
    rw [← hSmid_eq]
    exact (Finset.card_le_card himg_sub).trans (Finset.card_union_le P_cheb P_good)
  have hcheb : 32 * P_cheb.card ≤ H := chebyshev_prime_upper H hlogH
  have hS_nat : H ≤ 4 * S.card := by
    have h4 : (H : ℝ) ≤ 4 * (S.card : ℝ) := by linarith only [hS_card]
    exact_mod_cast h4
  have hSlarge_nat : 128 * Slarge.card ≤ H := by
    calc
      128 * Slarge.card ≤ 128 * (H / 128) := Nat.mul_le_mul_left 128 hSlarge_card
      _ ≤ H := Nat.mul_div_le H 128
  change H ≤ 6 * P_good.card
  linarith only [hS_split, hSmid_le, hcheb, hS_nat, hSlarge_nat]

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  refine ⟨2 ^ (2 ^ 20), fun v H hH hcov => ?_⟩
  have hlogH : 2 ^ 20 ≤ Nat.log 2 H := Nat.le_log_of_pow_le (by decide : 1 < 2) hH
  exact OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2.extract_witness_primes hlogH hcov
