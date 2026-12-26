import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Decomposition of the fifth-root emptiness hypothesis H2 for smoothly-covered
non-squarefree intervals into four elementary components:

- H1: fourth-root emptiness for small starting points 2^72 * v <= H^4.
- H2: small-prime sieve, cofactor injectivity, and Chebyshev prime bound
  isolating at least H / 6 witness primes in (2^10 * H, 16 * sqrt(v / H)].
- H3: upper dyadic window 2^40 * v <= p * H^3 bounded below H / 20 by
  Filaseta second differences.
- H4: Filaseta-Trifonov dyadic block bound on [P, 2*P) for 2^9 * H <= P
  and P * H^3 < 2^40 * v at the critical scale H ~ c * v^(1/5) * log v.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Fourth-root emptiness for non-squarefree intervals with `2^72 * v <= H^4`. -/
def H1 : Prop :=
  ∃ H₀ : ℕ, ∀ v H : ℕ, H₀ ≤ H → 2 ^ 72 * v ≤ H ^ 4 →
    ¬ (∀ u ∈ Ioc v (v + H), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u)

/-- Witness prime extraction in `(2^10 * H, 16 * sqrt(v / H)]` via small-prime sieve and Chebyshev bound. -/
def H2 : Prop :=
  ∃ H₀ : ℕ, ∀ v H : ℕ, H₀ ≤ H →
    (∀ u ∈ Ioc v (v + H), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u) →
    let witnessPrimes := (range (v + H + 1)).filter
      (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
    H ^ 3 ≤ 100 * v ∧
      H ≤ 6 * (witnessPrimes.filter (fun p => 2 ^ 10 * H < p ∧ p ^ 2 * H ≤ 256 * v)).card

/-- Upper dyadic window `2^40 * v <= p * H^3` bounded by Filaseta second differences. -/
def H3 : Prop :=
  ∃ v₀ : ℕ, ∀ v H : ℕ, v₀ ≤ v → 100 ≤ H → H ^ 3 ≤ 100 * v →
    v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5 →
    let witnessPrimes := (range (v + H + 1)).filter
      (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
    20 * (witnessPrimes.filter (fun p => 2 ^ 40 * v ≤ p * H ^ 3 ∧ p ^ 2 * H ≤ 256 * v)).card < H

/-- Filaseta-Trifonov dyadic block bound at the fifth-root scale `H ~ c * v^(1/5) * log2 v`. -/
def H4 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∃ v₀ : ℕ, ∀ v H : ℕ, v₀ ≤ v →
    c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5 →
    H ^ 5 ≤ 32 * c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 →
    ∀ P : ℕ, 2 ^ 9 * H ≤ P → P * H ^ 3 < 2 ^ 40 * v →
    let witnessPrimes := (range (v + H + 1)).filter
      (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H), p ^ 2 ∣ u)
    20 * (Nat.log 2 v + 1) * (witnessPrimes.filter (fun p => P ≤ p ∧ p < 2 * P)).card < H

private lemma nat_le_of_pow_le {a b n : ℕ} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_le hlt
  have hpow : b ^ n < a ^ n := Nat.pow_lt_pow_left hba (by omega)
  omega

private lemma nat_lt_of_pow_lt {a b n : ℕ} (h : a ^ n < b ^ n) : a < b := by
  by_contra hle
  have hba : b ≤ a := Nat.le_of_not_lt hle
  have hpow : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba n
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 m _hm
  obtain ⟨H₁, hH₁⟩ := h1
  obtain ⟨H₂, hH₂⟩ := h2
  obtain ⟨v₃, hv₃⟩ := h3
  obtain ⟨c, hc1, v₄, hv₄⟩ := h4
  let M : ℕ := max H₂ (max 100 (2 ^ 14))
  let V₀ : ℕ := max v₃ (max v₄ (max (2 ^ (c ^ 5)) (M ^ 5))) + 1
  let Hmin : ℕ := max H₁ (max 2 (2 ^ 18 * V₀)) + 1
  filter_upwards [eventually_ge_atTop (((Hmin ^ 5 + 1 : ℕ) : ℝ))] with x hx k _hlow _hlt4 hfifth
  dsimp only
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hv' : v ∈ range (2 * ⌊x⌋₊ + 5) ∧
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1) := by
    simpa only [Finset.mem_filter] using hv
  obtain ⟨hv_range, hv_pred⟩ := hv'
  set N : ℕ := 2 * ⌊x⌋₊ + 5
  set H : ℕ := 2 ^ k / 2 - 1
  have hv_lt : v < N := Finset.mem_range.mp hv_range
  have hx0 : (0 : ℝ) ≤ x := by
    have : (0 : ℝ) ≤ ((Hmin ^ 5 + 1 : ℕ) : ℝ) := by positivity
    linarith only [hx, this]
  have hHmin_N : Hmin ^ 5 < N := by
    have hfl : Hmin ^ 5 + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).2 hx
    omega
  have hHmin_H : Hmin < H := by
    have h1 : Hmin ^ 5 < H ^ 5 := by
      have hNle : N ≤ N * (Nat.log 2 N + 1) ^ 6 := Nat.le_mul_of_pos_right N (by positivity)
      omega
    exact nat_lt_of_pow_lt h1
  have hHmin_pos : 1 ≤ Hmin := Nat.succ_le_succ (Nat.zero_le _)
  have hH1_le_Hmin : H₁ ≤ Hmin := (le_max_left _ _).trans (Nat.le_succ _)
  have hV_mul_le_Hmin : 2 ^ 18 * V₀ ≤ Hmin :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hH_pos : 0 < H := lt_of_le_of_lt (Nat.zero_le _) hHmin_H
  have hcov : ∀ u ∈ Ioc v (v + H), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u := by
    intro u hu
    rw [mem_Ioc] at hu
    have hj_mem : u - v ∈ Ioo 0 (2 ^ k / 2) := by
      rw [mem_Ioo]
      omega
    obtain ⟨p, hp, hdvd, _⟩ := hv_pred (u - v) hj_mem
    have hadd : v + (u - v) = u := by omega
    rw [hadd] at hdvd
    exact ⟨p, hp, hdvd⟩
  by_cases hv4_le : 2 ^ 72 * v ≤ H ^ 4
  · exact hH₁ v H (hH1_le_Hmin.trans hHmin_H.le) hv4_le hcov
  · have hv4_gt : H ^ 4 < 2 ^ 72 * v := Nat.lt_of_not_le hv4_le
    have hV₀_lt_v : V₀ < v := by
      have hH_ge : 2 ^ 18 * V₀ < H := lt_of_le_of_lt hV_mul_le_Hmin hHmin_H
      have hpow4 : (2 ^ 18 * V₀) ^ 4 < H ^ 4 := Nat.pow_lt_pow_left hH_ge (by decide)
      have hmul : 2 ^ 72 * V₀ ^ 4 < 2 ^ 72 * v := by
        have hrew : (2 ^ 18 * V₀) ^ 4 = 2 ^ 72 * V₀ ^ 4 := by ring
        rw [hrew] at hpow4
        exact lt_trans hpow4 hv4_gt
      have hV4 : V₀ ^ 4 < v := Nat.lt_of_mul_lt_mul_left hmul
      have hVpos : 1 ≤ V₀ := Nat.succ_le_succ (Nat.zero_le _)
      have hVle4 : V₀ ≤ V₀ ^ 4 := by
        calc
          V₀ = V₀ ^ 1 := (pow_one V₀).symm
          _ ≤ V₀ ^ 4 := Nat.pow_le_pow_right hVpos (by decide)
      exact lt_of_le_of_lt hVle4 hV4
    have hv_v3 : v₃ ≤ v := ((le_max_left _ _).trans (Nat.le_succ _)).trans hV₀_lt_v.le
    have hv_v4 : v₄ ≤ v :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)).trans hV₀_lt_v.le
    have hv_M5 : M ^ 5 ≤ v :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (Nat.le_succ _)).trans hV₀_lt_v.le
    have hc5_log : c ^ 5 ≤ Nat.log 2 v + 1 := by
      have h2v : 2 ^ (c ^ 5) ≤ v :=
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (Nat.le_succ _)).trans hV₀_lt_v.le
      have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) h2v
      exact le_trans hlog (Nat.le_succ _)
    have hc5_le_H5 : c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ H ^ 5 := by
      have hlog_mono : Nat.log 2 v ≤ Nat.log 2 N := Nat.log_mono_right hv_lt.le
      have hpow6 : (Nat.log 2 v + 1) ^ 6 ≤ (Nat.log 2 N + 1) ^ 6 :=
        Nat.pow_le_pow_left (by omega) 6
      have h1 : c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ v * (Nat.log 2 v + 1) ^ 6 := by
        calc
          c ^ 5 * v * (Nat.log 2 v + 1) ^ 5
              = v * (c ^ 5 * (Nat.log 2 v + 1) ^ 5) := by ring
          _ ≤ v * ((Nat.log 2 v + 1) * (Nat.log 2 v + 1) ^ 5) :=
                Nat.mul_le_mul_left v (Nat.mul_le_mul_right _ hc5_log)
          _ = v * (Nat.log 2 v + 1) ^ 6 := by ring
      have h2 : v * (Nat.log 2 v + 1) ^ 6 ≤ N * (Nat.log 2 N + 1) ^ 6 :=
        Nat.mul_le_mul hv_lt.le hpow6
      exact h1.trans (h2.trans hfifth)
    have hex : ∃ h : ℕ, c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ h ^ 5 := ⟨H, hc5_le_H5⟩
    let H' : ℕ := Nat.find hex
    have hH'_ge : c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 ≤ H' ^ 5 := Nat.find_spec hex
    have hH'_le : H' ≤ H := Nat.find_min' hex hc5_le_H5
    have hM_le_H' : M ≤ H' := by
      have hc5_pos : 1 ≤ c ^ 5 := one_le_pow₀ hc1
      have hlog_pos : 1 ≤ (Nat.log 2 v + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hM5 : M ^ 5 ≤ H' ^ 5 := by
        calc
          M ^ 5 ≤ v := hv_M5
          _ = 1 * v * 1 := by ring
          _ ≤ c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right v hc5_pos) hlog_pos
          _ ≤ H' ^ 5 := hH'_ge
      exact nat_le_of_pow_le (by decide) hM5
    have hH'_H2 : H₂ ≤ H' := le_trans (le_max_left _ _) hM_le_H'
    have hH'_100 : 100 ≤ H' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_le_H'
    have hH'_214 : 2 ^ 14 ≤ H' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_le_H'
    have hH'_ub : H' ^ 5 ≤ 32 * c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 := by
      have hlt : (H' - 1) ^ 5 < c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 := by
        have hmin := Nat.find_min hex (show H' - 1 < H' by omega)
        exact Nat.lt_of_not_le hmin
      have h2 : H' ≤ 2 * (H' - 1) := by omega
      have hpow : H' ^ 5 ≤ (2 * (H' - 1)) ^ 5 := Nat.pow_le_pow_left h2 5
      have h32 : (2 * (H' - 1)) ^ 5 = 32 * (H' - 1) ^ 5 := by ring
      calc
        H' ^ 5 ≤ 32 * (H' - 1) ^ 5 := by rw [← h32]; exact hpow
        _ ≤ 32 * (c ^ 5 * v * (Nat.log 2 v + 1) ^ 5) := Nat.mul_le_mul_left 32 hlt.le
        _ = 32 * c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 := by ring
    have hcov' : ∀ u ∈ Ioc v (v + H'), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u := by
      intro u hu
      rw [mem_Ioc] at hu
      exact hcov u (mem_Ioc.mpr ⟨hu.1, by omega⟩)
    obtain ⟨hcube', hlb⟩ := hH₂ v H' hH'_H2 hcov'
    let W : Finset ℕ := (range (v + H' + 1)).filter
      (fun p => p.Prime ∧ ∃ u ∈ Ioc v (v + H'), p ^ 2 ∣ u)
    let B : Finset ℕ := W.filter (fun p => 2 ^ 10 * H' < p ∧ p ^ 2 * H' ≤ 256 * v)
    let Bhi : Finset ℕ := W.filter (fun p => 2 ^ 40 * v ≤ p * H' ^ 3 ∧ p ^ 2 * H' ≤ 256 * v)
    let Bmid : Finset ℕ := W.filter (fun p => 2 ^ 10 * H' < p ∧ p * H' ^ 3 < 2 ^ 40 * v)
    have hB_sub : B ⊆ Bhi ∪ Bmid := by
      intro p hp
      obtain ⟨hpW, hp_gt, hp_sq⟩ := mem_filter.mp hp
      by_cases hcut : 2 ^ 40 * v ≤ p * H' ^ 3
      · exact mem_union_left Bmid (mem_filter.mpr ⟨hpW, hcut, hp_sq⟩)
      · exact mem_union_right Bhi (mem_filter.mpr ⟨hpW, hp_gt, Nat.lt_of_not_le hcut⟩)
    have hB_card : B.card ≤ Bhi.card + Bmid.card :=
      (Finset.card_le_card hB_sub).trans (Finset.card_union_le Bhi Bmid)
    have hvlog5 : v * (Nat.log 2 v + 1) ^ 5 ≤ H' ^ 5 := by
      have hc5_pos : 1 ≤ c ^ 5 := one_le_pow₀ hc1
      calc
        v * (Nat.log 2 v + 1) ^ 5 = 1 * v * (Nat.log 2 v + 1) ^ 5 := by ring
        _ ≤ c ^ 5 * v * (Nat.log 2 v + 1) ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right v hc5_pos)
        _ ≤ H' ^ 5 := hH'_ge
    have hhi : 20 * Bhi.card < H' := hv₃ v H' hv_v3 hH'_100 hcube' hvlog5
    let J : Finset ℕ := (range (Nat.log 2 v + 1)).filter
      (fun j => 2 ^ 9 * H' ≤ 2 ^ j ∧ 2 ^ j * H' ^ 3 < 2 ^ 40 * v)
    have hmid_sub : Bmid ⊆ J.biUnion (fun j => W.filter (fun p => 2 ^ j ≤ p ∧ p < 2 * 2 ^ j)) := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨hpW, hp_gt, hp_lt⟩ := hp
      have hp_pos : 0 < p := by omega
      let j : ℕ := Nat.log 2 p
      have hj_le : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp_pos.ne'
      have hj_lt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      have hj_lt2 : p < 2 * 2 ^ j := by rw [pow_succ] at hj_lt; omega
      have hH3_ge : 2 ^ 42 ≤ H' ^ 3 := by
        have h1 := Nat.pow_le_pow_left hH'_214 3
        have h42 : (2 ^ 14) ^ 3 = 2 ^ 42 := by norm_num
        rw [h42] at h1
        exact h1
      have hp_lt_v : p < v := by
        have h1 : p * 2 ^ 42 ≤ p * H' ^ 3 := Nat.mul_le_mul_left p hH3_ge
        have h2 : p * 2 ^ 42 < 2 ^ 40 * v := lt_of_le_of_lt h1 hp_lt
        have h3 : 4 * p * 2 ^ 40 < v * 2 ^ 40 := by linarith only [h2]
        have h4 : 4 * p < v := Nat.lt_of_mul_lt_mul_right h3
        omega
      have hj_range : j < Nat.log 2 v + 1 :=
        Nat.lt_succ_of_le (Nat.log_mono_right hp_lt_v.le)
      have hj_lo : 2 ^ 9 * H' ≤ 2 ^ j := by omega
      have hj_hi : 2 ^ j * H' ^ 3 < 2 ^ 40 * v :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hj_le) hp_lt
      rw [mem_biUnion]
      exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj_range, hj_lo, hj_hi⟩,
        mem_filter.mpr ⟨hpW, hj_le, hj_lt2⟩⟩
    have hmid_bound : 20 * Bmid.card ≤ H' := by
      have hcard_le : Bmid.card ≤ ∑ j ∈ J,
          (W.filter (fun p => 2 ^ j ≤ p ∧ p < 2 * 2 ^ j)).card :=
        (Finset.card_le_card hmid_sub).trans Finset.card_biUnion_le
      have hmul : 20 * (Nat.log 2 v + 1) * Bmid.card ≤ (Nat.log 2 v + 1) * H' := by
        calc
          20 * (Nat.log 2 v + 1) * Bmid.card
              ≤ 20 * (Nat.log 2 v + 1) * ∑ j ∈ J,
                  (W.filter (fun p => 2 ^ j ≤ p ∧ p < 2 * 2 ^ j)).card :=
                Nat.mul_le_mul_left _ hcard_le
          _ = ∑ j ∈ J, 20 * (Nat.log 2 v + 1) *
                (W.filter (fun p => 2 ^ j ≤ p ∧ p < 2 * 2 ^ j)).card := by
                rw [Finset.mul_sum]
          _ ≤ ∑ _j ∈ J, H' := by
                apply Finset.sum_le_sum
                intro j hj
                rw [mem_filter] at hj
                exact (hv₄ v H' hv_v4 hH'_ge hH'_ub (2 ^ j) hj.2.1 hj.2.2).le
          _ = J.card * H' := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Nat.log 2 v + 1) * H' := by
                apply Nat.mul_le_mul_right H'
                calc
                  J.card ≤ (range (Nat.log 2 v + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
                  _ = Nat.log 2 v + 1 := Finset.card_range _
      have hrew : (Nat.log 2 v + 1) * (20 * Bmid.card) ≤ (Nat.log 2 v + 1) * H' := by
        linarith only [hmul]
      exact Nat.le_of_mul_le_mul_left hrew (Nat.succ_pos _)
    have hB_lb : H' ≤ 6 * B.card := hlb
    linarith only [hB_lb, hB_card, hhi, hmid_bound, hH'_100]

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H2_R1
