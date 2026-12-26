import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1.H1`:
`|Chebyshev.psi t - t| ≤ Real.sqrt t` for all `100 ≤ t ≤ 10000`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H1

open Real Finset ArithmeticFunction

private def isPowOf (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 1 => true
  | fuel + 1, m => if m % p == 0 then isPowOf p fuel (m / p) else false

private def pow32 (p : ℕ) : ℕ :=
  let p2 := p * p
  let p4 := p2 * p2
  let p8 := p4 * p4
  let p16 := p8 * p8
  p16 * p16

private def wLo (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ isPowOf n.minFac 15 n then (pow32 n.minFac).log2 else 0

private def wHi (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ isPowOf n.minFac 15 n then (pow32 n.minFac).log2 + 1 else 0

private def checkOne (j slo shi : ℕ) : Bool :=
  if j < 100 then true
  else
    let okUp : Bool :=
      decide (693148 * shi ≤ 32000000 * j) ||
      decide ((693148 * shi - 32000000 * j) ^ 2 ≤ 32000000 ^ 2 * j)
    let rhsN : ℕ := if j < 10000 then j + 1 else 10000
    let okLo : Bool :=
      decide (32000000 * rhsN ≤ 693147 * slo) ||
      decide ((32000000 * rhsN - 693147 * slo) ^ 2 ≤ 32000000 ^ 2 * j)
    okUp && okLo

private def checkSteps : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, 0, slo, shi => some (slo, shi)
  | k, count + 1, slo, shi =>
    let slo' := slo + wLo k
    let shi' := shi + wHi k
    if checkOne k slo' shi' then checkSteps (k + 1) count slo' shi'
    else none

private lemma pow32_eq (p : ℕ) : pow32 p = p ^ 32 := by
  dsimp [pow32]
  ring

private lemma isPowOf_true_implies {p fuel m : ℕ} (hp : 2 ≤ p)
    (h : isPowOf p fuel m = true) : ∃ k : ℕ, m = p ^ k := by
  induction fuel generalizing m with
  | zero => simp [isPowOf] at h
  | succ f ih =>
    cases m with
    | zero =>
      simp only [isPowOf, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Nat.zero_div] at h
      obtain ⟨k, hk⟩ := ih h
      have hpos : 0 < p ^ k := pow_pos (by omega) k
      omega
    | succ m' =>
      cases m' with
      | zero => exact ⟨0, by simp⟩
      | succ m'' =>
        simp only [isPowOf] at h
        split_ifs at h with hmod
        have hdvd : p ∣ (m'' + 2) := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        obtain ⟨k, hk⟩ := ih h
        refine ⟨k + 1, ?_⟩
        have hmul : p * ((m'' + 2) / p) = m'' + 2 := Nat.mul_div_cancel' hdvd
        rw [pow_succ, mul_comm, ← hk, hmul]

private lemma isPowOf_pow {p fuel k : ℕ} (hp : 2 ≤ p) (hk : k < fuel) :
    isPowOf p fuel (p ^ k) = true := by
  induction k generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => simp [isPowOf]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hge2 : 2 ≤ p ^ (k + 1) := by
        calc
          2 ≤ p := hp
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hne0 : p ^ (k + 1) ≠ 0 := by omega
      have hne1 : p ^ (k + 1) ≠ 1 := by omega
      obtain ⟨m, hm⟩ : ∃ m, p ^ (k + 1) = m + 2 := ⟨p ^ (k + 1) - 2, by omega⟩
      rw [hm]
      simp only [isPowOf]
      have hmod : (m + 2) % p = 0 := by
        rw [← hm, pow_succ]
        exact Nat.mul_mod_left _ _
      have hdiv : (m + 2) / p = p ^ k := by
        rw [← hm, pow_succ]
        exact Nat.mul_div_cancel _ (by omega)
      simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv]
      exact ih (by omega)

private lemma isPrimePow_iff_isPowOf {n : ℕ} (hn : n ≤ 10000) :
    IsPrimePow n ↔ 2 ≤ n ∧ isPowOf n.minFac 15 n = true := by
  constructor
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := hpp
    have hp2 : 2 ≤ p := hp.two_le
    have hn2 : 2 ≤ n := by
      rw [← hpk]
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk_pos
    have hmin : n.minFac = p := by
      rw [← hpk]
      have hne1 : p ^ k ≠ 1 := by omega
      have hpm : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (p ^ k).minFac ∣ p := hpm.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hpm.ne_one
    have hk15 : k < 15 := by
      by_contra hge
      push Not at hge
      have hpow : 2 ^ 15 ≤ p ^ k := by
        calc
          2 ^ 15 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
          _ ≤ p ^ k := Nat.pow_le_pow_left hp2 k
      rw [hpk] at hpow
      norm_num at hpow
      omega
    refine ⟨hn2, ?_⟩
    rw [hmin, ← hpk]
    exact isPowOf_pow hp2 hk15
  · rintro ⟨hn2, hpow⟩
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := isPowOf_true_implies hp.two_le hpow
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      omega
    rw [isPrimePow_nat_iff]
    exact ⟨n.minFac, k, hp, hk_pos, hk.symm⟩

private lemma vonMangoldt_bounds {n : ℕ} (hn : n ≤ 10000) :
    (693147 / 32000000 : ℝ) * (wLo n : ℝ) ≤ Λ n ∧
    Λ n ≤ (693148 / 32000000 : ℝ) * (wHi n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  have hiff := isPrimePow_iff_isPowOf hn
  by_cases hpp : IsPrimePow n
  · have hcond : 2 ≤ n ∧ isPowOf n.minFac 15 n = true := hiff.mp hpp
    rw [if_pos hpp]
    have hwlo : wLo n = (n.minFac ^ 32).log2 := by
      dsimp [wLo]; rw [if_pos hcond, pow32_eq]
    have hwhi : wHi n = (n.minFac ^ 32).log2 + 1 := by
      dsimp [wHi]; rw [if_pos hcond, pow32_eq]
    rw [hwlo, hwhi]
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hpow_ne0 : p ^ 32 ≠ 0 := pow_ne_zero 32 hp.ne_zero
    set h := (p ^ 32).log2
    have hlo_nat : 2 ^ h ≤ p ^ 32 := Nat.log2_self_le hpow_ne0
    have hhi_nat : p ^ 32 ≤ 2 ^ (h + 1) := le_of_lt Nat.lt_log2_self
    have hlo_real : (2 : ℝ) ^ h ≤ (p : ℝ) ^ 32 := by exact_mod_cast hlo_nat
    have hhi_real : (p : ℝ) ^ 32 ≤ (2 : ℝ) ^ (h + 1) := by exact_mod_cast hhi_nat
    have hlog_lo := Real.log_le_log (by positivity) hlo_real
    have hlog_hi := Real.log_le_log (by positivity) hhi_real
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog_lo hlog_hi
    have h2lo : (693147 / 1000000 : ℝ) ≤ Real.log 2 :=
      le_of_lt ((by norm_num : (693147 / 1000000 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9)
    have h2hi : Real.log 2 ≤ (693148 / 1000000 : ℝ) :=
      le_of_lt (Real.log_two_lt_d9.trans (by norm_num : (0.6931471808 : ℝ) < 693148 / 1000000))
    have hm1 := mul_le_mul_of_nonneg_left h2lo (Nat.cast_nonneg h)
    have hm2 := mul_le_mul_of_nonneg_left h2hi (Nat.cast_nonneg (h + 1))
    push_cast at hm2 hlog_hi ⊢
    constructor <;> linarith
  · have hcond : ¬ (2 ≤ n ∧ isPowOf n.minFac 15 n = true) := fun hc => hpp (hiff.mpr hc)
    rw [if_neg hpp]
    have hwlo : wLo n = 0 := by dsimp [wLo]; rw [if_neg hcond]
    have hwhi : wHi n = 0 := by dsimp [wHi]; rw [if_neg hcond]
    rw [hwlo, hwhi]
    norm_num

private lemma psi_bounds_of_nat {k : ℕ} (hk : k ≤ 10000) :
    (693147 / 32000000 : ℝ) * ((∑ j ∈ Ioc 0 k, wLo j : ℕ) : ℝ) ≤ Chebyshev.psi (k : ℝ) ∧
    Chebyshev.psi (k : ℝ) ≤ (693148 / 32000000 : ℝ) * ((∑ j ∈ Ioc 0 k, wHi j : ℕ) : ℝ) := by
  dsimp [Chebyshev.psi]
  rw [Nat.floor_natCast]
  have h1 : ∀ j ∈ Ioc 0 k,
      (693147 / 32000000 : ℝ) * (wLo j : ℝ) ≤ Λ j ∧
      Λ j ≤ (693148 / 32000000 : ℝ) * (wHi j : ℝ) := by
    intro j hj
    exact vonMangoldt_bounds (le_trans (Finset.mem_Ioc.mp hj).2 hk)
  constructor
  · calc
      (693147 / 32000000 : ℝ) * ((∑ j ∈ Ioc 0 k, wLo j : ℕ) : ℝ)
        = ∑ j ∈ Ioc 0 k, (693147 / 32000000 : ℝ) * (wLo j : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ j ∈ Ioc 0 k, Λ j := Finset.sum_le_sum fun j hj => (h1 j hj).1
  · calc
      ∑ j ∈ Ioc 0 k, Λ j
        ≤ ∑ j ∈ Ioc 0 k, (693148 / 32000000 : ℝ) * (wHi j : ℝ) :=
          Finset.sum_le_sum fun j hj => (h1 j hj).2
      _ = (693148 / 32000000 : ℝ) * ((∑ j ∈ Ioc 0 k, wHi j : ℕ) : ℝ) := by
          rw [Nat.cast_sum, Finset.mul_sum]

private lemma checkSteps_sound :
    ∀ (count k slo shi slo' shi' : ℕ),
      checkSteps k count slo shi = some (slo', shi') →
      slo' = slo + ∑ j ∈ Ico k (k + count), wLo j ∧
      shi' = shi + ∑ j ∈ Ico k (k + count), wHi j ∧
      ∀ j, k ≤ j → j < k + count →
        checkOne j (slo + ∑ i ∈ Icc k j, wLo i) (shi + ∑ i ∈ Icc k j, wHi i) = true := by
  intro count
  induction count with
  | zero =>
    intro k slo shi slo' shi' h
    simp only [checkSteps, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨by simp [h.1], by simp [h.2], fun j hj1 hj2 => by omega⟩
  | succ c ih =>
    intro k slo shi slo' shi' h
    simp only [checkSteps] at h
    split_ifs at h with hchk
    obtain ⟨hlo, hhi, hall⟩ := ih (k + 1) (slo + wLo k) (shi + wHi k) slo' shi' h
    have hico : Ico k (k + (c + 1)) = insert k (Ico (k + 1) (k + 1 + c)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Ico (k + 1) (k + 1 + c) := by simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hico, Finset.sum_insert hnotmem]; omega
    · rw [hico, Finset.sum_insert hnotmem]; omega
    · intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk
        simpa using hchk
      · have hj' : k + 1 ≤ j := by omega
        have hicc : Icc k j = insert k (Icc (k + 1) j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k ∉ Icc (k + 1) j := by simp
        have hsub := hall j hj' (by omega)
        rw [hicc, Finset.sum_insert hnm, Finset.sum_insert hnm]
        simpa [Nat.add_assoc] using hsub

private theorem chunk_0 : checkSteps 1 500 0 0 = some (23103, 23217) := by decide +kernel
private theorem chunk_1 : checkSteps 501 500 23103 23217 = some (45917, 46110) := by decide +kernel
private theorem chunk_2 : checkSteps 1001 500 45917 46110 = some (69547, 69814) := by decide +kernel
private theorem chunk_3 : checkSteps 1501 500 69547 69814 = some (91909, 92242) := by decide +kernel
private theorem chunk_4 : checkSteps 2001 500 91909 92242 = some (115139, 115541) := by decide +kernel
private theorem chunk_5 : checkSteps 2501 500 115139 115541 = some (138318, 138784) := by decide +kernel
private theorem chunk_6 : checkSteps 3001 500 138318 138784 = some (160579, 161106) := by decide +kernel
private theorem chunk_7 : checkSteps 3501 500 160579 161106 = some (183900, 184489) := by decide +kernel
private theorem chunk_8 : checkSteps 4001 500 183900 184489 = some (207225, 207876) := by decide +kernel
private theorem chunk_9 : checkSteps 4501 500 207225 207876 = some (230385, 231096) := by decide +kernel
private theorem chunk_10 : checkSteps 5001 500 230385 231096 = some (252896, 253665) := by decide +kernel
private theorem chunk_11 : checkSteps 5501 500 252896 253665 = some (276039, 276866) := by decide +kernel
private theorem chunk_12 : checkSteps 6001 500 276039 276866 = some (300015, 300902) := by decide +kernel
private theorem chunk_13 : checkSteps 6501 500 300015 300902 = some (323987, 324935) := by decide +kernel
private theorem chunk_14 : checkSteps 7001 500 323987 324935 = some (344476, 345474) := by decide +kernel
private theorem chunk_15 : checkSteps 7501 500 344476 345474 = some (368216, 369272) := by decide +kernel
private theorem chunk_16 : checkSteps 8001 500 368216 369272 = some (389868, 390977) := by decide +kernel
private theorem chunk_17 : checkSteps 8501 500 389868 390977 = some (414138, 415305) := by decide +kernel
private theorem chunk_18 : checkSteps 9001 500 414138 415305 = some (439618, 440846) := by decide +kernel
private theorem chunk_19 : checkSteps 9501 500 439618 440846 = some (461641, 462921) := by decide +kernel

private lemma checkSteps_append {k k' c1 c2 c slo0 shi0 slo1 shi1 slo2 shi2 : ℕ}
    (hk : k' = k + c1) (hc : c = c1 + c2)
    (h1 : checkSteps k c1 slo0 shi0 = some (slo1, shi1))
    (h2 : checkSteps k' c2 slo1 shi1 = some (slo2, shi2)) :
    checkSteps k c slo0 shi0 = some (slo2, shi2) := by
  subst hk hc
  induction c1 generalizing k slo0 shi0 with
  | zero =>
    simp only [checkSteps, Option.some.injEq, Prod.mk.injEq] at h1
    rw [Nat.add_zero] at h2
    rw [Nat.zero_add, h1.1, h1.2]
    exact h2
  | succ c ih =>
    simp only [checkSteps] at h1
    split_ifs at h1 with hchk
    have hadd : c + 1 + c2 = (c + c2) + 1 := by omega
    rw [hadd]
    simp only [checkSteps, hchk, ↓reduceIte]
    have hshift : k + 1 + c = k + (c + 1) := by omega
    rw [← hshift] at h2
    exact ih h1 h2

private theorem all_10000_ok :
    checkSteps 1 10000 0 0 = some (461641, 462921) := by
  have c01 : checkSteps 1 1000 0 0 = some (45917, 46110) := checkSteps_append rfl rfl chunk_0 chunk_1
  have c02 : checkSteps 1 1500 0 0 = some (69547, 69814) := checkSteps_append rfl rfl c01 chunk_2
  have c03 : checkSteps 1 2000 0 0 = some (91909, 92242) := checkSteps_append rfl rfl c02 chunk_3
  have c04 : checkSteps 1 2500 0 0 = some (115139, 115541) := checkSteps_append rfl rfl c03 chunk_4
  have c05 : checkSteps 1 3000 0 0 = some (138318, 138784) := checkSteps_append rfl rfl c04 chunk_5
  have c06 : checkSteps 1 3500 0 0 = some (160579, 161106) := checkSteps_append rfl rfl c05 chunk_6
  have c07 : checkSteps 1 4000 0 0 = some (183900, 184489) := checkSteps_append rfl rfl c06 chunk_7
  have c08 : checkSteps 1 4500 0 0 = some (207225, 207876) := checkSteps_append rfl rfl c07 chunk_8
  have c09 : checkSteps 1 5000 0 0 = some (230385, 231096) := checkSteps_append rfl rfl c08 chunk_9
  have c10 : checkSteps 1 5500 0 0 = some (252896, 253665) := checkSteps_append rfl rfl c09 chunk_10
  have c11 : checkSteps 1 6000 0 0 = some (276039, 276866) := checkSteps_append rfl rfl c10 chunk_11
  have c12 : checkSteps 1 6500 0 0 = some (300015, 300902) := checkSteps_append rfl rfl c11 chunk_12
  have c13 : checkSteps 1 7000 0 0 = some (323987, 324935) := checkSteps_append rfl rfl c12 chunk_13
  have c14 : checkSteps 1 7500 0 0 = some (344476, 345474) := checkSteps_append rfl rfl c13 chunk_14
  have c15 : checkSteps 1 8000 0 0 = some (368216, 369272) := checkSteps_append rfl rfl c14 chunk_15
  have c16 : checkSteps 1 8500 0 0 = some (389868, 390977) := checkSteps_append rfl rfl c15 chunk_16
  have c17 : checkSteps 1 9000 0 0 = some (414138, 415305) := checkSteps_append rfl rfl c16 chunk_17
  have c18 : checkSteps 1 9500 0 0 = some (439618, 440846) := checkSteps_append rfl rfl c17 chunk_18
  exact checkSteps_append rfl rfl c18 chunk_19

private lemma checkOne_implies_real {n slo shi : ℕ} (hn100 : 100 ≤ n) (hn_hi : n ≤ 10000)
    (hchk : checkOne n slo shi = true) :
    (693148 / 32000000 : ℝ) * (shi : ℝ) - (n : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    ((if n < 10000 then (n + 1 : ℕ) else 10000 : ℕ) : ℝ) -
      (693147 / 32000000 : ℝ) * (slo : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hnotlt : ¬ (n < 100) := by omega
  simp only [checkOne, hnotlt, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hup, hlo⟩ := hchk
  constructor
  · rcases hup with hle | hsq
    · have hler : (693148 : ℝ) * (shi : ℝ) ≤ 32000000 * (n : ℝ) := by exact_mod_cast hle
      have hsq_nn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      linarith
    · have hle_or : 32000000 * n ≤ 693148 * shi ∨ 693148 * shi ≤ 32000000 * n := le_total _ _
      rcases hle_or with hge | hle
      · have hsqr : (((693148 * shi - 32000000 * n : ℕ) : ℝ)) ^ 2 ≤ (32000000 : ℝ) ^ 2 * (n : ℝ) := by
          exact_mod_cast hsq
        rw [Nat.cast_sub hge] at hsqr
        push_cast at hsqr
        have hdiff_nn : 0 ≤ (693148 / 32000000 : ℝ) * (shi : ℝ) - (n : ℝ) := by
          have : (32000000 : ℝ) * (n : ℝ) ≤ 693148 * (shi : ℝ) := by exact_mod_cast hge
          linarith
        rw [Real.le_sqrt hdiff_nn (Nat.cast_nonneg n)]
        nlinarith
      · have hler : (693148 : ℝ) * (shi : ℝ) ≤ 32000000 * (n : ℝ) := by exact_mod_cast hle
        have hsq_nn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        linarith
  · set rhsN : ℕ := if n < 10000 then n + 1 else 10000
    rcases hlo with hle | hsq
    · have hler : (32000000 : ℝ) * (rhsN : ℝ) ≤ 693147 * (slo : ℝ) := by exact_mod_cast hle
      have hsq_nn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      linarith
    · have hle_or : 693147 * slo ≤ 32000000 * rhsN ∨ 32000000 * rhsN ≤ 693147 * slo := le_total _ _
      rcases hle_or with hge | hle
      · have hsqr : (((32000000 * rhsN - 693147 * slo : ℕ) : ℝ)) ^ 2 ≤ (32000000 : ℝ) ^ 2 * (n : ℝ) := by
          exact_mod_cast hsq
        rw [Nat.cast_sub hge] at hsqr
        push_cast at hsqr
        have hdiff_nn : 0 ≤ (rhsN : ℝ) - (693147 / 32000000 : ℝ) * (slo : ℝ) := by
          have : (693147 : ℝ) * (slo : ℝ) ≤ 32000000 * (rhsN : ℝ) := by exact_mod_cast hge
          linarith
        rw [Real.le_sqrt hdiff_nn (Nat.cast_nonneg n)]
        nlinarith
      · have hler : (32000000 : ℝ) * (rhsN : ℝ) ≤ 693147 * (slo : ℝ) := by exact_mod_cast hle
        have hsq_nn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        linarith

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H1

theorem OMA.solution :
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1.H1 := by
  open OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H1 in
  intro t ht_lo ht_hi
  have ht_nn : 0 ≤ t := by linarith
  set n : ℕ := ⌊t⌋₊
  have hn_lo : 100 ≤ n := (Nat.le_floor_iff ht_nn).2 (by exact_mod_cast ht_lo)
  have hn_hi : n ≤ 10000 := Nat.floor_le_of_le (by exact_mod_cast ht_hi)
  have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le ht_nn
  have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt hn_le_t
  have hpsi_eq : Chebyshev.psi t = Chebyshev.psi (n : ℝ) := by
    simp [Chebyshev.psi, n]
  obtain ⟨hpsi_lo, hpsi_hi⟩ := psi_bounds_of_nat hn_hi
  have hchk := (checkSteps_sound 10000 1 0 0 461641 462921 all_10000_ok).2.2 n (by omega) (by omega)
  have hicc_eq : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [zero_add, zero_add, hicc_eq] at hchk
  obtain ⟨hup, hlo⟩ := checkOne_implies_real hn_lo hn_hi hchk
  rw [hpsi_eq, abs_le]
  constructor
  · by_cases hlt : n < 10000
    · simp only [hlt, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hlo
      have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      linarith
    · have hn_eq : n = 10000 := by omega
      simp only [hlt, ↓reduceIte, Nat.cast_ofNat] at hlo
      linarith
  · linarith
