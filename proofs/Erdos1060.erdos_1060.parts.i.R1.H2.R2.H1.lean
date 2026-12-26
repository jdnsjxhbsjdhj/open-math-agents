import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R2

/-!
# Proof of `Erdos1060.erdos_1060.parts.i.R1.H2.R2.H1`

Elementary prime-factorization splitting bound on `B`-full divisors of `n`.
-/

-- Step Erdos1060.erdos_1060.parts.i.R1.H2.R2.H1
-- Credit: @ordinarybob

namespace OMA.P_Erdos1060_H1

open Finset Real
open scoped Classical

private lemma pow_add_one_le_add_one_pow {B : ℕ} (hB : 2 ≤ B) :
    ∀ {v : ℕ}, B ≤ v → (v + 1) ^ B ≤ (B + 1) ^ v := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [pow_succ']
    refine le_trans ?_ (Nat.mul_le_mul_left (B + 1) ih)
    have hstepR : ((k + 2 : ℕ) : ℝ) ^ B ≤ ((B + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ B := by
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdiv : (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ B ≤ ((B + 1 : ℕ) : ℝ) := by
        have h1 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [h1]
        have hexp : (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ B ≤ Real.exp ((B : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          calc (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ B
              ≤ (Real.exp (1 / ((k + 1 : ℕ) : ℝ))) ^ B := by
                gcongr
                linarith [Real.add_one_le_exp (1 / ((k + 1 : ℕ) : ℝ))]
            _ = Real.exp ((B : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp ((B : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring_nf
        have hle1 : (B : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hk1]
          exact_mod_cast (show B ≤ k + 1 by omega)
        have hB3 : (3 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ B + 1 by omega)
        have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        exact (hexp.trans (Real.exp_le_exp.mpr hle1)).trans (he3.le.trans hB3)
      rw [div_pow, div_le_iff₀ (pow_pos hk1 B)] at hdiv
      exact hdiv
    exact_mod_cast hstepR

private lemma log_succ_le_of_ge {B v : ℕ} (hB : 2 ≤ B) (hv : B ≤ v) :
    Real.log ((v + 1 : ℕ) : ℝ) ≤ (Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (v : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hpow : (((v + 1 : ℕ) : ℝ) ^ B) ≤ (((B + 1 : ℕ) : ℝ) ^ v) := by
    exact_mod_cast pow_add_one_le_add_one_pow hB hv
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
  linarith

private lemma two_log_B_bound {m : ℕ} (hm : 1 ≤ m) :
    let B := 64 * m ^ 2 + 2
    2 * Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
  intro B
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsq : Real.sqrt ((B + 1 : ℕ) : ℝ) ^ 2 = ((B + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hlog_le : Real.log ((B + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((B + 1 : ℕ) : ℝ) := by
    have hspos : 0 < Real.sqrt ((B + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    calc Real.log ((B + 1 : ℕ) : ℝ)
        = Real.log (Real.sqrt ((B + 1 : ℕ) : ℝ) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt ((B + 1 : ℕ) : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt ((B + 1 : ℕ) : ℝ) - 1) := by
          gcongr; exact Real.log_le_sub_one_of_pos hspos
      _ ≤ 2 * Real.sqrt ((B + 1 : ℕ) : ℝ) := by linarith
  have hmul_le : 8 * (m : ℝ) * Real.sqrt ((B + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
    have hsq_ineq : (8 * (m : ℝ) * Real.sqrt ((B + 1 : ℕ) : ℝ)) ^ 2 ≤ (B : ℝ) ^ 2 := by
      have h1 : (8 * (m : ℝ) * Real.sqrt ((B + 1 : ℕ) : ℝ)) ^ 2 =
          64 * (m : ℝ) ^ 2 * ((B + 1 : ℕ) : ℝ) := by
        rw [mul_pow, mul_pow, hsq]; ring
      rw [h1]
      have hBeq : ((B + 1 : ℕ) : ℝ) = (B : ℝ) + 1 := by push_cast; ring
      have hBval : (B : ℝ) = 64 * (m : ℝ) ^ 2 + 2 := by dsimp [B]; push_cast; ring
      rw [hBeq, hBval]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((B + 1 : ℕ) : ℝ)]
  rw [div_le_div_iff₀ hBpos (by positivity : (0 : ℝ) < 2 * (m : ℝ)), one_mul]
  nlinarith

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 := by norm_num
    rw [h2]
    linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp ((1 : ℝ) / 2) < 2 := by nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private lemma bfull_card_le_prod {B n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ^ B ∣ a).card ≤
      ∏ p ∈ n.primeFactors.filter (fun p => B ≤ n.factorization p), (n.factorization p + 1) := by
  let S := n.divisors.filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ^ B ∣ a
  let PB := n.primeFactors.filter fun p => B ≤ n.factorization p
  let f : ℕ → (p : PB) → Fin (n.factorization p.1 + 1) := fun a p =>
    if h : a.factorization p.1 < n.factorization p.1 + 1 then ⟨a.factorization p.1, h⟩
    else ⟨0, Nat.succ_pos _⟩
  have hcard : Fintype.card ((p : PB) → Fin (n.factorization p.1 + 1)) =
      ∏ p ∈ PB, (n.factorization p + 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort PB (fun p => n.factorization p + 1)
  rw [← hcard]
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hfab
    have ha_div : a ∣ n := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
    have hb_div : b ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hb).1).1
    have ha_ne : a ≠ 0 := ne_zero_of_dvd_ne_zero hn ha_div
    have hb_ne : b ≠ 0 := ne_zero_of_dvd_ne_zero hn hb_div
    have ha_bf : ∀ p, p.Prime → p ∣ a → p ^ B ∣ a := (mem_filter.mp ha).2
    have hb_bf : ∀ p, p.Prime → p ∣ b → p ^ B ∣ b := (mem_filter.mp hb).2
    have hfac_eq : a.factorization = b.factorization := by
      ext p
      by_cases hp : p ∈ PB
      · have hval := congrArg (fun g => (g ⟨p, hp⟩).1) hfab
        have hlt_a : a.factorization p < n.factorization p + 1 :=
          Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd ha_ne hn).mpr ha_div p)
        have hlt_b : b.factorization p < n.factorization p + 1 :=
          Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd hb_ne hn).mpr hb_div p)
        simpa only [f, dif_pos hlt_a, dif_pos hlt_b] using hval
      · have ha0 : a.factorization p = 0 := by
          by_contra hne
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hpa : p ∣ a := hp_pr.dvd_iff_one_le_factorization ha_ne |>.mpr (Nat.pos_of_ne_zero hne)
          have hpBa : p ^ B ∣ a := ha_bf p hp_pr hpa
          have hpBn : p ^ B ∣ n := dvd_trans hpBa ha_div
          have hBle : B ≤ n.factorization p := (hp_pr.pow_dvd_iff_le_factorization hn).mp hpBn
          have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hpa ha_div, hn⟩
          exact hp (mem_filter.mpr ⟨hpmem, hBle⟩)
        have hb0 : b.factorization p = 0 := by
          by_contra hne
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne)
          have hpb : p ∣ b := hp_pr.dvd_iff_one_le_factorization hb_ne |>.mpr (Nat.pos_of_ne_zero hne)
          have hpBb : p ^ B ∣ b := hb_bf p hp_pr hpb
          have hpBn : p ^ B ∣ n := dvd_trans hpBb hb_div
          have hBle : B ≤ n.factorization p := (hp_pr.pow_dvd_iff_le_factorization hn).mp hpBn
          have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hpb hb_div, hn⟩
          exact hp (mem_filter.mpr ⟨hpmem, hBle⟩)
        rw [ha0, hb0]
    exact Nat.eq_of_factorization_eq ha_ne hb_ne (fun p => congrArg (fun g => g p) hfac_eq)
  simpa only [Finset.card_univ] using Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj

end OMA.P_Erdos1060_H1

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R2.H1 := by
  open Finset Real OMA.P_Erdos1060_H1 in
  open scoped Classical in
  intro m hm
  let B : ℕ := 64 * m ^ 2 + 2
  let L0 : ℝ := (512 * (m : ℝ)) ^ 4 + 16
  let N : ℕ := Nat.ceil (Real.exp L0) + 3
  refine ⟨B, N, by dsimp [B]; omega, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : n ≠ 0 := by omega
  set L : ℝ := Real.log (n : ℝ)
  set LL : ℝ := Real.log L
  have hL_ge : L0 ≤ L := by
    have hce : Real.exp L0 ≤ (n : ℝ) := by
      calc Real.exp L0 ≤ (Nat.ceil (Real.exp L0) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp L0) ≤ N by omega)
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    calc L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hce
  have hL16 : 16 ≤ L := by
    have : (0 : ℝ) ≤ (512 * (m : ℝ)) ^ 4 := by positivity
    linarith
  have hLpos : 0 < L := by linarith
  have hLL1 : 1 < LL := by
    have he16 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he16 hL16)
    rwa [Real.log_exp] at h1
  have hLLpos : 0 < LL := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  -- Bound 4 * m * LL^2 <= (1/2) * sqrt L using s = sqrt(sqrt(sqrt L))
  let s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt L))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.sqrt (Real.sqrt L) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = Real.sqrt L := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt (Real.sqrt L) ^ 2 := by rw [hs2]
      _ = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
  have hs8 : s ^ 8 = L := by
    calc s ^ 8 = (s ^ 4) ^ 2 := by ring
      _ = Real.sqrt L ^ 2 := by rw [hs4]
      _ = L := Real.sq_sqrt hLpos.le
  have hs_pos : 0 < s := by
    by_contra hle
    have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs_nonneg
    rw [hs0, zero_pow (by norm_num)] at hs8
    linarith
  have hLL_le_8s : LL ≤ 8 * s := by
    calc LL = Real.log (s ^ 8) := by rw [hs8]
      _ = 8 * Real.log s := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * (s - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hs_pos
      _ ≤ 8 * s := by linarith
  have h512_le_s2 : 512 * (m : ℝ) ≤ s ^ 2 := by
    have h4 : (512 * (m : ℝ)) ^ 4 ≤ (s ^ 2) ^ 4 := by
      have : (s ^ 2) ^ 4 = L := by rw [← pow_mul]; exact hs8
      rw [this]
      linarith
    have h2 : (512 * (m : ℝ)) ^ 2 ≤ (s ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (512 * (m : ℝ)), sq_nonneg (s ^ 2)]
    nlinarith [sq_nonneg s]
  have hdenom_le : 4 * (m : ℝ) * LL ^ 2 ≤ (1 / 2 : ℝ) * Real.sqrt L := by
    have hLL2 : LL ^ 2 ≤ 64 * s ^ 2 := by nlinarith
    have hstep1 : 4 * (m : ℝ) * LL ^ 2 ≤ 256 * (m : ℝ) * s ^ 2 := by nlinarith
    have hstep2 : 256 * (m : ℝ) * s ^ 2 ≤ (1 / 2 : ℝ) * s ^ 4 := by
      have : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith
    rw [hs4] at hstep2
    linarith
  have hsqrtL_ge4 : 4 ≤ Real.sqrt L := by
    have : (4 : ℝ) ^ 2 ≤ Real.sqrt L ^ 2 := by rw [Real.sq_sqrt hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  have hfrac_ge : 2 * Real.sqrt L ≤ L / (4 * (m : ℝ) * LL ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ) * LL ^ 2)]
    have h1 : (2 * Real.sqrt L) * (4 * (m : ℝ) * LL ^ 2) ≤ (2 * Real.sqrt L) * ((1 / 2 : ℝ) * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hdenom_le (by positivity)
    have h2 : (2 * Real.sqrt L) * ((1 / 2 : ℝ) * Real.sqrt L) = L := by
      calc (2 * Real.sqrt L) * ((1 / 2 : ℝ) * Real.sqrt L) = Real.sqrt L ^ 2 := by ring
        _ = L := Real.sq_sqrt hLpos.le
    linarith
  let Y : ℕ := Nat.floor (L / (4 * (m : ℝ) * LL ^ 2))
  have hY_le : (Y : ℝ) ≤ L / (4 * (m : ℝ) * LL ^ 2) := Nat.floor_le (by positivity)
  have hY_ge_sqrt : Real.sqrt L ≤ (Y : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L / (4 * (m : ℝ) * LL ^ 2))
    linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hlogY : LL / 2 ≤ Real.log (Y : ℝ) := by
    have h1 : Real.log (Real.sqrt L) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (Real.sqrt_pos.mpr hLpos) hY_ge_sqrt
    have h2 : 2 * Real.log (Real.sqrt L) = LL := by
      calc 2 * Real.log (Real.sqrt L) = Real.log (Real.sqrt L ^ 2) := by rw [Real.log_pow]; norm_num
        _ = LL := by rw [Real.sq_sqrt hLpos.le]
    linarith
  -- Split B-full prime factors at Y
  let S := n.divisors.filter fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ^ B ∣ a
  let PB := n.primeFactors.filter fun p => B ≤ n.factorization p
  let Psmall := PB.filter fun p => p ≤ Y
  let Plarge := PB.filter fun p => ¬ p ≤ Y
  change (S.card : ℝ) ≤ (n : ℝ) ^ (1 / ((m : ℝ) * LL))
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero]
    exact Real.rpow_nonneg hn_pos.le _
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
  have hcard_le : (S.card : ℝ) ≤ ∏ p ∈ PB, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast bfull_card_le_prod (B := B) hn_ne
  have hsplit_prod : (∏ p ∈ PB, ((n.factorization p + 1 : ℕ) : ℝ)) =
      (∏ p ∈ Psmall, ((n.factorization p + 1 : ℕ) : ℝ)) *
      (∏ p ∈ Plarge, ((n.factorization p + 1 : ℕ) : ℝ)) :=
    (Finset.prod_filter_mul_prod_filter_not PB (fun p => p ≤ Y) _).symm
  have hprod_pos : ∀ T : Finset ℕ, (0 : ℝ) < ∏ p ∈ T, ((n.factorization p + 1 : ℕ) : ℝ) :=
    fun T => Finset.prod_pos fun p _ => by positivity
  have hlog_card : Real.log (S.card : ℝ) ≤
      (∑ p ∈ Psmall, Real.log ((n.factorization p + 1 : ℕ) : ℝ)) +
      (∑ p ∈ Plarge, Real.log ((n.factorization p + 1 : ℕ) : ℝ)) := by
    have h1 := Real.log_le_log hSpos hcard_le
    rw [hsplit_prod, Real.log_mul (hprod_pos Psmall).ne' (hprod_pos Plarge).ne',
        Real.log_prod (fun p _ => by positivity), Real.log_prod (fun p _ => by positivity)] at h1
    exact h1
  -- Small primes bound: sum_{p in Psmall} log(v_p + 1) <= L / (2 * m * LL)
  have hsmall_term : ∀ p ∈ Psmall, Real.log ((n.factorization p + 1 : ℕ) : ℝ) ≤ 2 * LL := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
    have hp2 : 2 ≤ p := hp_pr.two_le
    have h2pow : 2 ^ (n.factorization p) ≤ n := by
      calc 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp2 _
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) (Nat.ordProj_dvd n p)
    have h2powR : (2 : ℝ) ^ (n.factorization p) ≤ (n : ℝ) := by exact_mod_cast h2pow
    have hlog2 : (n.factorization p : ℝ) * Real.log 2 ≤ L := by
      have h := Real.log_le_log (by positivity) h2powR
      rwa [Real.log_pow] at h
    have hv_le : (n.factorization p : ℝ) ≤ 2 * L := by nlinarith [half_lt_log_two]
    have hv1_le : ((n.factorization p + 1 : ℕ) : ℝ) ≤ L ^ 2 := by
      push_cast; nlinarith
    calc Real.log ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ Real.log (L ^ 2) := Real.log_le_log (by positivity) hv1_le
      _ = 2 * LL := by rw [Real.log_pow]; norm_num; rfl
  have hPsmall_card : (Psmall.card : ℝ) ≤ (Y : ℝ) := by
    have hsub : Psmall ⊆ Finset.Icc 1 Y := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
      exact Finset.mem_Icc.mpr ⟨hp_pr.one_le, (mem_filter.mp hp).2⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    exact_mod_cast (hle.trans (by omega : Y + 1 - 1 ≤ Y))
  have hsmall_sum : ∑ p ∈ Psmall, Real.log ((n.factorization p + 1 : ℕ) : ℝ) ≤
      L / (2 * (m : ℝ) * LL) := by
    calc ∑ p ∈ Psmall, Real.log ((n.factorization p + 1 : ℕ) : ℝ)
        ≤ ∑ _p ∈ Psmall, (2 * LL) := Finset.sum_le_sum hsmall_term
      _ = (Psmall.card : ℝ) * (2 * LL) := by simp
      _ ≤ (Y : ℝ) * (2 * LL) := mul_le_mul_of_nonneg_right hPsmall_card (by positivity)
      _ ≤ (L / (4 * (m : ℝ) * LL ^ 2)) * (2 * LL) :=
          mul_le_mul_of_nonneg_right hY_le (by positivity)
      _ = L / (2 * (m : ℝ) * LL) := by field_simp [hmpos.ne', hLLpos.ne']; ring
  -- Large primes bound: sum_{p in Plarge} log(v_p + 1) <= L / (2 * m * LL)
  have hlarge_exp_sum : (∑ p ∈ Plarge, (n.factorization p : ℝ)) ≤ 2 * L / LL := by
    have hprod_dvd : (∏ p ∈ Plarge, p ^ (n.factorization p)) ∣ n := by
      have hsub : Plarge ⊆ n.primeFactors := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
      calc ∏ p ∈ Plarge, p ^ n.factorization p
          ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
            Finset.prod_dvd_prod_of_subset Plarge n.primeFactors (fun p => p ^ n.factorization p) hsub
        _ = n := (Nat.prod_primeFactors_pow_factorization hn_ne).symm
    have hYpow_le : Y ^ (∑ p ∈ Plarge, n.factorization p) ≤ n := by
      calc Y ^ (∑ p ∈ Plarge, n.factorization p)
          = ∏ p ∈ Plarge, Y ^ (n.factorization p) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ p ∈ Plarge, p ^ (n.factorization p) := by
            refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
            have hgt : Y < p := Nat.lt_of_not_ge (mem_filter.mp hp).2
            exact Nat.pow_le_pow_left hgt.le _
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn_ne) hprod_dvd
    have hYpowR : (Y : ℝ) ^ (∑ p ∈ Plarge, n.factorization p) ≤ (n : ℝ) := by exact_mod_cast hYpow_le
    have hlog_pow := Real.log_le_log (pow_pos hY_pos _) hYpowR
    rw [Real.log_pow, Nat.cast_sum] at hlog_pow
    rw [le_div_iff₀ hLLpos]
    have hsum_nonneg : (0 : ℝ) ≤ ∑ p ∈ Plarge, (n.factorization p : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  have hlarge_sum : ∑ p ∈ Plarge, Real.log ((n.factorization p + 1 : ℕ) : ℝ) ≤
      L / (2 * (m : ℝ) * LL) := by
    have hB2 : 2 ≤ B := by dsimp [B]; omega
    have hstep1 : ∑ p ∈ Plarge, Real.log ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (∑ p ∈ Plarge, (n.factorization p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hBp : B ≤ n.factorization p := (mem_filter.mp (mem_filter.mp hp).1).2
      exact log_succ_le_of_ge hB2 hBp
    have hlogB_nonneg : 0 ≤ Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ B + 1 by omega))) (by positivity)
    have hstep2 : (Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (∑ p ∈ Plarge, (n.factorization p : ℝ)) ≤
        (Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (2 * L / LL) :=
      mul_le_mul_of_nonneg_left hlarge_exp_sum hlogB_nonneg
    have hstep3 : (Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (2 * L / LL) =
        (2 * Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (L / LL) := by ring
    have hBbound : 2 * Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ) ≤ 1 / (2 * (m : ℝ)) :=
      two_log_B_bound hm
    have hstep4 : (2 * Real.log ((B + 1 : ℕ) : ℝ) / (B : ℝ)) * (L / LL) ≤
        (1 / (2 * (m : ℝ))) * (L / LL) :=
      mul_le_mul_of_nonneg_right hBbound (by positivity)
    have hstep5 : (1 / (2 * (m : ℝ))) * (L / LL) = L / (2 * (m : ℝ) * LL) := by ring
    linarith
  have hlog_total : Real.log (S.card : ℝ) ≤ L * (1 / ((m : ℝ) * LL)) := by
    have hsum : L / (2 * (m : ℝ) * LL) + L / (2 * (m : ℝ) * LL) = L * (1 / ((m : ℝ) * LL)) := by
      field_simp [hmpos.ne', hLLpos.ne']; ring
    linarith
  calc (S.card : ℝ) = Real.exp (Real.log (S.card : ℝ)) := (Real.exp_log hSpos).symm
    _ ≤ Real.exp (L * (1 / ((m : ℝ) * LL))) := Real.exp_le_exp.mpr hlog_total
    _ = (n : ℝ) ^ (1 / ((m : ℝ) * LL)) := (Real.rpow_def_of_pos hn_pos _).symm
