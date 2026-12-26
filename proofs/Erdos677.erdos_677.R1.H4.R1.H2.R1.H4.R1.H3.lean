import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1

open Finset

namespace Erdos677HansonH3

/-- Helper: monotonicity of `Finset.lcmInterval 0 n`. -/
private lemma lcmInterval_zero_mono {a b : ℕ} (h : a ≤ b) :
    Finset.lcmInterval 0 a ≤ Finset.lcmInterval 0 b := by
  have hd : Finset.lcmInterval 0 a ∣ Finset.lcmInterval 0 b := by
    refine Finset.lcm_dvd fun x hx => ?_
    simp only [mem_Ioc] at hx
    exact Finset.dvd_lcm (mem_Ioc.mpr ⟨hx.1, by omega⟩)
  exact Nat.le_of_dvd (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 b) hd

private lemma dvd_lcmInterval_zero {x n : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    x ∣ Finset.lcmInterval 0 n :=
  Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨by omega, by omega⟩)

/-- Strip all factors of `d` from `x` with fuel. -/
private def stripPowAux : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | fuel + 1, x, d =>
    if d ≤ 1 then x
    else if x % d == 0 then stripPowAux fuel (x / d) d
    else x

private lemma stripPowAux_prime_pow {p s fuel : ℕ} (hp : p.Prime) (hs : s ≤ fuel) :
    stripPowAux fuel (p ^ s) p = 1 := by
  induction s generalizing fuel with
  | zero =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      have hmod : ¬ (1 % p == 0) = true := by
        simp [Nat.mod_eq_of_lt hp.one_lt]
      simp [stripPowAux, hp1, hmod]
  | succ s ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hp1 : ¬ p ≤ 1 := by have := hp.two_le; omega
      have hmod : p ^ (s + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
      simp only [stripPowAux, hp1, ↓reduceIte, hmod, beq_self_eq_true]
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      exact ih (by omega)

/-- Check that if `x` is a prime power `p^s` (`s ≥ 1`), then `p ∣ M`. -/
private def checkDivLoop (M x d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if x < d * d then M % x == 0
    else if x % d == 0 then
      if stripPowAux x x d == 1 then M % d == 0 else true
    else checkDivLoop M x (d + 1) fuel

private lemma checkDivLoop_sound {M x d fuel p s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) (hx : x = p ^ s)
    (hd2 : 2 ≤ d) (hdp : ∀ k, 2 ≤ k → k < d → ¬ k ∣ x)
    (hfuel : p + 1 ≤ d + fuel)
    (hok : checkDivLoop M x d fuel = true) : p ∣ M := by
  induction fuel generalizing d with
  | zero =>
    exfalso
    have hpd : p < d := by omega
    exact hdp p hp.two_le hpd (hx ▸ dvd_pow_self p (by omega))
  | succ fuel ih =>
    simp only [checkDivLoop] at hok
    by_cases hsq : x < d * d
    · rw [if_pos hsq] at hok
      have hmod : M % x = 0 := by simpa using hok
      have hxp : p ∣ x := hx ▸ dvd_pow_self p (by omega)
      exact dvd_trans hxp (Nat.dvd_of_mod_eq_zero hmod)
    · rw [if_neg hsq] at hok
      by_cases hdx : x % d == 0
      · rw [if_pos hdx] at hok
        have hdvdx : d ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using hdx)
        have hdeq : d = p := by
          have hd_pow : ∃ s' ≥ 1, d = p ^ s' := by
            rw [hx] at hdvdx
            rcases (Nat.dvd_prime_pow hp).mp hdvdx with ⟨k, _, rfl⟩
            refine ⟨k, ?_, rfl⟩
            by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hd2
          rcases hd_pow with ⟨s', hs', hds'⟩
          have hple : p ≤ d := by
            rw [hds']; exact Nat.le_self_pow (by omega) p
          by_contra hne
          have hlt : p < d := lt_of_le_of_ne hple (Ne.symm hne)
          exact hdp p hp.two_le hlt (hx ▸ dvd_pow_self p (by omega))
        subst hdeq
        have hsp : stripPowAux x x d = 1 := by
          have hle : s ≤ x := by
            rw [hx]
            exact le_trans (Nat.lt_pow_self hp.one_lt).le le_rfl
          rw [hx]
          exact stripPowAux_prime_pow hp (by simpa [hx] using hle)
        rw [hsp] at hok
        simp only [beq_self_eq_true, ↓reduceIte] at hok
        exact Nat.dvd_of_mod_eq_zero (by simpa using hok)
      · rw [if_neg hdx] at hok
        have hndvd : ¬ d ∣ x := fun h => by
          have : (x % d == 0) = true := by simp [Nat.mod_eq_zero_of_dvd h]
          exact hdx this
        have hdp' : ∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ x := by
          intro k hk2 hkd
          by_cases heq : k = d
          · subst heq; exact hndvd
          · exact hdp k hk2 (by omega)
        exact ih (by omega) hdp' (by omega) hok

private def checkRange (a b M : ℕ) : Bool :=
  (List.range (b - a)).all fun i =>
    let x := a + 1 + i
    checkDivLoop M x 2 x

private lemma checkRange_append (a c b M : ℕ) (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : checkRange a c M = true) (h2 : checkRange c b M = true) :
    checkRange a b M = true := by
  unfold checkRange at *
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases hlt : i < c - a
  · exact h1 i (List.mem_range.mpr hlt)
  · have hmem : i - (c - a) ∈ List.range (b - c) := by rw [List.mem_range]; omega
    have hx := h2 (i - (c - a)) hmem
    have heq : c + 1 + (i - (c - a)) = a + 1 + i := by omega
    simpa only [heq] using hx

private lemma lcm_step_ok (a b M : ℕ) (hb : b < 2 * a) (hM : M ≠ 0)
    (hcheck : checkRange a b M = true) :
    Finset.lcmInterval 0 b ∣ Finset.lcmInterval 0 a * M := by
  have hLa_pos : 0 < Finset.lcmInterval 0 a :=
    OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 a
  have hLb_pos : 0 < Finset.lcmInterval 0 b :=
    OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 b
  have hRHS_ne : Finset.lcmInterval 0 a * M ≠ 0 := mul_ne_zero (ne_of_gt hLa_pos) hM
  rw [← Nat.factorization_le_iff_dvd (ne_of_gt hLb_pos) hRHS_ne]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (ne_of_gt hLa_pos) hM, Finsupp.add_apply]
    set s : ℕ := (Finset.lcmInterval 0 b).factorization p
    by_cases hs_le : s ≤ (Finset.lcmInterval 0 a).factorization p
    · omega
    · have hs1 : 1 ≤ s := by omega
      have hps_dvd : p ^ s ∣ Finset.lcmInterval 0 b :=
        (hp.pow_dvd_iff_le_factorization (ne_of_gt hLb_pos)).mpr le_rfl
      have hps_le_b : p ^ s ≤ b := by
        have h := (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.prime_pow_dvd_lcmInterval_iff hp).mp hps_dvd
        rcases h with h0 | ⟨i, hi, hd⟩
        · omega
        · simp only [mem_Ioc] at hi
          have := Nat.le_of_dvd (by omega) hd
          omega
      have hps_gt_a : a < p ^ s := by
        by_contra hle; push Not at hle
        have hd : p ^ s ∣ Finset.lcmInterval 0 a := dvd_lcmInterval_zero (Nat.pow_pos hp.pos) hle
        have : s ≤ (Finset.lcmInterval 0 a).factorization p :=
          (hp.pow_dvd_iff_le_factorization (ne_of_gt hLa_pos)).mp hd
        omega
      have hpred_le_a : p ^ (s - 1) ≤ a := by
        have hmul : p * p ^ (s - 1) = p ^ s := by
          conv_rhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
        have h2 : 2 * p ^ (s - 1) ≤ p ^ s := by
          calc 2 * p ^ (s - 1) ≤ p * p ^ (s - 1) := Nat.mul_le_mul_right _ hp.two_le
            _ = p ^ s := hmul
        omega
      have hs_eq : s ≤ (Finset.lcmInterval 0 a).factorization p + 1 := by
        have hd : p ^ (s - 1) ∣ Finset.lcmInterval 0 a :=
          dvd_lcmInterval_zero (Nat.pow_pos hp.pos) hpred_le_a
        have := (hp.pow_dvd_iff_le_factorization (ne_of_gt hLa_pos)).mp hd
        omega
      have hmem_range : p ^ s - (a + 1) ∈ List.range (b - a) := by
        rw [List.mem_range]; omega
      have hok : checkDivLoop M (p ^ s) 2 (p ^ s) = true := by
        have hall := List.all_eq_true.mp hcheck _ hmem_range
        have hx_eq : a + 1 + (p ^ s - (a + 1)) = p ^ s := by omega
        simpa [hx_eq] using hall
      have hple : p + 1 ≤ 2 + p ^ s := by
        have h1 : p ≤ p ^ s := Nat.le_self_pow (by omega) p
        omega
      have hpdvdM : p ∣ M :=
        checkDivLoop_sound hp hs1 rfl (by omega) (fun k hk2 hlt => by omega) hple hok
      have hvpM : 1 ≤ M.factorization p := by
        simpa using (hp.pow_dvd_iff_le_factorization hM).mp (by simpa using hpdvdM)
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma p3_200_val : (3 : ℕ) ^ 200 = 265613988875874769338781322035779626829233452653394495974574961739092490901302182994384699044001 := by norm_num
private lemma h_dvd_init : Finset.lcmInterval 0 6 ∣ 60 := by decide
private lemma h_dvd_0 : Finset.lcmInterval 0 8 ∣ 840 := by
  have hstep : Finset.lcmInterval 0 8 ∣ Finset.lcmInterval 0 6 * 14 :=
    lcm_step_ok 6 8 14 (by omega) (by norm_num) (by decide)
  have hmul : 60 * 14 = 840 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_init 14)
private lemma h_le_0 {n : ℕ} (ha : 7 ≤ n) (hb : n ≤ 8) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 840 ≤ 3 ^ 7 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 8 := lcmInterval_zero_mono hb
    _ ≤ 840 := Nat.le_of_dvd (by norm_num) h_dvd_0
    _ ≤ 3 ^ 7 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_1 : Finset.lcmInterval 0 10 ∣ 2520 := by
  have hstep : Finset.lcmInterval 0 10 ∣ Finset.lcmInterval 0 8 * 3 :=
    lcm_step_ok 8 10 3 (by omega) (by norm_num) (by decide)
  have hmul : 840 * 3 = 2520 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_0 3)
private lemma h_le_1 {n : ℕ} (ha : 9 ≤ n) (hb : n ≤ 10) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 2520 ≤ 3 ^ 9 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 10 := lcmInterval_zero_mono hb
    _ ≤ 2520 := Nat.le_of_dvd (by norm_num) h_dvd_1
    _ ≤ 3 ^ 9 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_2 : Finset.lcmInterval 0 12 ∣ 27720 := by
  have hstep : Finset.lcmInterval 0 12 ∣ Finset.lcmInterval 0 10 * 11 :=
    lcm_step_ok 10 12 11 (by omega) (by norm_num) (by decide)
  have hmul : 2520 * 11 = 27720 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_1 11)
private lemma h_le_2 {n : ℕ} (ha : 11 ≤ n) (hb : n ≤ 12) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 27720 ≤ 3 ^ 11 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 12 := lcmInterval_zero_mono hb
    _ ≤ 27720 := Nat.le_of_dvd (by norm_num) h_dvd_2
    _ ≤ 3 ^ 11 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_3 : Finset.lcmInterval 0 16 ∣ 720720 := by
  have hstep : Finset.lcmInterval 0 16 ∣ Finset.lcmInterval 0 12 * 26 :=
    lcm_step_ok 12 16 26 (by omega) (by norm_num) (by decide)
  have hmul : 27720 * 26 = 720720 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_2 26)
private lemma h_le_3 {n : ℕ} (ha : 13 ≤ n) (hb : n ≤ 16) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 720720 ≤ 3 ^ 13 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 16 := lcmInterval_zero_mono hb
    _ ≤ 720720 := Nat.le_of_dvd (by norm_num) h_dvd_3
    _ ≤ 3 ^ 13 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_4 : Finset.lcmInterval 0 18 ∣ 12252240 := by
  have hstep : Finset.lcmInterval 0 18 ∣ Finset.lcmInterval 0 16 * 17 :=
    lcm_step_ok 16 18 17 (by omega) (by norm_num) (by decide)
  have hmul : 720720 * 17 = 12252240 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_3 17)
private lemma h_le_4 {n : ℕ} (ha : 17 ≤ n) (hb : n ≤ 18) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 12252240 ≤ 3 ^ 17 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 18 := lcmInterval_zero_mono hb
    _ ≤ 12252240 := Nat.le_of_dvd (by norm_num) h_dvd_4
    _ ≤ 3 ^ 17 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_5 : Finset.lcmInterval 0 22 ∣ 232792560 := by
  have hstep : Finset.lcmInterval 0 22 ∣ Finset.lcmInterval 0 18 * 19 :=
    lcm_step_ok 18 22 19 (by omega) (by norm_num) (by decide)
  have hmul : 12252240 * 19 = 232792560 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_4 19)
private lemma h_le_5 {n : ℕ} (ha : 19 ≤ n) (hb : n ≤ 22) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 232792560 ≤ 3 ^ 19 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 22 := lcmInterval_zero_mono hb
    _ ≤ 232792560 := Nat.le_of_dvd (by norm_num) h_dvd_5
    _ ≤ 3 ^ 19 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_6 : Finset.lcmInterval 0 28 ∣ 80313433200 := by
  have hstep : Finset.lcmInterval 0 28 ∣ Finset.lcmInterval 0 22 * 345 :=
    lcm_step_ok 22 28 345 (by omega) (by norm_num) (by decide)
  have hmul : 232792560 * 345 = 80313433200 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_5 345)
private lemma h_le_6 {n : ℕ} (ha : 23 ≤ n) (hb : n ≤ 28) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 80313433200 ≤ 3 ^ 23 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 28 := lcmInterval_zero_mono hb
    _ ≤ 80313433200 := Nat.le_of_dvd (by norm_num) h_dvd_6
    _ ≤ 3 ^ 23 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_7 : Finset.lcmInterval 0 30 ∣ 2329089562800 := by
  have hstep : Finset.lcmInterval 0 30 ∣ Finset.lcmInterval 0 28 * 29 :=
    lcm_step_ok 28 30 29 (by omega) (by norm_num) (by decide)
  have hmul : 80313433200 * 29 = 2329089562800 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_6 29)
private lemma h_le_7 {n : ℕ} (ha : 29 ≤ n) (hb : n ≤ 30) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 2329089562800 ≤ 3 ^ 29 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 30 := lcmInterval_zero_mono hb
    _ ≤ 2329089562800 := Nat.le_of_dvd (by norm_num) h_dvd_7
    _ ≤ 3 ^ 29 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_8 : Finset.lcmInterval 0 36 ∣ 144403552893600 := by
  have hstep : Finset.lcmInterval 0 36 ∣ Finset.lcmInterval 0 30 * 62 :=
    lcm_step_ok 30 36 62 (by omega) (by norm_num) (by decide)
  have hmul : 2329089562800 * 62 = 144403552893600 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_7 62)
private lemma h_le_8 {n : ℕ} (ha : 31 ≤ n) (hb : n ≤ 36) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 144403552893600 ≤ 3 ^ 31 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 36 := lcmInterval_zero_mono hb
    _ ≤ 144403552893600 := Nat.le_of_dvd (by norm_num) h_dvd_8
    _ ≤ 3 ^ 31 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_9 : Finset.lcmInterval 0 42 ∣ 219060189739591200 := by
  have hstep : Finset.lcmInterval 0 42 ∣ Finset.lcmInterval 0 36 * 1517 :=
    lcm_step_ok 36 42 1517 (by omega) (by norm_num) (by decide)
  have hmul : 144403552893600 * 1517 = 219060189739591200 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_8 1517)
private lemma h_le_9 {n : ℕ} (ha : 37 ≤ n) (hb : n ≤ 42) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 219060189739591200 ≤ 3 ^ 37 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 42 := lcmInterval_zero_mono hb
    _ ≤ 219060189739591200 := Nat.le_of_dvd (by norm_num) h_dvd_9
    _ ≤ 3 ^ 37 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_10 : Finset.lcmInterval 0 46 ∣ 9419588158802421600 := by
  have hstep : Finset.lcmInterval 0 46 ∣ Finset.lcmInterval 0 42 * 43 :=
    lcm_step_ok 42 46 43 (by omega) (by norm_num) (by decide)
  have hmul : 219060189739591200 * 43 = 9419588158802421600 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_9 43)
private lemma h_le_10 {n : ℕ} (ha : 43 ≤ n) (hb : n ≤ 46) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 9419588158802421600 ≤ 3 ^ 43 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 46 := lcmInterval_zero_mono hb
    _ ≤ 9419588158802421600 := Nat.le_of_dvd (by norm_num) h_dvd_10
    _ ≤ 3 ^ 43 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_11 : Finset.lcmInterval 0 52 ∣ 3099044504245996706400 := by
  have hstep : Finset.lcmInterval 0 52 ∣ Finset.lcmInterval 0 46 * 329 :=
    lcm_step_ok 46 52 329 (by omega) (by norm_num) (by decide)
  have hmul : 9419588158802421600 * 329 = 3099044504245996706400 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_10 329)
private lemma h_le_11 {n : ℕ} (ha : 47 ≤ n) (hb : n ≤ 52) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 3099044504245996706400 ≤ 3 ^ 47 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 52 := lcmInterval_zero_mono hb
    _ ≤ 3099044504245996706400 := Nat.le_of_dvd (by norm_num) h_dvd_11
    _ ≤ 3 ^ 47 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_12 : Finset.lcmInterval 0 60 ∣ 9690712164777231700912800 := by
  have hstep : Finset.lcmInterval 0 60 ∣ Finset.lcmInterval 0 52 * 3127 :=
    lcm_step_ok 52 60 3127 (by omega) (by norm_num) (by decide)
  have hmul : 3099044504245996706400 * 3127 = 9690712164777231700912800 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_11 3127)
private lemma h_le_12 {n : ℕ} (ha : 53 ≤ n) (hb : n ≤ 60) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 9690712164777231700912800 ≤ 3 ^ 53 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 60 := lcmInterval_zero_mono hb
    _ ≤ 9690712164777231700912800 := Nat.le_of_dvd (by norm_num) h_dvd_12
    _ ≤ 3 ^ 53 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_13 : Finset.lcmInterval 0 70 ∣ 79211881234889091923261227200 := by
  have hstep : Finset.lcmInterval 0 70 ∣ Finset.lcmInterval 0 60 * 8174 :=
    lcm_step_ok 60 70 8174 (by omega) (by norm_num) (by decide)
  have hmul : 9690712164777231700912800 * 8174 = 79211881234889091923261227200 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_12 8174)
private lemma h_le_13 {n : ℕ} (ha : 61 ≤ n) (hb : n ≤ 70) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 79211881234889091923261227200 ≤ 3 ^ 61 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 70 := lcmInterval_zero_mono hb
    _ ≤ 79211881234889091923261227200 := Nat.le_of_dvd (by norm_num) h_dvd_13
    _ ≤ 3 ^ 61 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_14 : Finset.lcmInterval 0 78 ∣ 410555180440430163438262940577600 := by
  have hstep : Finset.lcmInterval 0 78 ∣ Finset.lcmInterval 0 70 * 5183 :=
    lcm_step_ok 70 78 5183 (by omega) (by norm_num) (by decide)
  have hmul : 79211881234889091923261227200 * 5183 = 410555180440430163438262940577600 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_13 5183)
private lemma h_le_14 {n : ℕ} (ha : 71 ≤ n) (hb : n ≤ 78) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 410555180440430163438262940577600 ≤ 3 ^ 71 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 78 := lcmInterval_zero_mono hb
    _ ≤ 410555180440430163438262940577600 := Nat.le_of_dvd (by norm_num) h_dvd_14
    _ ≤ 3 ^ 71 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_15 : Finset.lcmInterval 0 88 ∣ 8076030954443701744994070304101969600 := by
  have hstep : Finset.lcmInterval 0 88 ∣ Finset.lcmInterval 0 78 * 19671 :=
    lcm_step_ok 78 88 19671 (by omega) (by norm_num) (by decide)
  have hmul : 410555180440430163438262940577600 * 19671 = 8076030954443701744994070304101969600 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_14 19671)
private lemma h_le_15 {n : ℕ} (ha : 79 ≤ n) (hb : n ≤ 88) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 8076030954443701744994070304101969600 ≤ 3 ^ 79 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 88 := lcmInterval_zero_mono hb
    _ ≤ 8076030954443701744994070304101969600 := Nat.le_of_dvd (by norm_num) h_dvd_15
    _ ≤ 3 ^ 79 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_16 : Finset.lcmInterval 0 100 ∣ 69720375229712477164533808935312303556800 := by
  have hstep : Finset.lcmInterval 0 100 ∣ Finset.lcmInterval 0 88 * 8633 :=
    lcm_step_ok 88 100 8633 (by omega) (by norm_num) (by decide)
  have hmul : 8076030954443701744994070304101969600 * 8633 = 69720375229712477164533808935312303556800 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_15 8633)
private lemma h_le_16 {n : ℕ} (ha : 89 ≤ n) (hb : n ≤ 100) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 69720375229712477164533808935312303556800 ≤ 3 ^ 89 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 100 := lcmInterval_zero_mono hb
    _ ≤ 69720375229712477164533808935312303556800 := Nat.le_of_dvd (by norm_num) h_dvd_16
    _ ≤ 3 ^ 89 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_17 : Finset.lcmInterval 0 108 ∣ 77607213796072782293863037935883766647448772800 := by
  have hstep : Finset.lcmInterval 0 108 ∣ Finset.lcmInterval 0 100 * 1113121 :=
    lcm_step_ok 100 108 1113121 (by omega) (by norm_num) (by decide)
  have hmul : 69720375229712477164533808935312303556800 * 1113121 = 77607213796072782293863037935883766647448772800 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_16 1113121)
private lemma h_le_17 {n : ℕ} (ha : 101 ≤ n) (hb : n ≤ 108) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 77607213796072782293863037935883766647448772800 ≤ 3 ^ 101 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 108 := lcmInterval_zero_mono hb
    _ ≤ 77607213796072782293863037935883766647448772800 := Nat.le_of_dvd (by norm_num) h_dvd_17
    _ ≤ 3 ^ 101 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_18 : Finset.lcmInterval 0 120 ∣ 955888052326228459513511038256280353796626534577600 := by
  have hstep : Finset.lcmInterval 0 120 ∣ Finset.lcmInterval 0 108 * 12317 :=
    lcm_step_ok 108 120 12317 (by omega) (by norm_num) (by decide)
  have hmul : 77607213796072782293863037935883766647448772800 * 12317 = 955888052326228459513511038256280353796626534577600 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_17 12317)
private lemma h_le_18 {n : ℕ} (ha : 109 ≤ n) (hb : n ≤ 120) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 955888052326228459513511038256280353796626534577600 ≤ 3 ^ 109 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 120 := lcmInterval_zero_mono hb
    _ ≤ 955888052326228459513511038256280353796626534577600 := Nat.le_of_dvd (by norm_num) h_dvd_18
    _ ≤ 3 ^ 109 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_19 : Finset.lcmInterval 0 136 ∣ 1749342047920660916901891145781670987072592322134428432000 := by
  have hstep : Finset.lcmInterval 0 136 ∣ Finset.lcmInterval 0 120 * 1830070 :=
    lcm_step_ok 120 136 1830070 (by omega) (by norm_num) (by decide)
  have hmul : 955888052326228459513511038256280353796626534577600 * 1830070 = 1749342047920660916901891145781670987072592322134428432000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_18 1830070)
private lemma h_le_19 {n : ℕ} (ha : 121 ≤ n) (hb : n ≤ 136) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 1749342047920660916901891145781670987072592322134428432000 ≤ 3 ^ 121 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 136 := lcmInterval_zero_mono hb
    _ ≤ 1749342047920660916901891145781670987072592322134428432000 := Nat.le_of_dvd (by norm_num) h_dvd_19
    _ ≤ 3 ^ 121 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_20 : Finset.lcmInterval 0 150 ∣ 4963595372164418730243844250278933730416682962970482173955824000 := by
  have hstep : Finset.lcmInterval 0 150 ∣ Finset.lcmInterval 0 136 * 2837407 :=
    lcm_step_ok 136 150 2837407 (by omega) (by norm_num) (by decide)
  have hmul : 1749342047920660916901891145781670987072592322134428432000 * 2837407 = 4963595372164418730243844250278933730416682962970482173955824000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_19 2837407)
private lemma h_le_20 {n : ℕ} (ha : 137 ≤ n) (hb : n ≤ 150) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 4963595372164418730243844250278933730416682962970482173955824000 ≤ 3 ^ 137 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 150 := lcmInterval_zero_mono hb
    _ ≤ 4963595372164418730243844250278933730416682962970482173955824000 := Nat.le_of_dvd (by norm_num) h_dvd_20
    _ ≤ 3 ^ 137 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_21 : Finset.lcmInterval 0 166 ∣ 19180528744528005598576202949542117157359093389512019006369227289584000 := by
  have hstep : Finset.lcmInterval 0 166 ∣ Finset.lcmInterval 0 150 * 3864241 :=
    lcm_step_ok 150 166 3864241 (by omega) (by norm_num) (by decide)
  have hmul : 4963595372164418730243844250278933730416682962970482173955824000 * 3864241 = 19180528744528005598576202949542117157359093389512019006369227289584000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_20 3864241)
private lemma h_le_21 {n : ℕ} (ha : 151 ≤ n) (hb : n ≤ 166) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 19180528744528005598576202949542117157359093389512019006369227289584000 ≤ 3 ^ 151 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 166 := lcmInterval_zero_mono hb
    _ ≤ 19180528744528005598576202949542117157359093389512019006369227289584000 := Nat.le_of_dvd (by norm_num) h_dvd_21
    _ ≤ 3 ^ 151 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_22 : Finset.lcmInterval 0 180 ∣ 1289494614414635084884678239799219980907919666679843581569982055265585117488000 := by
  have hstep : Finset.lcmInterval 0 180 ∣ Finset.lcmInterval 0 166 * 67229357 :=
    lcm_step_ok 166 180 67229357 (by omega) (by norm_num) (by decide)
  have hmul : 19180528744528005598576202949542117157359093389512019006369227289584000 * 67229357 = 1289494614414635084884678239799219980907919666679843581569982055265585117488000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_21 67229357)
private lemma h_le_22 {n : ℕ} (ha : 167 ≤ n) (hb : n ≤ 180) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 1289494614414635084884678239799219980907919666679843581569982055265585117488000 ≤ 3 ^ 167 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 180 := lcmInterval_zero_mono hb
    _ ≤ 1289494614414635084884678239799219980907919666679843581569982055265585117488000 := Nat.le_of_dvd (by norm_num) h_dvd_22
    _ ≤ 3 ^ 167 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_23 : Finset.lcmInterval 0 196 ∣ 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 := by
  have hstep : Finset.lcmInterval 0 196 ∣ Finset.lcmInterval 0 180 * 6672203 :=
    lcm_step_ok 180 196 6672203 (by omega) (by norm_num) (by decide)
  have hmul : 1289494614414635084884678239799219980907919666679843581569982055265585117488000 * 6672203 = 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_22 6672203)
private lemma h_le_23 {n : ℕ} (ha : 181 ≤ n) (hb : n ≤ 196) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 ≤ 3 ^ 181 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 196 := lcmInterval_zero_mono hb
    _ ≤ 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 := Nat.le_of_dvd (by norm_num) h_dvd_23
    _ ≤ 3 ^ 181 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_24 : Finset.lcmInterval 0 222 ∣ 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 := by
  have hstep : Finset.lcmInterval 0 222 ∣ Finset.lcmInterval 0 196 * 8271833 :=
    lcm_step_ok 196 222 8271833 (by omega) (by norm_num) (by decide)
  have hmul : 8603769834781171457272804805623074954273764323780252384481978979089202817658786064000 * 8271833 = 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_23 8271833)
private lemma h_le_24 {n : ℕ} (ha : 197 ≤ n) (hb : n ≤ 222) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hub : 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 ≤ 3 ^ 197 := by norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 222 := lcmInterval_zero_mono hb
    _ ≤ 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 := Nat.le_of_dvd (by norm_num) h_dvd_24
    _ ≤ 3 ^ 197 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_25 : Finset.lcmInterval 0 242 ∣ 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 := by
  have hstep : Finset.lcmInterval 0 242 ∣ Finset.lcmInterval 0 222 * 155574017562503 :=
    lcm_step_ok 222 242 155574017562503 (by omega) (by norm_num) (by decide)
  have hmul : 71168947243747441838927276793711536968235214767668176422286721624536377810802929304135312000 * 155574017562503 = 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_24 155574017562503)
private lemma h_le_25 {n : ℕ} (ha : 223 ≤ n) (hb : n ≤ 242) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 223 = 25005745253694267115918266546661877100947851924479155683111942268320067287614161820805837058931962084566827 := by
    have heq : (3 : ℕ) ^ 223 = (3 ^ 200) * 3 ^ 23 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 ≤ 3 ^ 223 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 242 := lcmInterval_zero_mono hb
    _ ≤ 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 := Nat.le_of_dvd (by norm_num) h_dvd_25
    _ ≤ 3 ^ 223 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_26 : Finset.lcmInterval 0 268 ∣ 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 := by
  have hstep : Finset.lcmInterval 0 268 ∣ Finset.lcmInterval 0 242 * 101792046 :=
    lcm_step_ok 242 268 101792046 (by omega) (by norm_num) (by decide)
  have hmul : 11072039048403613991805450698390694123685474441507072941537485850955437832622863834921425341752329405936000 * 101792046 = 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_25 101792046)
private lemma h_le_26 {n : ℕ} (ha : 243 ≤ n) (hb : n ≤ 268) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 243 = 87189642485960958202911070585860771696964072404731750085525219437990967093723439943475549906831683116791055225665627 := by
    have heq : (3 : ℕ) ^ 243 = (3 ^ 200) * 3 ^ 43 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 ≤ 3 ^ 243 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 268 := lcmInterval_zero_mono hb
    _ ≤ 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 := Nat.le_of_dvd (by norm_num) h_dvd_26
    _ ≤ 3 ^ 243 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_27 : Finset.lcmInterval 0 292 ∣ 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 := by
  have hstep : Finset.lcmInterval 0 292 ∣ Finset.lcmInterval 0 268 * 27298766056493 :=
    lcm_step_ok 268 292 27298766056493 (by omega) (by norm_num) (by decide)
  have hmul : 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000 * 27298766056493 = 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_26 27298766056493)
private lemma h_le_27 {n : ℕ} (ha : 269 ≤ n) (hb : n ≤ 292) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 269 = 221624372819286521775997095693853177764970740877606600870189378499768401423307113448765763603087494981643340039604542994738147283 := by
    have heq : (3 : ℕ) ^ 269 = (3 ^ 200) * 3 ^ 69 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 ≤ 3 ^ 269 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 292 := lcmInterval_zero_mono hb
    _ ≤ 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 := Nat.le_of_dvd (by norm_num) h_dvd_27
    _ ≤ 3 ^ 269 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_28 : Finset.lcmInterval 0 316 ∣ 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 := by
  have hstep : Finset.lcmInterval 0 316 ∣ Finset.lcmInterval 0 292 * 8756100193 :=
    lcm_step_ok 292 316 8756100193 (by omega) (by norm_num) (by decide)
  have hmul : 30766951661432036257097520730189002884501808457271349280434541477083049998681312421410763147264896264746435967273501721768608000 * 8756100193 = 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_27 8756100193)
private lemma h_le_28 {n : ℕ} (ha : 293 ≤ n) (hb : n ≤ 316) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 293 = 62593268888243427522325572648417154077029581904589591436433557420379056779834968721444995955962021668152942131046179260545730559106399531123 := by
    have heq : (3 : ℕ) ^ 293 = (3 ^ 200) * 3 ^ 93 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 ≤ 3 ^ 293 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 316 := lcmInterval_zero_mono hb
    _ ≤ 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 := Nat.le_of_dvd (by norm_num) h_dvd_28
    _ ≤ 3 ^ 293 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_29 : Finset.lcmInterval 0 352 ∣ 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 := by
  have hstep : Finset.lcmInterval 0 352 ∣ Finset.lcmInterval 0 316 * 29975752800679 :=
    lcm_step_ok 316 352 29975752800679 (by omega) (by norm_num) (by decide)
  have hmul : 269398511380686723327154598885429429083463841741562693687783299751353399170482089438608080526043445605871247069105650109763940810141344000 * 29975752800679 = 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_28 29975752800679)
private lemma h_le_29 {n : ℕ} (ha : 317 ≤ n) (hb : n ≤ 352) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 317 = 17678187918937189425425129762265348404304624186638463475929096597991555069648770683672843412379273268176113845487788768161966012911937393135864623398163 := by
    have heq : (3 : ℕ) ^ 317 = (3 ^ 200) * 3 ^ 117 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 ≤ 3 ^ 317 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 352 := lcmInterval_zero_mono hb
    _ ≤ 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 := Nat.le_of_dvd (by norm_num) h_dvd_29
    _ ≤ 3 ^ 317 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_30 : Finset.lcmInterval 0 388 ∣ 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 := by
  have hstep : Finset.lcmInterval 0 388 ∣ Finset.lcmInterval 0 352 * 47844898205448131 :=
    lcm_step_ok 352 388 47844898205448131 (by omega) (by norm_num) (by decide)
  have hmul : 8075423182018373501924266068711926060694249270131076740229633642328875819505265127875963936659987174219026230337622061533499492503158376613849172576000 * 47844898205448131 = 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_29 47844898205448131)
private lemma h_le_30 {n : ℕ} (ha : 353 ≤ n) (hb : n ≤ 388) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 353 = 2653401168404693307532209085056612832595682440942898052047372636896830539188914035073354563174625047799435602624039137420172989968199221632299162226742961879755444014723 := by
    have heq : (3 : ℕ) ^ 353 = (3 ^ 200) * 3 ^ 153 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 ≤ 3 ^ 353 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 388 := lcmInterval_zero_mono hb
    _ ≤ 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 := Nat.le_of_dvd (by norm_num) h_dvd_30
    _ ≤ 3 ^ 353 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_31 : Finset.lcmInterval 0 430 ∣ 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 := by
  have hstep : Finset.lcmInterval 0 430 ∣ Finset.lcmInterval 0 388 * 4467904766228903 :=
    lcm_step_ok 388 430 4467904766228903 (by omega) (by norm_num) (checkRange_append 388 428 430 4467904766228903 (by omega) (by omega) (by decide : checkRange 388 428 4467904766228903 = true) (by decide))
  have hmul : 386367800109585114105216957412648461121040952095821888263003159492344288670085844954632516382768337642014287077098356759459958328289841831157599121592538469635655456000 * 4467904766228903 = 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_30 4467904766228903)
private lemma h_le_31 {n : ℕ} (ha : 389 ≤ n) (hb : n ≤ 430) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 389 = 398261280668333788957556557976905034894793305067471172319436531294699235954224085965775872746629263595516448682875554832240623849525109466681033742905808492539869629876657878442442058483 := by
    have heq : (3 : ℕ) ^ 389 = (3 ^ 200) * 3 ^ 189 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 ≤ 3 ^ 389 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 430 := lcmInterval_zero_mono hb
    _ ≤ 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 := Nat.le_of_dvd (by norm_num) h_dvd_31
    _ ≤ 3 ^ 389 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_32 : Finset.lcmInterval 0 466 ∣ 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 := by
  have hstep : Finset.lcmInterval 0 466 ∣ Finset.lcmInterval 0 430 * 1589563458401864243329 :=
    lcm_step_ok 430 466 1589563458401864243329 (by omega) (by norm_num) (by decide)
  have hmul : 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000 * 1589563458401864243329 = 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_31 1589563458401864243329)
private lemma h_le_32 {n : ℕ} (ha : 431 ≤ n) (hb : n ≤ 466) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 431 = 43577346740950608104565483329051009974790374079616009121679119099258926253289105522254050470939639437476095905675330903608178560487130265979566457870842014105805019016374231276425814004411031113385681619947 := by
    have heq : (3 : ℕ) ^ 431 = (3 ^ 200) * (3 ^ 200) * 3 ^ 31 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 ≤ 3 ^ 431 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 466 := lcmInterval_zero_mono hb
    _ ≤ 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 := Nat.le_of_dvd (by norm_num) h_dvd_32
    _ ≤ 3 ^ 431 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_33 : Finset.lcmInterval 0 508 ∣ 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 := by
  have hstep : Finset.lcmInterval 0 508 ∣ Finset.lcmInterval 0 466 * 13425528102933757 :=
    lcm_step_ok 466 508 13425528102933757 (by omega) (by norm_num) (checkRange_append 466 506 508 13425528102933757 (by omega) (by omega) (by decide : checkRange 466 506 13425528102933757 = true) (by decide))
  have hmul : 2743991129733144624077842249659999450340741689927653123924157645725502423283710904789012607742725458415038901035171970873872286107071914890693512297653643474051455146085299278324994786026390120252552672000 * 13425528102933757 = 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_32 13425528102933757)
private lemma h_le_33 {n : ℕ} (ha : 467 ≤ n) (hb : n ≤ 508) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 467 = 6540725966293854754057343365343920874215824125668399090182236694991477723013558691469893781692962216958288893174668162978561933806906000345378965760794351198599265429724440912092147953719136885956833860351352459455115066587 := by
    have heq : (3 : ℕ) ^ 467 = (3 ^ 200) * (3 ^ 200) * 3 ^ 67 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 ≤ 3 ^ 467 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 508 := lcmInterval_zero_mono hb
    _ ≤ 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 := Nat.le_of_dvd (by norm_num) h_dvd_33
    _ ≤ 3 ^ 467 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_34 : Finset.lcmInterval 0 568 ∣ 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 := by
  have hstep : Finset.lcmInterval 0 568 ∣ Finset.lcmInterval 0 508 * 592056573877618202434 :=
    lcm_step_ok 508 568 592056573877618202434 (by omega) (by norm_num) (checkRange_append 508 548 568 592056573877618202434 (by omega) (by omega) (by decide : checkRange 508 548 592056573877618202434 = true) (by decide))
  have hmul : 36839530026433281836713528883078276311369953140398497300313642587401942632664267837346863189405337473589961241144149664483796948696752538558439157653820881086086892027160565353075707787031689629481449194687851369348704000 * 592056573877618202434 = 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_33 592056573877618202434)
private lemma h_le_34 {n : ℕ} (ha : 509 ≤ n) (hb : n ≤ 568) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 509 = 715679623418107966868669211926651150200054287466789946303131023292683953570945814815479238140223309421854901084984671092783463300049368180892520017730690353428168523471385166028817123052124901411890496284008973207103389061443921592417497649683 := by
    have heq : (3 : ℕ) ^ 509 = (3 ^ 200) * (3 ^ 200) * 3 ^ 109 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 ≤ 3 ^ 509 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 568 := lcmInterval_zero_mono hb
    _ ≤ 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 := Nat.le_of_dvd (by norm_num) h_dvd_34
    _ ≤ 3 ^ 509 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_35 : Finset.lcmInterval 0 618 ∣ 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 := by
  have hstep : Finset.lcmInterval 0 618 ∣ Finset.lcmInterval 0 568 * 5393275510996874413384478429 :=
    lcm_step_ok 568 618 5393275510996874413384478429 (by omega) (by norm_num) (checkRange_append 568 608 618 5393275510996874413384478429 (by omega) (by omega) (by decide : checkRange 568 608 5393275510996874413384478429 = true) (by decide))
  have hmul : 21811085930711730377699502803219671088232672008374584517008789482580108000600245902852109543854248776556586806611792582594036865492990214842257929772511558412572537784407355031691040232196879205597434126499808020261199952736967009807545536000 * 5393275510996874413384478429 = 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_34 5393275510996874413384478429)
private lemma h_le_35 {n : ℕ} (ha : 569 ≤ n) (hb : n ≤ 618) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 569 = 30338488190664143774260124177484056549012196125200146235219598255386106506901658582055742133776551783279783736654435992103587299465430996422304759708715810512865629987682636904673121807608805024425241887579726045996873140289859949831344207288683014840221706747468142325283 := by
    have heq : (3 : ℕ) ^ 569 = (3 ^ 200) * (3 ^ 200) * 3 ^ 169 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 ≤ 3 ^ 569 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 618 := lcmInterval_zero_mono hb
    _ ≤ 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 := Nat.le_of_dvd (by norm_num) h_dvd_35
    _ ≤ 3 ^ 569 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_36 : Finset.lcmInterval 0 676 ∣ 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 := by
  have hstep : Finset.lcmInterval 0 676 ∣ Finset.lcmInterval 0 618 * 99696156416715254844392495 :=
    lcm_step_ok 618 676 99696156416715254844392495 (by omega) (by norm_num) (checkRange_append 618 658 676 99696156416715254844392495 (by omega) (by omega) (by decide : checkRange 618 658 99696156416715254844392495 = true) (by decide))
  have hmul : 117633195618356045808226485553688510325261264722627172979679045915909028722707253575859218127488856265133769456731290821614395073359921544996680820593835408829953439111169879542853586946723824805437360413652356410207846852507650911664883211304068885326403068027242944000 * 99696156416715254844392495 = 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_35 99696156416715254844392495)
private lemma h_le_36 {n : ℕ} (ha : 619 ≤ n) (hb : n ≤ 676) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 619 = 21779939621690822602706541060782655696503824676485738759973166334544821007913125365675537101951442409701619890116946454155665363956556194119862254131544835214736651890366537563669624136233134420331324230006446904139181295628799183716115211800146254064013141156462294526628991021150970540310905467 := by
    have heq : (3 : ℕ) ^ 619 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 19 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 ≤ 3 ^ 619 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 676 := lcmInterval_zero_mono hb
    _ ≤ 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 := Nat.le_of_dvd (by norm_num) h_dvd_36
    _ ≤ 3 ^ 619 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_37 : Finset.lcmInterval 0 742 ∣ 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 := by
  have hstep : Finset.lcmInterval 0 742 ∣ Finset.lcmInterval 0 676 * 134891517957585028517138097 :=
    lcm_step_ok 676 742 134891517957585028517138097 (by omega) (by norm_num) (checkRange_append 676 716 742 134891517957585028517138097 (by omega) (by omega) (by decide : checkRange 676 716 134891517957585028517138097 = true) (by decide))
  have hmul : 11727577470165687896703608021509740636170149667377703598852509773087161413780970520060652142176180254225713724740571529384943867880362716982857434525587491251725453583007646322059645665161095452074255555320602583710510587308148142263357975320547145194893266647866481926905462315846173455305280000 * 134891517957585028517138097 = 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_36 134891517957585028517138097)
private lemma h_le_37 {n : ℕ} (ha : 677 ≤ n) (hb : n ≤ 742) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 677 = 102586318636416464839290061032675654558298725767084226649535929371069310447686009417407361513619100054535354034278169982756002336098727712489428203776703222395220495057012119028426261058466739522565150055594862464021106252095440266546766792562913095871523534597910680251158620058120761610056589231249247199991961163317467763 := by
    have heq : (3 : ℕ) ^ 677 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 77 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 ≤ 3 ^ 677 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 742 := lcmInterval_zero_mono hb
    _ ≤ 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 := Nat.le_of_dvd (by norm_num) h_dvd_37
    _ ≤ 3 ^ 677 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_38 : Finset.lcmInterval 0 822 ∣ 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 := by
  have hstep : Finset.lcmInterval 0 822 ∣ Finset.lcmInterval 0 742 * 64559581647712295714791563201217 :=
    lcm_step_ok 742 822 64559581647712295714791563201217 (by omega) (by norm_num) (checkRange_append 742 782 822 64559581647712295714791563201217 (by omega) (by omega) (by decide : checkRange 742 782 64559581647712295714791563201217 = true) (by decide))
  have hmul : 1581950726915824487940445489940561253265202573386836771978244057024822934601361215767427009441419448579255707797716615870691440079434977305214187617540483101626815140922673385500622528158042782294437621263780268412700256636033319045742298261330878740866076585028864425451850195999326134868547650123026382756327053252160000 * 64559581647712295714791563201217 = 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_37 64559581647712295714791563201217)
private lemma h_le_38 {n : ℕ} (ha : 743 ≤ n) (hb : n ≤ 822) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 743 = 3170240842367119113508582549179065988628917002560517998011536851480776115427164648291664597088690600109864569409699237553291936667372618518201557812166551403236107879864004902333743638015930009740951180149838869514204958357350839931147018011328176169357784186571542839118495142092178554957145307657073417970982130373215201877767909819791136881117637135627 := by
    have heq : (3 : ℕ) ^ 743 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 143 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 ≤ 3 ^ 743 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 822 := lcmInterval_zero_mono hb
    _ ≤ 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 := Nat.le_of_dvd (by norm_num) h_dvd_38
    _ ≤ 3 ^ 743 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_39 : Finset.lcmInterval 0 910 ∣ 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 := by
  have hstep : Finset.lcmInterval 0 910 ∣ Finset.lcmInterval 0 822 * 4083389041378498962583774302458888282417 :=
    lcm_step_ok 822 910 4083389041378498962583774302458888282417 (by omega) (by norm_num) (checkRange_append 822 902 910 4083389041378498962583774302458888282417 (by omega) (by omega) (checkRange_append 822 862 902 4083389041378498962583774302458888282417 (by omega) (by omega) (by decide : checkRange 822 862 4083389041378498962583774302458888282417 = true) (by decide)) (by decide))
  have hmul : 102130077116979988249306697684471855613883841619283710830644860446746349580096023322258914010648979953477749204305546514196628515227148187490233162230089851223581214366137737461107287267297719018480209672919576633382069710400259137554183145883189799609776932912460417345135886073092408989964271576023319278570931628832881312940029499575540200319878720000 * 4083389041378498962583774302458888282417 = 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_38 4083389041378498962583774302458888282417)
private lemma h_le_39 {n : ℕ} (ha : 823 ≤ n) (hb : n ≤ 910) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 823 = 468589587871833833236183044564435826941505735017775420838390762915248642775810587802879574131900585223890583856137692330187638068532521301423879099846941077395245381811997913689083443460985199849157255460850276762035916305136513462639781979848042880107956311876668332364992518219322804352541616067576114381306247281177648970077869078731832366429995213676742314202181114763015785122036340730827 := by
    have heq : (3 : ℕ) ^ 823 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 23 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 ≤ 3 ^ 823 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 910 := lcmInterval_zero_mono hb
    _ ≤ 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 := Nat.le_of_dvd (by norm_num) h_dvd_39
    _ ≤ 3 ^ 823 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_40 : Finset.lcmInterval 0 1008 ∣ 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 := by
  have hstep : Finset.lcmInterval 0 1008 ∣ Finset.lcmInterval 0 910 * 17094090090634477895926046140097153593273 :=
    lcm_step_ok 910 1008 17094090090634477895926046140097153593273 (by omega) (by norm_num) (checkRange_append 910 990 1008 17094090090634477895926046140097153593273 (by omega) (by omega) (checkRange_append 910 950 990 17094090090634477895926046140097153593273 (by omega) (by omega) (by decide : checkRange 910 950 17094090090634477895926046140097153593273 = true) (by decide)) (by decide))
  have hmul : 417036837694617087270905537828844694039421928601794472958260895828933518701199708661235420299532833250939958699085870989780111857311775400638238735766575826541225543835669766279453700671056646556068558328398626617112310842555562470447223213273353727099181887102693799580828209720728157300516311788341809400337182914427201159887986589194730072048929215109839973786097689562378699802548466240000 * 17094090090634477895926046140097153593273 = 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_39 17094090090634477895926046140097153593273)
private lemma h_le_40 {n : ℕ} (ha : 911 ≤ n) (hb : n ≤ 1008) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 911 = 454425872370066831037209096065099851161438089890199670109801009865634345365087858081331207671496248183584883276312548312381607491325271005751140962580989423643777921492657600589457846294512174552793252062675840392236310988808934890323617126878841327797161667367743359818634196881643501558278462242816718596845505244289206416481273793724737185735053735992016455514418062948884558468507669736102727712213940060485711862510788444125783147 := by
    have heq : (3 : ℕ) ^ 911 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 111 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 ≤ 3 ^ 911 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1008 := lcmInterval_zero_mono hb
    _ ≤ 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 := Nat.le_of_dvd (by norm_num) h_dvd_40
    _ ≤ 3 ^ 911 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_41 : Finset.lcmInterval 0 1096 ∣ 28907097644076437829457950675909952510233226320285240338133857181601513597610786917578756834131178042282645569600031494216263583452966203984913150204106010562524185434528587018658774834413830364362563024259972274902050821437103041258092349414666378719078319284322114834768817684085234096792537562764214305541575092499645385630180376311469605988092260466564966040552999403082568951033934275444137204215107549110052256174526260610174004069025117756749025875828577456812474241920000 := by
  have hstep : Finset.lcmInterval 0 1096 ∣ Finset.lcmInterval 0 1008 * 4054936729805777443204758877717968250804324046 :=
    lcm_step_ok 1008 1096 4054936729805777443204758877717968250804324046 (by omega) (by norm_num) (checkRange_append 1008 1088 1096 4054936729805777443204758877717968250804324046 (by omega) (by omega) (checkRange_append 1008 1048 1088 4054936729805777443204758877717968250804324046 (by omega) (by omega) (by decide : checkRange 1008 1048 4054936729805777443204758877717968250804324046 = true) (by decide)) (by decide))
  have hmul : 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000 * 4054936729805777443204758877717968250804324046 = 28907097644076437829457950675909952510233226320285240338133857181601513597610786917578756834131178042282645569600031494216263583452966203984913150204106010562524185434528587018658774834413830364362563024259972274902050821437103041258092349414666378719078319284322114834768817684085234096792537562764214305541575092499645385630180376311469605988092260466564966040552999403082568951033934275444137204215107549110052256174526260610174004069025117756749025875828577456812474241920000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_40 4054936729805777443204758877717968250804324046)
private lemma h_le_41 {n : ℕ} (ha : 1009 ≤ n) (hb : n ≤ 1096) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1009 = 26022319939840717033914830877701457555297401870660532384148627607808667281575192537661139551521518483635636154407543038512182639039486482042245540861252302165885648892578548382730964801148714970803826245514496768903541079854909367824365806984223588013996633104043829618934382671696916586375170843361514309234602176140853835218565919967894157475047945701603065788965293525668451902673343856485867807595750636366723002931162135694858640724290465071464922568579563181800314899295279683 := by
    have heq : (3 : ℕ) ^ 1009 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 9 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 28907097644076437829457950675909952510233226320285240338133857181601513597610786917578756834131178042282645569600031494216263583452966203984913150204106010562524185434528587018658774834413830364362563024259972274902050821437103041258092349414666378719078319284322114834768817684085234096792537562764214305541575092499645385630180376311469605988092260466564966040552999403082568951033934275444137204215107549110052256174526260610174004069025117756749025875828577456812474241920000 ≤ 3 ^ 1009 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1096 := lcmInterval_zero_mono hb
    _ ≤ 28907097644076437829457950675909952510233226320285240338133857181601513597610786917578756834131178042282645569600031494216263583452966203984913150204106010562524185434528587018658774834413830364362563024259972274902050821437103041258092349414666378719078319284322114834768817684085234096792537562764214305541575092499645385630180376311469605988092260466564966040552999403082568951033934275444137204215107549110052256174526260610174004069025117756749025875828577456812474241920000 := Nat.le_of_dvd (by norm_num) h_dvd_41
    _ ≤ 3 ^ 1009 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_42 : Finset.lcmInterval 0 1212 ∣ 199420754599536500049166364735409981688681985004482499433965345029482592502187477220466861530089858249483286531879773292003972761975140105794876497173916980951041472575626261534427417961952525486407222932505739186982436893228262937334109845519903967815617506124744636107112721600865510367081109617686954801730759819947754780472888419934021268261416049002886881414283534766880395078369648466235363163707277629152411057465471426120534967084657368017653279878321014128425139234745035953857573910107695245470166651681873280000 := by
  have hstep : Finset.lcmInterval 0 1212 ∣ Finset.lcmInterval 0 1096 * 6898677862957343532028244035013237406511309 :=
    lcm_step_ok 1096 1212 6898677862957343532028244035013237406511309 (by omega) (by norm_num) (checkRange_append 1096 1176 1212 6898677862957343532028244035013237406511309 (by omega) (by omega) (checkRange_append 1096 1136 1176 6898677862957343532028244035013237406511309 (by omega) (by omega) (by decide : checkRange 1096 1136 6898677862957343532028244035013237406511309 = true) (by decide)) (by decide))
  have hmul : 28907097644076437829457950675909952510233226320285240338133857181601513597610786917578756834131178042282645569600031494216263583452966203984913150204106010562524185434528587018658774834413830364362563024259972274902050821437103041258092349414666378719078319284322114834768817684085234096792537562764214305541575092499645385630180376311469605988092260466564966040552999403082568951033934275444137204215107549110052256174526260610174004069025117756749025875828577456812474241920000 * 6898677862957343532028244035013237406511309 = 199420754599536500049166364735409981688681985004482499433965345029482592502187477220466861530089858249483286531879773292003972761975140105794876497173916980951041472575626261534427417961952525486407222932505739186982436893228262937334109845519903967815617506124744636107112721600865510367081109617686954801730759819947754780472888419934021268261416049002886881414283534766880395078369648466235363163707277629152411057465471426120534967084657368017653279878321014128425139234745035953857573910107695245470166651681873280000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_41 6898677862957343532028244035013237406511309)
private lemma h_le_42 {n : ℕ} (ha : 1097 ≤ n) (hb : n ≤ 1212) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1097 = 25235762265783578978250130902750473375010444904437964781026822025291567965008134792455944492491278899594998635463243328207886987914900981760752068279882623894239657147387183205477741315582902279060332917007398097820189405190908686659954646417136628264048563739566779209572807046621660991099163964733116712826035102868499626182712969869274061511070008075378466986773371078905892528043793433844963192071634443605745010720180544613372472820131372370361774341591266786710988977657637398947275600917085256494662996343724807508963 := by
    have heq : (3 : ℕ) ^ 1097 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 97 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 199420754599536500049166364735409981688681985004482499433965345029482592502187477220466861530089858249483286531879773292003972761975140105794876497173916980951041472575626261534427417961952525486407222932505739186982436893228262937334109845519903967815617506124744636107112721600865510367081109617686954801730759819947754780472888419934021268261416049002886881414283534766880395078369648466235363163707277629152411057465471426120534967084657368017653279878321014128425139234745035953857573910107695245470166651681873280000 ≤ 3 ^ 1097 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1212 := lcmInterval_zero_mono hb
    _ ≤ 199420754599536500049166364735409981688681985004482499433965345029482592502187477220466861530089858249483286531879773292003972761975140105794876497173916980951041472575626261534427417961952525486407222932505739186982436893228262937334109845519903967815617506124744636107112721600865510367081109617686954801730759819947754780472888419934021268261416049002886881414283534766880395078369648466235363163707277629152411057465471426120534967084657368017653279878321014128425139234745035953857573910107695245470166651681873280000 := Nat.le_of_dvd (by norm_num) h_dvd_42
    _ ≤ 3 ^ 1097 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_43 : Finset.lcmInterval 0 1320 ∣ 14004426370194880461934343682044774391282833031127910746297786781959105584828861694180270900155320736866485178357969757814225700469374818454186270560156419686116542029027696742870488277713573014598870206397512488706141517193426122086231634178080237723065448682598131182597623527313179068878231298472650458406330723014358986732179004322578669107971003162372262774921109835980551500767898797452304799628071849186633284721093163439037683000781898695594646092124867941059532453140720984993275703737648888419223774236963722967299484493466538792766661068428697404447683623975519360000 := by
  have hstep : Finset.lcmInterval 0 1320 ∣ Finset.lcmInterval 0 1212 * 70225520900859282915476232910264462357301578700846677387 :=
    lcm_step_ok 1212 1320 70225520900859282915476232910264462357301578700846677387 (by omega) (by norm_num) (checkRange_append 1212 1292 1320 70225520900859282915476232910264462357301578700846677387 (by omega) (by omega) (checkRange_append 1212 1252 1292 70225520900859282915476232910264462357301578700846677387 (by omega) (by omega) (by decide : checkRange 1212 1252 70225520900859282915476232910264462357301578700846677387 = true) (by decide)) (by decide))
  have hmul : 199420754599536500049166364735409981688681985004482499433965345029482592502187477220466861530089858249483286531879773292003972761975140105794876497173916980951041472575626261534427417961952525486407222932505739186982436893228262937334109845519903967815617506124744636107112721600865510367081109617686954801730759819947754780472888419934021268261416049002886881414283534766880395078369648466235363163707277629152411057465471426120534967084657368017653279878321014128425139234745035953857573910107695245470166651681873280000 * 70225520900859282915476232910264462357301578700846677387 = 14004426370194880461934343682044774391282833031127910746297786781959105584828861694180270900155320736866485178357969757814225700469374818454186270560156419686116542029027696742870488277713573014598870206397512488706141517193426122086231634178080237723065448682598131182597623527313179068878231298472650458406330723014358986732179004322578669107971003162372262774921109835980551500767898797452304799628071849186633284721093163439037683000781898695594646092124867941059532453140720984993275703737648888419223774236963722967299484493466538792766661068428697404447683623975519360000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_42 70225520900859282915476232910264462357301578700846677387)
private lemma h_le_43 {n : ℕ} (ha : 1213 ≤ n) (hb : n ≤ 1320) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1213 = 559863268121049819301174196346592374215181041955401721961222081645702019824521584923468712193150327874836565571206787648387357435835564025988615924102503612104873569666172731390984443674258586595770318991014105720827086031345384124090550719346122945221083865379940863580901890075641123686012464025158101080517738635143550549860143677126241541617699974110352502834690455474568073279674335223953315764759678915293835806538083157650855460144294570085183422983304473082200535981128119043706413275658493659962173509240804316072669952168955929546393322433626630712792888357623484866323 := by
    have heq : (3 : ℕ) ^ 1213 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 13 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 14004426370194880461934343682044774391282833031127910746297786781959105584828861694180270900155320736866485178357969757814225700469374818454186270560156419686116542029027696742870488277713573014598870206397512488706141517193426122086231634178080237723065448682598131182597623527313179068878231298472650458406330723014358986732179004322578669107971003162372262774921109835980551500767898797452304799628071849186633284721093163439037683000781898695594646092124867941059532453140720984993275703737648888419223774236963722967299484493466538792766661068428697404447683623975519360000 ≤ 3 ^ 1213 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1320 := lcmInterval_zero_mono hb
    _ ≤ 14004426370194880461934343682044774391282833031127910746297786781959105584828861694180270900155320736866485178357969757814225700469374818454186270560156419686116542029027696742870488277713573014598870206397512488706141517193426122086231634178080237723065448682598131182597623527313179068878231298472650458406330723014358986732179004322578669107971003162372262774921109835980551500767898797452304799628071849186633284721093163439037683000781898695594646092124867941059532453140720984993275703737648888419223774236963722967299484493466538792766661068428697404447683623975519360000 := Nat.le_of_dvd (by norm_num) h_dvd_43
    _ ≤ 3 ^ 1213 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_44 : Finset.lcmInterval 0 1458 ∣ 1268302012649386208784658420506662678937578587345127317015169682315076798205145095087081258642508761756152373232249380858182862630080511343428554906008119957924515058120448466548365936182946193804092189663926794087747302006965542921667153482238241381626652726502277559941222643057985674731249725468119944159795851128823124481658104015516458748108111997520871462440835283627335737880751031700713540721103776669268018306971706116114197459976218886371707250111204618860350897135767770075079880360283437058179425253814837850175526034569301856081516831131928052399572586123563286894909204195191168729417756817562186103849978287489920000 := by
  have hstep : Finset.lcmInterval 0 1458 ∣ Finset.lcmInterval 0 1320 * 90564367230968345836209767687404151479659584273628047 :=
    lcm_step_ok 1320 1458 90564367230968345836209767687404151479659584273628047 (by omega) (by norm_num) (checkRange_append 1320 1440 1458 90564367230968345836209767687404151479659584273628047 (by omega) (by omega) (checkRange_append 1320 1400 1440 90564367230968345836209767687404151479659584273628047 (by omega) (by omega) (checkRange_append 1320 1360 1400 90564367230968345836209767687404151479659584273628047 (by omega) (by omega) (by decide : checkRange 1320 1360 90564367230968345836209767687404151479659584273628047 = true) (by decide)) (by decide)) (by decide))
  have hmul : 14004426370194880461934343682044774391282833031127910746297786781959105584828861694180270900155320736866485178357969757814225700469374818454186270560156419686116542029027696742870488277713573014598870206397512488706141517193426122086231634178080237723065448682598131182597623527313179068878231298472650458406330723014358986732179004322578669107971003162372262774921109835980551500767898797452304799628071849186633284721093163439037683000781898695594646092124867941059532453140720984993275703737648888419223774236963722967299484493466538792766661068428697404447683623975519360000 * 90564367230968345836209767687404151479659584273628047 = 1268302012649386208784658420506662678937578587345127317015169682315076798205145095087081258642508761756152373232249380858182862630080511343428554906008119957924515058120448466548365936182946193804092189663926794087747302006965542921667153482238241381626652726502277559941222643057985674731249725468119944159795851128823124481658104015516458748108111997520871462440835283627335737880751031700713540721103776669268018306971706116114197459976218886371707250111204618860350897135767770075079880360283437058179425253814837850175526034569301856081516831131928052399572586123563286894909204195191168729417756817562186103849978287489920000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_43 90564367230968345836209767687404151479659584273628047)
private lemma h_le_44 {n : ℕ} (ha : 1321 ≤ n) (hb : n ≤ 1458) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1321 = 1893117127502923842740980157783600443774371676046110840640203057928267391258233503567835236279305279999234399252851472809545149068771393147996012348178392708120907129944517365055666118946108801477034307536027859280281925831366507471856421314910071349240334919033166583069206923051099977406589374867415259931917360032826117970555264686038544441817310396978948545269425630148850876101794371495160749383288870958950211902804911122287854599946704711032551094622611052512331375820982211013084901183538052458418883711150294313112521157382813494878854738159895854865592732590892284858887422194454453550390051011744640123791522874324911203 := by
    have heq : (3 : ℕ) ^ 1321 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 121 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 1268302012649386208784658420506662678937578587345127317015169682315076798205145095087081258642508761756152373232249380858182862630080511343428554906008119957924515058120448466548365936182946193804092189663926794087747302006965542921667153482238241381626652726502277559941222643057985674731249725468119944159795851128823124481658104015516458748108111997520871462440835283627335737880751031700713540721103776669268018306971706116114197459976218886371707250111204618860350897135767770075079880360283437058179425253814837850175526034569301856081516831131928052399572586123563286894909204195191168729417756817562186103849978287489920000 ≤ 3 ^ 1321 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1458 := lcmInterval_zero_mono hb
    _ ≤ 1268302012649386208784658420506662678937578587345127317015169682315076798205145095087081258642508761756152373232249380858182862630080511343428554906008119957924515058120448466548365936182946193804092189663926794087747302006965542921667153482238241381626652726502277559941222643057985674731249725468119944159795851128823124481658104015516458748108111997520871462440835283627335737880751031700713540721103776669268018306971706116114197459976218886371707250111204618860350897135767770075079880360283437058179425253814837850175526034569301856081516831131928052399572586123563286894909204195191168729417756817562186103849978287489920000 := Nat.le_of_dvd (by norm_num) h_dvd_44
    _ ≤ 3 ^ 1321 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_45 : Finset.lcmInterval 0 1600 ∣ 5935285007811676953531169673543146555358412955997017059945946429617176708425348902422298963861175655118565311781639620529142780117407796970237526150392530892973920813491774841865621137688492701421136885657113946517098038389082383118509700729993912786843668300312978451869761193702796538134491437298260011357069250466400351252971945099716649933920199302899180377246486169555910340036427309548981750141334775536327256929485642191522691511228184786358757836284566289805252677296024323499655681781209158975574863027773009542113236962027264665481675970500116771254416442482477626734482010578126338614146554249352617702228861684571482074752611224102570943832879359287257879488108886718267589741440000 := by
  have hstep : Finset.lcmInterval 0 1600 ∣ Finset.lcmInterval 0 1458 * 4679709523927443022596473416686711499382272933399082055936239857 :=
    lcm_step_ok 1458 1600 4679709523927443022596473416686711499382272933399082055936239857 (by omega) (by norm_num) (checkRange_append 1458 1578 1600 4679709523927443022596473416686711499382272933399082055936239857 (by omega) (by omega) (checkRange_append 1458 1538 1578 4679709523927443022596473416686711499382272933399082055936239857 (by omega) (by omega) (checkRange_append 1458 1498 1538 4679709523927443022596473416686711499382272933399082055936239857 (by omega) (by omega) (by decide : checkRange 1458 1498 4679709523927443022596473416686711499382272933399082055936239857 = true) (by decide)) (by decide)) (by decide))
  have hmul : 1268302012649386208784658420506662678937578587345127317015169682315076798205145095087081258642508761756152373232249380858182862630080511343428554906008119957924515058120448466548365936182946193804092189663926794087747302006965542921667153482238241381626652726502277559941222643057985674731249725468119944159795851128823124481658104015516458748108111997520871462440835283627335737880751031700713540721103776669268018306971706116114197459976218886371707250111204618860350897135767770075079880360283437058179425253814837850175526034569301856081516831131928052399572586123563286894909204195191168729417756817562186103849978287489920000 * 4679709523927443022596473416686711499382272933399082055936239857 = 5935285007811676953531169673543146555358412955997017059945946429617176708425348902422298963861175655118565311781639620529142780117407796970237526150392530892973920813491774841865621137688492701421136885657113946517098038389082383118509700729993912786843668300312978451869761193702796538134491437298260011357069250466400351252971945099716649933920199302899180377246486169555910340036427309548981750141334775536327256929485642191522691511228184786358757836284566289805252677296024323499655681781209158975574863027773009542113236962027264665481675970500116771254416442482477626734482010578126338614146554249352617702228861684571482074752611224102570943832879359287257879488108886718267589741440000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_44 4679709523927443022596473416686711499382272933399082055936239857)
private lemma h_le_45 {n : ℕ} (ha : 1459 ≤ n) (hb : n ≤ 1600) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1459 = 1317985511089392989489324347971218136174030924531380131865030093251399034234292089319904237837447691188305194563062897286711138510357547559715560548222902196239510596973200001978515378071867739428904530995094633097268998513891827868736222359099570505934684551729039478074376085522845368673984770823350384459279345853001229181703313431974947893892923102831281456078470465810278838421023106830827806615380401620031857065435375494705008577770119167129092543836519731241870290198850513192751367132736288757948893715323817605398481138702298177112363782822818029653717927542095288947616459722909647090306090349325763179031104802031911278692404170752710197441004952495635995518395405762529242317356447067 := by
    have heq : (3 : ℕ) ^ 1459 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 59 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 5935285007811676953531169673543146555358412955997017059945946429617176708425348902422298963861175655118565311781639620529142780117407796970237526150392530892973920813491774841865621137688492701421136885657113946517098038389082383118509700729993912786843668300312978451869761193702796538134491437298260011357069250466400351252971945099716649933920199302899180377246486169555910340036427309548981750141334775536327256929485642191522691511228184786358757836284566289805252677296024323499655681781209158975574863027773009542113236962027264665481675970500116771254416442482477626734482010578126338614146554249352617702228861684571482074752611224102570943832879359287257879488108886718267589741440000 ≤ 3 ^ 1459 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1600 := lcmInterval_zero_mono hb
    _ ≤ 5935285007811676953531169673543146555358412955997017059945946429617176708425348902422298963861175655118565311781639620529142780117407796970237526150392530892973920813491774841865621137688492701421136885657113946517098038389082383118509700729993912786843668300312978451869761193702796538134491437298260011357069250466400351252971945099716649933920199302899180377246486169555910340036427309548981750141334775536327256929485642191522691511228184786358757836284566289805252677296024323499655681781209158975574863027773009542113236962027264665481675970500116771254416442482477626734482010578126338614146554249352617702228861684571482074752611224102570943832879359287257879488108886718267589741440000 := Nat.le_of_dvd (by norm_num) h_dvd_45
    _ ≤ 3 ^ 1459 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_46 : Finset.lcmInterval 0 1752 ∣ 11353413980799556092827112994071179675741760020428283771055094665682346477993966056487931977204248039814013327751537561996987061724621494589016875642761148688246098417488478668403901557461187658520692880819501618585411228411601602993228776953612057282458425838100988228548099038607084972076946967359025098238025315773912370246202523654864380257854442333714193861567350335351841744496633466131981060462787551145402016775736009438574059492703839854880936358359618552272318224672682075329635404781205352983239609952208735637757355555390843695338272628475430242877743664686065903277981047990863985350831392776656801621903205391522729410115632466969831328752969463274320020566558405635900599650468875183260326130201117223177029103396792831277764265118490671753837440000 := by
  have hstep : Finset.lcmInterval 0 1752 ∣ Finset.lcmInterval 0 1600 * 1912867531358115555185447657518626935801311257974253597965275985658401 :=
    lcm_step_ok 1600 1752 1912867531358115555185447657518626935801311257974253597965275985658401 (by omega) (by norm_num) (checkRange_append 1600 1720 1752 1912867531358115555185447657518626935801311257974253597965275985658401 (by omega) (by omega) (checkRange_append 1600 1680 1720 1912867531358115555185447657518626935801311257974253597965275985658401 (by omega) (by omega) (checkRange_append 1600 1640 1680 1912867531358115555185447657518626935801311257974253597965275985658401 (by omega) (by omega) (by decide : checkRange 1600 1640 1912867531358115555185447657518626935801311257974253597965275985658401 = true) (by decide)) (by decide)) (by decide))
  have hmul : 5935285007811676953531169673543146555358412955997017059945946429617176708425348902422298963861175655118565311781639620529142780117407796970237526150392530892973920813491774841865621137688492701421136885657113946517098038389082383118509700729993912786843668300312978451869761193702796538134491437298260011357069250466400351252971945099716649933920199302899180377246486169555910340036427309548981750141334775536327256929485642191522691511228184786358757836284566289805252677296024323499655681781209158975574863027773009542113236962027264665481675970500116771254416442482477626734482010578126338614146554249352617702228861684571482074752611224102570943832879359287257879488108886718267589741440000 * 1912867531358115555185447657518626935801311257974253597965275985658401 = 11353413980799556092827112994071179675741760020428283771055094665682346477993966056487931977204248039814013327751537561996987061724621494589016875642761148688246098417488478668403901557461187658520692880819501618585411228411601602993228776953612057282458425838100988228548099038607084972076946967359025098238025315773912370246202523654864380257854442333714193861567350335351841744496633466131981060462787551145402016775736009438574059492703839854880936358359618552272318224672682075329635404781205352983239609952208735637757355555390843695338272628475430242877743664686065903277981047990863985350831392776656801621903205391522729410115632466969831328752969463274320020566558405635900599650468875183260326130201117223177029103396792831277764265118490671753837440000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_45 1912867531358115555185447657518626935801311257974253597965275985658401)
private lemma h_le_46 {n : ℕ} (ha : 1601 ≤ n) (hb : n ≤ 1752) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1601 = 74323954053682678420051984389976011920320847656979937185674836786694798371795480552484125898534456871273559656804330838613029773407553627581607440747492596164764109132070606208215270690190697426194102997986879638918003746062441108424936320506495143853981579977649729242956131642308784757455820143326630122026630286091454589551961402805299214427679432917253321656806491953450681701553866684770073876706786063233332189582339471541028583638196692033802766065499397996881894956069926410975492887592980803864214504141237228293011031091177523488587294844843533535090427886911270299354911074765745206150963338927100735842100657725809041106591526209450624967129942602052212669499122244906315173490657567311570729363130091179003381183139634695259019010991517571315401056003 := by
    have heq : (3 : ℕ) ^ 1601 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 1 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 11353413980799556092827112994071179675741760020428283771055094665682346477993966056487931977204248039814013327751537561996987061724621494589016875642761148688246098417488478668403901557461187658520692880819501618585411228411601602993228776953612057282458425838100988228548099038607084972076946967359025098238025315773912370246202523654864380257854442333714193861567350335351841744496633466131981060462787551145402016775736009438574059492703839854880936358359618552272318224672682075329635404781205352983239609952208735637757355555390843695338272628475430242877743664686065903277981047990863985350831392776656801621903205391522729410115632466969831328752969463274320020566558405635900599650468875183260326130201117223177029103396792831277764265118490671753837440000 ≤ 3 ^ 1601 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1752 := lcmInterval_zero_mono hb
    _ ≤ 11353413980799556092827112994071179675741760020428283771055094665682346477993966056487931977204248039814013327751537561996987061724621494589016875642761148688246098417488478668403901557461187658520692880819501618585411228411601602993228776953612057282458425838100988228548099038607084972076946967359025098238025315773912370246202523654864380257854442333714193861567350335351841744496633466131981060462787551145402016775736009438574059492703839854880936358359618552272318224672682075329635404781205352983239609952208735637757355555390843695338272628475430242877743664686065903277981047990863985350831392776656801621903205391522729410115632466969831328752969463274320020566558405635900599650468875183260326130201117223177029103396792831277764265118490671753837440000 := Nat.le_of_dvd (by norm_num) h_dvd_46
    _ ≤ 3 ^ 1601 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_47 : Finset.lcmInterval 0 1930 ∣ 172489819260896125389902895337839836166854553618503320019868042293436783398665887753365890449204262628999399657589795507160872054270387379728106777307866824556407638299567208753837204884805445085257428334240696508381785467727854502414343362444269054903149324445072196459146186398893387596354506166940546049545173545331559916138736613764863979472893132515705979457838250123995109717665878487632400466052104146209135630361733820720853925006332511681882554692486369466731306681433338731589671903978743626335901038837309252661834588795497769103553175273982378239798066003249525893440808260049735189306462268771831297902310385018563109928146732129294364213310018238298630480255687976440387187744640565814398491633519567319257077620384834787501181178464402308453384330237123481535034733084039973318135172963508943718040868249010811002240000 := by
  have hstep : Finset.lcmInterval 0 1930 ∣ Finset.lcmInterval 0 1752 * 15192771051298232739057579092171470090283458818973669646756637554451421 :=
    lcm_step_ok 1752 1930 15192771051298232739057579092171470090283458818973669646756637554451421 (by omega) (by norm_num) (checkRange_append 1752 1912 1930 15192771051298232739057579092171470090283458818973669646756637554451421 (by omega) (by omega) (checkRange_append 1752 1872 1912 15192771051298232739057579092171470090283458818973669646756637554451421 (by omega) (by omega) (checkRange_append 1752 1832 1872 15192771051298232739057579092171470090283458818973669646756637554451421 (by omega) (by omega) (checkRange_append 1752 1792 1832 15192771051298232739057579092171470090283458818973669646756637554451421 (by omega) (by omega) (by decide : checkRange 1752 1792 15192771051298232739057579092171470090283458818973669646756637554451421 = true) (by decide)) (by decide)) (by decide)) (by decide))
  have hmul : 11353413980799556092827112994071179675741760020428283771055094665682346477993966056487931977204248039814013327751537561996987061724621494589016875642761148688246098417488478668403901557461187658520692880819501618585411228411601602993228776953612057282458425838100988228548099038607084972076946967359025098238025315773912370246202523654864380257854442333714193861567350335351841744496633466131981060462787551145402016775736009438574059492703839854880936358359618552272318224672682075329635404781205352983239609952208735637757355555390843695338272628475430242877743664686065903277981047990863985350831392776656801621903205391522729410115632466969831328752969463274320020566558405635900599650468875183260326130201117223177029103396792831277764265118490671753837440000 * 15192771051298232739057579092171470090283458818973669646756637554451421 = 172489819260896125389902895337839836166854553618503320019868042293436783398665887753365890449204262628999399657589795507160872054270387379728106777307866824556407638299567208753837204884805445085257428334240696508381785467727854502414343362444269054903149324445072196459146186398893387596354506166940546049545173545331559916138736613764863979472893132515705979457838250123995109717665878487632400466052104146209135630361733820720853925006332511681882554692486369466731306681433338731589671903978743626335901038837309252661834588795497769103553175273982378239798066003249525893440808260049735189306462268771831297902310385018563109928146732129294364213310018238298630480255687976440387187744640565814398491633519567319257077620384834787501181178464402308453384330237123481535034733084039973318135172963508943718040868249010811002240000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_46 15192771051298232739057579092171470090283458818973669646756637554451421)
private lemma h_le_47 {n : ℕ} (ha : 1753 ≤ n) (hb : n ≤ 1930) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1753 = 247491064459281945429698793622032307270925248783770833825715870978432479977900959401517907249239244299012877621303348892879505546102764390918936164299275073346249552173129067136033677319274094341905563001235379680644436790313187597352778107217506815041768075732124581471956186547599732347385289130010047600430727704906703012711205946642711360827785863454529591961555970912336346659352484396163012521868731366306531058466383887157415460551238436125037115596035452257564351073686530508790095381355977671217069855925405981963409828853442461558018156651588034956757539725646113117159296114639471620773394779721808152157866902282775411843790643649049863764606855355147239860475260551329552009116044279146689002133399359725404852023642275638210748871310916083857504253032079236796881804025975997578706176742172450793190035812989157369905698723 := by
    have heq : (3 : ℕ) ^ 1753 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 153 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 172489819260896125389902895337839836166854553618503320019868042293436783398665887753365890449204262628999399657589795507160872054270387379728106777307866824556407638299567208753837204884805445085257428334240696508381785467727854502414343362444269054903149324445072196459146186398893387596354506166940546049545173545331559916138736613764863979472893132515705979457838250123995109717665878487632400466052104146209135630361733820720853925006332511681882554692486369466731306681433338731589671903978743626335901038837309252661834588795497769103553175273982378239798066003249525893440808260049735189306462268771831297902310385018563109928146732129294364213310018238298630480255687976440387187744640565814398491633519567319257077620384834787501181178464402308453384330237123481535034733084039973318135172963508943718040868249010811002240000 ≤ 3 ^ 1753 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 1930 := lcmInterval_zero_mono hb
    _ ≤ 172489819260896125389902895337839836166854553618503320019868042293436783398665887753365890449204262628999399657589795507160872054270387379728106777307866824556407638299567208753837204884805445085257428334240696508381785467727854502414343362444269054903149324445072196459146186398893387596354506166940546049545173545331559916138736613764863979472893132515705979457838250123995109717665878487632400466052104146209135630361733820720853925006332511681882554692486369466731306681433338731589671903978743626335901038837309252661834588795497769103553175273982378239798066003249525893440808260049735189306462268771831297902310385018563109928146732129294364213310018238298630480255687976440387187744640565814398491633519567319257077620384834787501181178464402308453384330237123481535034733084039973318135172963508943718040868249010811002240000 := Nat.le_of_dvd (by norm_num) h_dvd_47
    _ ≤ 3 ^ 1753 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_48 : Finset.lcmInterval 0 2128 ∣ 31927772418392712129988144851631460770520167622629712435473758526458809413632550903779656444273136043783214148978095863374594711859728830358201549855737759349793050911597060954421634316671165164611006698800934933707413819480941644716137049607344318952380084204742214936560143673531648645941072890115443842554432068164767721842647196097612901063848369637342401048676978022057008321621070404492825049105831615872400499827770347581835449918581772676198026770992719913072395799538040298396049301843259444253988048810338718914363067149219603647711407219581960298088279028238577678556878960391488218114407217269334400187132251544843379947037111307322550452486920597979763197135356180554909942047424161065440489170811066554655294253453496625482350124690613178345779125054741214976884673844672428909622707194305076917872959948269061711414702671417209963078156195905027771126491312325687392561468840209509217899788750395375360000 := by
  have hstep : Finset.lcmInterval 0 2128 ∣ Finset.lcmInterval 0 1930 * 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 :=
    lcm_step_ok 1930 2128 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 (by omega) (by norm_num) (checkRange_append 1930 2090 2128 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 (by omega) (by omega) (checkRange_append 1930 2050 2090 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 (by omega) (by omega) (checkRange_append 1930 2010 2050 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 (by omega) (by omega) (checkRange_append 1930 1970 2010 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 (by omega) (by omega) (by decide : checkRange 1930 1970 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 = true) (by decide)) (by decide)) (by decide)) (by decide))
  have hmul : 172489819260896125389902895337839836166854553618503320019868042293436783398665887753365890449204262628999399657589795507160872054270387379728106777307866824556407638299567208753837204884805445085257428334240696508381785467727854502414343362444269054903149324445072196459146186398893387596354506166940546049545173545331559916138736613764863979472893132515705979457838250123995109717665878487632400466052104146209135630361733820720853925006332511681882554692486369466731306681433338731589671903978743626335901038837309252661834588795497769103553175273982378239798066003249525893440808260049735189306462268771831297902310385018563109928146732129294364213310018238298630480255687976440387187744640565814398491633519567319257077620384834787501181178464402308453384330237123481535034733084039973318135172963508943718040868249010811002240000 * 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114 = 31927772418392712129988144851631460770520167622629712435473758526458809413632550903779656444273136043783214148978095863374594711859728830358201549855737759349793050911597060954421634316671165164611006698800934933707413819480941644716137049607344318952380084204742214936560143673531648645941072890115443842554432068164767721842647196097612901063848369637342401048676978022057008321621070404492825049105831615872400499827770347581835449918581772676198026770992719913072395799538040298396049301843259444253988048810338718914363067149219603647711407219581960298088279028238577678556878960391488218114407217269334400187132251544843379947037111307322550452486920597979763197135356180554909942047424161065440489170811066554655294253453496625482350124690613178345779125054741214976884673844672428909622707194305076917872959948269061711414702671417209963078156195905027771126491312325687392561468840209509217899788750395375360000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_47 185099460102633536750642293843765994483181617586852258409190278794998758927134676313114)
private lemma h_le_48 {n : ℕ} (ha : 1931 ≤ n) (hb : n ≤ 2128) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 1931 = 2094801439506297205563671573133555019202543515500789138066883181898224062904259106438312077518440191145705161429406278975330011765150458224551569454375654011678929106608987597970539823427258364564074731617252292257534430035303771913477632244001335559198545575664939147507800459285216973716039979226520271438366637188764931629107454725458965544105054262691646176023975758880982618391399205575991069252568914410106410970286675006608251712916147130024463548205797544127808080956655002683101289061506294453537275728469398118959252523001968720566536064675860888362964755233242092067989366032384694063565699808186098920694155854333742059543628425354783851728422198615570511570722980802373861123864890607647283008251784360849863303419258007208896444709027535735650446821794668989060318615309442971211081427803169408775027439265329046223901020805797718136428551692479872610313344629142331998913830717076575699986459007881341629947 := by
    have heq : (3 : ℕ) ^ 1931 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 131 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 31927772418392712129988144851631460770520167622629712435473758526458809413632550903779656444273136043783214148978095863374594711859728830358201549855737759349793050911597060954421634316671165164611006698800934933707413819480941644716137049607344318952380084204742214936560143673531648645941072890115443842554432068164767721842647196097612901063848369637342401048676978022057008321621070404492825049105831615872400499827770347581835449918581772676198026770992719913072395799538040298396049301843259444253988048810338718914363067149219603647711407219581960298088279028238577678556878960391488218114407217269334400187132251544843379947037111307322550452486920597979763197135356180554909942047424161065440489170811066554655294253453496625482350124690613178345779125054741214976884673844672428909622707194305076917872959948269061711414702671417209963078156195905027771126491312325687392561468840209509217899788750395375360000 ≤ 3 ^ 1931 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 2128 := lcmInterval_zero_mono hb
    _ ≤ 31927772418392712129988144851631460770520167622629712435473758526458809413632550903779656444273136043783214148978095863374594711859728830358201549855737759349793050911597060954421634316671165164611006698800934933707413819480941644716137049607344318952380084204742214936560143673531648645941072890115443842554432068164767721842647196097612901063848369637342401048676978022057008321621070404492825049105831615872400499827770347581835449918581772676198026770992719913072395799538040298396049301843259444253988048810338718914363067149219603647711407219581960298088279028238577678556878960391488218114407217269334400187132251544843379947037111307322550452486920597979763197135356180554909942047424161065440489170811066554655294253453496625482350124690613178345779125054741214976884673844672428909622707194305076917872959948269061711414702671417209963078156195905027771126491312325687392561468840209509217899788750395375360000 := Nat.le_of_dvd (by norm_num) h_dvd_48
    _ ≤ 3 ^ 1931 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha
private lemma h_dvd_49 : Finset.lcmInterval 0 2251 ∣ 15950019992011859026856711707207253986093833075327860516827115417140641445630457649037713195593763193680568057893028427550449917823526824415214929980489464207674804137349854312387195924616618851357788956730652529747831968527437340696263801476330523874078461929855541097185673720489907852942319595462011325742943437010057743303936221903464527861500973368790987624244882131904876266159432356241927739466696621877289389678270034618191705171050188709990481172691076663926568390740909670834879621105604307540509102931371135205330609280125667233282051849669004514920494566325695431100508683573147907560285542627160839104523825761202802130233840209587131346954019558738074299342145829619493714317493783574574039401812440128310913441743540625538620646624692717565470798519953227808127999923407233313760221637719460373049509254881191377498977787025768015148839403560383209603512598504104989274709956491421313247775400110569820537326169501003046558783916464149907655685636855386919680000 := by
  have hstep : Finset.lcmInterval 0 2251 ∣ Finset.lcmInterval 0 2128 * 499565700450291699913853292241023242069843982567940964013 :=
    lcm_step_ok 2128 2251 499565700450291699913853292241023242069843982567940964013 (by omega) (by norm_num) (checkRange_append 2128 2248 2251 499565700450291699913853292241023242069843982567940964013 (by omega) (by omega) (checkRange_append 2128 2208 2248 499565700450291699913853292241023242069843982567940964013 (by omega) (by omega) (checkRange_append 2128 2168 2208 499565700450291699913853292241023242069843982567940964013 (by omega) (by omega) (by decide : checkRange 2128 2168 499565700450291699913853292241023242069843982567940964013 = true) (by decide)) (by decide)) (by decide))
  have hmul : 31927772418392712129988144851631460770520167622629712435473758526458809413632550903779656444273136043783214148978095863374594711859728830358201549855737759349793050911597060954421634316671165164611006698800934933707413819480941644716137049607344318952380084204742214936560143673531648645941072890115443842554432068164767721842647196097612901063848369637342401048676978022057008321621070404492825049105831615872400499827770347581835449918581772676198026770992719913072395799538040298396049301843259444253988048810338718914363067149219603647711407219581960298088279028238577678556878960391488218114407217269334400187132251544843379947037111307322550452486920597979763197135356180554909942047424161065440489170811066554655294253453496625482350124690613178345779125054741214976884673844672428909622707194305076917872959948269061711414702671417209963078156195905027771126491312325687392561468840209509217899788750395375360000 * 499565700450291699913853292241023242069843982567940964013 = 15950019992011859026856711707207253986093833075327860516827115417140641445630457649037713195593763193680568057893028427550449917823526824415214929980489464207674804137349854312387195924616618851357788956730652529747831968527437340696263801476330523874078461929855541097185673720489907852942319595462011325742943437010057743303936221903464527861500973368790987624244882131904876266159432356241927739466696621877289389678270034618191705171050188709990481172691076663926568390740909670834879621105604307540509102931371135205330609280125667233282051849669004514920494566325695431100508683573147907560285542627160839104523825761202802130233840209587131346954019558738074299342145829619493714317493783574574039401812440128310913441743540625538620646624692717565470798519953227808127999923407233313760221637719460373049509254881191377498977787025768015148839403560383209603512598504104989274709956491421313247775400110569820537326169501003046558783916464149907655685636855386919680000 := by norm_num
  rw [← hmul]
  exact dvd_trans hstep (Nat.mul_dvd_mul_right h_dvd_48 499565700450291699913853292241023242069843982567940964013)
private lemma h_le_49 {n : ℕ} (ha : 2129 ≤ n) (hb : n ≤ 2251) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  have hp : (3 : ℕ) ^ 2129 = 61823174027799119946794192723229018621185116797061029360000056885374657127245648652965378949783665931702410292704752225592680174831349253613195805144344846884211450189155195555818524423909703624391595695315259198961003114400079334929706868576087288234234181434021009667129834605705260922657647372514667414683251521631226733245788126068676013277850694198888405489845525306180031131181455778314341772453863604285669786603503120766612216208012945263196604034231290945694757170301188216767368106303727175024184212141269865180469184440512128655896130185833764362989550687605987566187080588085759229819032302051668981871932008066130471288040597037667165745753245044624203997324646220395403435369429583500283003581894047367217311193060808891066233247658040047008626749003664651222172426254653581419552702853110413553895508541059876067756669133466681175201522440015349972575238306087162257626733488677698866979976869729557396229092348960115939084182851456061700211818847708985675791505510434003439799077594618978210445810883 := by
    have heq : (3 : ℕ) ^ 2129 = (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * (3 ^ 200) * 3 ^ 129 := by simp only [← pow_add]
    rw [heq, p3_200_val]; norm_num
  have hub : 15950019992011859026856711707207253986093833075327860516827115417140641445630457649037713195593763193680568057893028427550449917823526824415214929980489464207674804137349854312387195924616618851357788956730652529747831968527437340696263801476330523874078461929855541097185673720489907852942319595462011325742943437010057743303936221903464527861500973368790987624244882131904876266159432356241927739466696621877289389678270034618191705171050188709990481172691076663926568390740909670834879621105604307540509102931371135205330609280125667233282051849669004514920494566325695431100508683573147907560285542627160839104523825761202802130233840209587131346954019558738074299342145829619493714317493783574574039401812440128310913441743540625538620646624692717565470798519953227808127999923407233313760221637719460373049509254881191377498977787025768015148839403560383209603512598504104989274709956491421313247775400110569820537326169501003046558783916464149907655685636855386919680000 ≤ 3 ^ 2129 := by rw [hp]; norm_num
  calc Finset.lcmInterval 0 n
      ≤ Finset.lcmInterval 0 2251 := lcmInterval_zero_mono hb
    _ ≤ 15950019992011859026856711707207253986093833075327860516827115417140641445630457649037713195593763193680568057893028427550449917823526824415214929980489464207674804137349854312387195924616618851357788956730652529747831968527437340696263801476330523874078461929855541097185673720489907852942319595462011325742943437010057743303936221903464527861500973368790987624244882131904876266159432356241927739466696621877289389678270034618191705171050188709990481172691076663926568390740909670834879621105604307540509102931371135205330609280125667233282051849669004514920494566325695431100508683573147907560285542627160839104523825761202802130233840209587131346954019558738074299342145829619493714317493783574574039401812440128310913441743540625538620646624692717565470798519953227808127999923407233313760221637719460373049509254881191377498977787025768015148839403560383209603512598504104989274709956491421313247775400110569820537326169501003046558783916464149907655685636855386919680000 := Nat.le_of_dvd (by norm_num) h_dvd_49
    _ ≤ 3 ^ 2129 := hub
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) ha

private lemma lcmInterval_zero_le_three_pow_lo {n : ℕ} (h7 : 7 ≤ n) (hn : n ≤ 222) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  if h_0 : n ≤ 8 then exact h_le_0 (by omega) h_0
  else if h_1 : n ≤ 10 then exact h_le_1 (by omega) h_1
  else if h_2 : n ≤ 12 then exact h_le_2 (by omega) h_2
  else if h_3 : n ≤ 16 then exact h_le_3 (by omega) h_3
  else if h_4 : n ≤ 18 then exact h_le_4 (by omega) h_4
  else if h_5 : n ≤ 22 then exact h_le_5 (by omega) h_5
  else if h_6 : n ≤ 28 then exact h_le_6 (by omega) h_6
  else if h_7 : n ≤ 30 then exact h_le_7 (by omega) h_7
  else if h_8 : n ≤ 36 then exact h_le_8 (by omega) h_8
  else if h_9 : n ≤ 42 then exact h_le_9 (by omega) h_9
  else if h_10 : n ≤ 46 then exact h_le_10 (by omega) h_10
  else if h_11 : n ≤ 52 then exact h_le_11 (by omega) h_11
  else if h_12 : n ≤ 60 then exact h_le_12 (by omega) h_12
  else if h_13 : n ≤ 70 then exact h_le_13 (by omega) h_13
  else if h_14 : n ≤ 78 then exact h_le_14 (by omega) h_14
  else if h_15 : n ≤ 88 then exact h_le_15 (by omega) h_15
  else if h_16 : n ≤ 100 then exact h_le_16 (by omega) h_16
  else if h_17 : n ≤ 108 then exact h_le_17 (by omega) h_17
  else if h_18 : n ≤ 120 then exact h_le_18 (by omega) h_18
  else if h_19 : n ≤ 136 then exact h_le_19 (by omega) h_19
  else if h_20 : n ≤ 150 then exact h_le_20 (by omega) h_20
  else if h_21 : n ≤ 166 then exact h_le_21 (by omega) h_21
  else if h_22 : n ≤ 180 then exact h_le_22 (by omega) h_22
  else if h_23 : n ≤ 196 then exact h_le_23 (by omega) h_23
  else if h_24 : n ≤ 222 then exact h_le_24 (by omega) h_24
  else omega

private lemma lcmInterval_zero_le_three_pow_hi {n : ℕ} (hlo : 223 ≤ n) (hn : n ≤ 2251) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  if h_25 : n ≤ 242 then exact h_le_25 (by omega) h_25
  else if h_26 : n ≤ 268 then exact h_le_26 (by omega) h_26
  else if h_27 : n ≤ 292 then exact h_le_27 (by omega) h_27
  else if h_28 : n ≤ 316 then exact h_le_28 (by omega) h_28
  else if h_29 : n ≤ 352 then exact h_le_29 (by omega) h_29
  else if h_30 : n ≤ 388 then exact h_le_30 (by omega) h_30
  else if h_31 : n ≤ 430 then exact h_le_31 (by omega) h_31
  else if h_32 : n ≤ 466 then exact h_le_32 (by omega) h_32
  else if h_33 : n ≤ 508 then exact h_le_33 (by omega) h_33
  else if h_34 : n ≤ 568 then exact h_le_34 (by omega) h_34
  else if h_35 : n ≤ 618 then exact h_le_35 (by omega) h_35
  else if h_36 : n ≤ 676 then exact h_le_36 (by omega) h_36
  else if h_37 : n ≤ 742 then exact h_le_37 (by omega) h_37
  else if h_38 : n ≤ 822 then exact h_le_38 (by omega) h_38
  else if h_39 : n ≤ 910 then exact h_le_39 (by omega) h_39
  else if h_40 : n ≤ 1008 then exact h_le_40 (by omega) h_40
  else if h_41 : n ≤ 1096 then exact h_le_41 (by omega) h_41
  else if h_42 : n ≤ 1212 then exact h_le_42 (by omega) h_42
  else if h_43 : n ≤ 1320 then exact h_le_43 (by omega) h_43
  else if h_44 : n ≤ 1458 then exact h_le_44 (by omega) h_44
  else if h_45 : n ≤ 1600 then exact h_le_45 (by omega) h_45
  else if h_46 : n ≤ 1752 then exact h_le_46 (by omega) h_46
  else if h_47 : n ≤ 1930 then exact h_le_47 (by omega) h_47
  else if h_48 : n ≤ 2128 then exact h_le_48 (by omega) h_48
  else if h_49 : n ≤ 2251 then exact h_le_49 (by omega) h_49
  else omega

private lemma lcmInterval_zero_le_three_pow_small {n : ℕ} (hn : n ≤ 2251) :
    Finset.lcmInterval 0 n ≤ 3 ^ n := by
  if h06 : n ≤ 6 then
    interval_cases n <;> decide
  else if hlo : n ≤ 222 then
    exact lcmInterval_zero_le_three_pow_lo (by omega) hlo
  else
    exact lcmInterval_zero_le_three_pow_hi (by omega) hn


/-- Hanson's multinomial coefficient for Sylvester's sequence `(2, 3, 7, 43)`. -/
private def hansonC (n : ℕ) : ℕ :=
  let k1 := n / 2
  let k2 := n / 3
  let k3 := n / 7
  let k4 := n / 43
  Nat.choose n k1 * Nat.choose (n - k1) k2 * Nat.choose (n - k1 - k2) k3 *
    Nat.choose (n - k1 - k2 - k3) k4

private lemma hanson_denom_dvd (n : ℕ) :
    (n / 2).factorial * (n / 3).factorial * (n / 7).factorial * (n / 43).factorial *
      (n - n / 2 - n / 3 - n / 7 - n / 43).factorial * hansonC n = n.factorial := by
  set k1 := n / 2
  set k2 := n / 3
  set k3 := n / 7
  set k4 := n / 43
  set k5 := n - k1 - k2 - k3 - k4
  have h1 : k1 ≤ n := by omega
  have h2 : k2 ≤ n - k1 := by omega
  have h3 : k3 ≤ n - k1 - k2 := by omega
  have h4 : k4 ≤ n - k1 - k2 - k3 := by omega
  have hc1 : n.choose k1 * k1.factorial * (n - k1).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial h1
  have hc2 : (n - k1).choose k2 * k2.factorial * (n - k1 - k2).factorial = (n - k1).factorial :=
    Nat.choose_mul_factorial_mul_factorial h2
  have hc3 : (n - k1 - k2).choose k3 * k3.factorial * (n - k1 - k2 - k3).factorial = (n - k1 - k2).factorial :=
    Nat.choose_mul_factorial_mul_factorial h3
  have hc4 : (n - k1 - k2 - k3).choose k4 * k4.factorial * k5.factorial = (n - k1 - k2 - k3).factorial :=
    Nat.choose_mul_factorial_mul_factorial h4
  unfold hansonC
  change k1.factorial * k2.factorial * k3.factorial * k4.factorial * k5.factorial *
    (n.choose k1 * (n - k1).choose k2 * (n - k1 - k2).choose k3 * (n - k1 - k2 - k3).choose k4) = n.factorial
  calc k1.factorial * k2.factorial * k3.factorial * k4.factorial * k5.factorial *
        (n.choose k1 * (n - k1).choose k2 * (n - k1 - k2).choose k3 * (n - k1 - k2 - k3).choose k4)
      = n.choose k1 * k1.factorial * ((n - k1).choose k2 * k2.factorial *
          ((n - k1 - k2).choose k3 * k3.factorial *
            ((n - k1 - k2 - k3).choose k4 * k4.factorial * k5.factorial))) := by ring
    _ = n.choose k1 * k1.factorial * ((n - k1).choose k2 * k2.factorial *
          ((n - k1 - k2).choose k3 * k3.factorial * (n - k1 - k2 - k3).factorial)) := by rw [hc4]
    _ = n.choose k1 * k1.factorial * ((n - k1).choose k2 * k2.factorial *
          (n - k1 - k2).factorial) := by rw [hc3]
    _ = n.choose k1 * k1.factorial * (n - k1).factorial := by rw [hc2]
    _ = n.factorial := hc1

private lemma choose_mul_pow_le_add_pow (n k p q : ℕ) (hk : k ≤ n) :
    n.choose k * p ^ k * q ^ (n - k) ≤ (p + q) ^ n := by
  rw [add_pow]
  have hle := Finset.single_le_sum (f := fun m => p ^ m * q ^ (n - m) * n.choose m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show k < n + 1 by omega))
  simpa only [Nat.cast_id, mul_comm, mul_left_comm, mul_assoc] using hle

private lemma hansonC_le_pow (n : ℕ) :
    hansonC n ≤ 2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 43 ^ (n / 43) *
      1806 ^ (n - n / 2 - n / 3 - n / 7 - n / 43) := by
  set k1 := n / 2
  set k2 := n / 3
  set k3 := n / 7
  set k4 := n / 43
  set k5 := n - k1 - k2 - k3 - k4
  have h1 : n.choose k1 * 903 ^ k1 * 903 ^ (n - k1) ≤ 1806 ^ n := by
    simpa using choose_mul_pow_le_add_pow n k1 903 903 (by omega)
  have h2 : (n - k1).choose k2 * 602 ^ k2 * 301 ^ (n - k1 - k2) ≤ 903 ^ (n - k1) := by
    simpa using choose_mul_pow_le_add_pow (n - k1) k2 602 301 (by omega)
  have h3 : (n - k1 - k2).choose k3 * 258 ^ k3 * 43 ^ (n - k1 - k2 - k3) ≤ 301 ^ (n - k1 - k2) := by
    simpa using choose_mul_pow_le_add_pow (n - k1 - k2) k3 258 43 (by omega)
  have h4 : (n - k1 - k2 - k3).choose k4 * 42 ^ k4 * 1 ^ k5 ≤ 43 ^ (n - k1 - k2 - k3) := by
    simpa using choose_mul_pow_le_add_pow (n - k1 - k2 - k3) k4 42 1 (by omega)
  have hprod : hansonC n * (903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4) ≤ 1806 ^ n := by
    unfold hansonC
    calc n.choose k1 * (n - k1).choose k2 * (n - k1 - k2).choose k3 * (n - k1 - k2 - k3).choose k4 *
          (903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4)
        = n.choose k1 * 903 ^ k1 *
            ((n - k1).choose k2 * 602 ^ k2 *
              ((n - k1 - k2).choose k3 * 258 ^ k3 *
                ((n - k1 - k2 - k3).choose k4 * 42 ^ k4 * 1 ^ k5))) := by ring
      _ ≤ n.choose k1 * 903 ^ k1 *
            ((n - k1).choose k2 * 602 ^ k2 *
              ((n - k1 - k2).choose k3 * 258 ^ k3 * 43 ^ (n - k1 - k2 - k3))) := by gcongr
      _ ≤ n.choose k1 * 903 ^ k1 *
            ((n - k1).choose k2 * 602 ^ k2 * 301 ^ (n - k1 - k2)) := by gcongr
      _ ≤ n.choose k1 * 903 ^ k1 * 903 ^ (n - k1) := by gcongr
      _ ≤ 1806 ^ n := h1
  have hpow : 1806 ^ n = (2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) *
      (903 ^ k1 * 602 ^ k2 * 258 ^ k3 * 42 ^ k4) := by
    have hn_eq : n = k1 + k2 + k3 + k4 + k5 := by omega
    conv_lhs => rw [hn_eq, pow_add, pow_add, pow_add, pow_add]
    have e1 : (1806 : ℕ) ^ k1 = 2 ^ k1 * 903 ^ k1 := by rw [← mul_pow]; norm_num
    have e2 : (1806 : ℕ) ^ k2 = 3 ^ k2 * 602 ^ k2 := by rw [← mul_pow]; norm_num
    have e3 : (1806 : ℕ) ^ k3 = 7 ^ k3 * 258 ^ k3 := by rw [← mul_pow]; norm_num
    have e4 : (1806 : ℕ) ^ k4 = 43 ^ k4 * 42 ^ k4 := by rw [← mul_pow]; norm_num
    rw [e1, e2, e3, e4]; ring
  rw [hpow] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)

private lemma legendre_sum_eq (m p E : ℕ) (hp : p.Prime) (hE : m < p ^ (E + 1)) :
    m.factorial.factorization p = ∑ s ∈ Icc 1 E, m / p ^ s := by
  have hfac : m.factorial = ∏ i ∈ Ioc 0 m, i := by
    clear hE
    induction m with
    | zero => simp
    | succ m ih =>
      have hins : Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) := by
        ext i; simp only [mem_Ioc, mem_insert]; omega
      rw [Nat.factorial_succ, ih, hins, Finset.prod_insert (by simp)]
  rw [hfac, Nat.factorization_prod (fun i hi => by simp only [mem_Ioc] at hi; omega),
      Finsupp.finsetSum_apply]
  have hterm : ∀ i ∈ Ioc 0 m, i.factorization p = ∑ s ∈ Icc 1 E, (if p ^ s ∣ i then 1 else 0) := by
    intro i hi
    simp only [mem_Ioc] at hi
    have hle : i.factorization p ≤ E := by
      by_contra hgt; push Not at hgt
      have hd : p ^ (E + 1) ∣ i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have := Nat.le_of_dvd (by omega) hd; omega
    rw [OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.nat_le_eq_sum_ind hle]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hp.pow_dvd_iff_le_factorization (show i ≠ 0 by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : ((Ioc 0 m).filter (fun i => p ^ s ∣ i)).card = m / p ^ s := by
    have hps_pos : 0 < p ^ s := Nat.pow_pos hp.pos
    have hbij : (Ioc 0 m).filter (fun i => p ^ s ∣ i) =
        (Icc 1 (m / p ^ s)).image (fun q => q * p ^ s) := by
      ext i
      simp only [mem_filter, mem_Ioc, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨hi0, him⟩, ⟨q, rfl⟩⟩
        have hq0 : 0 < q := by
          by_contra h; push Not at h; simp [show q = 0 by omega] at hi0
        have hqle : q ≤ m / p ^ s := (Nat.le_div_iff_mul_le hps_pos).mpr (by linarith)
        exact ⟨q, ⟨by omega, hqle⟩, by ring⟩
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        have hmul_le : q * p ^ s ≤ m := (Nat.le_div_iff_mul_le hps_pos).mp hqle
        exact ⟨⟨Nat.mul_pos (by omega) hps_pos, hmul_le⟩, ⟨q, by ring⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hps_pos h),
        Nat.card_Icc]
    exact Nat.add_sub_cancel _ 1
  exact hcard

private lemma hansonC_pos (n : ℕ) : 0 < hansonC n := by
  have heq := hanson_denom_dvd n
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  by_contra h0
  simp [show hansonC n = 0 by omega] at heq
  omega

private lemma lcmInterval_zero_dvd_mul_hansonC (n : ℕ) :
    Finset.lcmInterval 0 n ∣
      Finset.lcmInterval 0 (n - n / 2 - n / 3 - n / 7 - n / 43) * hansonC n := by
  set k1 := n / 2
  set k2 := n / 3
  set k3 := n / 7
  set k4 := n / 43
  set k5 := n - k1 - k2 - k3 - k4
  have hLn_pos : 0 < Finset.lcmInterval 0 n :=
    OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 n
  have hLk5_pos : 0 < Finset.lcmInterval 0 k5 :=
    OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 k5
  have hC_pos : 0 < hansonC n := hansonC_pos n
  rw [← Nat.factorization_le_iff_dvd (ne_of_gt hLn_pos)
    (mul_ne_zero (ne_of_gt hLk5_pos) (ne_of_gt hC_pos))]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (ne_of_gt hLk5_pos) (ne_of_gt hC_pos), Finsupp.add_apply]
    have hE_lt : n < p ^ (n + 1) := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
      have h3 : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have h_eq_fac := hanson_denom_dvd n
    have hfac_eq :
        k1.factorial.factorization p + k2.factorial.factorization p +
        k3.factorial.factorization p + k4.factorial.factorization p +
        k5.factorial.factorization p + (hansonC n).factorization p =
        n.factorial.factorization p := by
      have h := congrArg (fun x => x.factorization p) h_eq_fac
      change (k1.factorial * k2.factorial * k3.factorial * k4.factorial * k5.factorial * hansonC n).factorization p =
        n.factorial.factorization p at h
      have f1 : k1.factorial ≠ 0 := ne_of_gt (Nat.factorial_pos _)
      have f2 : k2.factorial ≠ 0 := ne_of_gt (Nat.factorial_pos _)
      have f3 : k3.factorial ≠ 0 := ne_of_gt (Nat.factorial_pos _)
      have f4 : k4.factorial ≠ 0 := ne_of_gt (Nat.factorial_pos _)
      have f5 : k5.factorial ≠ 0 := ne_of_gt (Nat.factorial_pos _)
      have fC : hansonC n ≠ 0 := ne_of_gt hC_pos
      simp only [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f1 f2) f3) f4) f5) fC,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero f1 f2) f3) f4) f5,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero f1 f2) f3) f4,
        Nat.factorization_mul (mul_ne_zero f1 f2) f3,
        Nat.factorization_mul f1 f2,
        Finsupp.add_apply] at h
      exact h
    have hsum_n := legendre_sum_eq n p n hp hE_lt
    have hsum_k1 := legendre_sum_eq k1 p n hp (by omega)
    have hsum_k2 := legendre_sum_eq k2 p n hp (by omega)
    have hsum_k3 := legendre_sum_eq k3 p n hp (by omega)
    have hsum_k4 := legendre_sum_eq k4 p n hp (by omega)
    have hsum_k5 := legendre_sum_eq k5 p n hp (by omega)
    have hC_ge : ((Icc 1 n).filter (fun s => k5 < p ^ s ∧ p ^ s ≤ n)).card ≤
        (hansonC n).factorization p := by
      have hterm_le : ∀ s ∈ Icc 1 n,
          k1 / p ^ s + k2 / p ^ s + k3 / p ^ s + k4 / p ^ s + k5 / p ^ s +
            (if k5 < p ^ s ∧ p ^ s ≤ n then 1 else 0) ≤ n / p ^ s := by
        intro s _
        have hps_pos : 0 < p ^ s := Nat.pow_pos hp.pos
        have hd1 : k1 / p ^ s = (n / p ^ s) / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        have hd2 : k2 / p ^ s = (n / p ^ s) / 3 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        have hd3 : k3 / p ^ s = (n / p ^ s) / 7 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        have hd4 : k4 / p ^ s = (n / p ^ s) / 43 := by rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        by_cases hcond : k5 < p ^ s ∧ p ^ s ≤ n
        · rw [if_pos hcond, hd1, hd2, hd3, hd4, Nat.div_eq_of_lt hcond.1]
          have hq1 : 1 ≤ n / p ^ s := (Nat.le_div_iff_mul_le hps_pos).mpr (by linarith)
          omega
        · rw [if_neg hcond]
          have hle_sum : k1 + k2 + k3 + k4 + k5 = n := by omega
          have hadd : ∀ a b : ℕ, a / p ^ s + b / p ^ s ≤ (a + b) / p ^ s := fun a b => by
            rw [Nat.le_div_iff_mul_le hps_pos, add_mul]
            exact add_le_add (Nat.div_mul_le_self a _) (Nat.div_mul_le_self b _)
          calc k1 / p ^ s + k2 / p ^ s + k3 / p ^ s + k4 / p ^ s + k5 / p ^ s + 0
              = k1 / p ^ s + k2 / p ^ s + k3 / p ^ s + k4 / p ^ s + k5 / p ^ s := by omega
            _ ≤ (k1 + k2) / p ^ s + k3 / p ^ s + k4 / p ^ s + k5 / p ^ s := by
                have := hadd k1 k2; omega
            _ ≤ (k1 + k2 + k3) / p ^ s + k4 / p ^ s + k5 / p ^ s := by
                have := hadd (k1 + k2) k3; omega
            _ ≤ (k1 + k2 + k3 + k4) / p ^ s + k5 / p ^ s := by
                have := hadd (k1 + k2 + k3) k4; omega
            _ ≤ (k1 + k2 + k3 + k4 + k5) / p ^ s := hadd _ _
            _ = n / p ^ s := by rw [hle_sum]
      have hsum_le := Finset.sum_le_sum hterm_le
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
      omega
    have hLn_le : (Finset.lcmInterval 0 n).factorization p ≤
        (Finset.lcmInterval 0 k5).factorization p +
        ((Icc 1 n).filter (fun s => k5 < p ^ s ∧ p ^ s ≤ n)).card := by
      set vL := (Finset.lcmInterval 0 n).factorization p
      set vK := (Finset.lcmInterval 0 k5).factorization p
      have hvL_le_E : vL ≤ n := by
        by_contra hgt; push Not at hgt
        have hd : p ^ vL ∣ Finset.lcmInterval 0 n :=
          (hp.pow_dvd_iff_le_factorization (ne_of_gt hLn_pos)).mpr le_rfl
        have h := (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.prime_pow_dvd_lcmInterval_iff hp).mp hd
        rcases h with h0 | ⟨i, hi, hdi⟩
        · omega
        · simp only [mem_Ioc] at hi
          have : p ^ vL ≤ n := le_trans (Nat.le_of_dvd (by omega) hdi) (by omega)
          have : n < p ^ vL := lt_of_lt_of_le hE_lt (Nat.pow_le_pow_right hp.pos (by omega))
          omega
      have hsub : Icc (vK + 1) vL ⊆ (Icc 1 n).filter (fun s => k5 < p ^ s ∧ p ^ s ≤ n) := by
        intro s hs
        simp only [mem_Icc, mem_filter] at hs ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · by_contra hle; push Not at hle
          have hd : p ^ s ∣ Finset.lcmInterval 0 k5 := dvd_lcmInterval_zero (Nat.pow_pos hp.pos) hle
          have := (hp.pow_dvd_iff_le_factorization (ne_of_gt hLk5_pos)).mp hd
          omega
        · have hd : p ^ s ∣ Finset.lcmInterval 0 n :=
            (hp.pow_dvd_iff_le_factorization (ne_of_gt hLn_pos)).mpr (by omega)
          have h := (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.prime_pow_dvd_lcmInterval_iff hp).mp hd
          rcases h with h0 | ⟨i, hi, hdi⟩
          · omega
          · simp only [mem_Ioc] at hi
            exact le_trans (Nat.le_of_dvd (by omega) hdi) (by omega)
      have hcard_sub := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard_sub
      omega
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma hanson_base_ineq :
    (2 ^ 903 * 3 ^ 602 * 7 ^ 258 * 43 ^ 42 * 5418) * 65 ^ 1806 ≤ 3 ^ 1806 * 64 ^ 1806 := by
  have p2 : (2 : ℕ) ^ 200 = 1606938044258990275541962092341162602522202993782792835301376 := by norm_num
  have p7 : (7 : ℕ) ^ 200 = 10461838291314357175018899611816813659819188550170233659950140084035125767424262251774382614909364050293065248252546314174063180343683591188150754267339816534637456120001 := by norm_num
  have p64 : (64 : ℕ) ^ 200 = 17218479456385750618067377696052635483579924745448689921733236816400740691241745619397484537236046173286370919031961587788584927290816661024991609882728717344659503471655990880884679896520055123906467064419056526231345685268240569209892573766037966584735183775739433978714578587782701380797240772477647874555986712746271362892227516205318914435913511141036261376 := by norm_num
  have p65 : (65 : ℕ) ^ 200 = 382535133475122488291799997171917139881642698807680091736965888065754802161738759319903209274067350866745564226513470026905671822660870245511233906997679031395153077796464322366839855856141869532965522896868345345602946730987991624451183776497164997032506164256115785520227047623315907750171446692497995157897983234258063901800372974548736237920820713043212890625 := by norm_num
  have h1 : (2 : ℕ) ^ 903 = (2 ^ 200) ^ 4 * 2 ^ 103 := by simp only [← pow_mul, ← pow_add]
  have h2 : (3 : ℕ) ^ 602 = (3 ^ 200) ^ 3 * 3 ^ 2 := by simp only [← pow_mul, ← pow_add]
  have h3 : (7 : ℕ) ^ 258 = (7 ^ 200) * 7 ^ 58 := by simp only [← pow_add]
  have h4 : (65 : ℕ) ^ 1806 = (65 ^ 200) ^ 9 * 65 ^ 6 := by simp only [← pow_mul, ← pow_add]
  have h5 : (3 : ℕ) ^ 1806 = (3 ^ 200) ^ 9 * 3 ^ 6 := by simp only [← pow_mul, ← pow_add]
  have h6 : (64 : ℕ) ^ 1806 = (64 ^ 200) ^ 9 * 64 ^ 6 := by simp only [← pow_mul, ← pow_add]
  rw [h1, h2, h3, h4, h5, h6, p2, p3_200_val, p7, p64, p65]
  norm_num

private lemma hanson_const_ineq {n : ℕ} (hn : 2250 ≤ n) :
    5418 ^ 4 * 64 ^ n ≤ 65 ^ n := by
  have h1 : 5418 ^ 4 ≤ 2 ^ 50 := by norm_num
  have h2 : 2 * 64 ^ 45 ≤ 65 ^ 45 := by norm_num
  have h3 : 2 ^ 50 * 64 ^ 2250 ≤ 65 ^ 2250 := by
    rw [show (64 : ℕ) ^ 2250 = (64 ^ 45) ^ 50 by rw [← pow_mul],
        show (65 : ℕ) ^ 2250 = (65 ^ 45) ^ 50 by rw [← pow_mul],
        ← mul_pow]
    exact Nat.pow_le_pow_left h2 50
  have h2250 : 5418 ^ 4 * 64 ^ 2250 ≤ 65 ^ 2250 :=
    le_trans (Nat.mul_le_mul_right _ h1) h3
  calc 5418 ^ 4 * 64 ^ n
      = (5418 ^ 4 * 64 ^ 2250) * 64 ^ (n - 2250) := by
          rw [mul_assoc, ← pow_add, show 2250 + (n - 2250) = n by omega]
    _ ≤ 65 ^ 2250 * 65 ^ (n - 2250) :=
          Nat.mul_le_mul h2250 (Nat.pow_le_pow_left (by norm_num) _)
    _ = 65 ^ n := by
          rw [← pow_add, show 2250 + (n - 2250) = n by omega]

theorem lcmInterval_zero_le_three_pow (n : ℕ) : Finset.lcmInterval 0 n ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    if hsmall : n ≤ 2251 then
      exact lcmInterval_zero_le_three_pow_small hsmall
    else
      set k1 := n / 2
      set k2 := n / 3
      set k3 := n / 7
      set k4 := n / 43
      set k5 := n - k1 - k2 - k3 - k4
      have hk5_lt : k5 < n := by omega
      have hdiv := lcmInterval_zero_dvd_mul_hansonC n
      have hpos_rhs : 0 < Finset.lcmInterval 0 k5 * hansonC n :=
        Nat.mul_pos (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 k5) (hansonC_pos n)
      have hle_rhs : Finset.lcmInterval 0 n ≤ 3 ^ k5 * hansonC n :=
        le_trans (Nat.le_of_dvd hpos_rhs hdiv) (Nat.mul_le_mul_right _ (ih k5 hk5_lt))
      have hle_pow : Finset.lcmInterval 0 n ≤
          2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 5418 ^ k5 := by
        calc Finset.lcmInterval 0 n
            ≤ 3 ^ k5 * (2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 1806 ^ k5) :=
              le_trans hle_rhs (Nat.mul_le_mul_left _ (hansonC_le_pow n))
          _ = 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * (3 * 1806) ^ k5 := by
              rw [mul_pow]; ring
          _ = 2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 5418 ^ k5 := by norm_num
      have hk5_ub : k5 ≤ n / 1806 + 4 := by omega
      have he1 : 1806 * k1 ≤ 903 * n := by omega
      have he2 : 1806 * k2 ≤ 602 * n := by omega
      have he3 : 1806 * k3 ≤ 258 * n := by omega
      have he4 : 1806 * k4 ≤ 42 * n := by omega
      have he5 : 1806 * k5 ≤ n + 4 * 1806 := by omega
      have h1806 : (Finset.lcmInterval 0 n) ^ 1806 ≤ (3 ^ n) ^ 1806 := by
        set B := 2 ^ 903 * 3 ^ 602 * 7 ^ 258 * 43 ^ 42 * 5418
        have hstep1 : (Finset.lcmInterval 0 n) ^ 1806 ≤
            5418 ^ (4 * 1806) * B ^ n := by
          calc (Finset.lcmInterval 0 n) ^ 1806
              ≤ (2 ^ k1 * 3 ^ k2 * 7 ^ k3 * 43 ^ k4 * 5418 ^ k5) ^ 1806 :=
                Nat.pow_le_pow_left hle_pow 1806
            _ = 2 ^ (1806 * k1) * 3 ^ (1806 * k2) * 7 ^ (1806 * k3) *
                43 ^ (1806 * k4) * 5418 ^ (1806 * k5) := by
                simp only [mul_pow, ← pow_mul]; ring
            _ ≤ 2 ^ (903 * n) * 3 ^ (602 * n) * 7 ^ (258 * n) *
                43 ^ (42 * n) * 5418 ^ (n + 4 * 1806) := by
                gcongr <;> norm_num
            _ = 5418 ^ (4 * 1806) * B ^ n := by
                have : 5418 ^ (n + 4 * 1806) = 5418 ^ (4 * 1806) * 5418 ^ n := by
                  rw [← pow_add, add_comm]
                rw [this]
                dsimp only [B]
                simp only [mul_pow, ← pow_mul]
                ring
        have hstep2 : (5418 ^ (4 * 1806) * B ^ n) * 65 ^ (1806 * n) ≤
            (3 ^ n) ^ 1806 * 65 ^ (1806 * n) := by
          have hBpow : B ^ n * (65 ^ 1806) ^ n ≤ (3 ^ 1806) ^ n * (64 ^ 1806) ^ n := by
            rw [← mul_pow, ← mul_pow]
            exact Nat.pow_le_pow_left hanson_base_ineq n
          have hCpow : 5418 ^ (4 * 1806) * (64 ^ n) ^ 1806 ≤ (65 ^ n) ^ 1806 := by
            rw [show (5418 : ℕ) ^ (4 * 1806) = (5418 ^ 4) ^ 1806 by rw [pow_mul], ← mul_pow]
            exact Nat.pow_le_pow_left (hanson_const_ineq (by omega)) 1806
          have h1 : (5418 ^ (4 * 1806) * B ^ n) * 65 ^ (1806 * n) =
              5418 ^ (4 * 1806) * (B ^ n * (65 ^ 1806) ^ n) := by
            rw [← pow_mul]; ring
          have h2 : 5418 ^ (4 * 1806) * ((3 ^ 1806) ^ n * (64 ^ 1806) ^ n) =
              (3 ^ n) ^ 1806 * (5418 ^ (4 * 1806) * (64 ^ n) ^ 1806) := by
            simp only [← pow_mul]; ring
          have h3 : (3 ^ n) ^ 1806 * (65 ^ n) ^ 1806 = (3 ^ n) ^ 1806 * 65 ^ (1806 * n) := by
            have : (65 ^ n) ^ 1806 = 65 ^ (1806 * n) := by rw [← pow_mul, mul_comm]
            rw [this]
          calc (5418 ^ (4 * 1806) * B ^ n) * 65 ^ (1806 * n)
              = 5418 ^ (4 * 1806) * (B ^ n * (65 ^ 1806) ^ n) := h1
            _ ≤ 5418 ^ (4 * 1806) * ((3 ^ 1806) ^ n * (64 ^ 1806) ^ n) :=
                Nat.mul_le_mul_left _ hBpow
            _ = (3 ^ n) ^ 1806 * (5418 ^ (4 * 1806) * (64 ^ n) ^ 1806) := h2
            _ ≤ (3 ^ n) ^ 1806 * (65 ^ n) ^ 1806 := Nat.mul_le_mul_left _ hCpow
            _ = (3 ^ n) ^ 1806 * 65 ^ (1806 * n) := h3
        exact Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_right _ hstep1) hstep2)
          (by positivity)
      exact (Nat.pow_le_pow_iff_left (by norm_num : 1806 ≠ 0)).mp h1806
private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left (n + 1) ih
      _ ≤ (n + 1) * (n + 1) ^ n :=
        Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by rw [pow_succ']

private lemma prime_pow_dvd_finset_lcm {s : Finset ℕ} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : p ^ e ∣ s.lcm id) : ∃ x ∈ s, p ^ e ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at h
    have : p ^ e = 1 := Nat.eq_one_of_dvd_one h
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega
  | @insert a s _ ih =>
    rw [Finset.lcm_insert] at h
    by_cases h0 : a = 0 ∨ s.lcm id = 0
    · rcases h0 with rfl | hs0
      · exact ⟨0, Finset.mem_insert_self 0 s, dvd_zero _⟩
      · have ⟨x, hx, hdx⟩ := ih (by rw [hs0]; exact dvd_zero _)
        exact ⟨x, Finset.mem_insert_of_mem hx, hdx⟩
    · push Not at h0
      have hfac := Nat.factorization_lcm h0.1 h0.2
      have hle : e ≤ (Nat.lcm a (s.lcm id)).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero h0.1 h0.2)).mp h
      rw [hfac, Finsupp.sup_apply] at hle
      rcases le_max_iff.mp hle with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization h0.1).mpr ha⟩
      · have ⟨x, hx, hdx⟩ := ih ((hp.pow_dvd_iff_le_factorization h0.2).mpr hs)
        exact ⟨x, Finset.mem_insert_of_mem hx, hdx⟩

private lemma dvd_of_prime_pow_dvd {a b : ℕ} (ha : a ≠ 0)
    (h : ∀ p e : ℕ, p.Prime → p ^ e ∣ a → p ^ e ∣ b) : a ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero a
  · rw [← Nat.factorization_le_iff_dvd ha hb]
    intro p
    by_cases hp : p.Prime
    · have hd : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
      exact (hp.pow_dvd_iff_le_factorization hb).mp (h p (a.factorization p) hp hd)
    · simp [Nat.factorization_eq_zero_of_not_prime a hp]

private lemma lcmInterval_ne_zero (m k : ℕ) : Finset.lcmInterval m k ≠ 0 :=
  ne_of_gt (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos m k)

private lemma lcmInterval_dvd_lcm_three_k_of_eq {m n k : ℕ}
    (hmn : n + k ≤ m) (hm2 : m ≤ n + 2 * k)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    Finset.lcmInterval m k ∣ Finset.lcmInterval 0 (3 * k) := by
  apply dvd_of_prime_pow_dvd (lcmInterval_ne_zero m k)
  intro p e hp hpe
  rcases e with _ | e
  · simp
  · have hpe_m : p ^ (e + 1) ∣ (Finset.Ioc m (m + k)).lcm id := by
      simpa [Finset.lcmInterval] using hpe
    obtain ⟨x, hx, hdx⟩ := prime_pow_dvd_finset_lcm hp (Nat.succ_pos e) hpe_m
    have hpe_n : p ^ (e + 1) ∣ (Finset.Ioc n (n + k)).lcm id := by
      rw [heq] at hpe
      simpa [Finset.lcmInterval] using hpe
    obtain ⟨y, hy, hdy⟩ := prime_pow_dvd_finset_lcm hp (Nat.succ_pos e) hpe_n
    have hxI := Finset.mem_Ioc.mp hx
    have hyI := Finset.mem_Ioc.mp hy
    have hsub : p ^ (e + 1) ∣ x - y := Nat.dvd_sub hdx hdy
    exact hsub.trans (dvd_lcmInterval_zero (by omega) (by omega))

private lemma factorization_prod_Ioc_one (a p : ℕ) :
    ∑ r ∈ Finset.Icc 1 a, r.factorization p = a.factorial.factorization p := by
  have hprod : ∏ r ∈ Finset.Icc 1 a, r = a.factorial := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hnot : a + 1 ∉ Finset.Icc 1 a := by simp
      have hsplit : Finset.Icc 1 (a + 1) = insert (a + 1) (Finset.Icc 1 a) := by
        ext x; simp; omega
      rw [hsplit, Finset.prod_insert hnot, ih, Nat.factorial_succ]
  have hne : ∀ r ∈ Finset.Icc 1 a, r ≠ 0 := by
    intro r hr; have := (Finset.mem_Icc.mp hr).1; omega
  rw [← hprod, Nat.factorization_prod hne, Finset.sum_apply']

private lemma prod_Ioc_dvd_lcmInterval_mul_factorial (m k : ℕ) :
    (∏ x ∈ Finset.Ioc m (m + k), x) ∣ Finset.lcmInterval m k * k.factorial := by
  set s := Finset.Ioc m (m + k)
  have hs_ne : ∀ x ∈ s, x ≠ 0 := by
    intro x hx; have := (Finset.mem_Ioc.mp hx).1; omega
  have hprod_ne : ∏ x ∈ s, x ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
  have hlcm_ne : Finset.lcmInterval m k ≠ 0 := lcmInterval_ne_zero m k
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  rw [← Nat.factorization_le_iff_dvd hprod_ne (mul_ne_zero hlcm_ne hfac_ne)]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hlcm_ne hfac_ne, Finsupp.add_apply,
        Nat.factorization_prod hs_ne, Finset.sum_apply']
    rcases s.eq_empty_or_nonempty with hsemp | hsne
    · simp [hsemp]
    · obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image (fun x => x.factorization p) hsne
      have hx₀I := Finset.mem_Ioc.mp hx₀
      have hmax_le_lcm : x₀.factorization p ≤ (Finset.lcmInterval m k).factorization p := by
        have hdvd : x₀ ∣ Finset.lcmInterval m k := Finset.dvd_lcm hx₀
        exact (Nat.factorization_le_iff_dvd (hs_ne x₀ hx₀) hlcm_ne).mpr hdvd p
      set s₁ := s.filter (fun x => x < x₀)
      set s₂ := s.filter (fun x => x₀ < x)
      have hpart : ∑ x ∈ s, x.factorization p =
          x₀.factorization p + (∑ x ∈ s₁, x.factorization p + ∑ x ∈ s₂, x.factorization p) := by
        rw [← Finset.add_sum_erase s (fun x => x.factorization p) hx₀]
        congr 1
        have hunion : s.erase x₀ = s₁ ∪ s₂ := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, s₁, s₂]
          constructor
          · rintro ⟨hne, hx⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hx, hlt⟩
            · exact Or.inr ⟨hx, hgt⟩
          · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
            · exact ⟨ne_of_lt hlt, hx⟩
            · exact ⟨ne_of_gt hgt, hx⟩
        have hdisj : Disjoint s₁ s₂ := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_filter, s₁, s₂] at hx₁ hx₂
          omega
        rw [hunion, Finset.sum_union hdisj]
      rw [hpart]
      set a := x₀ - (m + 1)
      set b := m + k - x₀
      have hsum₁ : ∑ x ∈ s₁, x.factorization p ≤ a.factorial.factorization p := by
        calc ∑ x ∈ s₁, x.factorization p
            ≤ ∑ x ∈ s₁, (x₀ - x).factorization p := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              have hle : x.factorization p ≤ x₀.factorization p := hmax x hx'.1
              have hdx : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
              have hdx₀ : p ^ x.factorization p ∣ x₀ :=
                (hp.pow_dvd_iff_le_factorization (hs_ne x₀ hx₀)).mpr hle
              have hdsub : p ^ x.factorization p ∣ x₀ - x := Nat.dvd_sub hdx₀ hdx
              exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdsub
          _ = ∑ r ∈ s₁.image (fun x => x₀ - x), r.factorization p := by
              rw [Finset.sum_image]
              intro x hx y hy hxy
              have hx' := Finset.mem_filter.mp hx
              have hy' := Finset.mem_filter.mp hy
              dsimp only at hxy
              omega
          _ ≤ ∑ r ∈ Finset.Icc 1 a, r.factorization p := by
              apply Finset.sum_le_sum_of_subset
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
              have hx' := Finset.mem_filter.mp hx
              have hxI := Finset.mem_Ioc.mp hx'.1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          _ = a.factorial.factorization p := factorization_prod_Ioc_one a p
      have hsum₂ : ∑ x ∈ s₂, x.factorization p ≤ b.factorial.factorization p := by
        calc ∑ x ∈ s₂, x.factorization p
            ≤ ∑ x ∈ s₂, (x - x₀).factorization p := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' := Finset.mem_filter.mp hx
              have hle : x.factorization p ≤ x₀.factorization p := hmax x hx'.1
              have hdx : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
              have hdx₀ : p ^ x.factorization p ∣ x₀ :=
                (hp.pow_dvd_iff_le_factorization (hs_ne x₀ hx₀)).mpr hle
              have hdsub : p ^ x.factorization p ∣ x - x₀ := Nat.dvd_sub hdx hdx₀
              exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hdsub
          _ = ∑ r ∈ s₂.image (fun x => x - x₀), r.factorization p := by
              rw [Finset.sum_image]
              intro x hx y hy hxy
              have hx' := Finset.mem_filter.mp hx
              have hy' := Finset.mem_filter.mp hy
              dsimp only at hxy
              omega
          _ ≤ ∑ r ∈ Finset.Icc 1 b, r.factorization p := by
              apply Finset.sum_le_sum_of_subset
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
              have hx' := Finset.mem_filter.mp hx
              have hxI := Finset.mem_Ioc.mp hx'.1
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          _ = b.factorial.factorization p := factorization_prod_Ioc_one b p
      have hab_dvd : a.factorial * b.factorial ∣ k.factorial := by
        have h1 : a.factorial * b.factorial ∣ (a + b).factorial := by
          refine ⟨(a + b).choose a, ?_⟩
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
          simpa [Nat.add_sub_cancel_left, mul_comm, mul_left_comm, mul_assoc] using this.symm
        have h2 : (a + b).factorial ∣ k.factorial := Nat.factorial_dvd_factorial (by omega)
        exact h1.trans h2
      have hab_le : a.factorial.factorization p + b.factorial.factorization p ≤
          k.factorial.factorization p := by
        have hle := (Nat.factorization_le_iff_dvd
          (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)) hfac_ne).mpr hab_dvd p
        rwa [Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b),
          Finsupp.add_apply] at hle
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem h3_proof : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro k m n hk hmn hm324 hm2 heq
  have hlcm_dvd : Finset.lcmInterval m k ∣ Finset.lcmInterval 0 (3 * k) :=
    lcmInterval_dvd_lcm_three_k_of_eq hmn hm2 heq
  have hlcm_le : Finset.lcmInterval m k ≤ 27 ^ k := by
    calc Finset.lcmInterval m k
        ≤ Finset.lcmInterval 0 (3 * k) :=
          Nat.le_of_dvd (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos 0 (3 * k)) hlcm_dvd
      _ ≤ 3 ^ (3 * k) := lcmInterval_zero_le_three_pow (3 * k)
      _ = 27 ^ k := by rw [pow_mul]; norm_num
  have hprod_dvd := prod_Ioc_dvd_lcmInterval_mul_factorial m k
  have hprod_pos : 0 < Finset.lcmInterval m k * k.factorial :=
    Nat.mul_pos (OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.lcmInterval_pos m k) (Nat.factorial_pos k)
  have hlow : (m + 1) ^ k ≤ ∏ x ∈ Finset.Ioc m (m + k), x := by
    have hcard : (Finset.Ioc m (m + k)).card = k := by simp
    calc (m + 1) ^ k = ∏ _x ∈ Finset.Ioc m (m + k), (m + 1) := by
            rw [Finset.prod_const, hcard]
      _ ≤ ∏ x ∈ Finset.Ioc m (m + k), x := by
            apply Finset.prod_le_prod'
            intro x hx
            have := (Finset.mem_Ioc.mp hx).1
            omega
  have hchain : (m + 1) ^ k ≤ (27 * k) ^ k := by
    calc (m + 1) ^ k ≤ ∏ x ∈ Finset.Ioc m (m + k), x := hlow
      _ ≤ Finset.lcmInterval m k * k.factorial := Nat.le_of_dvd hprod_pos hprod_dvd
      _ ≤ 27 ^ k * k ^ k := Nat.mul_le_mul hlcm_le (factorial_le_pow_self k)
      _ = (27 * k) ^ k := by rw [mul_pow]
  have hm_le : m + 1 ≤ 27 * k := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hchain
  omega

end Erdos677HansonH3

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1.H3 :=
  Erdos677HansonH3.h3_proof
