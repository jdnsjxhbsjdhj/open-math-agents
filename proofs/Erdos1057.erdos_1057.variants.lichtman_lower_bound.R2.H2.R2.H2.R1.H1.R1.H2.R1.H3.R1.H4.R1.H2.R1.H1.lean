import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1

private def tau : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 0 else 1
  | k + 1, n => ∑ d ∈ n.divisors, tau k d

private lemma tau_zero_right (k : ℕ) : tau k 0 = 0 := by
  cases k with
  | zero => simp [tau]
  | succ k => simp [tau]

private lemma tau_one_eq_card_divisors (n : ℕ) : tau 1 n = n.divisors.card := by
  simp only [tau]
  by_cases hn : n = 0
  · simp [hn]
  · have : ∀ d ∈ n.divisors, (if d = 0 then 0 else 1) = 1 := by
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn))
      simp [hd0]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]

private lemma tau_mul_le (k a b : ℕ) : tau k (a * b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    simp only [tau]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb]
  | succ k ih =>
    simp only [tau]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdab, hab0⟩ := hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdab
      exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩, rfl⟩
    calc ∑ d ∈ (a * b).divisors, tau k d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), tau k d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k p.1 * tau k p.2 :=
          Finset.sum_le_sum (fun p _ => ih p.1 p.2)
      _ = (∑ x ∈ a.divisors, tau k x) * (∑ y ∈ b.divisors, tau k y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1; ext x; rw [Finset.mul_sum]

private lemma tau_conv (A B n : ℕ) :
    ∑ d ∈ n.divisors, tau A d * tau B (n / d) = tau (A + B + 1) n := by
  induction B generalizing n with
  | zero =>
    simp only [tau]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
       Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
    simp [hnd0]
  | succ B ih =>
    have hstep : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    rw [hstep]
    change ∑ d ∈ n.divisors, tau A d * (∑ e ∈ (n / d).divisors, tau B e) =
      ∑ m ∈ n.divisors, tau (A + B + 1) m
    have h1 : ∑ m ∈ n.divisors, tau (A + B + 1) m =
        ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau A d * tau B (m / d) :=
      Finset.sum_congr rfl (fun m _ => (ih m).symm)
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, tau A d * (∑ e ∈ (n / d).divisors, tau B e) =
        ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, tau A d * tau B ((n / d) / e) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.mul_sum]
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
      refine Finset.sum_bij (fun e _ => (n / d) / e) ?_ ?_ ?_ ?_
      · intro e he
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1d : e₁ ∣ n / d := (Nat.mem_divisors.mp he₁).1
        have h2d : e₂ ∣ n / d := (Nat.mem_divisors.mp he₂).1
        calc e₁ = (n / d) / ((n / d) / e₁) := (Nat.div_div_self h1d hnd0).symm
          _ = (n / d) / ((n / d) / e₂) := by rw [heq]
          _ = e₂ := Nat.div_div_self h2d hnd0
      · intro e he
        refine ⟨(n / d) / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩,
          Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0⟩
      · intro e he
        rw [Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0]
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨n / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, hn0⟩, ⟨hend, hnd0⟩⟩ := hp
      have he_dvd_n : e ∣ n := dvd_trans hend (Nat.div_dvd_of_dvd hdn)
      have hne0 : n / e ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos he_dvd_n (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) he_dvd_n⟩
      obtain ⟨k, hk⟩ := hend
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_n (Nat.pos_of_ne_zero hn0)
      have hn_eq : n = e * (d * k) := by
        calc n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
          _ = d * (e * k) := by rw [hk]
          _ = e * (d * k) := by ring
      have hne_eq : n / e = d * k := by rw [hn_eq, Nat.mul_div_cancel_left _ he_pos]
      exact ⟨⟨Nat.div_dvd_of_dvd he_dvd_n, hn0⟩, ⟨hne_eq ▸ dvd_mul_right d k, hne0⟩⟩
    · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨hdiv, hd⟩ := heq
      have hd_eq : d₁ = d₂ := eq_of_heq hd
      subst hd_eq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have he₁ : e₁ ∣ n := dvd_trans hp₁.2.1 (Nat.div_dvd_of_dvd hp₁.1.1)
      have he₂ : e₂ ∣ n := dvd_trans hp₂.2.1 (Nat.div_dvd_of_dvd hp₂.1.1)
      have he_eq : e₁ = e₂ := by
        calc e₁ = n / (n / e₁) := (Nat.div_div_self he₁ hp₁.1.2).symm
          _ = n / (n / e₂) := by rw [hdiv]
          _ = e₂ := Nat.div_div_self he₂ hp₂.1.2
      subst he_eq; rfl
    · intro ⟨m, d⟩ hmd
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
      obtain ⟨⟨hmn, hn0⟩, ⟨hdm, hm0⟩⟩ := hmd
      have hdn : d ∣ n := dvd_trans hdm hmn
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn⟩
      refine ⟨⟨d, n / m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        refine ⟨⟨hdn, hn0⟩, ⟨?_, hnd0⟩⟩
        obtain ⟨k, hk⟩ := hdm
        obtain ⟨j, hj⟩ := hmn
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hm_pos
        have hnm : n / m = j := by rw [hj, Nat.mul_div_cancel_left _ hm_pos]
        have hnd : n / d = k * j := by
          rw [hj, hk, show d * k * j = d * (k * j) by ring, Nat.mul_div_cancel_left _ hd_pos]
        rw [hnm, hnd]; exact dvd_mul_left j k
      · simp only [Sigma.mk.inj_iff]
        exact ⟨Nat.div_div_self hmn hn0, HEq.rfl⟩
    · intro ⟨d, e⟩ _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d e]

private lemma tau_mul_tau_le (a b n : ℕ) : tau a n * tau b n ≤ tau (a * (b + 1) + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [tau_zero_right, hn]
    · simp [tau, hn]
  | succ a ih =>
    change (∑ d ∈ n.divisors, tau a d) * tau b n ≤ tau ((a + 1) * (b + 1) + b) n
    rw [Finset.sum_mul]
    have hstep : (a + 1) * (b + 1) + b = (a * (b + 1) + b) + b + 1 := by ring
    rw [hstep, ← tau_conv]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    calc tau a d * tau b n
        = tau a d * tau b (d * (n / d)) := by rw [hmul]
      _ ≤ tau a d * (tau b d * tau b (n / d)) := Nat.mul_le_mul_left _ (tau_mul_le b d (n / d))
      _ = (tau a d * tau b d) * tau b (n / d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ tau (a * (b + 1) + b) d * tau b (n / d) := Nat.mul_le_mul_right _ (ih d)

private lemma sum_tau_le (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (tau k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k := by
  induction k generalizing N with
  | zero =>
    have hsum : (∑ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ)) = (N : ℝ) := by
      have : ∀ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ) = 1 := by
        intro n hn; have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1; simp [tau, hn0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc]
      simp [show N + 1 - 1 = N by omega]
    simp [hsum]
  | succ k ih =>
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.log_nonneg h1]
    have hswap : (∑ n ∈ Finset.Icc 1 N, (tau (k + 1) n : ℝ)) =
        ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ) := by
      have hnat : ∑ n ∈ Finset.Icc 1 N, tau (k + 1) n =
          ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), tau k d := by
        simp only [tau]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩ := hp
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          exact ⟨⟨hq_pos, le_trans (Nat.div_le_self n d) hnN⟩,
            ⟨hd_pos, (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [Nat.mul_div_cancel' hdn]; exact hnN)⟩⟩
        · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨hq, hd⟩ := heq; have hd_eq : d₁ = d₂ := eq_of_heq hd; subst hd_eq
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
          have hn_eq : n₁ = n₂ := by
            calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
              _ = d₁ * (n₂ / d₁) := by rw [hq]
              _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
          subst hn_eq; rfl
        · intro ⟨q, d⟩ hqd
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hqd
          obtain ⟨⟨hq1, hqN⟩, ⟨hd1, hdq⟩⟩ := hqd
          have hdqN : d * q ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hdq
          refine ⟨⟨d * q, d⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨Nat.mul_pos hd1 hq1, hdqN⟩, ⟨dvd_mul_right d q, by nlinarith⟩⟩
          · simp only [Sigma.mk.inj_iff]; exact ⟨Nat.mul_div_cancel_left q hd1, HEq.rfl⟩
        · intro _ _; rfl
      exact_mod_cast hnat
    rw [hswap]
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      by_cases hNq : 1 ≤ N / q
      · have h1 := ih (N / q) hNq
        have hNq_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hNq_leN : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N q
        have hNq_pos : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / q)
        have hlog_le : 1 + Real.log ((N / q : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
          linarith [Real.log_le_log hNq_pos hNq_leN]
        have hlog_nn' : 0 ≤ 1 + Real.log ((N / q : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hNq
          linarith [Real.log_nonneg this]
        calc (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
            ≤ ((N / q : ℕ) : ℝ) * (1 + Real.log ((N / q : ℕ) : ℝ)) ^ k := h1
          _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by gcongr
      · have hNq0 : N / q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hNq)
        rw [hNq0]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]; positivity
    calc (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
          Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => by ring)
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ((harmonic N : ℚ) : ℝ) := by
          congr 1; rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) := by
          gcongr; exact harmonic_le_one_add_log N
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

private lemma nat_div_totient_le_divisors_card {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ (n.divisors.card : ℝ) := by
  have hprod : ((Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hpm1_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' (Finset.prod_pos hpm1_pos).ne']
    linarith
  have hle2 : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ n.primeFactors.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => by positivity [hpm1_pos p hp]) (fun p hp => ?_)
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    rw [div_le_iff₀ (hpm1_pos p hp)]
    have hcast : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
      have : p ≤ 2 * (p - 1) := by omega
      exact_mod_cast this
    exact hcast
  have h2pow_le : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    have hcard_ps : (n.primeFactors.powerset).card = 2 ^ n.primeFactors.card := Finset.card_powerset _
    rw [← hcard_ps]
    refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) ?_ ?_
    · intro T hT
      have hTn : T ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      exact Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd n
        (fun p hp => (Nat.prime_of_mem_primeFactors (hTn hp)).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hTn hp)), by omega⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have h1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁)
      have h2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂)
      ext p
      constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors (h1 hp)
        have hdvd : p ∣ ∏ q ∈ T₂, q := heq ▸ Finset.dvd_prod_of_mem (fun q => q) hp
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime (fun q => q)).mp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (h2 hq))).mp hpq]
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors (h2 hp)
        have hdvd : p ∣ ∏ q ∈ T₁, q := heq.symm ▸ Finset.dvd_prod_of_mem (fun q => q) hp
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime (fun q => q)).mp hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (h1 hq))).mp hpq]
  have h2pow_r : (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by exact_mod_cast h2pow_le
  rw [hratio]
  exact le_trans hle2 h2pow_r

private theorem four_le {a b c d A B C D : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (hD : d ≤ D) :
    a * b * c * d ≤ A * B * C * D :=
  mul_le_mul
    (mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc
      (mul_nonneg (ha.trans hA) (hb.trans hB))) hD hd
    (mul_nonneg (mul_nonneg (ha.trans hA) (hb.trans hB)) (hc.trans hC))

private theorem weight_le {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) / (n.totient : ℝ) ≤ (tau 3 n : ℝ) / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := nat_div_totient_le_divisors_card hn
  have h₂ : (n.divisors.card : ℝ) * (n.divisors.card : ℝ) ≤ (tau 3 n : ℝ) := by
    exact_mod_cast (by simpa only [tau_one_eq_card_divisors] using tau_mul_tau_le 1 1 n)
  calc
    _ = ((n.divisors.card : ℝ) * ((n : ℝ) / (n.totient : ℝ))) / (n : ℝ) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂) hn'.le

private theorem band_moment {x Y : ℝ} (hY : 1 ≤ Y) (hYx : Y ≤ x) :
    ∑ n ∈ Ioc ⌊Y⌋₊ ⌊(9 / 8 : ℝ) * Y⌋₊, (tau 3 n : ℝ) / (n : ℝ) ≤
      (9 / 8 : ℝ) * (1 + log (2 * x)) ^ (3 : ℕ) := by
  let F := ⌊(9 / 8 : ℝ) * Y⌋₊
  have hF : 1 ≤ F := Nat.le_floor (by norm_num; linarith)
  have hFY : (F : ℝ) ≤ 9 / 8 * Y := Nat.floor_le (by positivity)
  have hFx : (F : ℝ) ≤ 2 * x := by linarith
  have hFpos : (0 : ℝ) < F := by exact_mod_cast hF
  have hFreal : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have hlogF := log_nonneg hFreal
  have hlogcomp := log_le_log hFpos hFx
  calc
    _ ≤ ∑ n ∈ Ioc ⌊Y⌋₊ F, (tau 3 n : ℝ) / Y := by
      refine sum_le_sum fun n hn => ?_
      exact div_le_div_of_nonneg_left (by positivity) (by linarith)
        ((Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hn).1).le
    _ ≤ ∑ n ∈ Icc 1 F, (tau 3 n : ℝ) / Y := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro n hn
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, hu⟩
    _ = (∑ n ∈ Icc 1 F, (tau 3 n : ℝ)) / Y := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ((F : ℝ) * (1 + log (F : ℝ)) ^ (3 : ℕ)) / Y :=
      div_le_div_of_nonneg_right (sum_tau_le 3 F hF) (by linarith)
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < Y)]
      calc
        _ ≤ (9 / 8 * Y) * (1 + log (2 * x)) ^ (3 : ℕ) :=
          mul_le_mul hFY (pow_le_pow_left₀ (by linarith) (by linarith) 3)
            (by positivity) (by positivity)
        _ = _ := by ring

private lemma sum_prod_mul_four (A B C D : Finset ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ A ×ˢ (B ×ˢ (C ×ˢ D)), f u.1 * f u.2.1 * f u.2.2.1 * f u.2.2.2 =
      (∑ a ∈ A, f a) * (∑ b ∈ B, f b) * (∑ c ∈ C, f c) * (∑ d ∈ D, f d) := by
  rw [Finset.sum_product]
  have h1 : ∀ a : ℕ, ∑ x ∈ B ×ˢ (C ×ˢ D), f a * f x.1 * f x.2.1 * f x.2.2 =
      f a * ((∑ b ∈ B, f b) * (∑ c ∈ C, f c) * (∑ d ∈ D, f d)) := by
    intro a
    rw [Finset.sum_product]
    have h2 : ∀ b : ℕ, ∑ y ∈ C ×ˢ D, f a * f b * f y.1 * f y.2 =
        f a * f b * ((∑ c ∈ C, f c) * (∑ d ∈ D, f d)) := by
      intro b
      rw [Finset.sum_product]
      have h3 : ∀ c : ℕ, ∑ d ∈ D, f a * f b * f c * f d =
          (f a * f b * f c) * (∑ d ∈ D, f d) := fun c => (Finset.mul_sum D _ _).symm
      rw [Finset.sum_congr rfl (fun c _ => h3 c), ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl (fun b _ => h2 b)]
    have h4 : ∑ b ∈ B, f a * f b * ((∑ c ∈ C, f c) * (∑ d ∈ D, f d)) =
        (f a * ((∑ c ∈ C, f c) * (∑ d ∈ D, f d))) * ∑ b ∈ B, f b := by
      rw [Finset.mul_sum B]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    rw [h4]; ring
  rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.sum_mul]
  ring

private theorem box_moment {x R S T U : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hT : 1 ≤ T) (hU : 1 ≤ U)
    (hprod : R * S * T * U ≤ x) :
    let J (Y : ℝ) := Ioc ⌊Y⌋₊ ⌊(9 / 8 : ℝ) * Y⌋₊
    (∑ u ∈ J R ×ˢ (J S ×ˢ (J T ×ˢ J U)),
      let q := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
      (q.divisors.card : ℝ) / (q.totient : ℝ)) ≤
      ((9 / 8 : ℝ) * (1 + log (2 * x)) ^ (3 : ℕ)) ^ (4 : ℕ) := by
  intro J
  let f (n : ℕ) : ℝ := (tau 3 n : ℝ) / (n : ℝ)
  have h_one : (0 : ℝ) ≤ 1 := by norm_num
  have hRx : R ≤ x := by
    refine le_trans ?_ hprod
    simpa using four_le (by linarith : 0 ≤ R) h_one h_one h_one le_rfl hS hT hU
  have hSx : S ≤ x := by
    refine le_trans ?_ hprod
    simpa using four_le h_one (by linarith : 0 ≤ S) h_one h_one hR le_rfl hT hU
  have hTx : T ≤ x := by
    refine le_trans ?_ hprod
    simpa using four_le h_one h_one (by linarith : 0 ≤ T) h_one hR hS le_rfl hU
  have hUx : U ≤ x := by
    refine le_trans ?_ hprod
    simpa using four_le h_one h_one h_one (by linarith : 0 ≤ U) hR hS hT le_rfl
  have hterm : ∀ u ∈ J R ×ˢ (J S ×ˢ (J T ×ˢ J U)),
      let q := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
      (q.divisors.card : ℝ) / (q.totient : ℝ) ≤ f u.1 * f u.2.1 * f u.2.2.1 * f u.2.2.2 := by
    intro ⟨r, s, t, m⟩ hu
    dsimp only
    simp only [mem_product, J, mem_Ioc] at hu
    obtain ⟨hr, hs, ht, hm⟩ := hu
    have hr1 : 0 < r := by omega
    have hs1 : 0 < s := by omega
    have ht1 : 0 < t := by omega
    have hm1 : 0 < m := by omega
    have hq : 0 < r * s * t * m := by positivity
    have hτ : tau 3 (r * s * t * m) ≤ tau 3 r * tau 3 s * tau 3 t * tau 3 m :=
      (tau_mul_le 3 (r * s * t) m).trans (Nat.mul_le_mul_right _
        ((tau_mul_le 3 (r * s) t).trans (Nat.mul_le_mul_right _ (tau_mul_le 3 r s))))
    refine (weight_le hq).trans ?_
    change (tau 3 (r * s * t * m) : ℝ) / (↑(r * s * t * m) : ℝ) ≤ f r * f s * f t * f m
    dsimp [f]
    rw [show (tau 3 r : ℝ) / r * ((tau 3 s : ℝ) / s) * ((tau 3 t : ℝ) / t) * ((tau 3 m : ℝ) / m) =
      ((tau 3 r : ℝ) * (tau 3 s : ℝ) * (tau 3 t : ℝ) * (tau 3 m : ℝ)) / (↑(r * s * t * m) : ℝ) by
        push_cast; ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hτ) (by positivity)
  calc
    _ ≤ ∑ u ∈ J R ×ˢ (J S ×ˢ (J T ×ˢ J U)), f u.1 * f u.2.1 * f u.2.2.1 * f u.2.2.2 :=
      sum_le_sum hterm
    _ = (∑ n ∈ J R, f n) * (∑ n ∈ J S, f n) * (∑ n ∈ J T, f n) * (∑ n ∈ J U, f n) :=
      sum_prod_mul_four (J R) (J S) (J T) (J U) f
    _ ≤ _ := by
      rw [pow_succ, pow_succ _ 2, pow_succ _ 1, pow_one]
      exact four_le (sum_nonneg fun _ _ => by dsimp [f]; positivity) (sum_nonneg fun _ _ => by dsimp [f]; positivity)
        (sum_nonneg fun _ _ => by dsimp [f]; positivity) (sum_nonneg fun _ _ => by dsimp [f]; positivity)
        (band_moment hR hRx) (band_moment hS hSx) (band_moment hT hTx) (band_moment hU hUx)

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1

open OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  have hl : ∀ᶠ x : ℝ in atTop, 16 ≤ log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop 16
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with x hxlog hx
  intro R S T U hR hS hT hU hprod
  refine (box_moment hR hS hT hU hprod).trans ?_
  have hlogx : 0 ≤ log x := by linarith
  have hlog2x : 1 + log (2 * x) ≤ 2 * log x := by
    rw [Real.log_mul (by norm_num) (by linarith : x ≠ 0)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow : (1 + log (2 * x)) ^ (3 : ℕ) ≤ (2 * log x) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by linarith [log_nonneg (show 1 ≤ 2 * x by linarith)]) hlog2x 3
  calc
    _ ≤ ((9 / 8 : ℝ) * (2 * log x) ^ (3 : ℕ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity [log_nonneg (show 1 ≤ 2 * x by linarith)])
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) _
    _ = 9 ^ (4 : ℕ) * log x ^ (12 : ℕ) := by ring
    _ ≤ log x ^ (16 : ℕ) := by
      rw [show (16 : ℕ) = 4 + 12 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 4) (by positivity)
