import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H2`:
the elementary prime-power error bound on `box5`.

We bound the count of proper prime powers up to `N = floor(2 * x)` by `2 * sqrt(N) * log(N)`,
bound the fiber multiplicity of `r * s * t * m * n = k` by `tau_5(k)`, apply Cauchy-Schwarz
together with `sum_{k <= N} tau_5(k)^2 <= N * (1 + log N)^24`, and obtain an error bound of
`2^15 * x^(3/4) * (log x)^14 <= eta * x` for all sufficiently large `x`.
-/

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2

private lemma tau_zero_right (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d) (k : ℕ) :
    tau k 0 = 0 := by
  cases k with
  | zero => simp [h0]
  | succ k => simp [hs]

private lemma tau_mul_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k a b : ℕ) : tau k (a * b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    rw [h0, h0, h0]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb]
  | succ k ih =>
    rw [hs, hs, hs]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdab, hab0⟩ := hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdab
      refine Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Nat.mem_divisors.mpr ⟨hd₁, ha0⟩
      · exact Nat.mem_divisors.mpr ⟨hd₂, hb0⟩
    calc ∑ d ∈ (a * b).divisors, tau k d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), tau k d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k p.1 * tau k p.2 :=
          Finset.sum_le_sum (fun p _ => ih p.1 p.2)
      _ = (∑ x ∈ a.divisors, tau k x) * (∑ y ∈ b.divisors, tau k y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1
          ext x
          rw [Finset.mul_sum]

private lemma tau_conv (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (A B n : ℕ) :
    ∑ d ∈ n.divisors, tau A d * tau B (n / d) = tau (A + B + 1) n := by
  induction B generalizing n with
  | zero =>
    simp only [Nat.add_zero, hs]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
       Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
    simp [h0, hnd0]
  | succ B ih =>
    have hstep : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    rw [hstep, hs]
    have h1 : ∑ m ∈ n.divisors, tau (A + B + 1) m =
        ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau A d * tau B (m / d) := by
      refine Finset.sum_congr rfl (fun m _ => (ih m).symm)
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, tau A d * tau (B + 1) (n / d) =
        ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, tau A d * tau B ((n / d) / e) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [hs, Finset.mul_sum]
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
        have hed : e ∣ n / d := (Nat.mem_divisors.mp he).1
        refine ⟨(n / d) / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hed, hnd0⟩, ?_⟩
        exact Nat.div_div_self hed hnd0
      · intro e he
        have hed : e ∣ n / d := (Nat.mem_divisors.mp he).1
        rw [Nat.div_div_self hed hnd0]
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨n / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, hn0⟩, ⟨hend, hnd0⟩⟩ := hp
      have hde_dvd : d * e ∣ n := by
        obtain ⟨k, hk⟩ := hend
        refine ⟨k, ?_⟩
        have hmul := Nat.mul_div_cancel' hdn
        calc n = d * (n / d) := hmul.symm
          _ = d * (e * k) := by rw [hk]
          _ = d * e * k := (Nat.mul_assoc d e k).symm
      have he_dvd : e ∣ n := dvd_trans (dvd_mul_left e d) hde_dvd
      have hne0 : n / e ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) he_dvd⟩
      have hd_ne : d ∣ n / e := by
        obtain ⟨k, hk⟩ := hde_dvd
        refine ⟨k, ?_⟩
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (Nat.pos_of_ne_zero hn0)
        rw [hk, show d * e * k = e * (d * k) by ring, Nat.mul_div_cancel_left _ he_pos]
      exact ⟨⟨Nat.div_dvd_of_dvd he_dvd, hn0⟩, ⟨hd_ne, hne0⟩⟩
    · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨hm, hd⟩ := heq
      have h1 : d₁ = d₂ := eq_of_heq hd
      subst h1
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hn0 : n ≠ 0 := hp₁.1.2
      have he₁ : e₁ ∣ n := dvd_trans hp₁.2.1 (Nat.div_dvd_of_dvd hp₁.1.1)
      have he₂ : e₂ ∣ n := dvd_trans hp₂.2.1 (Nat.div_dvd_of_dvd hp₂.1.1)
      have h2 : e₁ = e₂ := by
        calc e₁ = n / (n / e₁) := (Nat.div_div_self he₁ hn0).symm
          _ = n / (n / e₂) := by rw [hm]
          _ = e₂ := Nat.div_div_self he₂ hn0
      subst h2
      rfl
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
        rw [hnm, hnd]
        exact dvd_mul_left j k
      · simp only [Sigma.mk.inj_iff]
        exact ⟨Nat.div_div_self hmn hn0, HEq.rfl⟩
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d e]

private lemma tau_mul_tau_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (a b n : ℕ) :
    tau a n * tau b n ≤ tau (a * (b + 1) + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [tau_zero_right tau h0 hs, hn]
    · simp [h0, hn]
  | succ a ih =>
    rw [hs, Finset.sum_mul]
    have hstep : (a + 1) * (b + 1) + b = (a * (b + 1) + b) + b + 1 := by ring
    rw [hstep, ← tau_conv tau h0 hs]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    calc tau a d * tau b n
        = tau a d * tau b (d * (n / d)) := by rw [hmul]
      _ ≤ tau a d * (tau b d * tau b (n / d)) :=
          Nat.mul_le_mul_left _ (tau_mul_le tau h0 hs b d (n / d))
      _ = (tau a d * tau b d) * tau b (n / d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ tau (a * (b + 1) + b) d * tau b (n / d) :=
          Nat.mul_le_mul_right _ (ih d)

private lemma sum_tau_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (tau k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k := by
  induction k generalizing N with
  | zero =>
    have hsum : (∑ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ)) = (N : ℝ) := by
      have : ∀ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ) = 1 := by
        intro n hn
        have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
        simp [h0, hn0]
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
        simp only [hs]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩ := hp
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          have hqN : n / d ≤ N := le_trans (Nat.div_le_self n d) hnN
          have hdq : d ≤ N / (n / d) := by
            rw [Nat.le_div_iff_mul_le hq_pos, Nat.mul_div_cancel' hdn]
            exact hnN
          exact ⟨⟨hq_pos, hqN⟩, ⟨hd_pos, hdq⟩⟩
        · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨hq, hd⟩ := heq
          have hd_eq : d₁ = d₂ := eq_of_heq hd
          subst hd_eq
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
          have hn_eq : n₁ = n₂ := by
            calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
              _ = d₁ * (n₂ / d₁) := by rw [hq]
              _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
          subst hn_eq
          rfl
        · intro ⟨q, d⟩ hqd
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hqd
          obtain ⟨⟨hq1, hqN⟩, ⟨hd1, hdq⟩⟩ := hqd
          have hdqN : d * q ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hdq
          have hdq1 : 1 ≤ d * q := Nat.mul_pos hd1 hq1
          refine ⟨⟨d * q, d⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨hdq1, hdqN⟩, ⟨dvd_mul_right d q, by omega⟩⟩
          · simp only [Sigma.mk.inj_iff]
            exact ⟨Nat.mul_div_cancel_left q hd1, HEq.rfl⟩
        · intro _ _
          rfl
      exact_mod_cast hnat
    rw [hswap]
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      by_cases hNq : 1 ≤ N / q
      · have h1 := ih (N / q) hNq
        have hNq_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hNq_leN : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_le_self N q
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
        rw [hNq0]
        simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
        positivity
    calc (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
          Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          ring
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ((harmonic N : ℚ) : ℝ) := by
          congr 1
          rw [harmonic_eq_sum_Icc]
          push_cast
          rfl
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) := by
          gcongr
          exact harmonic_le_one_add_log N
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

private lemma card_filter_mul_le {α : Type*} [DecidableEq α]
    (tau : ℕ → ℕ → ℕ)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (S : Finset α) (f : α → ℕ) (B : Finset ℕ) (j : ℕ)
    (hS : ∀ d, (S.filter (fun a => f a = d)).card ≤ tau j d) (k : ℕ) (hk : k ≠ 0) :
    ((S ×ˢ B).filter (fun p => f p.1 * p.2 = k)).card ≤ tau (j + 1) k := by
  have hcard : ((S ×ˢ B).filter (fun p => f p.1 * p.2 = k)).card ≤
      (S.filter (fun a => f a ∣ k)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, ⟨b, hp.2.symm⟩⟩
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hfst
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      dsimp only at hfst
      subst hfst
      have hfa0 : f a₁ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hp₁
        exact hk hp₁.2.symm
      have hb : b₁ = b₂ :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfa0) (hp₁.2.trans hp₂.2.symm)
      subst hb
      rfl
  calc ((S ×ˢ B).filter (fun p => f p.1 * p.2 = k)).card
      ≤ (S.filter (fun a => f a ∣ k)).card := hcard
    _ = ∑ d ∈ k.divisors, (S.filter (fun a => f a = d)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
          constructor
          · intro ⟨ha, hdvd⟩
            exact ⟨f a, ⟨hdvd, hk⟩, ha, rfl⟩
          · intro ⟨d, ⟨hdvd, _⟩, ha, hfa⟩
            exact ⟨ha, hfa ▸ hdvd⟩
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          simp only [Finset.mem_filter] at ha₁ ha₂
          exact hne (ha₁.2.symm.trans ha₂.2)
    _ ≤ ∑ d ∈ k.divisors, tau j d := Finset.sum_le_sum (fun d _ => hS d)
    _ = tau (j + 1) k := (hs j k).symm

private lemma card_box5_fiber_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s) (hIm : ∀ m ∈ Im, 0 < m)
    (k : ℕ) (hk : k ≠ 0) :
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter
      (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 = k)).card) ≤ tau 4 k := by
  have hb0 : ∀ d, (Ir.filter (fun r => r = d)).card ≤ tau 0 d := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : Ir.filter (fun r => r = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr
        have := hIr r hr
        omega
      simp [hemp, h0]
    · rw [h0]
      simp only [hd0, ↓reduceIte]
      have hsub : Ir.filter (fun r => r = d) ⊆ {d} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_singleton] at hr ⊢
        exact hr.2
      exact (Finset.card_le_card hsub).trans (by simp)
  have hb1 : ∀ d, ((Ir ×ˢ Is).filter (fun u => u.1 * u.2 = d)).card ≤ tau 1 d := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : (Ir ×ˢ Is).filter (fun u => u.1 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨r, s⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1)) (Nat.ne_of_gt (hIs s hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs Ir id Is 0 hb0 d hd0
  have hb2 : ∀ d, (((Ir ×ˢ Is) ×ˢ Is).filter (fun u => u.1.1 * u.1.2 * u.2 = d)).card ≤ tau 2 d := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : ((Ir ×ˢ Is) ×ˢ Is).filter (fun u => u.1.1 * u.1.2 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨⟨r, s⟩, t⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero
          (Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1.1)) (Nat.ne_of_gt (hIs s hu.1.2)))
          (Nat.ne_of_gt (hIs t hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs (Ir ×ˢ Is) (fun u => u.1 * u.2) Is 1 hb1 d hd0
  have hb3 : ∀ d, ((((Ir ×ˢ Is) ×ˢ Is) ×ˢ Im).filter
      (fun u => u.1.1.1 * u.1.1.2 * u.1.2 * u.2 = d)).card ≤ tau 3 d := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have hemp : (((Ir ×ˢ Is) ×ˢ Is) ×ˢ Im).filter
          (fun u => u.1.1.1 * u.1.1.2 * u.1.2 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨⟨⟨r, s⟩, t⟩, m⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero
          (Nat.mul_ne_zero
            (Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1.1.1)) (Nat.ne_of_gt (hIs s hu.1.1.2)))
            (Nat.ne_of_gt (hIs t hu.1.2)))
          (Nat.ne_of_gt (hIm m hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs ((Ir ×ˢ Is) ×ˢ Is)
        (fun u => u.1.1 * u.1.2 * u.2) Im 2 hb2 d hd0
  have hb4 := card_filter_mul_le tau hs (((Ir ×ˢ Is) ×ˢ Is) ×ˢ Im)
    (fun u => u.1.1.1 * u.1.1.2 * u.1.2 * u.2) Im 3 hb3 k hk
  refine le_trans ?_ hb4
  refine Finset.card_le_card_of_injOn
    (fun u => ((((u.1, u.2.1), u.2.2.1), u.2.2.2.1), u.2.2.2.2)) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu ⊢
    exact ⟨⟨⟨⟨⟨hu.1.1, hu.1.2.1⟩, hu.1.2.2.1⟩, hu.1.2.2.2.1⟩, hu.1.2.2.2.2⟩, hu.2⟩
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    rcases u₁ with ⟨r₁, s₁, t₁, m₁, n₁⟩
    rcases u₂ with ⟨r₂, s₂, t₂, m₂, n₂⟩
    simp only at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl

private lemma proper_prime_pow_card_le (N : ℕ) (hN : 4 ≤ N) :
    (((Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) ⊆
      (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.log 2 N)).image (fun pa => pa.1 ^ pa.2) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmN⟩, hpp, hnp⟩ := hm
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, a, hp, ha_pos, hpa⟩ := hpp
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      subst ha1
      rw [pow_one] at hpa
      subst hpa
      exact hnp hp
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
        _ = m := hpa
        _ ≤ N := hmN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    have h2a : 2 ^ a ≤ N := by
      calc 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp.two_le a
        _ = m := hpa
        _ ≤ N := hmN
    have ha_le : a ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2a
    refine Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr ⟨?_, ?_⟩, hpa⟩
    · exact Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, ha_le⟩
  have hcard_nat : ((Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      Nat.sqrt N * Nat.log 2 N := by
    calc ((Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card
        ≤ ((Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.log 2 N)).image
            (fun pa => pa.1 ^ pa.2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.log 2 N)).card := Finset.card_image_le
      _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 1 (Nat.log 2 N)).card :=
          Finset.card_product _ _
      _ = Nat.sqrt N * Nat.log 2 N := by simp [Nat.card_Icc]
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hsqR : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
    nlinarith
  have hlog2_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpowR : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hln2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    nlinarith
  have hcardR : (((Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card : ℝ) ≤
      (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_nat
  have h1 : (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) ≤
      Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by
    have : 0 ≤ (Nat.sqrt N : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    gcongr
  linarith

private lemma log_pow_fourteen_le (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 14 ≤ (60 : ℝ) ^ 14 * x ^ (14 / 60 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log (x ^ (1 / 60 : ℝ)) ≤ x ^ (1 / 60 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hx0] at h1
  have h2 : Real.log x ≤ 60 * x ^ (1 / 60 : ℝ) := by linarith
  calc Real.log x ^ 14
      ≤ (60 * x ^ (1 / 60 : ℝ)) ^ 14 := pow_le_pow_left₀ hlog_nn h2 14
    _ = (60 : ℝ) ^ 14 * (x ^ (1 / 60 : ℝ)) ^ (14 : ℕ) := by ring
    _ = (60 : ℝ) ^ 14 * x ^ (14 / 60 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx0)]
        congr 1
        norm_num

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1.H2 := by
  intro θ hθ1 hθ2 η hη
  let tau : ℕ → ℕ → ℕ :=
    Nat.rec (fun n => if n = 0 then 0 else 1) (fun _ prev n => ∑ d ∈ n.divisors, prev d)
  have htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1 := fun _ => rfl
  have htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := fun _ _ => rfl
  set αr : ℝ := 1 / 32 - (17 / 32 - θ) / 2
  set αs : ℝ := 1 / 64 - 3 * (17 / 32 - θ) / 4
  set αm : ℝ := 1 - θ
  have hαr_pos : 0 < αr := by dsimp [αr]; linarith
  have hαs_pos : 0 < αs := by dsimp [αs]; linarith
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith
  have hlog2x : ∀ᶠ x : ℝ in atTop, 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
    have hlogx : 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 2) hx
      rwa [Real.log_exp] at this
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    linarith
  set C0 : ℝ := (2 : ℝ) ^ 15 * (60 : ℝ) ^ 14 / η
  filter_upwards [hlog2x,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 60)).eventually_ge_atTop C0,
    eventually_ge_atTop (max (64 : ℝ) (Real.exp 2))] with x hlog2 hxpow hxbig
  have hx64 : 64 ≤ x := le_trans (le_max_left _ _) hxbig
  have hxe2 : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hxbig
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe2
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := by linarith
  have hpow_1 : x ^ αr * x ^ αs * x ^ αs * x ^ αm * x ^ αm = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have : αr + αs + αs + αm + αm = 1 := by dsimp [αr, αs, αm]; ring
    rw [this, Real.rpow_one]
  set Ir := Finset.Ioc ⌊x ^ αr⌋₊ ⌊(9 / 8 : ℝ) * x ^ αr⌋₊
  set Is := Finset.Ioc ⌊x ^ αs⌋₊ ⌊(9 / 8 : ℝ) * x ^ αs⌋₊
  set Im := Finset.Ioc ⌊x ^ αm⌋₊ ⌊(9 / 8 : ℝ) * x ^ αm⌋₊
  set box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
  let fprod : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1
  set N : ℕ := ⌊2 * x⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set PP := (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have hfprod_le : ∀ u ∈ box5, fprod u ≤ N := by
    intro u hubox
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hubox).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).1
    have hu3 : u.2.2.1 ∈ Is :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).1
    have hu4 : u.2.2.2.1 ∈ Im :=
      (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).1
    have hu5 : u.2.2.2.2 ∈ Im :=
      (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).2
    have h1l : (u.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αr :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu1).2
    have h2l : (u.2.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu2).2
    have h3l : (u.2.2.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu3).2
    have h4l : (u.2.2.2.1 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu4).2
    have h5l : (u.2.2.2.2 : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hu5).2
    apply (Nat.le_floor_iff (by positivity)).mpr
    dsimp [fprod]
    push_cast
    have hprod_le : (u.1 : ℝ) * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 ≤ (9 / 8 : ℝ) ^ 5 * x := by
      have p1 : 0 ≤ (u.1 : ℝ) := Nat.cast_nonneg _
      have p2 : 0 ≤ (u.2.1 : ℝ) := Nat.cast_nonneg _
      have p3 : 0 ≤ (u.2.2.1 : ℝ) := Nat.cast_nonneg _
      have p4 : 0 ≤ (u.2.2.2.1 : ℝ) := Nat.cast_nonneg _
      have p5 : 0 ≤ (u.2.2.2.2 : ℝ) := Nat.cast_nonneg _
      calc (u.1 : ℝ) * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2
          ≤ ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) *
              ((9 / 8 : ℝ) * x ^ αm) * ((9 / 8 : ℝ) * x ^ αm) := by gcongr
        _ = (9 / 8 : ℝ) ^ 5 * (x ^ αr * x ^ αs * x ^ αs * x ^ αm * x ^ αm) := by ring
        _ = (9 / 8 : ℝ) ^ 5 * x := by rw [hpow_1]
    have h985 : (9 / 8 : ℝ) ^ 5 < 1.81 := by norm_num
    nlinarith
  have hsum_pp_eq : ∑ u ∈ box5.filter (fun u => ¬ (fprod u).Prime),
        ArithmeticFunction.vonMangoldt (fprod u) =
      ∑ u ∈ box5.filter (fun u => fprod u ∈ PP), ArithmeticFunction.vonMangoldt (fprod u) := by
    have hsub : box5.filter (fun u => fprod u ∈ PP) ⊆ box5.filter (fun u => ¬ (fprod u).Prime) := by
      intro u hu
      simp only [Finset.mem_filter, PP] at hu ⊢
      exact ⟨hu.1, hu.2.2.2⟩
    symm
    refine Finset.sum_subset hsub (fun u hu hnot => ?_)
    simp only [Finset.mem_filter] at hu hnot
    have hnotpp : ¬ IsPrimePow (fprod u) := by
      intro hpp
      apply hnot
      refine ⟨hu.1, ?_⟩
      simp only [PP, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by dsimp [fprod]; omega, hfprod_le u hu.1⟩, hpp, hu.2⟩
    rw [ArithmeticFunction.vonMangoldt_apply]
    simp [hnotpp]
  have hsum_le_card : ∑ u ∈ box5.filter (fun u => fprod u ∈ PP),
        ArithmeticFunction.vonMangoldt (fprod u) ≤
      ((box5.filter (fun u => fprod u ∈ PP)).card : ℝ) * Real.log (2 * x) := by
    calc ∑ u ∈ box5.filter (fun u => fprod u ∈ PP), ArithmeticFunction.vonMangoldt (fprod u)
        ≤ ∑ _u ∈ box5.filter (fun u => fprod u ∈ PP), Real.log (2 * x) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have hubox : u ∈ box5 := (Finset.mem_filter.mp hu).1
          rw [ArithmeticFunction.vonMangoldt_apply]
          split_ifs with hpp
          · have hmin_pos : (0 : ℝ) < (Nat.minFac (fprod u) : ℝ) := by
              exact_mod_cast Nat.minFac_pos (fprod u)
            have hmin_le : (Nat.minFac (fprod u) : ℝ) ≤ 2 * x := by
              have h1 : Nat.minFac (fprod u) ≤ fprod u :=
                Nat.minFac_le (by dsimp [fprod]; omega)
              have h2 : fprod u ≤ N := hfprod_le u hubox
              have h3 : (Nat.minFac (fprod u) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans h1 h2
              linarith
            exact Real.log_le_log hmin_pos hmin_le
          · exact Real.log_nonneg (by linarith)
      _ = ((box5.filter (fun u => fprod u ∈ PP)).card : ℝ) * Real.log (2 * x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let F : ℕ → ℝ := fun m => ((box5.filter (fun u => fprod u = m)).card : ℝ)
  have hcard_eq_sum : ((box5.filter (fun u => fprod u ∈ PP)).card : ℝ) = ∑ m ∈ PP, F m := by
    have hnat : (box5.filter (fun u => fprod u ∈ PP)).card =
        ∑ m ∈ PP, (box5.filter (fun u => fprod u = m)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · intro ⟨hu, hm⟩; exact ⟨fprod u, hm, hu, rfl⟩
        · rintro ⟨m, hm, hu, rfl⟩; exact ⟨hu, hm⟩
      · intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    dsimp [F]
    exact_mod_cast hnat
  have hcs : (∑ m ∈ PP, F m) ^ 2 ≤ (PP.card : ℝ) * ∑ m ∈ PP, F m ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr => by
    have h : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity)
      ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hr).1)
    exact_mod_cast h
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs => by
    have h : (0 : ℝ) < (s : ℝ) := lt_trans (by positivity)
      ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hs).1)
    exact_mod_cast h
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm => by
    have h : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity)
      ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1)
    exact_mod_cast h
  have hsum_Fsq_le : ∑ m ∈ PP, F m ^ 2 ≤ (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by
    have hterm : ∀ m ∈ PP, F m ^ 2 ≤ (Nat.cast (tau 24 (m - 1)) : ℝ) := by
      intro m hm
      have hm_pp : IsPrimePow m := (Finset.mem_filter.mp hm).2.1
      have hm_gt1 : 1 < m := hm_pp.one_lt
      have hm1_ne : m - 1 ≠ 0 := by omega
      have hfib_eq : box5.filter (fun u => fprod u = m) =
          box5.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 = m - 1) := by
        ext u
        simp only [Finset.mem_filter, fprod]
        constructor <;> intro ⟨hu, heq⟩ <;> exact ⟨hu, by omega⟩
      have hle4 : (box5.filter (fun u => fprod u = m)).card ≤ tau 4 (m - 1) := by
        rw [hfib_eq]
        exact OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2.card_box5_fiber_le
          tau htau0 htaus Ir Is Im hIr_pos hIs_pos hIm_pos (m - 1) hm1_ne
      have hsq : (box5.filter (fun u => fprod u = m)).card ^ 2 ≤ tau 24 (m - 1) := by
        calc (box5.filter (fun u => fprod u = m)).card ^ 2
            ≤ tau 4 (m - 1) ^ 2 := Nat.pow_le_pow_left hle4 2
          _ = tau 4 (m - 1) * tau 4 (m - 1) := sq _
          _ ≤ tau (4 * (4 + 1) + 4) (m - 1) :=
              OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2.tau_mul_tau_le
                tau htau0 htaus 4 4 (m - 1)
          _ = tau 24 (m - 1) := rfl
      dsimp [F]
      exact_mod_cast hsq
    have hlogN : 1 + Real.log (N : ℝ) ≤ 2 * Real.log x := by
      have := Real.log_le_log hN_pos hN_le
      linarith
    have hlogN_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith [Real.log_nonneg this]
    calc ∑ m ∈ PP, F m ^ 2
        ≤ ∑ m ∈ PP, (Nat.cast (tau 24 (m - 1)) : ℝ) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ PP.image (fun m => m - 1), (Nat.cast (tau 24 k) : ℝ) := by
          symm
          rw [Finset.sum_image]
          intro m₁ hm₁ m₂ hm₂ heq
          have h1' : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
          have h2' : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
          dsimp only at heq
          omega
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (Nat.cast (tau 24 k) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro k hk
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          have hm_pp : IsPrimePow m := (Finset.mem_filter.mp hm).2.1
          have hm_gt1 : 1 < m := hm_pp.one_lt
          have hm_leN : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          rw [Finset.mem_Icc]
          omega
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 24 :=
          OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2.sum_tau_le
            tau htau0 htaus 24 N hN1
      _ ≤ (2 * x) * (2 * Real.log x) ^ 24 := by gcongr
      _ = (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by ring
  have hPP_le : (PP.card : ℝ) ≤ 8 * Real.sqrt x * Real.log x := by
    have h1 := OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2.proper_prime_pow_card_le N hN4
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hN_le
        _ = Real.sqrt 2 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
        _ ≤ 2 * Real.sqrt x := by
            have h2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_iff]
              constructor <;> norm_num
            exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log x := by
      have := Real.log_le_log hN_pos hN_le
      linarith
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    calc (PP.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := h1
      _ ≤ 2 * (2 * Real.sqrt x) * (2 * Real.log x) := by gcongr
      _ = 8 * Real.sqrt x * Real.log x := by ring
  have hsum_F_le : ∑ m ∈ PP, F m ≤ (2 : ℝ) ^ 14 * x ^ (3 / 4 : ℝ) * Real.log x ^ 13 := by
    have hsq_le : (∑ m ∈ PP, F m) ^ 2 ≤ ((2 : ℝ) ^ 14 * x ^ (3 / 4 : ℝ) * Real.log x ^ 13) ^ 2 := by
      have hprod_le : (PP.card : ℝ) * ∑ m ∈ PP, F m ^ 2 ≤
          (8 * Real.sqrt x * Real.log x) * ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) := by
        have hFsq_nn : 0 ≤ ∑ m ∈ PP, F m ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        exact mul_le_mul hPP_le hsum_Fsq_le hFsq_nn (by positivity)
      have hlog_step : Real.log x ^ 25 ≤ Real.log x ^ 26 := by
        have h1 : (1 : ℝ) ≤ Real.log x := by linarith
        calc Real.log x ^ 25 = Real.log x ^ 25 * 1 := by ring
          _ ≤ Real.log x ^ 25 * Real.log x := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Real.log x ^ 26 := by ring
      have hx_pow : Real.sqrt x * x = (x ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (ne_of_gt hx0), sq, ← Real.rpow_add hx0]
        congr 1
        norm_num
      calc (∑ m ∈ PP, F m) ^ 2
          ≤ (PP.card : ℝ) * ∑ m ∈ PP, F m ^ 2 := hcs
        _ ≤ (8 * Real.sqrt x * Real.log x) * ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) := hprod_le
        _ = (2 : ℝ) ^ 28 * (Real.sqrt x * x) * Real.log x ^ 25 := by ring
        _ ≤ (2 : ℝ) ^ 28 * (Real.sqrt x * x) * Real.log x ^ 26 :=
            mul_le_mul_of_nonneg_left hlog_step (by positivity)
        _ = ((2 : ℝ) ^ 14 * x ^ (3 / 4 : ℝ) * Real.log x ^ 13) ^ 2 := by
            rw [hx_pow]; ring
    have hFnn : 0 ≤ ∑ m ∈ PP, F m := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    nlinarith [hFnn, show (0 : ℝ) ≤ (2 : ℝ) ^ 14 * x ^ (3 / 4 : ℝ) * Real.log x ^ 13 by positivity]
  have hlog2_le : Real.log (2 * x) ≤ 2 * Real.log x := by linarith
  have hbound1 : ∑ u ∈ box5.filter (fun u => ¬ (fprod u).Prime),
        ArithmeticFunction.vonMangoldt (fprod u) ≤
      (2 : ℝ) ^ 15 * x ^ (3 / 4 : ℝ) * Real.log x ^ 14 := by
    rw [hsum_pp_eq]
    calc ∑ u ∈ box5.filter (fun u => fprod u ∈ PP), ArithmeticFunction.vonMangoldt (fprod u)
        ≤ ((box5.filter (fun u => fprod u ∈ PP)).card : ℝ) * Real.log (2 * x) := hsum_le_card
      _ = (∑ m ∈ PP, F m) * Real.log (2 * x) := by rw [hcard_eq_sum]
      _ ≤ ((2 : ℝ) ^ 14 * x ^ (3 / 4 : ℝ) * Real.log x ^ 13) * (2 * Real.log x) := by
          have hFnn : 0 ≤ ∑ m ∈ PP, F m := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          have hl2nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
          exact mul_le_mul hsum_F_le hlog2_le hl2nn (by positivity)
      _ = (2 : ℝ) ^ 15 * x ^ (3 / 4 : ℝ) * Real.log x ^ 14 := by ring
  have hbound2 : (2 : ℝ) ^ 15 * x ^ (3 / 4 : ℝ) * Real.log x ^ 14 ≤ η * x := by
    have hlog14 :=
      OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H2.log_pow_fourteen_le
        x hx1
    have hmul : (2 : ℝ) ^ 15 * (60 : ℝ) ^ 14 ≤ η * x ^ (1 / 60 : ℝ) := by
      dsimp [C0] at hxpow
      have := (div_le_iff₀ hη).mp hxpow
      linarith
    have hpow_tot : x ^ (3 / 4 : ℝ) * x ^ (14 / 60 : ℝ) * x ^ (1 / 60 : ℝ) = x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : (3 / 4 : ℝ) + 14 / 60 + 1 / 60 = 1 := by norm_num
      rw [this, Real.rpow_one]
    calc (2 : ℝ) ^ 15 * x ^ (3 / 4 : ℝ) * Real.log x ^ 14
        ≤ (2 : ℝ) ^ 15 * x ^ (3 / 4 : ℝ) * ((60 : ℝ) ^ 14 * x ^ (14 / 60 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog14 (by positivity)
      _ = ((2 : ℝ) ^ 15 * (60 : ℝ) ^ 14) * (x ^ (3 / 4 : ℝ) * x ^ (14 / 60 : ℝ)) := by ring
      _ ≤ (η * x ^ (1 / 60 : ℝ)) * (x ^ (3 / 4 : ℝ) * x ^ (14 / 60 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = η * (x ^ (3 / 4 : ℝ) * x ^ (14 / 60 : ℝ) * x ^ (1 / 60 : ℝ)) := by ring
      _ = η * x := by rw [hpow_tot]
  exact le_trans hbound1 hbound2
