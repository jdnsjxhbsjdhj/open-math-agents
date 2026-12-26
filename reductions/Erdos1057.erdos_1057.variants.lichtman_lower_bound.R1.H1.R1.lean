import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1`
(Lichtman, arXiv:2211.09641, Theorem 1.1 for `a = 1`).

We reduce Theorem 1.1 to three inputs from Section 3 of Lichtman (2022) on the symmetric
five-factor box `p - 1 = r * s * t * m * n` with `r ~ x^(1/32 - δ/2)`, `s, t ~ x^(1/64 - 3δ/4)`,
and `m, n ~ x^(1 - θ)` where `δ = 17/32 - θ`:
1. `H1`: quadrilinear mean value lower bound on prime count in the full box.
2. `H2`: quadrilinear mean value upper bound on the rough subset where `m` has a prime factor
   above `x ^ β`.
3. `H3`: elementary Mertens-totient ratio bound showing rough `m` contribute at most
   `log ((1 - θ) / β) + ε` of the main-term totient sum.

Inside `main`, exact `m <-> n` symmetry gives `|N'| ≥ |N| - 2 |N₁|`, and Cauchy-Schwarz
combined with an elementary proof of `∑_{k ≤ N} τ₅(k)² ≤ N (1 + log N)²⁴` yields the bound
`≫ x / (log x)²⁶`.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1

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

private lemma ioc_card_ge (A : ℝ) (hA : 16 ≤ A) :
    A / 16 ≤ ((Finset.Ioc ⌊A⌋₊ ⌊(9 / 8 : ℝ) * A⌋₊).card : ℝ) := by
  rw [Nat.card_Ioc]
  have hA0 : 0 ≤ A := by linarith
  have h1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0
  have h2 : (9 / 8 : ℝ) * A - 1 < (⌊(9 / 8 : ℝ) * A⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hle : ⌊A⌋₊ ≤ ⌊(9 / 8 : ℝ) * A⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub hle]
  linarith

private lemma swap_mn_card (Ir Is Im : Finset ℕ) (x β : ℝ) :
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
      (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
      ∃ q ∈ u.2.2.2.2.primeFactors, ⌊x ^ β⌋₊ < q)).card) =
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
      (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
      ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ β⌋₊ < q)).card) := by
  refine Finset.card_bij (fun u _ => (u.1, u.2.1, u.2.2.1, u.2.2.2.2, u.2.2.2.1)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_product] at hu ⊢
    refine ⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.2, hu.1.2.2.2.1⟩, ?_, hu.2.2⟩
    have hmul : u.1 * u.2.1 * u.2.2.1 * u.2.2.2.2 * u.2.2.2.1 =
        u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 := by ring
    rw [hmul]
    exact hu.2.1
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    rcases u₁ with ⟨r₁, s₁, t₁, m₁, n₁⟩
    rcases u₂ with ⟨r₂, s₂, t₂, m₂, n₂⟩
    simp only at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  · intro u hu
    refine ⟨(u.1, u.2.1, u.2.2.1, u.2.2.2.2, u.2.2.2.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hu ⊢
    refine ⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.2, hu.1.2.2.2.1⟩, ?_, hu.2.2⟩
    have hmul : u.1 * u.2.1 * u.2.2.1 * u.2.2.2.2 * u.2.2.2.1 =
        u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 := by ring
    rw [hmul]
    exact hu.2.1

private lemma main_pointwise
    (tau : ℕ → ℕ → ℕ)
    (htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (x β β₀ L ε c₀ c₁ c_final αr αs αm : ℝ)
    (Ir Is Im : Finset ℕ)
    (hx64 : 64 ≤ x)
    (hβ₀_le_β : β₀ ≤ β)
    (hc₀_pos : 0 < c₀)
    (hε_pos : 0 < ε)
    (hcomb_coeff : c₀ ≤ (1 - ε) - 2 * (1 + ε) * (L + ε))
    (hc₁_eq : c₁ = c₀ / (8 * 16 ^ 4 : ℝ))
    (hc_final_eq : c_final = c₁ ^ 2 / (2 ^ 25 : ℝ))
    (hpow1 : x ^ αr * x ^ αs * x ^ αs * x ^ αm * x ^ αm = x)
    (hlog2 : 1 + Real.log (2 * x) ≤ 2 * Real.log x)
    (hcr : x ^ αr / 16 ≤ (Ir.card : ℝ))
    (hcs : x ^ αs / 16 ≤ (Is.card : ℝ))
    (hcm : x ^ αm / 16 ≤ (Im.card : ℝ))
    (hIr_mem : ∀ r ∈ Ir, x ^ αr < (r : ℝ) ∧ (r : ℝ) ≤ (9 / 8 : ℝ) * x ^ αr ∧ (r : ℝ) ≤ x ^ β₀)
    (hIs_mem : ∀ s ∈ Is, x ^ αs < (s : ℝ) ∧ (s : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs ∧ (s : ℝ) ≤ x ^ β₀)
    (hIm_mem : ∀ m ∈ Im, x ^ αm < (m : ℝ) ∧ (m : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm)
    (hx1 : (1 - ε) * ((x ^ αm / (8 * Real.log x)) *
        ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
      ((((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card : ℕ) : ℝ))
    (hx2 : ((((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
          ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ β₀⌋₊ < q)).card : ℕ) : ℝ) ≤
        (1 + ε) * ((x ^ αm / (8 * Real.log x)) *
          ∑ u ∈ (Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β₀⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)))
    (hx3 : ∑ u ∈ (Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β₀⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) ≤
        (L + ε) * ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) :
    c_final * x / Real.log x ^ (26 : ℝ) ≤
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.ncard : ℕ) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1_gt : 1 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1_gt
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr => by
    have h1 : (0 : ℝ) < (r : ℝ) := lt_trans (by positivity) (hIr_mem r hr).1
    exact_mod_cast h1
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs => by
    have h1 : (0 : ℝ) < (s : ℝ) := lt_trans (by positivity) (hIs_mem s hs).1
    exact_mod_cast h1
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm => by
    have h1 : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) (hIm_mem m hm).1
    exact_mod_cast h1
  let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
  let Nset := box5.filter (fun u => (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)
  let N1 := box5.filter (fun u =>
    (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
    ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ β₀⌋₊ < q)
  let N2 := box5.filter (fun u =>
    (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
    ∃ q ∈ u.2.2.2.2.primeFactors, ⌊x ^ β₀⌋₊ < q)
  let Nprime := Nset.filter (fun u =>
    ∀ q ∈ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2).primeFactors, q ≤ ⌊x ^ β₀⌋₊)
  let sum4 : ℝ := ∑ u ∈ box4,
    ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
      ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)
  let mainT : ℝ := (x ^ αm / (8 * Real.log x)) * sum4
  have hsum4_ge : (box4.card : ℝ) ≤ sum4 := by
    have hcard_eq : (box4.card : ℝ) = ∑ _u ∈ box4, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hu).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 : u.2.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 : u.2.2.2 ∈ Im := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    set d := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    have hd_pos : 0 < d :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hIr_pos _ hu1) (hIs_pos _ hu2)) (hIs_pos _ hu3)) (hIm_pos _ hu4)
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    rw [one_le_div hphi_pos]
    exact_mod_cast Nat.totient_le d
  have hmain_lb : (1 / (8 * 16 ^ 4 : ℝ)) * (x / Real.log x) ≤ mainT := by
    have hbox4_card : (box4.card : ℝ) =
        (Ir.card : ℝ) * (Is.card : ℝ) * (Is.card : ℝ) * (Im.card : ℝ) := by
      simp only [box4, Finset.card_product, Nat.cast_mul]
      ring
    have hprod_ge : (x ^ αr / 16) * (x ^ αs / 16) * (x ^ αs / 16) * (x ^ αm / 16) ≤ (box4.card : ℝ) := by
      rw [hbox4_card]
      have : 0 ≤ x ^ αr / 16 := by positivity
      have : 0 ≤ x ^ αs / 16 := by positivity
      have : 0 ≤ x ^ αm / 16 := by positivity
      gcongr
    have hfac_nn : 0 ≤ x ^ αm / (8 * Real.log x) := by positivity
    calc (1 / (8 * 16 ^ 4 : ℝ)) * (x / Real.log x)
        = (x ^ αm / (8 * Real.log x)) *
            ((x ^ αr / 16) * (x ^ αs / 16) * (x ^ αs / 16) * (x ^ αm / 16)) := by
          have : x ^ αm * (x ^ αr * x ^ αs * x ^ αs * x ^ αm) = x := by linarith
          field_simp
          linarith
      _ ≤ (x ^ αm / (8 * Real.log x)) * (box4.card : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_ge hfac_nn
      _ ≤ mainT := mul_le_mul_of_nonneg_left hsum4_ge hfac_nn
  have hmain_nn : 0 ≤ mainT := le_trans (by positivity) hmain_lb
  have hcover : Nset ⊆ Nprime ∪ (N1 ∪ N2) := by
    intro u hu
    by_cases hsm : ∀ q ∈ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2).primeFactors, q ≤ ⌊x ^ β₀⌋₊
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hsm⟩)
    · push Not at hsm
      obtain ⟨q, hqmem, hqgt_fl⟩ := hsm
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
      have hqdvd : q ∣ u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 := (Nat.mem_primeFactors.mp hqmem).2.1
      have hqgt : x ^ β₀ < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hqgt_fl
      have hubox : u ∈ box5 := (Finset.mem_filter.mp hu).1
      have huprime : (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime :=
        (Finset.mem_filter.mp hu).2
      have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hubox).1
      have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).1
      have hu3 : u.2.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).1
      have hu4 : u.2.2.2.1 ∈ Im := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).1
      have hu5 : u.2.2.2.2 ∈ Im := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).2
      have hq_not_r : ¬ q ∣ u.1 := fun hd => by
        have h1 : (q : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd (hIr_pos _ hu1) hd
        linarith [(hIr_mem _ hu1).2.2]
      have hq_not_s : ¬ q ∣ u.2.1 := fun hd => by
        have h1 : (q : ℝ) ≤ (u.2.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd (hIs_pos _ hu2) hd
        linarith [(hIs_mem _ hu2).2.2]
      have hq_not_t : ¬ q ∣ u.2.2.1 := fun hd => by
        have h1 : (q : ℝ) ≤ (u.2.2.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd (hIs_pos _ hu3) hd
        linarith [(hIs_mem _ hu3).2.2]
      have hmn : q ∣ u.2.2.2.1 ∨ q ∣ u.2.2.2.2 := by
        rcases hqp.dvd_mul.mp hqdvd with hleft | hn
        · rcases hqp.dvd_mul.mp hleft with hleft2 | hm
          · rcases hqp.dvd_mul.mp hleft2 with hleft3 | ht
            · rcases hqp.dvd_mul.mp hleft3 with hr | hs
              · exact absurd hr hq_not_r
              · exact absurd hs hq_not_s
            · exact absurd ht hq_not_t
          · exact Or.inl hm
        · exact Or.inr hn
      apply Finset.mem_union_right
      rcases hmn with hm | hn
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hubox, huprime, q, ?_, hqgt_fl⟩)
        exact Nat.mem_primeFactors.mpr ⟨hqp, hm, Nat.ne_of_gt (hIm_pos _ hu4)⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hubox, huprime, q, ?_, hqgt_fl⟩)
        exact Nat.mem_primeFactors.mpr ⟨hqp, hn, Nat.ne_of_gt (hIm_pos _ hu5)⟩
  have hNprime_lb : c₁ * (x / Real.log x) ≤ (Nprime.card : ℝ) := by
    have hcard_le : Nset.card ≤ Nprime.card + N1.card + N2.card := by
      calc Nset.card ≤ (Nprime ∪ (N1 ∪ N2)).card := Finset.card_le_card hcover
        _ ≤ Nprime.card + (N1 ∪ N2).card := Finset.card_union_le _ _
        _ ≤ Nprime.card + (N1.card + N2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = Nprime.card + N1.card + N2.card := by omega
    have hN2_eq : N2.card = N1.card := swap_mn_card Ir Is Im x β₀
    have hcard_r : (Nset.card : ℝ) - 2 * (N1.card : ℝ) ≤ (Nprime.card : ℝ) := by
      have hcr : (Nset.card : ℝ) ≤ (Nprime.card : ℝ) + (N1.card : ℝ) + (N2.card : ℝ) := by
        exact_mod_cast hcard_le
      rw [hN2_eq] at hcr
      linarith
    have hN1_ub : (N1.card : ℝ) ≤ (1 + ε) * (L + ε) * mainT := by
      have hfac_nn : 0 ≤ x ^ αm / (8 * Real.log x) := by positivity
      have hx3' : (x ^ αm / (8 * Real.log x)) *
          (∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β₀⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
          (L + ε) * mainT := by
        calc _ ≤ (x ^ αm / (8 * Real.log x)) * ((L + ε) * sum4) := mul_le_mul_of_nonneg_left hx3 hfac_nn
          _ = (L + ε) * mainT := by dsimp [mainT]; ring
      calc (N1.card : ℝ) ≤ (1 + ε) * ((x ^ αm / (8 * Real.log x)) *
              (∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β₀⌋₊ < q),
                ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
                  ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ))) := hx2
        _ ≤ (1 + ε) * ((L + ε) * mainT) := mul_le_mul_of_nonneg_left hx3' (by linarith)
        _ = (1 + ε) * (L + ε) * mainT := by ring
    calc c₁ * (x / Real.log x)
        = c₀ * ((1 / (8 * 16 ^ 4 : ℝ)) * (x / Real.log x)) := by rw [hc₁_eq]; ring
      _ ≤ c₀ * mainT := mul_le_mul_of_nonneg_left hmain_lb (le_of_lt hc₀_pos)
      _ ≤ ((1 - ε) - 2 * (1 + ε) * (L + ε)) * mainT := mul_le_mul_of_nonneg_right hcomb_coeff hmain_nn
      _ = (1 - ε) * mainT - 2 * ((1 + ε) * (L + ε) * mainT) := by ring
      _ ≤ (Nset.card : ℝ) - 2 * (N1.card : ℝ) := by linarith
      _ ≤ (Nprime.card : ℝ) := hcard_r
  let fprod : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1
  let Sfin : Finset ℕ := Nprime.image fprod
  have hSfin_sub : (Sfin : Set ℕ) ⊆
      {p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β} := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have huN : u ∈ Nset := (Finset.mem_filter.mp hu).1
    have huSm : ∀ q ∈ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2).primeFactors, q ≤ ⌊x ^ β₀⌋₊ :=
      (Finset.mem_filter.mp hu).2
    have hubox : u ∈ box5 := (Finset.mem_filter.mp huN).1
    have hp_prime : (fprod u).Prime := (Finset.mem_filter.mp huN).2
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hubox).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).1
    have hu3 : u.2.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).1
    have hu4 : u.2.2.2.1 ∈ Im := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).1
    have hu5 : u.2.2.2.2 ∈ Im := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).2
    have hprod_gt : x < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 : ℕ) : ℝ) := by
      push_cast
      rw [← hpow1]
      have : 0 < x ^ αr := by positivity
      have : 0 < x ^ αs := by positivity
      have : 0 < x ^ αm := by positivity
      have h1 := (hIr_mem _ hu1).1
      have h2 := (hIs_mem _ hu2).1
      have h3 := (hIs_mem _ hu3).1
      have h4 := (hIm_mem _ hu4).1
      have h5 := (hIm_mem _ hu5).1
      gcongr
    have hprod_le : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 : ℕ) : ℝ) ≤ (9 / 8 : ℝ) ^ 5 * x := by
      push_cast
      have h1 := (hIr_mem _ hu1).2.1
      have h2 := (hIs_mem _ hu2).2.1
      have h3 := (hIs_mem _ hu3).2.1
      have h4 := (hIm_mem _ hu4).2
      have h5 := (hIm_mem _ hu5).2
      calc (u.1 : ℝ) * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2
          ≤ ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) *
            ((9 / 8 : ℝ) * x ^ αm) * ((9 / 8 : ℝ) * x ^ αm) := by
              have : 0 ≤ (u.1 : ℝ) := Nat.cast_nonneg _
              have : 0 ≤ (u.2.1 : ℝ) := Nat.cast_nonneg _
              have : 0 ≤ (u.2.2.1 : ℝ) := Nat.cast_nonneg _
              have : 0 ≤ (u.2.2.2.1 : ℝ) := Nat.cast_nonneg _
              have : 0 ≤ (u.2.2.2.2 : ℝ) := Nat.cast_nonneg _
              gcongr
        _ = (9 / 8 : ℝ) ^ 5 * (x ^ αr * x ^ αs * x ^ αs * x ^ αm * x ^ αm) := by ring
        _ = (9 / 8 : ℝ) ^ 5 * x := by rw [hpow1]
    refine ⟨hp_prime, ?_, ?_, ?_⟩
    · simp only [fprod, Nat.cast_add, Nat.cast_one]; linarith
    · simp only [fprod, Nat.cast_add, Nat.cast_one]; nlinarith
    · intro q hqp hqdvd
      simp only [fprod, Nat.add_sub_cancel] at hqdvd
      have hprod_ne : u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 ≠ 0 := by
        have h1' : (0 : ℝ) < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 : ℕ) : ℝ) := by linarith
        exact_mod_cast ne_of_gt h1'
      have hqle_fl : q ≤ ⌊x ^ β₀⌋₊ := huSm q (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hprod_ne⟩)
      have hqle_β₀ : (q : ℝ) ≤ x ^ β₀ := (Nat.le_floor_iff (by positivity)).mp hqle_fl
      exact le_trans hqle_β₀ (Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1_gt) hβ₀_le_β)
  have htarget_fin : {p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.Finite := by
    refine Set.Finite.subset (Set.finite_Iic ⌊2 * x⌋₊) ?_
    intro p hp
    exact (Nat.le_floor_iff (by positivity)).mpr hp.2.2.1
  have hSfin_le_ncard : (Sfin.card : ℝ) ≤
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ β}.ncard : ℕ) : ℝ) := by
    exact_mod_cast (by
      rw [← Set.ncard_coe_finset Sfin]
      exact Set.ncard_le_ncard hSfin_sub htarget_fin)
  let Γ : ℕ → ℝ := fun p => ((Nprime.filter (fun u => fprod u = p)).card : ℝ)
  have hsum_Γ : ∑ p ∈ Sfin, Γ p = (Nprime.card : ℝ) := by
    have hnat : ∑ p ∈ Sfin, (Nprime.filter (fun u => fprod u = p)).card = Nprime.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_biUnion, Sfin, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨p, _, hu, _⟩; exact hu
        · intro hu; exact ⟨fprod u, ⟨u, hu, rfl⟩, hu, rfl⟩
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    dsimp [Γ]
    exact_mod_cast hnat
  have hcs : (Nprime.card : ℝ) ^ 2 ≤ (Sfin.card : ℝ) * ∑ p ∈ Sfin, Γ p ^ 2 := by
    rw [← hsum_Γ]
    exact sq_sum_le_card_mul_sum_sq
  have hΓ_sq_le : ∑ p ∈ Sfin, Γ p ^ 2 ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, (tau 24 k : ℝ) := by
    have hterm : ∀ p ∈ Sfin, Γ p ^ 2 ≤ (tau 24 (p - 1) : ℝ) := by
      intro p hp
      have hp_mem := hSfin_sub (Finset.mem_coe.mpr hp)
      have hp_gt1 : 1 < p := hp_mem.1.one_lt
      have hp1_ne : p - 1 ≠ 0 := by omega
      have hfib_sub : Nprime.filter (fun u => fprod u = p) ⊆
          box5.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 = p - 1) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu.1).1).1, ?_⟩
        dsimp [fprod] at hu
        omega
      have hcard_le : (Nprime.filter (fun u => fprod u = p)).card ≤ tau 4 (p - 1) :=
        le_trans (Finset.card_le_card hfib_sub)
          (card_box5_fiber_le tau htau0 htaus Ir Is Im hIr_pos hIs_pos hIm_pos (p - 1) hp1_ne)
      have hsq_nat : (Nprime.filter (fun u => fprod u = p)).card ^ 2 ≤ tau 24 (p - 1) := by
        calc (Nprime.filter (fun u => fprod u = p)).card ^ 2
            ≤ tau 4 (p - 1) ^ 2 := Nat.pow_le_pow_left hcard_le 2
          _ = tau 4 (p - 1) * tau 4 (p - 1) := sq _
          _ ≤ tau (4 * (4 + 1) + 4) (p - 1) := tau_mul_tau_le tau htau0 htaus 4 4 (p - 1)
          _ = tau 24 (p - 1) := rfl
      dsimp [Γ]
      exact_mod_cast hsq_nat
    calc ∑ p ∈ Sfin, Γ p ^ 2
        ≤ ∑ p ∈ Sfin, (tau 24 (p - 1) : ℝ) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ Sfin.image (fun p => p - 1), (tau 24 k : ℝ) := by
          symm
          rw [Finset.sum_image]
          intro p₁ hp₁ p₂ hp₂ heq
          have h1' : 1 ≤ p₁ := (hSfin_sub (Finset.mem_coe.mpr hp₁)).1.one_lt.le
          have h2' : 1 ≤ p₂ := (hSfin_sub (Finset.mem_coe.mpr hp₂)).1.one_lt.le
          dsimp only at heq
          omega
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, (tau 24 k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          have hp_mem := hSfin_sub (Finset.mem_coe.mpr hp)
          rw [Finset.mem_Icc]
          refine ⟨by have := hp_mem.1.one_lt; omega, ?_⟩
          have hple : p ≤ ⌊2 * x⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hp_mem.2.2.1
          omega
  have h2x_ge1 : 1 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hdiv_ub : ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, (tau 24 k : ℝ) ≤
      (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by
    have h1' := sum_tau_le tau htau0 htaus 24 ⌊2 * x⌋₊ h2x_ge1
    have hfl_le : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
    have hfl_pos : (0 : ℝ) < (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊2 * x⌋₊)
    have hlog_le : 1 + Real.log (⌊2 * x⌋₊ : ℝ) ≤ 2 * Real.log x := by
      have := Real.log_le_log hfl_pos hfl_le
      linarith
    have hlog_nn' : 0 ≤ 1 + Real.log (⌊2 * x⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h2x_ge1
      linarith [Real.log_nonneg this]
    calc ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, (tau 24 k : ℝ)
        ≤ (⌊2 * x⌋₊ : ℝ) * (1 + Real.log (⌊2 * x⌋₊ : ℝ)) ^ 24 := h1'
      _ ≤ (2 * x) * (2 * Real.log x) ^ 24 := by gcongr
      _ = (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by ring
  have hden_pos : 0 < (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by positivity
  have hc₁_pos : 0 < c₁ := by rw [hc₁_eq]; positivity
  have hSfin_lb : c_final * x / Real.log x ^ (26 : ℝ) ≤ (Sfin.card : ℝ) := by
    have hsq_lb : (c₁ * (x / Real.log x)) ^ 2 ≤ (Sfin.card : ℝ) * ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) := by
      calc (c₁ * (x / Real.log x)) ^ 2
          ≤ (Nprime.card : ℝ) ^ 2 := by
            have : 0 ≤ c₁ * (x / Real.log x) := by positivity
            gcongr
        _ ≤ (Sfin.card : ℝ) * ∑ p ∈ Sfin, Γ p ^ 2 := hcs
        _ ≤ (Sfin.card : ℝ) * ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) :=
            mul_le_mul_of_nonneg_left (le_trans hΓ_sq_le hdiv_ub) (Nat.cast_nonneg _)
    rw [show Real.log x ^ (26 : ℝ) = Real.log x ^ (26 : ℕ) by norm_cast]
    rw [div_le_iff₀ (by positivity)]
    have hdiv := (div_le_iff₀ hden_pos).mpr hsq_lb
    have heq : c_final * x = (c₁ * (x / Real.log x)) ^ 2 / ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) * Real.log x ^ (26 : ℕ) := by
      rw [hc_final_eq]
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  exact le_trans hSfin_lb hSfin_le_ncard

/-- Quadrilinear mean value theorem lower bound (Lichtman Theorem 1.2 applied to the full
symmetric five-factor box `p - 1 = r * s * t * m * n`). -/
def H1 : Prop :=
  ∀ θ : ℝ, 33 / 64 < θ → θ < 17 / 32 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      let Ir := Finset.Ioc ⌊x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
        ⌊(9 / 8 : ℝ) * x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
      let Is := Finset.Ioc ⌊x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
        ⌊(9 / 8 : ℝ) * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
      let Im := Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊
      let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
      let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
      (1 - ε) * ((x ^ (1 - θ) / (8 * Real.log x)) *
        ∑ u ∈ box4, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
        (((box5.filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card : ℕ) : ℝ)

/-- Quadrilinear mean value theorem upper bound (Lichtman Theorem 1.2 applied to the rough
subset where `m` has a prime factor exceeding `x ^ β`). -/
def H2 : Prop :=
  ∀ θ : ℝ, 33 / 64 < θ → θ < 17 / 32 →
    ∀ β : ℝ, 15 / (32 * Real.sqrt (Real.exp 1)) < β → β ≤ 3 / 10 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
          ⌊(9 / 8 : ℝ) * x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
        let Is := Finset.Ioc ⌊x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
          ⌊(9 / 8 : ℝ) * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
        let Im := Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊
        let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
        let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
        (((box5.filter (fun u =>
            (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
            ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ β⌋₊ < q)).card : ℕ) : ℝ) ≤
          (1 + ε) * ((x ^ (1 - θ) / (8 * Real.log x)) *
            ∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β⌋₊ < q),
              ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
                ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ))

/-- Elementary Mertens-totient ratio bound: rough `m` with a prime factor above `x ^ β`
contribute at most `log ((1 - θ) / β) + ε` of the full totient-weighted sum on `box4`. -/
def H3 : Prop :=
  ∀ θ : ℝ, 33 / 64 < θ → θ < 17 / 32 →
    ∀ β : ℝ, 15 / (32 * Real.sqrt (Real.exp 1)) < β → β ≤ 3 / 10 →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
          ⌊(9 / 8 : ℝ) * x ^ (1 / 32 - (17 / 32 - θ) / 2)⌋₊
        let Is := Finset.Ioc ⌊x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
          ⌊(9 / 8 : ℝ) * x ^ (1 / 64 - 3 * (17 / 32 - θ) / 4)⌋₊
        let Im := Finset.Ioc ⌊x ^ (1 - θ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1 - θ)⌋₊
        let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
        ∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ β⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) ≤
          (Real.log ((1 - θ) / β) + ε) *
            ∑ u ∈ box4, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1.H1 := by
  intro h1 h2 h3 β hβ
  let tau : ℕ → ℕ → ℕ :=
    Nat.rec (fun n => if n = 0 then 0 else 1) (fun _ prev n => ∑ d ∈ n.divisors, prev d)
  have htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1 := fun _ => rfl
  have htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := fun _ _ => rfl
  have hthresh : 15 / (32 * Real.sqrt (Real.exp 1)) < (0.2844 : ℝ) :=
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1.threshold
  set β₀ : ℝ := min β (3 / 10)
  have hβ₀_gt : 15 / (32 * Real.sqrt (Real.exp 1)) < β₀ := lt_min hβ (by linarith)
  have hβ₀_le : β₀ ≤ 3 / 10 := min_le_right _ _
  have hβ₀_le_β : β₀ ≤ β := min_le_left _ _
  have hsqrte_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hβ₀_pos : 0 < β₀ := lt_trans (by positivity) hβ₀_gt
  have hgap : 0 < β₀ * Real.sqrt (Real.exp 1) - 15 / 32 := by
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * Real.sqrt (Real.exp 1))).mp hβ₀_gt
    linarith
  set δ : ℝ := min (1 / 128 : ℝ) ((β₀ * Real.sqrt (Real.exp 1) - 15 / 32) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt : δ < 1 / 64 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_gap : δ < β₀ * Real.sqrt (Real.exp 1) - 15 / 32 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set θ : ℝ := 17 / 32 - δ
  have hθ1 : 33 / 64 < θ := by dsimp [θ]; linarith
  have hθ2 : θ < 17 / 32 := by dsimp [θ]; linarith
  have hratio_lt : (1 - θ) / β₀ < Real.sqrt (Real.exp 1) := by
    rw [div_lt_iff₀ hβ₀_pos]
    dsimp [θ]
    linarith
  have hratio_pos : 0 < (1 - θ) / β₀ := by
    apply div_pos
    · dsimp [θ]; linarith
    · exact hβ₀_pos
  have hlog_lt : Real.log ((1 - θ) / β₀) < 1 / 2 := by
    have hlt := Real.log_lt_log hratio_pos hratio_lt
    rw [Real.log_sqrt (le_of_lt (Real.exp_pos 1)), Real.log_exp] at hlt
    linarith
  set L : ℝ := Real.log ((1 - θ) / β₀)
  have hL_nn : 0 ≤ L := by
    apply Real.log_nonneg
    rw [one_le_div hβ₀_pos]
    dsimp [θ]
    linarith
  set ε : ℝ := min (1 / 10 : ℝ) ((1 - 2 * L) / 10)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - 2 * L) / 10 := min_le_right _ _
  set c₀ : ℝ := (1 - 2 * L) / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hcomb_coeff : c₀ ≤ (1 - ε) - 2 * (1 + ε) * (L + ε) := by
    dsimp [c₀]
    nlinarith
  set c₁ : ℝ := c₀ / (8 * 16 ^ 4 : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  set c_final : ℝ := c₁ ^ 2 / (2 ^ 25 : ℝ)
  have hc_final_pos : 0 < c_final := by positivity
  refine ⟨26, by norm_num, c_final, hc_final_pos, ?_⟩
  set αr : ℝ := 1 / 32 - (17 / 32 - θ) / 2
  set αs : ℝ := 1 / 64 - 3 * (17 / 32 - θ) / 4
  set αm : ℝ := 1 - θ
  have hαr_pos : 0 < αr := by dsimp [αr]; linarith
  have hαs_pos : 0 < αs := by dsimp [αs]; linarith
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith
  have hαr_lt : αr < β₀ := by
    have : (0.28 : ℝ) < β₀ := by
      have hs : Real.sqrt (Real.exp 1) < (1.65 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]
        have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
        linarith
      have h15 : (0.28 : ℝ) < 15 / (32 * Real.sqrt (Real.exp 1)) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      linarith
    dsimp [αr]
    linarith
  have hαs_lt : αs < β₀ := by
    have hlt : αs < αr := by dsimp [αs, αr]; linarith
    linarith
  have hr_small : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) * x ^ αr ≤ x ^ β₀ := by
    have hdiff : 0 < β₀ - αr := by linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hdiff).eventually_ge_atTop (9 / 8 : ℝ)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    calc (9 / 8 : ℝ) * x ^ αr ≤ x ^ (β₀ - αr) * x ^ αr :=
          mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = x ^ β₀ := by rw [← Real.rpow_add hx0]; ring_nf
  have hs_small : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) * x ^ αs ≤ x ^ β₀ := by
    have hdiff : 0 < β₀ - αs := by linarith
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hdiff).eventually_ge_atTop (9 / 8 : ℝ)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    calc (9 / 8 : ℝ) * x ^ αs ≤ x ^ (β₀ - αs) * x ^ αs :=
          mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = x ^ β₀ := by rw [← Real.rpow_add hx0]; ring_nf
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
  filter_upwards [h1 θ hθ1 hθ2 ε hε_pos,
    h2 θ hθ1 hθ2 β₀ hβ₀_gt hβ₀_le ε hε_pos,
    h3 θ hθ1 hθ2 β₀ hβ₀_gt hβ₀_le ε hε_pos,
    (tendsto_rpow_atTop hαr_pos).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hαs_pos).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop hαm_pos).eventually_ge_atTop (16 : ℝ),
    hr_small, hs_small, hlog2x,
    eventually_ge_atTop (64 : ℝ)] with x hx1 hx2 hx3 hxr hxs hxm hrx hsx hlog2 hx64
  have hx0 : 0 < x := by linarith
  have hpow1 : x ^ αr * x ^ αs * x ^ αs * x ^ αm * x ^ αm = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    have : αr + αs + αs + αm + αm = 1 := by dsimp [αr, αs, αm]; ring
    rw [this, Real.rpow_one]
  refine main_pointwise tau htau0 htaus x β β₀ L ε c₀ c₁ c_final αr αs αm
    (Finset.Ioc ⌊x ^ αr⌋₊ ⌊(9 / 8 : ℝ) * x ^ αr⌋₊)
    (Finset.Ioc ⌊x ^ αs⌋₊ ⌊(9 / 8 : ℝ) * x ^ αs⌋₊)
    (Finset.Ioc ⌊x ^ αm⌋₊ ⌊(9 / 8 : ℝ) * x ^ αm⌋₊)
    hx64 hβ₀_le_β hc₀_pos hε_pos hcomb_coeff rfl rfl hpow1 hlog2
    (ioc_card_ge _ hxr) (ioc_card_ge _ hxs) (ioc_card_ge _ hxm) ?_ ?_ ?_ hx1 hx2 hx3
  · intro r hr
    have hgt : x ^ αr < (r : ℝ) := (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hr).1
    have hle : (r : ℝ) ≤ (9 / 8 : ℝ) * x ^ αr := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hr).2
    exact ⟨hgt, hle, le_trans hle hrx⟩
  · intro s hs
    have hgt : x ^ αs < (s : ℝ) := (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hs).1
    have hle : (s : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hs).2
    exact ⟨hgt, hle, le_trans hle hsx⟩
  · intro m hm
    exact ⟨(Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2⟩

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1
