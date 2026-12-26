import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2`
(Lichtman, arXiv:2211.09641, Theorem 1.1 for `a = 1` at exponent `0.2844 > 15 / (32 * sqrt e)`).

We reduce the smooth shifted primes bound at exponent `0.2844` to TWO hypotheses at the fixed
exponent choice `theta = 332 / 625 < 17 / 32` (`delta = 1 / 20000`):
1. `H1`: Lichtman Theorem 1.2 (quadrilinear mean value theorem in standard fixed-endpoint
   von Mangoldt form) for moduli `q = r * s * t * m` of size `x ^ (332 / 625)` on narrow
   sub-boxes of `[1, 9/8]^4`, with weight `1` on `Im` or indicator of `x ^ 0.2844`-rough `m`.
2. `H2`: Elementary Mertens-totient ratio bound showing `x ^ 0.2844`-rough `m` contribute at most
   `log ((293 / 625) / 0.2844) + eps` of the full totient-weighted sum on `box4`.

Inside `main`, we completely formalize:
- K-subdivision of `[1, 9/8]^4` into `K^4` disjoint sub-boxes converting fixed-endpoint
  von Mangoldt estimates into both the lower bound on full `box5` primes and the upper bound on
  rough `box5` primes;
- elementary prime-power error bound via `tau_5` and Cauchy-Schwarz (`O(x^(3/4) (log x)^14)`);
- exact `m <-> n` symmetry (`|N'| >= |N| - 2 |N1|`);
- elementary divisor moment bound `sum_{k <= N} tau_5(k)^2 <= N (1 + log N)^24` and
  Cauchy-Schwarz yielding `c * x / (log x)^26` smooth shifted primes in `(x, 2x]`.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1

/-- Lichtman (arXiv:2211.09641, Theorem 1.2): quadrilinear mean value theorem in fixed-endpoint
von Mangoldt form for moduli `q = r * s * t * m` at level `332 / 625 < 17 / 32` on sub-boxes
of `[1, 9/8]^4`, with `m` ranging over either the full interval or its `x ^ 0.2844`-rough subset. -/
def H1 : Prop :=
  ∀ (c_x a_r b_r a_s b_s a_t b_t a_m b_m : ℝ),
    1 ≤ c_x → c_x ≤ 2 →
    1 ≤ a_r → a_r < b_r → b_r ≤ 9 / 8 →
    1 ≤ a_s → a_s < b_s → b_s ≤ 9 / 8 →
    1 ≤ a_t → a_t < b_t → b_t ≤ 9 / 8 →
    1 ≤ a_m → a_m < b_m → b_m ≤ 9 / 8 →
    ∀ (rough : Bool) (η : ℝ), 0 < η →
      ∀ᶠ x : ℝ in atTop,
        let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
        let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
        let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
        let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
        let Y := ⌊c_x * x⌋₊
        |∑ u ∈ box,
          ((∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
              ArithmeticFunction.vonMangoldt n) -
            (c_x * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤ η * x

/-- Elementary Mertens-totient ratio bound: `x ^ 0.2844`-rough `m` contribute at most
`log ((293 / 625) / 0.2844) + eps` of the full totient-weighted sum on `box4`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    let Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
    let Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
    let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
    let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
    ∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q),
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) ≤
      (Real.log ((293 / 625 : ℝ) / (0.2844 : ℝ)) + ε) *
        ∑ u ∈ box4, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)

/- Section 1: Divisor function moments and fiber bounds -/

section Helpers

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

private lemma card_box4_fiber_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s) (hIm : ∀ m ∈ Im, 0 < m)
    (d : ℕ) :
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter
      (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = d)).card) ≤ tau 3 d := by
  have hb0 : ∀ e, (Ir.filter (fun r => r = e)).card ≤ tau 0 e := by
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hemp : Ir.filter (fun r => r = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr
        have := hIr r hr
        omega
      simp [hemp, h0]
    · rw [h0]
      simp only [he0, ↓reduceIte]
      have hsub : Ir.filter (fun r => r = e) ⊆ {e} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_singleton] at hr ⊢
        exact hr.2
      exact (Finset.card_le_card hsub).trans (by simp)
  have hb1 : ∀ e, ((Ir ×ˢ Is).filter (fun u => u.1 * u.2 = e)).card ≤ tau 1 e := by
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hemp : (Ir ×ˢ Is).filter (fun u => u.1 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨r, s⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1)) (Nat.ne_of_gt (hIs s hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs Ir id Is 0 hb0 e he0
  have hb2 : ∀ e, (((Ir ×ˢ Is) ×ˢ Is).filter (fun u => u.1.1 * u.1.2 * u.2 = e)).card ≤ tau 2 e := by
    intro e
    by_cases he0 : e = 0
    · subst he0
      have hemp : ((Ir ×ˢ Is) ×ˢ Is).filter (fun u => u.1.1 * u.1.2 * u.2 = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨⟨r, s⟩, t⟩ hu
        simp only [Finset.mem_product] at hu
        exact Nat.mul_ne_zero
          (Nat.mul_ne_zero (Nat.ne_of_gt (hIr r hu.1.1)) (Nat.ne_of_gt (hIs s hu.1.2)))
          (Nat.ne_of_gt (hIs t hu.2))
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · exact card_filter_mul_le tau hs (Ir ×ˢ Is) (fun u => u.1 * u.2) Is 1 hb1 e he0
  have hb3 : ((((Ir ×ˢ Is) ×ˢ Is) ×ˢ Im).filter
      (fun u => u.1.1.1 * u.1.1.2 * u.1.2 * u.2 = d)).card ≤ tau 3 d := by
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
  refine le_trans ?_ hb3
  refine Finset.card_le_card_of_injOn (fun u => (((u.1, u.2.1), u.2.2.1), u.2.2.2)) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu ⊢
    exact ⟨⟨⟨⟨hu.1.1, hu.1.2.1⟩, hu.1.2.2.1⟩, hu.1.2.2.2⟩, hu.2⟩
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    rcases u₁ with ⟨r₁, s₁, t₁, m₁⟩
    rcases u₂ with ⟨r₂, s₂, t₂, m₂⟩
    simp only at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rfl

private lemma card_box4_dvd_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s) (hIm : ∀ m ∈ Im, 0 < m)
    (k : ℕ) (hk : k ≠ 0) :
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter
      (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ k)).card) ≤ tau 4 k := by
  let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpart : (box4.filter (fun u => qf u ∣ k)).card =
      ∑ d ∈ k.divisors, (box4.filter (fun u => qf u = d)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
      constructor
      · intro ⟨hu, hdvd⟩
        exact ⟨qf u, ⟨hdvd, hk⟩, hu, rfl⟩
      · intro ⟨d, ⟨hdvd, _⟩, hu, heq⟩
        exact ⟨hu, heq ▸ hdvd⟩
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart, hs 3 k]
  exact Finset.sum_le_sum (fun d _ => card_box4_fiber_le tau h0 hs Ir Is Im hIr hIs hIm d)

private lemma card_box5_fiber_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (Ir Is Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s) (hIm : ∀ m ∈ Im, 0 < m)
    (k : ℕ) (hk : k ≠ 0) :
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter
      (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 = k)).card) ≤ tau 4 k := by
  have hb4 := card_filter_mul_le tau hs (Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)))
    (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2) Im 3
    (card_box4_fiber_le tau h0 hs Ir Is Im hIr hIs hIm) k hk
  refine le_trans ?_ hb4
  refine Finset.card_le_card_of_injOn
    (fun u => ((u.1, u.2.1, u.2.2.1, u.2.2.2.1), u.2.2.2.2)) ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hu ⊢
    exact ⟨⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.1⟩, hu.1.2.2.2.2⟩, hu.2⟩
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    rcases u₁ with ⟨r₁, s₁, t₁, m₁, n₁⟩
    rcases u₂ with ⟨r₂, s₂, t₂, m₂, n₂⟩
    simp only at h
    rcases h with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    rfl

/- Section 2: Proper prime-power bound via `tau_5` and Cauchy-Schwarz -/

private lemma card_proper_primePow_le (N : ℕ) (hN : 4 ≤ N) :
    (((Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)).card : ℝ) ≤
      Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by
  let S := (Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  let A := Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊
  let B := Finset.Icc 2 (Nat.log 2 N)
  have hsub : S ⊆ (A ×ˢ B).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn2, hnN⟩, hn_np, hn_pp⟩ := hn
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff n).mp hn_pp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hn_np (hpk ▸ hp)
    have hp_sq_le : p ^ 2 ≤ N := by
      calc p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ N := hnN
    have hp_le_sqrt : p ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
      have hsq : (p : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hp_sq_le
      calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg p)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
    have hk_le_log : k ≤ Nat.log 2 N := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ = n := hpk
        _ ≤ N := hnN
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
    · exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, hp_le_sqrt⟩
    · exact Finset.mem_Icc.mpr ⟨hk2, hk_le_log⟩
  have hcard_nat : S.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ * Nat.log 2 N := by
    calc S.card ≤ ((A ×ˢ B).image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
      _ ≤ (A ×ˢ B).card := Finset.card_image_le
      _ = A.card * B.card := Finset.card_product A B
      _ ≤ ⌊Real.sqrt (N : ℝ)⌋₊ * Nat.log 2 N := by
          have hA : A.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
            simp only [A, Nat.card_Icc]; omega
          have hB : B.card ≤ Nat.log 2 N := by
            simp only [B, Nat.card_Icc]; omega
          exact Nat.mul_le_mul hA hB
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ (2 : ℝ) := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hnatlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hfl_le : (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (N : ℝ) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc (S.card : ℝ)
      ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by gcongr

private lemma sum_proper_primePow_box_le (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (x c_lo c_hi : ℝ) (hx64 : 64 ≤ x) (hclo : 1 ≤ c_lo) (hchi : c_hi ≤ 2)
    (hlog2 : 1 + Real.log (2 * x) ≤ 2 * Real.log x)
    (Ir Is Im : Finset ℕ) (hIr : ∀ r ∈ Ir, 0 < r) (hIs : ∀ s ∈ Is, 0 < s) (hIm : ∀ m ∈ Im, 0 < m) :
    (∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
      ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
        (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
        ArithmeticFunction.vonMangoldt n) ^ 2 ≤
      (2 ^ 30 : ℝ) * x * Real.sqrt x * Real.log x ^ 27 := by
  let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let N := ⌊2 * x⌋₊
  let S := (Finset.Icc 2 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hN4 : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log x := by
    have := Real.log_le_log hN_pos hN_le
    linarith
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by linarith
  have hstep1 :
      ∑ u ∈ box4,
        ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
          ArithmeticFunction.vonMangoldt n ≤
      Real.log (2 * x) * ∑ n ∈ S, (tau 4 (n - 1) : ℝ) := by
    have hinner : ∀ u ∈ box4,
        ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
          ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ S.filter (fun n => qf u ∣ n - 1), Real.log (2 * x) := by
      intro u _
      have hsub : ((Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
            (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u])).filter IsPrimePow ⊆
          S.filter (fun n => qf u ∣ n - 1) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ioc, S, Finset.mem_Icc] at hn ⊢
        obtain ⟨⟨⟨hlo, hhi⟩, hnp, hmod⟩, hpp⟩ := hn
        have hn_gt_x : x < (n : ℝ) := by
          have h1 : c_lo * x < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hlo
          nlinarith
        have hn2 : 2 ≤ n := by
          have : (2 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast le_of_lt this
        have hnN : n ≤ N := le_trans hhi (Nat.floor_mono (by nlinarith))
        have hdvd : qf u ∣ n - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp hmod.symm
        exact ⟨⟨⟨hn2, hnN⟩, hnp, hpp⟩, hdvd⟩
      calc ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
              ArithmeticFunction.vonMangoldt n
          = ∑ n ∈ ((Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
              (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u])).filter IsPrimePow,
              ArithmeticFunction.vonMangoldt n := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
            simp only [Finset.mem_filter] at hnot
            by_contra hne
            have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
            exact hnot ⟨Finset.mem_filter.mp hn, hpp⟩
        _ ≤ ∑ n ∈ S.filter (fun n => qf u ∣ n - 1), ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ ∑ n ∈ S.filter (fun n => qf u ∣ n - 1), Real.log (2 * x) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hnS := (Finset.mem_filter.mp hn).1
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).1
            have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
            have hn_le : (n : ℝ) ≤ 2 * x := le_trans (by exact_mod_cast hnN) hN_le
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hn_pos hn_le)
    calc ∑ u ∈ box4,
            ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
              ArithmeticFunction.vonMangoldt n
        ≤ ∑ u ∈ box4, ∑ n ∈ S.filter (fun n => qf u ∣ n - 1), Real.log (2 * x) :=
          Finset.sum_le_sum hinner
      _ = ∑ u ∈ box4, ∑ n ∈ S, if qf u ∣ n - 1 then Real.log (2 * x) else 0 := by
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_filter _ _)
      _ = ∑ n ∈ S, ∑ u ∈ box4, if qf u ∣ n - 1 then Real.log (2 * x) else 0 := Finset.sum_comm
      _ = ∑ n ∈ S, Real.log (2 * x) * ((box4.filter (fun u => qf u ∣ n - 1)).card : ℝ) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = Real.log (2 * x) * ∑ n ∈ S, ((box4.filter (fun u => qf u ∣ n - 1)).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.log (2 * x) * ∑ n ∈ S, (tau 4 (n - 1) : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n hn => ?_))
            (Real.log_nonneg (by linarith))
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          exact_mod_cast card_box4_dvd_le tau h0 hs Ir Is Im hIr hIs hIm (n - 1) (by omega)
  have hlhs_nn : 0 ≤ ∑ u ∈ box4,
      ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  have hcs : (∑ n ∈ S, (tau 4 (n - 1) : ℝ)) ^ 2 ≤
      (S.card : ℝ) * ∑ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hS_card : (S.card : ℝ) ≤ 4 * Real.sqrt (2 * x) * Real.log x := by
    have h1 := card_proper_primePow_le N hN4
    have hsq_le : Real.sqrt (N : ℝ) ≤ Real.sqrt (2 * x) := Real.sqrt_le_sqrt hN_le
    have h2 : 2 * Real.log (N : ℝ) ≤ 4 * Real.log x := by linarith
    have hlogN_nn : 0 ≤ 2 * Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith [Real.log_nonneg this]
    calc (S.card : ℝ) ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := h1
      _ ≤ Real.sqrt (2 * x) * (4 * Real.log x) := by gcongr
      _ = 4 * Real.sqrt (2 * x) * Real.log x := by ring
  have hsum_sq : ∑ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2 ≤ (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by
    have hterm : ∀ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2 ≤ (tau 24 (n - 1) : ℝ) := by
      intro n _
      have hnat : tau 4 (n - 1) ^ 2 ≤ tau 24 (n - 1) := by
        calc tau 4 (n - 1) ^ 2 = tau 4 (n - 1) * tau 4 (n - 1) := sq _
          _ ≤ tau (4 * (4 + 1) + 4) (n - 1) := tau_mul_tau_le tau h0 hs 4 4 (n - 1)
          _ = tau 24 (n - 1) := rfl
      exact_mod_cast hnat
    have hsub_img : S.image (fun n => n - 1) ⊆ Finset.Icc 1 N := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      have hni := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hlog_nn' : 0 ≤ 1 + Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith [Real.log_nonneg this]
    have h1logN : 1 + Real.log (N : ℝ) ≤ 2 * Real.log x := by
      have := Real.log_le_log hN_pos hN_le
      linarith
    calc ∑ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2
        ≤ ∑ n ∈ S, (tau 24 (n - 1) : ℝ) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ S.image (fun n => n - 1), (tau 24 k : ℝ) := by
          symm
          rw [Finset.sum_image]
          intro n₁ hn₁ n₂ hn₂ heq
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1
          dsimp only at heq
          omega
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (tau 24 k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 24 := sum_tau_le tau h0 hs 24 N hN1
      _ ≤ (2 * x) * (2 * Real.log x) ^ 24 := by gcongr
      _ = (2 ^ 25 : ℝ) * x * Real.log x ^ 24 := by ring
  have hsqrt2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg x]
  calc (∑ u ∈ box4,
          ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
            ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ (Real.log (2 * x) * ∑ n ∈ S, (tau 4 (n - 1) : ℝ)) ^ 2 := by gcongr
    _ = Real.log (2 * x) ^ 2 * (∑ n ∈ S, (tau 4 (n - 1) : ℝ)) ^ 2 := by ring
    _ ≤ (2 * Real.log x) ^ 2 * ((S.card : ℝ) * ∑ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2) := by
        have h1 : Real.log (2 * x) ^ 2 ≤ (2 * Real.log x) ^ 2 := by
          have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
          gcongr
        exact mul_le_mul h1 hcs (sq_nonneg _) (by positivity)
    _ ≤ (2 * Real.log x) ^ 2 * ((4 * (2 * Real.sqrt x) * Real.log x) * ((2 ^ 25 : ℝ) * x * Real.log x ^ 24)) := by
        have hS2 : (S.card : ℝ) ≤ 4 * (2 * Real.sqrt x) * Real.log x := by
          nlinarith [hS_card, hsqrt2, hlogx_pos]
        gcongr
    _ = (2 ^ 30 : ℝ) * x * Real.sqrt x * Real.log x ^ 27 := by ring

/- Section 3: Interval partition and K-subdivision from `H1` -/

private lemma ioc_card_ge (A : ℝ) (hA : 16 ≤ A) :
    A / 16 ≤ ((Finset.Ioc ⌊A⌋₊ ⌊(9 / 8 : ℝ) * A⌋₊).card : ℝ) := by
  rw [Nat.card_Ioc]
  have hA0 : 0 ≤ A := by linarith
  have h1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0
  have h2 : (9 / 8 : ℝ) * A - 1 < (⌊(9 / 8 : ℝ) * A⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hle : ⌊A⌋₊ ≤ ⌊(9 / 8 : ℝ) * A⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub hle]
  linarith

private lemma sum_Ioc_partition {β : Type*} [AddCommMonoid β]
    (K : ℕ) (f : ℕ → ℕ) (hf : ∀ j < K, f j ≤ f (j + 1)) (g : ℕ → β) :
    ∑ n ∈ Finset.Ioc (f 0) (f K), g n =
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (f j) (f (j + 1)), g n := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hf_sub : ∀ j < K, f j ≤ f (j + 1) := fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have h0K : f 0 ≤ f K := by
      have hle_m : ∀ m ≤ K, f 0 ≤ f m := by
        intro m
        induction m with
        | zero => intro _; exact le_refl _
        | succ k ihk => intro hk; exact le_trans (ihk (by omega)) (hf_sub k (by omega))
      exact hle_m K (le_refl K)
    have hKK1 : f K ≤ f (K + 1) := hf K (Nat.lt_succ_self K)
    have hunion : Finset.Ioc (f 0) (f (K + 1)) =
        Finset.Ioc (f 0) (f K) ∪ Finset.Ioc (f K) (f (K + 1)) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc (f 0) (f K)) (Finset.Ioc (f K) (f (K + 1))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Ioc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj, ih hf_sub, Finset.sum_range_succ]

private lemma sum_Ioc_filter_partition {β : Type*} [AddCommMonoid β]
    (K : ℕ) (f : ℕ → ℕ) (hf : ∀ j < K, f j ≤ f (j + 1)) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → β) :
    ∑ n ∈ (Finset.Ioc (f 0) (f K)).filter P, g n =
      ∑ j ∈ Finset.range K, ∑ n ∈ (Finset.Ioc (f j) (f (j + 1))).filter P, g n := by
  rw [Finset.sum_filter, sum_Ioc_partition K f hf (fun n => if P n then g n else 0)]
  refine Finset.sum_congr rfl (fun j _ => (Finset.sum_filter _ _).symm)

private lemma sum_prod_partition_4 {α β γ δ : Type*}
    (K : ℕ) (fr : ℕ → Finset α) (fs : ℕ → Finset β) (ft : ℕ → Finset γ) (fm : ℕ → Finset δ)
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (hA : ∀ g : α → ℝ, ∑ a ∈ A, g a = ∑ j ∈ Finset.range K, ∑ a ∈ fr j, g a)
    (hB : ∀ g : β → ℝ, ∑ b ∈ B, g b = ∑ j ∈ Finset.range K, ∑ b ∈ fs j, g b)
    (hC : ∀ g : γ → ℝ, ∑ c ∈ C, g c = ∑ j ∈ Finset.range K, ∑ c ∈ ft j, g c)
    (hD : ∀ g : δ → ℝ, ∑ d ∈ D, g d = ∑ j ∈ Finset.range K, ∑ d ∈ fm j, g d)
    (F : α × β × γ × δ → ℝ) :
    ∑ u ∈ A ×ˢ (B ×ˢ (C ×ˢ D)), F u =
      ∑ idx ∈ Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K)),
        ∑ u ∈ fr idx.1 ×ˢ (fs idx.2.1 ×ˢ (ft idx.2.2.1 ×ˢ fm idx.2.2.2)), F u := by
  simp_rw [Finset.sum_product]
  rw [hA]
  refine Finset.sum_congr rfl (fun jr _ => ?_)
  conv_lhs => arg 2; ext r; rw [hB]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun js _ => ?_)
  conv_lhs => arg 2; ext r; arg 2; ext s; rw [hC]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun jt _ => ?_)
  conv_lhs => arg 2; ext r; arg 2; ext s; arg 2; ext t; rw [hD]
  conv_lhs => arg 2; ext r; arg 2; ext s; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma grid_ratio_pow4 (K : ℕ) (hK : 100 ≤ K) :
    (1 + 1 / (8 * (K : ℝ))) ^ 4 ≤ 1 + 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set t : ℝ := 1 / (8 * (K : ℝ))
  have ht_nn : 0 ≤ t := by positivity
  have ht_le : t ≤ 1 / 800 := by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h8t : 8 * t = 1 / (K : ℝ) := by
    dsimp [t]; field_simp
  rw [← h8t]
  have hsq : t ^ 2 ≤ (1 / 800 : ℝ) * t := by nlinarith
  have hcu : t ^ 3 ≤ (1 / 800 : ℝ) ^ 2 * t := by nlinarith
  have hqu : t ^ 4 ≤ (1 / 800 : ℝ) ^ 3 * t := by nlinarith
  nlinarith

private lemma grid_bounds (K : ℕ) (hK : 100 ≤ K) (j : ℕ) (hj : j < K) :
    let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
    1 ≤ g j ∧ g j < g (j + 1) ∧ g (j + 1) ≤ 9 / 8 ∧ g (j + 1) ≤ (1 + 1 / (8 * (K : ℝ))) * g j := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ K)
  have hgj1 : 1 ≤ 1 + (j : ℝ) / (8 * (K : ℝ)) := by
    have : 0 ≤ (j : ℝ) / (8 * (K : ℝ)) := by positivity
    linarith
  refine ⟨hgj1, ?_, ?_, ?_⟩
  · have hlt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
    have := div_lt_div_of_pos_right hlt (by positivity : (0 : ℝ) < 8 * (K : ℝ))
    linarith
  · have : ((j + 1 : ℕ) : ℝ) / (8 * (K : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · have hdiff : 1 + ((j + 1 : ℕ) : ℝ) / (8 * (K : ℝ)) =
        (1 + (j : ℝ) / (8 * (K : ℝ))) + 1 / (8 * (K : ℝ)) := by push_cast; ring
    have hinv_nn : 0 ≤ 1 / (8 * (K : ℝ)) := by positivity
    dsimp only
    rw [hdiff]
    nlinarith only [hgj1, hinv_nn]

private lemma prod4_le_prod4 {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ := by
  have h12 : a₁ * a₂ ≤ b₁ * b₂ := mul_le_mul h1 h2 ha₂ (le_trans ha₁ h1)
  have h123 : a₁ * a₂ * a₃ ≤ b₁ * b₂ * b₃ :=
    mul_le_mul h12 h3 ha₃ (mul_nonneg (le_trans ha₁ h1) (le_trans ha₂ h2))
  exact mul_le_mul h123 h4 ha₄
    (mul_nonneg (mul_nonneg (le_trans ha₁ h1) (le_trans ha₂ h2)) (le_trans ha₃ h3))

private lemma prod4_lt_prod4 {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (h3 : a₃ < b₃) (h4 : a₄ < b₄) :
    a₁ * a₂ * a₃ * a₄ < b₁ * b₂ * b₃ * b₄ := by
  have h12 : a₁ * a₂ < b₁ * b₂ := mul_lt_mul'' h1 h2 (le_of_lt ha₁) (le_of_lt ha₂)
  have h123 : a₁ * a₂ * a₃ < b₁ * b₂ * b₃ :=
    mul_lt_mul'' h12 h3 (mul_nonneg (le_of_lt ha₁) (le_of_lt ha₂)) (le_of_lt ha₃)
  exact mul_lt_mul'' h123 h4
    (mul_nonneg (mul_nonneg (le_of_lt ha₁) (le_of_lt ha₂)) (le_of_lt ha₃)) (le_of_lt ha₄)

private lemma H1_diff_interval
    (h1 : H1)
    (c_lo c_hi a_r b_r a_s b_s a_t b_t a_m b_m : ℝ)
    (hclo1 : 1 ≤ c_lo) (hclohi : c_lo < c_hi) (hchi2 : c_hi ≤ 2)
    (har1 : 1 ≤ a_r) (harb : a_r < b_r) (hbr : b_r ≤ 9 / 8)
    (has1 : 1 ≤ a_s) (hasb : a_s < b_s) (hbs : b_s ≤ 9 / 8)
    (hat1 : 1 ≤ a_t) (hatb : a_t < b_t) (hbt : b_t ≤ 9 / 8)
    (ham1 : 1 ≤ a_m) (hamb : a_m < b_m) (hbm : b_m ≤ 9 / 8)
    (rough : Bool) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
      let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
      let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
      let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
      let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
      let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
      |∑ u ∈ box,
        ((∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          ((c_hi - c_lo) * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤
        2 * η * x := by
  have h_hi := h1 c_hi a_r b_r a_s b_s a_t b_t a_m b_m
    (by linarith) hchi2 har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough η hη
  have h_lo := h1 c_lo a_r b_r a_s b_s a_t b_t a_m b_m
    hclo1 (by linarith) har1 harb hbr has1 hasb hbs hat1 hatb hbt ham1 hamb hbm rough η hη
  filter_upwards [h_hi, h_lo, eventually_ge_atTop (1 : ℝ)] with x hhi hlo hx1
  dsimp only at hhi hlo ⊢
  let Ir := Finset.Ioc ⌊a_r * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊b_r * x ^ (1249 / 40000 : ℝ)⌋₊
  let Is := Finset.Ioc ⌊a_s * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_s * x ^ (1247 / 80000 : ℝ)⌋₊
  let It := Finset.Ioc ⌊a_t * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊b_t * x ^ (1247 / 80000 : ℝ)⌋₊
  let Im0 := Finset.Ioc ⌊a_m * x ^ (293 / 625 : ℝ)⌋₊ ⌊b_m * x ^ (293 / 625 : ℝ)⌋₊
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hYle : ⌊c_lo * x⌋₊ ≤ ⌊c_hi * x⌋₊ := Nat.floor_mono (by nlinarith)
  have hYlo1 : 1 ≤ ⌊c_lo * x⌋₊ := Nat.le_floor (by norm_num; nlinarith)
  have heq :
      ∑ u ∈ box,
        ((∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
            ArithmeticFunction.vonMangoldt n) -
          ((c_hi - c_lo) * x) / (Nat.totient (qf u) : ℝ)) =
      (∑ u ∈ box,
        ((∑ n ∈ (Finset.Icc 1 ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
            ArithmeticFunction.vonMangoldt n) -
          (c_hi * x) / (Nat.totient (qf u) : ℝ))) -
      (∑ u ∈ box,
        ((∑ n ∈ (Finset.Icc 1 ⌊c_lo * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
            ArithmeticFunction.vonMangoldt n) -
          (c_lo * x) / (Nat.totient (qf u) : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hsplit : (Finset.Icc 1 ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]) =
        (Finset.Icc 1 ⌊c_lo * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]) ∪
        (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      by_cases hm : n ≡ 1 [MOD qf u]
      · simp only [hm, and_true]; omega
      · simp only [hm, and_false, or_self]
    have hdisj : Disjoint
        ((Finset.Icc 1 ⌊c_lo * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]))
        ((Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u])) := by
      rw [Finset.disjoint_left]
      intro n h1' h2'
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1' h2'
      omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [heq]
  calc |(_ : ℝ) - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ η * x + η * x := add_le_add hhi hlo
    _ = 2 * η * x := by ring

private lemma mul4_rpow_assoc (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    (a₁ * b₁) * (a₂ * b₂) * (a₃ * b₃) * (a₄ * b₄) =
      (a₁ * a₂ * a₃ * a₄) * (b₁ * b₂ * b₃ * b₄) := by ring

private lemma subbox_q_bounds (K : ℕ) (hK100 : 100 ≤ K) (x : ℝ) (hx0 : 0 < x)
    (jr js jt jm : ℕ) (hjr : jr < K) (hjs : js < K) (hjt : jt < K) (hjm : jm < K)
    (u : ℕ × ℕ × ℕ × ℕ)
    (hu : u ∈ Finset.Ioc ⌊(1 + (jr : ℝ) / (8 * (K : ℝ))) * x ^ (1249 / 40000 : ℝ)⌋₊
        ⌊(1 + ((jr + 1 : ℕ) : ℝ) / (8 * (K : ℝ))) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊(1 + (js : ℝ) / (8 * (K : ℝ))) * x ^ (1247 / 80000 : ℝ)⌋₊
        ⌊(1 + ((js + 1 : ℕ) : ℝ) / (8 * (K : ℝ))) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊(1 + (jt : ℝ) / (8 * (K : ℝ))) * x ^ (1247 / 80000 : ℝ)⌋₊
        ⌊(1 + ((jt + 1 : ℕ) : ℝ) / (8 * (K : ℝ))) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      Finset.Ioc ⌊(1 + (jm : ℝ) / (8 * (K : ℝ))) * x ^ (293 / 625 : ℝ)⌋₊
        ⌊(1 + ((jm + 1 : ℕ) : ℝ) / (8 * (K : ℝ))) * x ^ (293 / 625 : ℝ)⌋₊))) :
    let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
    (g jr * g js * g jt * g jm) * x ^ (332 / 625 : ℝ) < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ∧
    ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤
      (g (jr + 1) * g (js + 1) * g (jt + 1) * g (jm + 1)) * x ^ (332 / 625 : ℝ) := by
  dsimp only
  let g : ℕ → ℝ := fun i => 1 + (i : ℝ) / (8 * (K : ℝ))
  have hgr := grid_bounds K hK100 jr hjr
  have hgs := grid_bounds K hK100 js hjs
  have hgt := grid_bounds K hK100 jt hjt
  have hgm := grid_bounds K hK100 jm hjm
  have hpow_theta : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  simp only [Finset.mem_product, Finset.mem_Ioc] at hu
  have hpos_r : 0 < g jr * x ^ (1249 / 40000 : ℝ) := mul_pos (by linarith [hgr.1]) (Real.rpow_pos_of_pos hx0 _)
  have hpos_s : 0 < g js * x ^ (1247 / 80000 : ℝ) := mul_pos (by linarith [hgs.1]) (Real.rpow_pos_of_pos hx0 _)
  have hpos_t : 0 < g jt * x ^ (1247 / 80000 : ℝ) := mul_pos (by linarith [hgt.1]) (Real.rpow_pos_of_pos hx0 _)
  have hpos_m : 0 < g jm * x ^ (293 / 625 : ℝ) := mul_pos (by linarith [hgm.1]) (Real.rpow_pos_of_pos hx0 _)
  have hnn_r2 : 0 ≤ g (jr + 1) * x ^ (1249 / 40000 : ℝ) := mul_nonneg (by linarith [hgr.1, hgr.2.1]) (Real.rpow_nonneg (le_of_lt hx0) _)
  have hnn_s2 : 0 ≤ g (js + 1) * x ^ (1247 / 80000 : ℝ) := mul_nonneg (by linarith [hgs.1, hgs.2.1]) (Real.rpow_nonneg (le_of_lt hx0) _)
  have hnn_t2 : 0 ≤ g (jt + 1) * x ^ (1247 / 80000 : ℝ) := mul_nonneg (by linarith [hgt.1, hgt.2.1]) (Real.rpow_nonneg (le_of_lt hx0) _)
  have hnn_m2 : 0 ≤ g (jm + 1) * x ^ (293 / 625 : ℝ) := mul_nonneg (by linarith [hgm.1, hgm.2.1]) (Real.rpow_nonneg (le_of_lt hx0) _)
  constructor
  · have hr : g jr * x ^ (1249 / 40000 : ℝ) < (u.1 : ℝ) := (Nat.floor_lt (le_of_lt hpos_r)).mp hu.1.1
    have hs' : g js * x ^ (1247 / 80000 : ℝ) < (u.2.1 : ℝ) := (Nat.floor_lt (le_of_lt hpos_s)).mp hu.2.1.1
    have ht' : g jt * x ^ (1247 / 80000 : ℝ) < (u.2.2.1 : ℝ) := (Nat.floor_lt (le_of_lt hpos_t)).mp hu.2.2.1.1
    have hm' : g jm * x ^ (293 / 625 : ℝ) < (u.2.2.2 : ℝ) := (Nat.floor_lt (le_of_lt hpos_m)).mp hu.2.2.2.1
    have hmul := prod4_lt_prod4 hpos_r hpos_s hpos_t hpos_m hr hs' ht' hm'
    rw [mul4_rpow_assoc, hpow_theta] at hmul
    simpa [Nat.cast_mul, g] using hmul
  · have hr : (u.1 : ℝ) ≤ g (jr + 1) * x ^ (1249 / 40000 : ℝ) := (Nat.le_floor_iff hnn_r2).mp hu.1.2
    have hs' : (u.2.1 : ℝ) ≤ g (js + 1) * x ^ (1247 / 80000 : ℝ) := (Nat.le_floor_iff hnn_s2).mp hu.2.1.2
    have ht' : (u.2.2.1 : ℝ) ≤ g (jt + 1) * x ^ (1247 / 80000 : ℝ) := (Nat.le_floor_iff hnn_t2).mp hu.2.2.1.2
    have hm' : (u.2.2.2 : ℝ) ≤ g (jm + 1) * x ^ (293 / 625 : ℝ) := (Nat.le_floor_iff hnn_m2).mp hu.2.2.2.2
    have hmul := prod4_le_prod4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr hs' ht' hm'
    rw [mul4_rpow_assoc, hpow_theta] at hmul
    simpa [Nat.cast_mul, g] using hmul

private lemma subbox_prime_inject_lower
    (x Qlo Qhi c_lo c_hi : ℝ) (K : ℕ) (hx64 : 64 ≤ x) (hx128K : 128 * (K : ℝ) ≤ x)
    (hKpos : (0 : ℝ) < (K : ℝ)) (hQlo1 : 1 ≤ Qlo) (hclo1 : 1 ≤ c_lo) (hchi2 : c_hi ≤ 2)
    (hc_lo_eq : c_lo = Qhi + 1 / (64 * (K : ℝ))) (hc_hi_eq : c_hi = (9 / 8 : ℝ) * Qlo)
    (Im : Finset ℕ) (hIm_eq : Im = Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊)
    (q : ℕ) (hq_lo : Qlo * x ^ (332 / 625 : ℝ) < (q : ℝ)) (hq_hi : (q : ℝ) ≤ Qhi * x ^ (332 / 625 : ℝ)) :
    ∑ p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
        ArithmeticFunction.vonMangoldt p ≤
      Real.log (2 * x) * (((Im.filter (fun n => (q * n + 1).Prime)).card : ℕ) : ℝ) := by
  have hx0 : 0 < x := by linarith only [hx64]
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith only [hx64])
  have hpow1 : x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hq_real_pos : (0 : ℝ) < (q : ℝ) :=
    lt_trans (mul_pos (by linarith only [hQlo1]) (Real.rpow_pos_of_pos hx0 _)) hq_lo
  have hclox_nn : 0 ≤ c_lo * x := mul_nonneg (by linarith only [hclo1]) (le_of_lt hx0)
  have hchix_nn : 0 ≤ c_hi * x := mul_nonneg (by rw [hc_hi_eq]; linarith only [hQlo1]) (le_of_lt hx0)
  have hcard_le : ((Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card ≤
      (Im.filter (fun n => (q * n + 1).Prime)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / q) ?_ ?_
    · intro p hp
      rw [hIm_eq]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      obtain ⟨⟨hplo, hphi⟩, hpp, hmod⟩ := hp
      have hdvd : q ∣ p - 1 := (Nat.modEq_iff_dvd' hpp.one_lt.le).mp hmod.symm
      have hmul_eq : q * ((p - 1) / q) + 1 = p := by rw [Nat.mul_div_cancel' hdvd]; omega
      have hp_gt : c_lo * x < (p : ℝ) := (Nat.floor_lt hclox_nn).mp hplo
      have hp_le : (p : ℝ) ≤ c_hi * x := (Nat.le_floor_iff hchix_nn).mp hphi
      have hcast_eq : (q : ℝ) * (((p - 1) / q : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hmul_eq
      have hn_gt : x ^ (293 / 625 : ℝ) < (((p - 1) / q : ℕ) : ℝ) := by
        have hqx : (q : ℝ) * x ^ (293 / 625 : ℝ) ≤ Qhi * x := by
          calc (q : ℝ) * x ^ (293 / 625 : ℝ)
              ≤ (Qhi * x ^ (332 / 625 : ℝ)) * x ^ (293 / 625 : ℝ) :=
                mul_le_mul_of_nonneg_right hq_hi (Real.rpow_nonneg (le_of_lt hx0) _)
            _ = Qhi * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by ring
            _ = Qhi * x := by rw [hpow1]
        have h2 : (2 : ℝ) ≤ x / (64 * (K : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith only [hx128K]
        have hc : c_lo * x = Qhi * x + x / (64 * (K : ℝ)) := by
          rw [hc_lo_eq, add_mul, one_div_mul_eq_div]
        nlinarith only [hqx, h2, hc, hp_gt, hcast_eq, hq_real_pos]
      have hn_le : (((p - 1) / q : ℕ) : ℝ) ≤ (9 / 8 : ℝ) * x ^ (293 / 625 : ℝ) := by
        have hqx : c_hi * x < (q : ℝ) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) := by
          calc c_hi * x = ((9 / 8 : ℝ) * Qlo) * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by
                rw [hc_hi_eq, hpow1]
            _ = (Qlo * x ^ (332 / 625 : ℝ)) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) := by ring
            _ < (q : ℝ) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) :=
                mul_lt_mul_of_pos_right hq_lo (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx0 _))
        nlinarith only [hqx, hp_le, hcast_eq, hq_real_pos]
      refine ⟨⟨(Nat.floor_lt (Real.rpow_nonneg (le_of_lt hx0) _)).mpr hn_gt,
        (Nat.le_floor_iff (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hx0) _))).mpr hn_le⟩, ?_⟩
      rw [hmul_eq]; exact hpp
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hd1 : q ∣ p₁ - 1 := (Nat.modEq_iff_dvd' hp₁.2.1.one_lt.le).mp hp₁.2.2.symm
      have hd2 : q ∣ p₂ - 1 := (Nat.modEq_iff_dvd' hp₂.2.1.one_lt.le).mp hp₂.2.2.symm
      have hsub : p₁ - 1 = p₂ - 1 := by
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      have := hp₁.2.1.one_lt; have := hp₂.2.1.one_lt
      omega
  calc ∑ p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
          ArithmeticFunction.vonMangoldt p
      ≤ ∑ _p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]),
          Real.log (2 * x) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpi := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
        have hp_le : (p : ℝ) ≤ 2 * x := by
          have h1 : (p : ℝ) ≤ c_hi * x := (Nat.le_floor_iff hchix_nn).mp hpi.2
          nlinarith only [h1, hchi2, hx0]
        exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hp_pos hp_le)
    _ = Real.log (2 * x) *
          (((Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ Real.log (2 * x) * (((Im.filter (fun n => (q * n + 1).Prime)).card : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (le_of_lt hlog2x_pos)

private lemma subbox_lower_coeff (K : ℕ) (hK100 : 100 ≤ K) (Qlo Qhi : ℝ)
    (hQlo1 : 1 ≤ Qlo) (hQlo_le_Qhi : Qlo ≤ Qhi) (hQhi_le : Qhi ≤ (1 + 1 / (K : ℝ)) * Qlo) :
    (1 - 32 / (K : ℝ)) * (Qhi / 8) ≤ (9 / 8 : ℝ) * Qlo - (Qhi + 1 / (64 * (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKnn : 0 ≤ 1 / (K : ℝ) := by positivity
  have hK_inv : 1 / (K : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    have : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
    linarith
  have h1 : 1 / (64 * (K : ℝ)) ≤ (1 / (K : ℝ)) * Qlo := by
    have h64 : 1 / (64 * (K : ℝ)) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hKpos]; linarith
    calc 1 / (64 * (K : ℝ)) ≤ 1 / (K : ℝ) := h64
      _ = (1 / (K : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (1 / (K : ℝ)) * Qlo := mul_le_mul_of_nonneg_left hQlo1 hKnn
  have hQlo_ge : (1 - 1 / (K : ℝ)) * Qhi ≤ Qlo := by
    have hprod : (1 - 1 / (K : ℝ)) * Qhi ≤ (1 - 1 / (K : ℝ)) * ((1 + 1 / (K : ℝ)) * Qlo) :=
      mul_le_mul_of_nonneg_left hQhi_le (by linarith only [hK_inv])
    have hsq : 0 ≤ (1 / (K : ℝ)) ^ 2 := sq_nonneg _
    nlinarith only [hprod, hsq, hQlo1]
  have hQhi_nn : 0 ≤ Qhi := by linarith only [hQlo1, hQlo_le_Qhi]
  have hstep1 : (1 / 8 - 2 * (1 / (K : ℝ))) * Qlo ≤ (9 / 8 : ℝ) * Qlo - (Qhi + 1 / (64 * (K : ℝ))) := by
    linarith only [hQhi_le, h1]
  have hstep2 : (1 / 8 - 2 * (1 / (K : ℝ))) * ((1 - 1 / (K : ℝ)) * Qhi) ≤
      (1 / 8 - 2 * (1 / (K : ℝ))) * Qlo :=
    mul_le_mul_of_nonneg_left hQlo_ge (by linarith only [hK_inv])
  have h32 : 32 / (K : ℝ) = 32 * (1 / (K : ℝ)) := by ring
  have hsq : 0 ≤ (1 / (K : ℝ)) ^ 2 := sq_nonneg _
  have hstep3 : (1 - 32 / (K : ℝ)) * (Qhi / 8) ≤ (1 / 8 - 2 * (1 / (K : ℝ))) * ((1 - 1 / (K : ℝ)) * Qhi) := by
    have hfac : (1 - 32 * (1 / (K : ℝ))) / 8 ≤ (1 / 8 - 2 * (1 / (K : ℝ))) * (1 - 1 / (K : ℝ)) := by
      nlinarith only [hKnn, hK_inv, hsq]
    rw [h32]
    calc (1 - 32 * (1 / (K : ℝ))) * (Qhi / 8) = ((1 - 32 * (1 / (K : ℝ))) / 8) * Qhi := by ring
      _ ≤ ((1 / 8 - 2 * (1 / (K : ℝ))) * (1 - 1 / (K : ℝ))) * Qhi := mul_le_mul_of_nonneg_right hfac hQhi_nn
      _ = (1 / 8 - 2 * (1 / (K : ℝ))) * ((1 - 1 / (K : ℝ)) * Qhi) := by ring
  linarith only [hstep1, hstep2, hstep3]

private lemma subbox_pp_bound
    (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (K : ℕ) (hK100 : 100 ≤ K) (x c_lo c_hi η : ℝ) (hx64 : 64 ≤ x)
    (hclo1 : 1 ≤ c_lo) (hchi2 : c_hi ≤ 2) (hη : 0 < η)
    (hlog2 : 1 + Real.log (2 * x) ≤ 2 * Real.log x)
    (hpp : (2 ^ 30 : ℝ) * x * Real.sqrt x * Real.log x ^ 27 ≤ (η * x) ^ 2)
    (jr js jt jm : ℕ) (hjr : jr < K) (hjs : js < K) (hjt : jt < K) (hjm : jm < K) :
    let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
    let B := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊))
    ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
        (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
        ArithmeticFunction.vonMangoldt n ≤ η * x := by
  dsimp only
  have hx0 : 0 < x := by linarith only [hx64]
  let g : ℕ → ℝ := fun i => 1 + (i : ℝ) / (8 * (K : ℝ))
  let Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
  let Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
  let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
  let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  let B := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
    (Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
    (Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
    Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊))
  have hgr := grid_bounds K hK100 jr hjr
  have hgs := grid_bounds K hK100 js hjs
  have hgt := grid_bounds K hK100 jt hjt
  have hgm := grid_bounds K hK100 jm hjm
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr => by have := (Finset.mem_Ioc.mp hr).1; omega
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs => by have := (Finset.mem_Ioc.mp hs).1; omega
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hB_sub : B ⊆ box4 := by
    intro u hu
    simp only [B, box4, Ir, Is, Im, Finset.mem_product, Finset.mem_Ioc] at hu ⊢
    have hge1 : ∀ (a α : ℝ), 1 ≤ a → ⌊x ^ α⌋₊ ≤ ⌊a * x ^ α⌋₊ := fun a α ha =>
      Nat.floor_mono (by nlinarith [Real.rpow_nonneg (le_of_lt hx0) α])
    have hle98 : ∀ (b α : ℝ), b ≤ 9 / 8 → ⌊b * x ^ α⌋₊ ≤ ⌊(9 / 8 : ℝ) * x ^ α⌋₊ := fun b α hb =>
      Nat.floor_mono (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (le_of_lt hx0) α))
    refine ⟨⟨lt_of_le_of_lt (hge1 _ _ hgr.1) hu.1.1, le_trans hu.1.2 (hle98 _ _ hgr.2.2.1)⟩,
      ⟨lt_of_le_of_lt (hge1 _ _ hgs.1) hu.2.1.1, le_trans hu.2.1.2 (hle98 _ _ hgs.2.2.1)⟩,
      ⟨lt_of_le_of_lt (hge1 _ _ hgt.1) hu.2.2.1.1, le_trans hu.2.2.1.2 (hle98 _ _ hgt.2.2.1)⟩,
      ⟨lt_of_le_of_lt (hge1 _ _ hgm.1) hu.2.2.2.1, le_trans hu.2.2.2.2 (hle98 _ _ hgm.2.2.1)⟩⟩
  have hle_box4 :
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
          (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          ArithmeticFunction.vonMangoldt n ≤
      ∑ u ∈ box4, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
          (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
          ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hB_sub
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  have hsq2 : (∑ u ∈ box4, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
      (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
      ArithmeticFunction.vonMangoldt n) ^ 2 ≤ (η * x) ^ 2 :=
    le_trans (sum_proper_primePow_box_le tau h0 hs x c_lo c_hi hx64 hclo1 hchi2 hlog2
      Ir Is Im hIr_pos hIs_pos hIm_pos) hpp
  have hnn : 0 ≤ ∑ u ∈ box4, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
      (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
      ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))
  have hle_eta : ∑ u ∈ box4, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
      (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
      ArithmeticFunction.vonMangoldt n ≤ η * x := by
    nlinarith only [hsq2, hnn, mul_nonneg (le_of_lt hη) (le_of_lt hx0)]
  exact le_trans hle_box4 hle_eta

private lemma subbox_lower_pointwise
    (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (K : ℕ) (hK100 : 100 ≤ K) (x η : ℝ) (hx64 : 64 ≤ x) (hx128K : 128 * (K : ℝ) ≤ x)
    (hη : 0 < η) (hlog2 : 1 + Real.log (2 * x) ≤ 2 * Real.log x)
    (hpp : (2 ^ 30 : ℝ) * x * Real.sqrt x * Real.log x ^ 27 ≤ (η * x) ^ 2)
    (jr js jt jm : ℕ) (hjr : jr < K) (hjs : js < K) (hjt : jt < K) (hjm : jm < K)
    (hbox_err :
      let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
      let Qlo := g jr * g js * g jt * g jm
      let Qhi := g (jr + 1) * g (js + 1) * g (jt + 1) * g (jm + 1)
      let c_lo := Qhi + 1 / (64 * (K : ℝ))
      let c_hi := (9 / 8 : ℝ) * Qlo
      let B := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊))
      |∑ u ∈ B,
        ((∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          ((c_hi - c_lo) * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤
        2 * η * x) :
    let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
    let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
    let B := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊))
    (1 - 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) *
      ∑ u ∈ B, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
        ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) - 3 * η * x ≤
    Real.log (2 * x) *
      ∑ u ∈ B, (((Im.filter (fun n => (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1).Prime)).card : ℕ) : ℝ) := by
  dsimp only at hbox_err ⊢
  have hx0 : 0 < x := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  set g : ℕ → ℝ := fun i => 1 + (i : ℝ) / (8 * (K : ℝ))
  set Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
  set Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
  set box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  set Irj := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊
  set Isj := Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Itj := Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Imj := Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊
  set B := Irj ×ˢ (Isj ×ˢ (Itj ×ˢ Imj))
  set Qlo := g jr * g js * g jt * g jm
  set Qhi := g (jr + 1) * g (js + 1) * g (jt + 1) * g (jm + 1)
  set c_lo := Qhi + 1 / (64 * (K : ℝ))
  set c_hi := (9 / 8 : ℝ) * Qlo
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpow_theta : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hpow1 : x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hgr := grid_bounds K hK100 jr hjr
  have hgs := grid_bounds K hK100 js hjs
  have hgt := grid_bounds K hK100 jt hjt
  have hgm := grid_bounds K hK100 jm hjm
  have hQlo1 : 1 ≤ Qlo := by
    have h1 := prod4_le_prod4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgr.1 hgs.1 hgt.1 hgm.1
    dsimp [Qlo]; linarith
  have hQlo_le_Qhi : Qlo ≤ Qhi := prod4_le_prod4
    (by linarith [hgr.1]) (by linarith [hgs.1]) (by linarith [hgt.1]) (by linarith [hgm.1])
    (le_of_lt hgr.2.1) (le_of_lt hgs.2.1) (le_of_lt hgt.2.1) (le_of_lt hgm.2.1)
  have hQhi_le : Qhi ≤ (1 + 1 / (K : ℝ)) * Qlo := by
    have h1 := prod4_le_prod4
      (by linarith [hgr.1, hgr.2.1]) (by linarith [hgs.1, hgs.2.1])
      (by linarith [hgt.1, hgt.2.1]) (by linarith [hgm.1, hgm.2.1])
      hgr.2.2.2 hgs.2.2.2 hgt.2.2.2 hgm.2.2.2
    calc Qhi ≤ (1 + 1 / (8 * (K : ℝ))) ^ 4 * Qlo := by
          refine le_trans h1 (le_of_eq ?_); dsimp [Qlo]; ring
      _ ≤ (1 + 1 / (K : ℝ)) * Qlo := mul_le_mul_of_nonneg_right (grid_ratio_pow4 K hK100) (by linarith)
  have hQlo_le_pow : Qlo ≤ (9 / 8 : ℝ) ^ 4 := by
    have h1 := prod4_le_prod4
      (by linarith [hgr.1]) (by linarith [hgs.1]) (by linarith [hgt.1]) (by linarith [hgm.1])
      (le_of_lt (lt_of_lt_of_le hgr.2.1 hgr.2.2.1)) (le_of_lt (lt_of_lt_of_le hgs.2.1 hgs.2.2.1))
      (le_of_lt (lt_of_lt_of_le hgt.2.1 hgt.2.2.1)) (le_of_lt (lt_of_lt_of_le hgm.2.1 hgm.2.2.1))
    dsimp [Qlo]; linarith [show ((9 / 8 : ℝ) * (9 / 8) * (9 / 8) * (9 / 8)) = (9 / 8 : ℝ) ^ 4 by ring]
  have hclo1 : 1 ≤ c_lo := by
    have : 0 ≤ 1 / (64 * (K : ℝ)) := by positivity
    dsimp [c_lo]; linarith
  have hchi2 : c_hi ≤ 2 := by
    have : (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ 4 ≤ 2 := by norm_num
    dsimp [c_hi]; nlinarith
  have hpsi_lb : ((c_hi - c_lo) * x) * ∑ u ∈ B, (1 : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) - 2 * η * x ≤
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n := by
    have h1 := (abs_le.mp hbox_err).1
    rw [Finset.sum_sub_distrib] at h1
    have hmain : ∑ u ∈ B, ((c_hi - c_lo) * x) / (Nat.totient (qf u) : ℝ) =
        ((c_hi - c_lo) * x) * ∑ u ∈ B, (1 : ℝ) / (Nat.totient (qf u) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
    linarith
  have hpp_B :
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n ≤ η * x :=
    subbox_pp_bound tau h0 hs K hK100 x c_lo c_hi η hx64 hclo1 hchi2 hη hlog2 hpp
      jr js jt jm hjr hjs hjt hjm
  have hq_bounds : ∀ u ∈ B, Qlo * x ^ (332 / 625 : ℝ) < (qf u : ℝ) ∧ (qf u : ℝ) ≤ Qhi * x ^ (332 / 625 : ℝ) :=
    fun u hu => subbox_q_bounds K hK100 x hx0 jr js jt jm hjr hjs hjt hjm u hu
  have hprime_part :
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n.Prime ∧ n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n ≤
      Real.log (2 * x) * ∑ u ∈ B, (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have ⟨hq_lo, hq_hi⟩ := hq_bounds u hu
    exact subbox_prime_inject_lower x Qlo Qhi c_lo c_hi K hx64 hx128K hKpos hQlo1 hclo1 hchi2
      rfl rfl Im rfl (qf u) hq_lo hq_hi
  have hsplit_sum :
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n =
      (∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n.Prime ∧ n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n) +
      (∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => ¬ n.Prime ∧ n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h1 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]))
      Nat.Prime (fun n => ArithmeticFunction.vonMangoldt n)).symm
    rw [h1]
    congr 1 <;> refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]; tauto) (fun _ _ => rfl)
  have hcoeff : (1 - 32 / (K : ℝ)) * (Qhi / 8) ≤ c_hi - c_lo :=
    subbox_lower_coeff K hK100 Qlo Qhi hQlo1 hQlo_le_Qhi hQhi_le
  have hmain_cmp :
      (1 - 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) *
        ∑ u ∈ B, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)) ≤
      ((c_hi - c_lo) * x) * ∑ u ∈ B, (1 : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hq_hi := (hq_bounds u hu).2
    have hphi_nn : 0 ≤ (1 : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) := by positivity
    have hfac_nn : 0 ≤ 1 - 32 / (K : ℝ) := by
      have : (32 : ℝ) / (K : ℝ) ≤ 32 / 100 := by
        rw [div_le_div_iff₀ hKpos (by norm_num)]
        have : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
        linarith
      linarith
    have hqmul : (1 - 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (qf u : ℝ)) ≤ (c_hi - c_lo) * x := by
      calc (1 - 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (qf u : ℝ))
          ≤ (1 - 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (Qhi * x ^ (332 / 625 : ℝ))) := by gcongr
        _ = ((1 - 32 / (K : ℝ)) * (Qhi / 8)) * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by ring
        _ = ((1 - 32 / (K : ℝ)) * (Qhi / 8)) * x := by rw [hpow1]
        _ ≤ (c_hi - c_lo) * x := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hx0)
    have h1 := mul_le_mul_of_nonneg_right hqmul hphi_nn
    calc (1 - 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * ((qf u : ℝ) / (Nat.totient (qf u) : ℝ)))
        = ((1 - 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (qf u : ℝ))) * (1 / (Nat.totient (qf u) : ℝ)) := by ring
      _ ≤ ((c_hi - c_lo) * x) * (1 / (Nat.totient (qf u) : ℝ)) := h1
  linarith only [hpsi_lb, hsplit_sum, hprime_part, hpp_B, hmain_cmp]

private lemma primePow_sq_eventually_le (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      (2 ^ 30 : ℝ) * x * Real.sqrt x * Real.log x ^ 27 ≤ (η * x) ^ 2 := by
  have hlim : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 60 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 60)).tendsto_div_nhds_zero
  have hpow27 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 60 : ℝ)) ^ 27) atTop (nhds 0) := by
    simpa using hlim.pow 27
  filter_upwards [eventually_ge_atTop (64 : ℝ),
    hpow27.eventually (ge_mem_nhds (by positivity : 0 < η ^ 2 / (2 ^ 30 : ℝ)))] with x hx64 hrat
  have hx0 : 0 < x := by linarith
  have hrat' : Real.log x ^ 27 ≤ (η ^ 2 / (2 ^ 30 : ℝ)) * x ^ (27 / 60 : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 60 : ℝ)) 27, ← Real.rpow_mul (le_of_lt hx0)] at hrat
    have hexp : (1 / 60 : ℝ) * (27 : ℕ) = (27 / 60 : ℝ) := by norm_num
    rw [hexp, div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)] at hrat
    exact hrat
  have hxp : x ^ (27 / 60 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmul : (2 ^ 30 : ℝ) * Real.log x ^ 27 ≤ η ^ 2 * Real.sqrt x := by
    calc (2 ^ 30 : ℝ) * Real.log x ^ 27
        ≤ (2 ^ 30 : ℝ) * ((η ^ 2 / (2 ^ 30 : ℝ)) * x ^ (27 / 60 : ℝ)) := by gcongr
      _ = η ^ 2 * x ^ (27 / 60 : ℝ) := by ring
      _ ≤ η ^ 2 * Real.sqrt x := by gcongr
  have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
  have h1' := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ x * Real.sqrt x)
  calc (2 ^ 30 : ℝ) * x * Real.sqrt x * Real.log x ^ 27
      = x * Real.sqrt x * ((2 ^ 30 : ℝ) * Real.log x ^ 27) := by ring
    _ ≤ x * Real.sqrt x * (η ^ 2 * Real.sqrt x) := h1'
    _ = η ^ 2 * x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = η ^ 2 * x * x := by rw [hsqrt_sq]
    _ = (η * x) ^ 2 := by ring

private lemma all_subboxes_lower_ev (h1 : H1) (K : ℕ) (hK100 : 100 ≤ K) (η : ℝ) (hη : 0 < η) :
    let g : ℕ → ℝ := fun j => 1 + (j : ℝ) / (8 * (K : ℝ))
    let idxs := Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))
    ∀ᶠ x : ℝ in atTop,
      ∀ idx ∈ idxs,
        let Qlo := g idx.1 * g idx.2.1 * g idx.2.2.1 * g idx.2.2.2
        let Qhi := g (idx.1 + 1) * g (idx.2.1 + 1) * g (idx.2.2.1 + 1) * g (idx.2.2.2 + 1)
        let c_lo := Qhi + 1 / (64 * (K : ℝ))
        let c_hi := (9 / 8 : ℝ) * Qlo
        let B := Finset.Ioc ⌊g idx.1 * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (idx.1 + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
          (Finset.Ioc ⌊g idx.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
          (Finset.Ioc ⌊g idx.2.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
          Finset.Ioc ⌊g idx.2.2.2 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (idx.2.2.2 + 1) * x ^ (293 / 625 : ℝ)⌋₊))
        |∑ u ∈ B,
          ((∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
              (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
              ArithmeticFunction.vonMangoldt n) -
            ((c_hi - c_lo) * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤
          2 * η * x := by
  dsimp only
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let g : ℕ → ℝ := fun j => 1 + (j : ℝ) / (8 * (K : ℝ))
  let idxs := Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))
  rw [Filter.eventually_all_finset]
  intro idx hidx
  simp only [Finset.mem_product, Finset.mem_range] at hidx
  obtain ⟨hjr, hjs, hjt, hjm⟩ := hidx
  have hgr := grid_bounds K hK100 idx.1 hjr
  have hgs := grid_bounds K hK100 idx.2.1 hjs
  have hgt := grid_bounds K hK100 idx.2.2.1 hjt
  have hgm := grid_bounds K hK100 idx.2.2.2 hjm
  set Qlo := g idx.1 * g idx.2.1 * g idx.2.2.1 * g idx.2.2.2
  set Qhi := g (idx.1 + 1) * g (idx.2.1 + 1) * g (idx.2.2.1 + 1) * g (idx.2.2.2 + 1)
  have hQlo1 : 1 ≤ Qlo := by
    have := prod4_le_prod4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgr.1 hgs.1 hgt.1 hgm.1
    dsimp [Qlo]; linarith
  have hQlo_le_Qhi : Qlo ≤ Qhi := prod4_le_prod4
    (by linarith [hgr.1]) (by linarith [hgs.1]) (by linarith [hgt.1]) (by linarith [hgm.1])
    (le_of_lt hgr.2.1) (le_of_lt hgs.2.1) (le_of_lt hgt.2.1) (le_of_lt hgm.2.1)
  have hQhi_le : Qhi ≤ (1 + 1 / (K : ℝ)) * Qlo := by
    have h1' := prod4_le_prod4
      (by linarith [hgr.1, hgr.2.1]) (by linarith [hgs.1, hgs.2.1])
      (by linarith [hgt.1, hgt.2.1]) (by linarith [hgm.1, hgm.2.1])
      hgr.2.2.2 hgs.2.2.2 hgt.2.2.2 hgm.2.2.2
    calc Qhi ≤ (1 + 1 / (8 * (K : ℝ))) ^ 4 * Qlo := by
          refine le_trans h1' (le_of_eq ?_); dsimp [Qlo]; ring
      _ ≤ (1 + 1 / (K : ℝ)) * Qlo := mul_le_mul_of_nonneg_right (grid_ratio_pow4 K hK100) (by linarith)
  have hQlo_le_pow : Qlo ≤ (9 / 8 : ℝ) ^ 4 := by
    have h1' := prod4_le_prod4
      (by linarith [hgr.1]) (by linarith [hgs.1]) (by linarith [hgt.1]) (by linarith [hgm.1])
      (le_of_lt (lt_of_lt_of_le hgr.2.1 hgr.2.2.1)) (le_of_lt (lt_of_lt_of_le hgs.2.1 hgs.2.2.1))
      (le_of_lt (lt_of_lt_of_le hgt.2.1 hgt.2.2.1)) (le_of_lt (lt_of_lt_of_le hgm.2.1 hgm.2.2.1))
    dsimp [Qlo]; linarith [show ((9 / 8 : ℝ) * (9 / 8) * (9 / 8) * (9 / 8)) = (9 / 8 : ℝ) ^ 4 by ring]
  have hK_inv : 1 / (K : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hKpos (by norm_num)]
    have : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
    linarith
  have hclo1 : 1 ≤ Qhi + 1 / (64 * (K : ℝ)) := by
    have : 0 ≤ 1 / (64 * (K : ℝ)) := by positivity
    linarith
  have hclohi : Qhi + 1 / (64 * (K : ℝ)) < (9 / 8 : ℝ) * Qlo := by
    have h1' : 1 / (64 * (K : ℝ)) ≤ (1 / 6400 : ℝ) * Qlo := by
      have h64 : 1 / (64 * (K : ℝ)) ≤ 1 / 6400 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
        linarith
      nlinarith only [h64, hQlo1]
    nlinarith only [hQhi_le, hK_inv, h1', hQlo1]
  have hchi2 : (9 / 8 : ℝ) * Qlo ≤ 2 := by
    have : (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ 4 ≤ 2 := by norm_num
    nlinarith only [hQlo_le_pow, this]
  exact H1_diff_interval h1 (Qhi + 1 / (64 * (K : ℝ))) ((9 / 8 : ℝ) * Qlo)
    (g idx.1) (g (idx.1 + 1)) (g idx.2.1) (g (idx.2.1 + 1))
    (g idx.2.2.1) (g (idx.2.2.1 + 1)) (g idx.2.2.2) (g (idx.2.2.2 + 1))
    hclo1 hclohi hchi2 hgr.1 hgr.2.1 hgr.2.2.1 hgs.1 hgs.2.1 hgs.2.2.1
    hgt.1 hgt.2.1 hgt.2.2.1 hgm.1 hgm.2.1 hgm.2.2.1 false η hη

private lemma box4_sum_lower (x : ℝ) (hx0 : 0 < x)
    (hxr : 16 ≤ x ^ (1249 / 40000 : ℝ))
    (hxs : 16 ≤ x ^ (1247 / 80000 : ℝ))
    (hxm : 16 ≤ x ^ (293 / 625 : ℝ)) :
    let Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
    let Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
    let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
    let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
    (1 / (8 * 16 ^ 4 : ℝ)) * x ≤
      (x ^ (293 / 625 : ℝ) / 8) *
        ∑ u ∈ box4, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) := by
  dsimp only
  set Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
  set Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
  set box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpow_theta : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hpow1 : x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr => by have := (Finset.mem_Ioc.mp hr).1; omega
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs => by have := (Finset.mem_Ioc.mp hs).1; omega
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hsum4_ge : (box4.card : ℝ) ≤ ∑ u ∈ box4, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) := by
    have hcard_eq : (box4.card : ℝ) = ∑ _u ∈ box4, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hu1 := (Finset.mem_product.mp hu).1
    have hu2 := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    have hqpos : 0 < qf u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hIr_pos _ hu1) (hIs_pos _ hu2))
      (hIs_pos _ hu3)) (hIm_pos _ hu4)
    have hphi_pos : (0 : ℝ) < (Nat.totient (qf u) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    rw [one_le_div hphi_pos]
    exact_mod_cast Nat.totient_le (qf u)
  have hbox4_card : (box4.card : ℝ) = (Ir.card : ℝ) * (Is.card : ℝ) * (Is.card : ℝ) * (Im.card : ℝ) := by
    simp only [box4, Finset.card_product, Nat.cast_mul]; ring
  have hprod_ge : (x ^ (1249 / 40000 : ℝ) / 16) * (x ^ (1247 / 80000 : ℝ) / 16) *
      (x ^ (1247 / 80000 : ℝ) / 16) * (x ^ (293 / 625 : ℝ) / 16) ≤ (box4.card : ℝ) := by
    rw [hbox4_card]
    exact prod4_le_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
      (ioc_card_ge _ hxr) (ioc_card_ge _ hxs) (ioc_card_ge _ hxs) (ioc_card_ge _ hxm)
  calc (1 / (8 * 16 ^ 4 : ℝ)) * x
      = (x ^ (293 / 625 : ℝ) / 8) *
          ((x ^ (1249 / 40000 : ℝ) / 16) * (x ^ (1247 / 80000 : ℝ) / 16) *
            (x ^ (1247 / 80000 : ℝ) / 16) * (x ^ (293 / 625 : ℝ) / 16)) := by
        have : x ^ (293 / 625 : ℝ) * (x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
            x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ)) = x := by
          rw [hpow_theta, mul_comm, hpow1]
        field_simp; linarith
    _ ≤ (x ^ (293 / 625 : ℝ) / 8) * (box4.card : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    _ ≤ (x ^ (293 / 625 : ℝ) / 8) * ∑ u ∈ box4, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum4_ge (by positivity)

private lemma box5_lower_combine
    (x ε η sum4 cnt : ℝ) (K : ℕ)
    (hx64 : 64 ≤ x) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hK100 : 100 ≤ K)
    (hK_eps : 128 / (K : ℝ) ≤ ε)
    (hη_eq : η = ε / (100 * (8 * 16 ^ 4 : ℝ) * ((K : ℝ) ^ 4)))
    (hlograt : Real.log (2 * x) ≤ (1 + ε / 4) * Real.log x)
    (hsum4_nn' : 0 ≤ sum4)
    (hmain_ge : (1 / (8 * 16 ^ 4 : ℝ)) * x ≤ (x ^ (293 / 625 : ℝ) / 8) * sum4)
    (hsum_all : (1 - 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) - (K : ℝ) ^ 4 * (3 * η * x) ≤
      Real.log (2 * x) * cnt) :
    (1 - ε) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4) ≤ cnt := by
  have hx0 : 0 < x := by linarith only [hx64]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx64])
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith only [hx64])
  have herr_le : (K : ℝ) ^ 4 * (3 * η * x) ≤ (ε / 4) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) := by
    have h1' : (K : ℝ) ^ 4 * (3 * η * x) = (3 * ε / 100) * ((1 / (8 * 16 ^ 4 : ℝ)) * x) := by
      rw [hη_eq]; field_simp
    rw [h1']
    have : 0 ≤ (1 / (8 * 16 ^ 4 : ℝ)) * x := by positivity
    nlinarith only [hmain_ge, hε, this]
  have hK32 : 32 / (K : ℝ) ≤ ε / 4 := by
    have : 32 / (K : ℝ) = (128 / (K : ℝ)) / 4 := by ring
    linarith only [this, hK_eps]
  have hsum4_nn : 0 ≤ (x ^ (293 / 625 : ℝ) / 8) * sum4 := le_trans (by positivity) hmain_ge
  have hcomb : (1 - ε / 2) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) ≤ Real.log (2 * x) * cnt := by
    nlinarith only [hsum_all, herr_le, hK32, hsum4_nn]
  have hcoeff_log : (1 - ε) * (1 + ε / 4) ≤ 1 - ε / 2 := by nlinarith only [hε, hε1]
  have h1' : Real.log (2 * x) * ((1 - ε) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4)) ≤
      Real.log (2 * x) * cnt := by
    have hsum4_div_nn : 0 ≤ (x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4 := by positivity
    have h1a : (1 - ε) * Real.log (2 * x) ≤ (1 - ε) * ((1 + ε / 4) * Real.log x) :=
      mul_le_mul_of_nonneg_left hlograt (by linarith only [hε1])
    calc Real.log (2 * x) * ((1 - ε) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4))
        = (1 - ε) * Real.log (2 * x) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4) := by ring
      _ ≤ (1 - ε) * ((1 + ε / 4) * Real.log x) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4) :=
          mul_le_mul_of_nonneg_right h1a hsum4_div_nn
      _ = ((1 - ε) * (1 + ε / 4)) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) := by field_simp
      _ ≤ (1 - ε / 2) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) :=
          mul_le_mul_of_nonneg_right hcoeff_log hsum4_nn
      _ ≤ Real.log (2 * x) * cnt := hcomb
  exact le_of_mul_le_mul_left h1' hlog2x_pos

private lemma box5_lower_from_H1
    (tau : ℕ → ℕ → ℕ)
    (h0 : ∀ n, tau 0 n = if n = 0 then 0 else 1)
    (hs : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d)
    (h1 : H1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∀ᶠ x : ℝ in atTop,
      let Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
      let Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
      let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
      let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
      let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
      (1 - ε) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
        ∑ u ∈ box4, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
          ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
        (((box5.filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card : ℕ) : ℝ) := by
  let K : ℕ := max 100 (⌈128 / ε⌉₊ + 1)
  have hK100 : 100 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_eps : 128 / (K : ℝ) ≤ ε := by
    have h1' : 128 / ε ≤ (K : ℝ) := by
      have := Nat.le_ceil (128 / ε)
      have h2 : ⌈128 / ε⌉₊ ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans this (by exact_mod_cast h2)
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ hε).mp h1'
    linarith
  let g : ℕ → ℝ := fun j => 1 + (j : ℝ) / (8 * (K : ℝ))
  let idxs := Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))
  let η : ℝ := ε / (100 * (8 * 16 ^ 4 : ℝ) * ((K : ℝ) ^ 4))
  have hη : 0 < η := by positivity
  have hall_boxes := all_subboxes_lower_ev h1 K hK100 η hη
  have hpp_ev := primePow_sq_eventually_le η hη
  have hlog_ratio : ∀ᶠ x : ℝ in atTop, Real.log (2 * x) ≤ (1 + ε / 4) * Real.log x := by
    have h1' := Real.tendsto_log_atTop.eventually_ge_atTop (4 / ε)
    filter_upwards [h1', eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have h4 : 1 ≤ (ε / 4) * Real.log x := by have := (div_le_iff₀ hε).mp hx; linarith
    linarith
  have hlog2x : ∀ᶠ x : ℝ in atTop, 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
    have hlogx : 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 2) hx; rwa [Real.log_exp] at this
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  filter_upwards [hall_boxes, hpp_ev, hlog_ratio, hlog2x,
    eventually_ge_atTop (max 64 (128 * (K : ℝ))),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1249 / 40000)).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1247 / 80000)).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 293 / 625)).eventually_ge_atTop (16 : ℝ)] with
    x hboxes hpp hlograt hlog2 hxbig hxr hxs hxm
  dsimp only at hboxes ⊢
  have hx64 : 64 ≤ x := le_trans (le_max_left _ _) hxbig
  have hx128K : 128 * (K : ℝ) ≤ x := le_trans (le_max_right _ _) hxbig
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  set Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
  set Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
  set box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  set box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpow_theta : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hpow1 : x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr => by have := (Finset.mem_Ioc.mp hr).1; omega
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs => by have := (Finset.mem_Ioc.mp hs).1; omega
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hbox5_eq :
      (((box5.filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card : ℕ) : ℝ) =
      ∑ u ∈ box4, (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ) := by
    have hnat : (box5.filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card =
        ∑ u ∈ box4, (Im.filter (fun n => (qf u * n + 1).Prime)).card := by
      have h1' : (box5.filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card =
          ((box4 ×ˢ Im).filter (fun p => (qf p.1 * p.2 + 1).Prime)).card := by
        refine Finset.card_bij (fun u _ => ((u.1, u.2.1, u.2.2.1, u.2.2.2.1), u.2.2.2.2)) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_product, box5, box4] at hu ⊢
          exact ⟨⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.1⟩, hu.1.2.2.2.2⟩, hu.2⟩
        · intro u₁ _ u₂ _ h
          simp only [Prod.mk.injEq] at h
          rcases u₁ with ⟨r₁, s₁, t₁, m₁, n₁⟩; rcases u₂ with ⟨r₂, s₂, t₂, m₂, n₂⟩
          simp only at h; rcases h with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
        · intro p hp
          refine ⟨(p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2), ?_, by rcases p with ⟨⟨_,_,_,_⟩,_⟩; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, box5, box4] at hp ⊢
          exact ⟨⟨hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2.1, hp.1.1.2.2.2, hp.1.2⟩, hp.2⟩
      rw [h1']; simp_rw [Finset.card_filter, Finset.sum_product]
    exact_mod_cast hnat
  have hpart_box4 : ∀ F : ℕ × ℕ × ℕ × ℕ → ℝ,
      ∑ u ∈ box4, F u =
        ∑ idx ∈ idxs,
          ∑ u ∈ Finset.Ioc ⌊g idx.1 * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (idx.1 + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
            (Finset.Ioc ⌊g idx.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
            (Finset.Ioc ⌊g idx.2.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
            Finset.Ioc ⌊g idx.2.2.2 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (idx.2.2.2 + 1) * x ^ (293 / 625 : ℝ)⌋₊)),
            F u := by
    intro F
    have hmon : ∀ (α : ℝ), ∀ j < K, ⌊g j * x ^ α⌋₊ ≤ ⌊g (j + 1) * x ^ α⌋₊ := by
      intro α j hj
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt (grid_bounds K hK100 j hj).2.1)
        (Real.rpow_nonneg (le_of_lt hx0) α))
    have hg0 : g 0 = 1 := by dsimp [g]; simp
    have hgK : g K = 9 / 8 := by dsimp [g]; field_simp; ring
    have hpart_I : ∀ (α : ℝ) (fn : ℕ → ℝ),
        ∑ n ∈ Finset.Ioc ⌊x ^ α⌋₊ ⌊(9 / 8 : ℝ) * x ^ α⌋₊, fn n =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc ⌊g j * x ^ α⌋₊ ⌊g (j + 1) * x ^ α⌋₊, fn n := by
      intro α fn
      have heq : Finset.Ioc ⌊x ^ α⌋₊ ⌊(9 / 8 : ℝ) * x ^ α⌋₊ =
          Finset.Ioc ⌊g 0 * x ^ α⌋₊ ⌊g K * x ^ α⌋₊ := by simp [hg0, hgK]
      rw [heq]
      exact sum_Ioc_partition K (fun j => ⌊g j * x ^ α⌋₊) (hmon α) fn
    exact sum_prod_partition_4 K _ _ _ _ Ir Is Is Im
      (hpart_I _) (hpart_I _) (hpart_I _) (hpart_I _) F
  have hsub_lb : ∀ idx ∈ idxs,
      let B := Finset.Ioc ⌊g idx.1 * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (idx.1 + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g idx.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g idx.2.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        Finset.Ioc ⌊g idx.2.2.2 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (idx.2.2.2 + 1) * x ^ (293 / 625 : ℝ)⌋₊))
      (1 - 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) *
        ∑ u ∈ B, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)) - 3 * η * x ≤
      Real.log (2 * x) * ∑ u ∈ B, (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ) := by
    intro idx hidx
    have hidx' := hidx
    simp only [idxs, Finset.mem_product, Finset.mem_range] at hidx'
    exact subbox_lower_pointwise tau h0 hs K hK100 x η hx64 hx128K hη hlog2 hpp
      idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 hidx'.1 hidx'.2.1 hidx'.2.2.1 hidx'.2.2.2 (hboxes idx hidx)
  have hsum_all := Finset.sum_le_sum hsub_lb
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  rw [← hpart_box4 (fun u => ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)),
      ← hpart_box4 (fun u => (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ))] at hsum_all
  have hidxs_card : (idxs.card : ℝ) = (K : ℝ) ^ 4 := by
    simp only [idxs, Finset.card_product, Finset.card_range, Nat.cast_mul]; ring
  rw [hidxs_card] at hsum_all
  set sum4 : ℝ := ∑ u ∈ box4, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)
  have hmain_ge : (1 / (8 * 16 ^ 4 : ℝ)) * x ≤ (x ^ (293 / 625 : ℝ) / 8) * sum4 :=
    box4_sum_lower x hx0 hxr hxs hxm
  have hsum4_nn' : 0 ≤ sum4 := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [← hbox5_eq] at hsum_all
  exact box5_lower_combine x ε η sum4 _ K hx64 hε hε1 hK100 hK_eps rfl hlograt hsum4_nn' hmain_ge hsum_all

private lemma subbox_rough_upper_pointwise
    (K : ℕ) (hK100 : 100 ≤ K) (x η : ℝ) (hx64 : 64 ≤ x) (hx128K : 128 * (K : ℝ) ≤ x)
    (jr js jt jm : ℕ) (hjr : jr < K) (hjs : js < K) (hjt : jt < K) (hjm : jm < K)
    (hbox_err :
      let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
      let Qlo := g jr * g js * g jt * g jm
      let Qhi := g (jr + 1) * g (js + 1) * g (jt + 1) * g (jm + 1)
      let c_lo := Qlo
      let c_hi := (9 / 8 : ℝ) * Qhi + 1 / (64 * (K : ℝ))
      let B := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
          (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)))
      |∑ u ∈ B,
        ((∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
            (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
            ArithmeticFunction.vonMangoldt n) -
          ((c_hi - c_lo) * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤
        2 * η * x) :
    let g := fun i : ℕ => 1 + (i : ℝ) / (8 * (K : ℝ))
    let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
    let B := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
      (Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
        (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)))
    Real.log x *
      ∑ u ∈ B, (((Im.filter (fun n => (u.1 * u.2.1 * u.2.2.1 * u.2.2.2 * n + 1).Prime)).card : ℕ) : ℝ) ≤
    (1 + 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) *
      ∑ u ∈ B, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
        ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) + 2 * η * x := by
  dsimp only at hbox_err ⊢
  have hx0 : 0 < x := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set g : ℕ → ℝ := fun i => 1 + (i : ℝ) / (8 * (K : ℝ))
  set Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
  set Irj := Finset.Ioc ⌊g jr * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (jr + 1) * x ^ (1249 / 40000 : ℝ)⌋₊
  set Isj := Finset.Ioc ⌊g js * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (js + 1) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Itj := Finset.Ioc ⌊g jt * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (jt + 1) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Imj := (Finset.Ioc ⌊g jm * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (jm + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
    (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
  set B := Irj ×ˢ (Isj ×ˢ (Itj ×ˢ Imj))
  set Qlo := g jr * g js * g jt * g jm
  set Qhi := g (jr + 1) * g (js + 1) * g (jt + 1) * g (jm + 1)
  set c_lo := Qlo
  set c_hi := (9 / 8 : ℝ) * Qhi + 1 / (64 * (K : ℝ))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpow_theta : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hpow1 : x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hgr := grid_bounds K hK100 jr hjr
  have hgs := grid_bounds K hK100 js hjs
  have hgt := grid_bounds K hK100 jt hjt
  have hgm := grid_bounds K hK100 jm hjm
  have hQlo1 : 1 ≤ Qlo := by
    have := prod4_le_prod4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgr.1 hgs.1 hgt.1 hgm.1
    dsimp [Qlo]; linarith
  have hQhi_le : Qhi ≤ (1 + 1 / (K : ℝ)) * Qlo := by
    have h1' := prod4_le_prod4
      (by linarith [hgr.1, hgr.2.1]) (by linarith [hgs.1, hgs.2.1])
      (by linarith [hgt.1, hgt.2.1]) (by linarith [hgm.1, hgm.2.1])
      hgr.2.2.2 hgs.2.2.2 hgt.2.2.2 hgm.2.2.2
    calc Qhi ≤ (1 + 1 / (8 * (K : ℝ))) ^ 4 * Qlo := by
          refine le_trans h1' (le_of_eq ?_); dsimp [Qlo]; ring
      _ ≤ (1 + 1 / (K : ℝ)) * Qlo := mul_le_mul_of_nonneg_right (grid_ratio_pow4 K hK100) (by linarith)
  have hpsi_ub :
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n ≤
      ((c_hi - c_lo) * x) * ∑ u ∈ B, (1 : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) + 2 * η * x := by
    have h1' := (abs_le.mp hbox_err).2
    rw [Finset.sum_sub_distrib] at h1'
    have hmain : ∑ u ∈ B, ((c_hi - c_lo) * x) / (Nat.totient (qf u) : ℝ) =
        ((c_hi - c_lo) * x) * ∑ u ∈ B, (1 : ℝ) / (Nat.totient (qf u) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
    linarith
  have hq_bounds : ∀ u ∈ B, Qlo * x ^ (332 / 625 : ℝ) < (qf u : ℝ) ∧ (qf u : ℝ) ≤ Qhi * x ^ (332 / 625 : ℝ) := by
    intro u hu
    simp only [B, Finset.mem_product, Irj, Isj, Itj, Imj, Finset.mem_filter, Finset.mem_Ioc] at hu
    constructor
    · have hr : g jr * x ^ (1249 / 40000 : ℝ) < (u.1 : ℝ) := (Nat.floor_lt (by positivity)).mp hu.1.1
      have hs' : g js * x ^ (1247 / 80000 : ℝ) < (u.2.1 : ℝ) := (Nat.floor_lt (by positivity)).mp hu.2.1.1
      have ht' : g jt * x ^ (1247 / 80000 : ℝ) < (u.2.2.1 : ℝ) := (Nat.floor_lt (by positivity)).mp hu.2.2.1.1
      have hm' : g jm * x ^ (293 / 625 : ℝ) < (u.2.2.2 : ℝ) := (Nat.floor_lt (by positivity)).mp hu.2.2.2.1.1
      have hmul := prod4_lt_prod4
        (by have := hgr.1; positivity) (by have := hgs.1; positivity)
        (by have := hgt.1; positivity) (by have := hgm.1; positivity) hr hs' ht' hm'
      dsimp [qf]; push_cast
      refine lt_of_eq_of_lt ?_ hmul
      rw [← hpow_theta]; dsimp [Qlo]; ring
    · have hr : (u.1 : ℝ) ≤ g (jr + 1) * x ^ (1249 / 40000 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hu.1.2
      have hs' : (u.2.1 : ℝ) ≤ g (js + 1) * x ^ (1247 / 80000 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hu.2.1.2
      have ht' : (u.2.2.1 : ℝ) ≤ g (jt + 1) * x ^ (1247 / 80000 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hu.2.2.1.2
      have hm' : (u.2.2.2 : ℝ) ≤ g (jm + 1) * x ^ (293 / 625 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hu.2.2.2.1.2
      have hmul := prod4_le_prod4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) hr hs' ht' hm'
      dsimp [qf]; push_cast
      refine le_trans hmul (le_of_eq ?_)
      rw [← hpow_theta]; dsimp [Qhi]; ring
  have hprime_le_psi :
      Real.log x * ∑ u ∈ B, (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ) ≤
      ∑ u ∈ B, ∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun n => n ≡ 1 [MOD qf u]),
        ArithmeticFunction.vonMangoldt n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have ⟨hq_lo, hq_hi⟩ := hq_bounds u hu
    have hq_real_pos : (0 : ℝ) < (qf u : ℝ) := lt_trans (by positivity) hq_lo
    have hq_pos : 0 < qf u := by exact_mod_cast hq_real_pos
    let fimg : ℕ → ℕ := fun n => qf u * n + 1
    have hinj : Set.InjOn fimg (Im.filter (fun n => (qf u * n + 1).Prime)) := by
      intro n₁ _ n₂ _ heq
      dsimp [fimg] at heq
      exact Nat.eq_of_mul_eq_mul_left hq_pos (by omega)
    have hsub : (Im.filter (fun n => (qf u * n + 1).Prime)).image fimg ⊆
        (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p ≡ 1 [MOD qf u]) := by
      intro p hp
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_filter, Im, Finset.mem_Ioc] at hn ⊢
      obtain ⟨⟨hnlo, hnhi⟩, _⟩ := hn
      have hn_gt : x ^ (293 / 625 : ℝ) < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hnlo
      have hn_le : (n : ℝ) ≤ (9 / 8 : ℝ) * x ^ (293 / 625 : ℝ) := (Nat.le_floor_iff (by positivity)).mp hnhi
      have hlo_p : c_lo * x < ((qf u * n + 1 : ℕ) : ℝ) := by
        push_cast
        have h1' : Qlo * x < (qf u : ℝ) * (n : ℝ) := by
          calc Qlo * x = Qlo * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by rw [hpow1]
            _ = (Qlo * x ^ (332 / 625 : ℝ)) * x ^ (293 / 625 : ℝ) := by ring
            _ < (qf u : ℝ) * (n : ℝ) :=
                mul_lt_mul'' hq_lo hn_gt (by positivity) (by positivity)
        dsimp [c_lo]; linarith
      have hhi_p : ((qf u * n + 1 : ℕ) : ℝ) ≤ c_hi * x := by
        push_cast
        have h1' : (qf u : ℝ) * (n : ℝ) ≤ (9 / 8 : ℝ) * Qhi * x := by
          calc (qf u : ℝ) * (n : ℝ)
              ≤ (Qhi * x ^ (332 / 625 : ℝ)) * ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)) :=
                mul_le_mul hq_hi hn_le (Nat.cast_nonneg _) (by positivity)
            _ = (9 / 8 : ℝ) * Qhi * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by ring
            _ = (9 / 8 : ℝ) * Qhi * x := by rw [hpow1]
        have h2' : (2 : ℝ) ≤ x / (64 * (K : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
        have hc : c_hi * x = (9 / 8 : ℝ) * Qhi * x + x / (64 * (K : ℝ)) := by dsimp [c_hi]; ring
        linarith
      refine ⟨⟨(Nat.floor_lt (by positivity)).mpr hlo_p, (Nat.le_floor_iff (by positivity)).mpr hhi_p⟩, ?_⟩
      change qf u * n + 1 ≡ 1 [MOD qf u]
      rw [Nat.ModEq, Nat.mul_add_mod]
    calc Real.log x * (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ)
        = ∑ _n ∈ Im.filter (fun n => (qf u * n + 1).Prime), Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ Im.filter (fun n => (qf u * n + 1).Prime), ArithmeticFunction.vonMangoldt (fimg n) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hpr : (fimg n).Prime := (Finset.mem_filter.mp hn).2
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
          have hnlo : x ^ (293 / 625 : ℝ) < (n : ℝ) :=
            (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          have hgt_x : x < (fimg n : ℝ) := by
            dsimp [fimg]; push_cast
            have h1' : Qlo * x < (qf u : ℝ) * (n : ℝ) := by
              calc Qlo * x = Qlo * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by rw [hpow1]
                _ = (Qlo * x ^ (332 / 625 : ℝ)) * x ^ (293 / 625 : ℝ) := by ring
                _ < (qf u : ℝ) * (n : ℝ) :=
                    mul_lt_mul'' hq_lo hnlo (by positivity) (by positivity)
            nlinarith only [h1', hQlo1, hx0]
          exact Real.log_le_log hx0 (le_of_lt hgt_x)
      _ = ∑ p ∈ (Im.filter (fun n => (qf u * n + 1).Prime)).image fimg,
            ArithmeticFunction.vonMangoldt p := (Finset.sum_image hinj).symm
      _ ≤ ∑ p ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter (fun p => p ≡ 1 [MOD qf u]),
            ArithmeticFunction.vonMangoldt p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hcoeff : c_hi - c_lo ≤ (1 + 32 / (K : ℝ)) * (Qlo / 8) := by
    have hKnn : 0 ≤ 1 / (K : ℝ) := by positivity
    have h1' : 1 / (64 * (K : ℝ)) ≤ (1 / (K : ℝ)) * Qlo := by
      have h64 : 1 / (64 * (K : ℝ)) ≤ 1 / (K : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hKpos]; linarith
      calc 1 / (64 * (K : ℝ)) ≤ 1 / (K : ℝ) := h64
        _ = (1 / (K : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (1 / (K : ℝ)) * Qlo := mul_le_mul_of_nonneg_left hQlo1 hKnn
    have h32 : 32 / (K : ℝ) = 32 * (1 / (K : ℝ)) := by ring
    dsimp [c_hi, c_lo]
    nlinarith only [hQhi_le, h1', hQlo1, h32, hKnn]
  have hmain_cmp :
      ((c_hi - c_lo) * x) * ∑ u ∈ B, (1 : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) ≤
      (1 + 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) *
        ∑ u ∈ B, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hq_lo := (hq_bounds u hu).1
    have hphi_nn : 0 ≤ (1 : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) := by positivity
    have hqmul : (c_hi - c_lo) * x ≤ (1 + 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (qf u : ℝ)) := by
      calc (c_hi - c_lo) * x
          ≤ ((1 + 32 / (K : ℝ)) * (Qlo / 8)) * x := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hx0)
        _ = ((1 + 32 / (K : ℝ)) * (Qlo / 8)) * (x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by
            rw [hpow1]
        _ = (1 + 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (Qlo * x ^ (332 / 625 : ℝ))) := by ring
        _ ≤ (1 + 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (qf u : ℝ)) := by
            have : 0 ≤ 1 + 32 / (K : ℝ) := by positivity
            have : 0 ≤ x ^ (293 / 625 : ℝ) / 8 := by positivity
            gcongr
    have h1' := mul_le_mul_of_nonneg_right hqmul hphi_nn
    calc ((c_hi - c_lo) * x) * (1 / (Nat.totient (qf u) : ℝ))
        ≤ ((1 + 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * (qf u : ℝ))) * (1 / (Nat.totient (qf u) : ℝ)) := h1'
      _ = (1 + 32 / (K : ℝ)) * (x ^ (293 / 625 : ℝ) / 8 * ((qf u : ℝ) / (Nat.totient (qf u) : ℝ))) := by ring
  linarith only [hpsi_ub, hprime_le_psi, hmain_cmp]

private lemma box5_rough_upper_from_H1
    (h1 : H1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) :
    ∀ᶠ x : ℝ in atTop,
      let Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
      let Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
      let Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
      let box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
      let box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
      (((box5.filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
          ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card : ℕ) : ℝ) ≤
        (1 + ε / 2) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
          ∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) +
        (ε / 4) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
          ∑ u ∈ box4, ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) := by
  let K : ℕ := max 100 (⌈128 / ε⌉₊ + 1)
  have hK100 : 100 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_eps : 128 / (K : ℝ) ≤ ε := by
    have h1' : 128 / ε ≤ (K : ℝ) := by
      have := Nat.le_ceil (128 / ε)
      have h2 : ⌈128 / ε⌉₊ ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact le_trans this (by exact_mod_cast h2)
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ hε).mp h1'
    linarith
  let g : ℕ → ℝ := fun j => 1 + (j : ℝ) / (8 * (K : ℝ))
  let idxs := Finset.range K ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range K))
  let η : ℝ := ε / (100 * (8 * 16 ^ 4 : ℝ) * ((K : ℝ) ^ 4))
  have hη : 0 < η := by positivity
  have hall_boxes : ∀ᶠ x : ℝ in atTop,
      ∀ idx ∈ idxs,
        let Qlo := g idx.1 * g idx.2.1 * g idx.2.2.1 * g idx.2.2.2
        let Qhi := g (idx.1 + 1) * g (idx.2.1 + 1) * g (idx.2.2.1 + 1) * g (idx.2.2.2 + 1)
        let c_lo := Qlo
        let c_hi := (9 / 8 : ℝ) * Qhi + 1 / (64 * (K : ℝ))
        let B := Finset.Ioc ⌊g idx.1 * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (idx.1 + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
          (Finset.Ioc ⌊g idx.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
          (Finset.Ioc ⌊g idx.2.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
          (Finset.Ioc ⌊g idx.2.2.2 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (idx.2.2.2 + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
            (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)))
        |∑ u ∈ B,
          ((∑ n ∈ (Finset.Ioc ⌊c_lo * x⌋₊ ⌊c_hi * x⌋₊).filter
              (fun n => n ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)]),
              ArithmeticFunction.vonMangoldt n) -
            ((c_hi - c_lo) * x) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ))| ≤
          2 * η * x := by
    rw [Filter.eventually_all_finset]
    intro idx hidx
    simp only [idxs, Finset.mem_product, Finset.mem_range] at hidx
    obtain ⟨hjr, hjs, hjt, hjm⟩ := hidx
    have hgr := grid_bounds K hK100 idx.1 hjr
    have hgs := grid_bounds K hK100 idx.2.1 hjs
    have hgt := grid_bounds K hK100 idx.2.2.1 hjt
    have hgm := grid_bounds K hK100 idx.2.2.2 hjm
    set Qlo := g idx.1 * g idx.2.1 * g idx.2.2.1 * g idx.2.2.2
    set Qhi := g (idx.1 + 1) * g (idx.2.1 + 1) * g (idx.2.2.1 + 1) * g (idx.2.2.2 + 1)
    have hQlo1 : 1 ≤ Qlo := by
      have := prod4_le_prod4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hgr.1 hgs.1 hgt.1 hgm.1
      dsimp [Qlo]; linarith
    have hQlo_lt_Qhi : Qlo < Qhi := prod4_lt_prod4
      (by linarith [hgr.1]) (by linarith [hgs.1]) (by linarith [hgt.1]) (by linarith [hgm.1])
      hgr.2.1 hgs.2.1 hgt.2.1 hgm.2.1
    have hQhi_le_pow : Qhi ≤ (9 / 8 : ℝ) ^ 4 := by
      have h1' := prod4_le_prod4
        (by linarith [hgr.1, hgr.2.1]) (by linarith [hgs.1, hgs.2.1])
        (by linarith [hgt.1, hgt.2.1]) (by linarith [hgm.1, hgm.2.1])
        hgr.2.2.1 hgs.2.2.1 hgt.2.2.1 hgm.2.2.1
      dsimp [Qhi]; linarith [show ((9 / 8 : ℝ) * (9 / 8) * (9 / 8) * (9 / 8)) = (9 / 8 : ℝ) ^ 4 by ring]
    have hclohi : Qlo < (9 / 8 : ℝ) * Qhi + 1 / (64 * (K : ℝ)) := by
      have : 0 < 1 / (64 * (K : ℝ)) := by positivity
      linarith
    have hchi2 : (9 / 8 : ℝ) * Qhi + 1 / (64 * (K : ℝ)) ≤ 2 := by
      have h1' : 1 / (64 * (K : ℝ)) ≤ 1 / 6400 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
        linarith
      have h2' : (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ 4 + 1 / 6400 ≤ 2 := by norm_num
      nlinarith
    exact H1_diff_interval h1 Qlo ((9 / 8 : ℝ) * Qhi + 1 / (64 * (K : ℝ)))
      (g idx.1) (g (idx.1 + 1)) (g idx.2.1) (g (idx.2.1 + 1))
      (g idx.2.2.1) (g (idx.2.2.1 + 1)) (g idx.2.2.2) (g (idx.2.2.2 + 1))
      hQlo1 hclohi hchi2 hgr.1 hgr.2.1 hgr.2.2.1 hgs.1 hgs.2.1 hgs.2.2.1
      hgt.1 hgt.2.1 hgt.2.2.1 hgm.1 hgm.2.1 hgm.2.2.1 true η hη
  filter_upwards [hall_boxes,
    eventually_ge_atTop (max 64 (128 * (K : ℝ))),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1249 / 40000)).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1247 / 80000)).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 293 / 625)).eventually_ge_atTop (16 : ℝ)] with
    x hboxes hxbig hxr hxs hxm
  dsimp only at hboxes ⊢
  have hx64 : 64 ≤ x := le_trans (le_max_left _ _) hxbig
  have hx128K : 128 * (K : ℝ) ≤ x := le_trans (le_max_right _ _) hxbig
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set Ir := Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊
  set Is := Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊
  set Im := Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊
  set ImR := Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
  set box4 := Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))
  set box4R := box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
  set box5 := Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))
  let qf : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hpow_theta : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) = x ^ (332 / 625 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have hpow1 : x ^ (332 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hIr_pos : ∀ r ∈ Ir, 0 < r := fun r hr => by have := (Finset.mem_Ioc.mp hr).1; omega
  have hIs_pos : ∀ s ∈ Is, 0 < s := fun s hs => by have := (Finset.mem_Ioc.mp hs).1; omega
  have hIm_pos : ∀ m ∈ Im, 0 < m := fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
  have hbox4R_eq : box4R = Ir ×ˢ (Is ×ˢ (Is ×ˢ ImR)) := by
    ext ⟨r, s, t, m⟩
    simp only [box4R, box4, ImR, Finset.mem_filter, Finset.mem_product]
    tauto
  have hN1_eq :
      (((box5.filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
        ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card : ℕ) : ℝ) =
      ∑ u ∈ box4R, (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ) := by
    have hnat : (box5.filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
        ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card =
        ∑ u ∈ box4R, (Im.filter (fun n => (qf u * n + 1).Prime)).card := by
      have h1' : (box5.filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
          ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card =
          ((box4R ×ˢ Im).filter (fun p => (qf p.1 * p.2 + 1).Prime)).card := by
        refine Finset.card_bij (fun u _ => ((u.1, u.2.1, u.2.2.1, u.2.2.2.1), u.2.2.2.2)) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_product, box5, box4R, box4] at hu ⊢
          exact ⟨⟨⟨⟨hu.1.1, hu.1.2.1, hu.1.2.2.1, hu.1.2.2.2.1⟩, hu.2.2⟩, hu.1.2.2.2.2⟩, hu.2.1⟩
        · intro u₁ _ u₂ _ h
          simp only [Prod.mk.injEq] at h
          rcases u₁ with ⟨r₁, s₁, t₁, m₁, n₁⟩; rcases u₂ with ⟨r₂, s₂, t₂, m₂, n₂⟩
          simp only at h; rcases h with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
        · intro p hp
          refine ⟨(p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2), ?_, by rcases p with ⟨⟨_,_,_,_⟩,_⟩; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, box5, box4R, box4] at hp ⊢
          exact ⟨⟨hp.1.1.1.1, hp.1.1.1.2.1, hp.1.1.1.2.2.1, hp.1.1.1.2.2.2, hp.1.2⟩, hp.2, hp.1.1.2⟩
      rw [h1']; simp_rw [Finset.card_filter, Finset.sum_product]
    exact_mod_cast hnat
  have hpart_box4R : ∀ F : ℕ × ℕ × ℕ × ℕ → ℝ,
      ∑ u ∈ box4R, F u =
        ∑ idx ∈ idxs,
          ∑ u ∈ Finset.Ioc ⌊g idx.1 * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (idx.1 + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
            (Finset.Ioc ⌊g idx.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
            (Finset.Ioc ⌊g idx.2.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
            (Finset.Ioc ⌊g idx.2.2.2 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (idx.2.2.2 + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
              (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q))),
            F u := by
    intro F
    have hmon : ∀ (α : ℝ), ∀ j < K, ⌊g j * x ^ α⌋₊ ≤ ⌊g (j + 1) * x ^ α⌋₊ := by
      intro α j hj
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt (grid_bounds K hK100 j hj).2.1)
        (Real.rpow_nonneg (le_of_lt hx0) α))
    have hg0 : g 0 = 1 := by dsimp [g]; simp
    have hgK : g K = 9 / 8 := by dsimp [g]; field_simp; ring
    have hpart_I : ∀ (α : ℝ) (fn : ℕ → ℝ),
        ∑ n ∈ Finset.Ioc ⌊x ^ α⌋₊ ⌊(9 / 8 : ℝ) * x ^ α⌋₊, fn n =
        ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc ⌊g j * x ^ α⌋₊ ⌊g (j + 1) * x ^ α⌋₊, fn n := by
      intro α fn
      have heq : Finset.Ioc ⌊x ^ α⌋₊ ⌊(9 / 8 : ℝ) * x ^ α⌋₊ =
          Finset.Ioc ⌊g 0 * x ^ α⌋₊ ⌊g K * x ^ α⌋₊ := by simp [hg0, hgK]
      rw [heq]
      exact sum_Ioc_partition K (fun j => ⌊g j * x ^ α⌋₊) (hmon α) fn
    have hpart_ImR : ∀ (fn : ℕ → ℝ),
        ∑ n ∈ ImR, fn n =
        ∑ j ∈ Finset.range K,
          ∑ n ∈ (Finset.Ioc ⌊g j * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (j + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
            (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q), fn n := by
      intro fn
      have heq : Im = Finset.Ioc ⌊g 0 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g K * x ^ (293 / 625 : ℝ)⌋₊ := by
        simp [Im, hg0, hgK]
      rw [show ImR = Im.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) from rfl, heq]
      exact sum_Ioc_filter_partition K (fun j => ⌊g j * x ^ (293 / 625 : ℝ)⌋₊) (hmon _) _ fn
    rw [hbox4R_eq]
    exact sum_prod_partition_4 K _ _ _ _ Ir Is Is ImR
      (hpart_I _) (hpart_I _) (hpart_I _) hpart_ImR F
  have hsub_ub : ∀ idx ∈ idxs,
      let B := Finset.Ioc ⌊g idx.1 * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊g (idx.1 + 1) * x ^ (1249 / 40000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g idx.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g idx.2.2.1 * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊g (idx.2.2.1 + 1) * x ^ (1247 / 80000 : ℝ)⌋₊ ×ˢ
        (Finset.Ioc ⌊g idx.2.2.2 * x ^ (293 / 625 : ℝ)⌋₊ ⌊g (idx.2.2.2 + 1) * x ^ (293 / 625 : ℝ)⌋₊).filter
          (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)))
      Real.log x * ∑ u ∈ B, (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ) ≤
        (1 + 32 / (K : ℝ)) * ((x ^ (293 / 625 : ℝ) / 8) *
          ∑ u ∈ B, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)) + 2 * η * x := by
    intro idx hidx
    have hidx' := hidx
    simp only [idxs, Finset.mem_product, Finset.mem_range] at hidx'
    exact subbox_rough_upper_pointwise K hK100 x η hx64 hx128K
      idx.1 idx.2.1 idx.2.2.1 idx.2.2.2 hidx'.1 hidx'.2.1 hidx'.2.2.1 hidx'.2.2.2 (hboxes idx hidx)
  have hsum_all := Finset.sum_le_sum hsub_ub
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  rw [← hpart_box4R (fun u => ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)),
      ← hpart_box4R (fun u => (((Im.filter (fun n => (qf u * n + 1).Prime)).card : ℕ) : ℝ))] at hsum_all
  have hidxs_card : (idxs.card : ℝ) = (K : ℝ) ^ 4 := by
    simp only [idxs, Finset.card_product, Finset.card_range, Nat.cast_mul]; ring
  rw [Finset.sum_const, nsmul_eq_mul, hidxs_card] at hsum_all
  set sum4 : ℝ := ∑ u ∈ box4, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)
  have hsum4_ge : (box4.card : ℝ) ≤ sum4 := by
    have hcard_eq : (box4.card : ℝ) = ∑ _u ∈ box4, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hu1 := (Finset.mem_product.mp hu).1
    have hu2 := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    have hqpos : 0 < qf u := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hIr_pos _ hu1) (hIs_pos _ hu2))
      (hIs_pos _ hu3)) (hIm_pos _ hu4)
    have hphi_pos : (0 : ℝ) < (Nat.totient (qf u) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
    rw [one_le_div hphi_pos]
    exact_mod_cast Nat.totient_le (qf u)
  have hmain_ge : (1 / (8 * 16 ^ 4 : ℝ)) * x ≤ (x ^ (293 / 625 : ℝ) / 8) * sum4 := by
    have hbox4_card : (box4.card : ℝ) = (Ir.card : ℝ) * (Is.card : ℝ) * (Is.card : ℝ) * (Im.card : ℝ) := by
      simp only [box4, Finset.card_product, Nat.cast_mul]; ring
    have hprod_ge : (x ^ (1249 / 40000 : ℝ) / 16) * (x ^ (1247 / 80000 : ℝ) / 16) *
        (x ^ (1247 / 80000 : ℝ) / 16) * (x ^ (293 / 625 : ℝ) / 16) ≤ (box4.card : ℝ) := by
      rw [hbox4_card]
      exact prod4_le_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
        (ioc_card_ge _ hxr) (ioc_card_ge _ hxs) (ioc_card_ge _ hxs) (ioc_card_ge _ hxm)
    calc (1 / (8 * 16 ^ 4 : ℝ)) * x
        = (x ^ (293 / 625 : ℝ) / 8) *
            ((x ^ (1249 / 40000 : ℝ) / 16) * (x ^ (1247 / 80000 : ℝ) / 16) *
              (x ^ (1247 / 80000 : ℝ) / 16) * (x ^ (293 / 625 : ℝ) / 16)) := by
          have : x ^ (293 / 625 : ℝ) * (x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
              x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ)) = x := by
            rw [hpow_theta, mul_comm, hpow1]
          field_simp; linarith
      _ ≤ (x ^ (293 / 625 : ℝ) / 8) * (box4.card : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ ≤ (x ^ (293 / 625 : ℝ) / 8) * sum4 :=
          mul_le_mul_of_nonneg_left hsum4_ge (by positivity)
  have herr_le : (K : ℝ) ^ 4 * (2 * η * x) ≤ (ε / 4) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) := by
    have h1' : (K : ℝ) ^ 4 * (2 * η * x) = (2 * ε / 100) * ((1 / (8 * 16 ^ 4 : ℝ)) * x) := by
      dsimp [η]; field_simp
    rw [h1']
    have : 0 ≤ (1 / (8 * 16 ^ 4 : ℝ)) * x := by positivity
    nlinarith only [hmain_ge, hε, this]
  have hK32 : 32 / (K : ℝ) ≤ ε / 2 := by
    have : 32 / (K : ℝ) = (128 / (K : ℝ)) / 4 := by ring
    linarith only [this, hK_eps, hε]
  have hsum4R_nn : 0 ≤ (x ^ (293 / 625 : ℝ) / 8) *
      ∑ u ∈ box4R, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
  have hmul_log :
      Real.log x * (((box5.filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
        ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card : ℕ) : ℝ) ≤
      (1 + ε / 2) * ((x ^ (293 / 625 : ℝ) / 8) *
        ∑ u ∈ box4R, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)) +
      (ε / 4) * ((x ^ (293 / 625 : ℝ) / 8) * sum4) := by
    rw [hN1_eq]
    nlinarith only [hsum_all, herr_le, hK32, hsum4R_nn]
  have hdiv : (((box5.filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
        ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card : ℕ) : ℝ) ≤
      ((1 + ε / 2) * ((x ^ (293 / 625 : ℝ) / 8) *
          ∑ u ∈ box4R, ((qf u : ℕ) : ℝ) / ((Nat.totient (qf u) : ℕ) : ℝ)) +
        (ε / 4) * ((x ^ (293 / 625 : ℝ) / 8) * sum4)) / Real.log x := by
    rw [le_div_iff₀ hlogx_pos, mul_comm]
    exact hmul_log
  refine le_trans hdiv (le_of_eq ?_)
  dsimp only [qf]
  field_simp

/- Section 4: Symmetry, Cauchy-Schwarz, and `main` -/

private lemma swap_mn_card (Ir Is Im : Finset ℕ) (x : ℝ) :
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
      (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
      ∃ q ∈ u.2.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card) =
    (((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
      (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
      ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card) := by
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
    (x L ε c₀ c₁ c_final : ℝ) (Ir Is Im : Finset ℕ)
    (hx64 : 64 ≤ x) (hc₀_pos : 0 < c₀) (hε_pos : 0 < ε)
    (hcomb_coeff : c₀ ≤ (1 - ε) - 2 * ((1 + ε / 2) * (L + ε / 2) + ε / 4))
    (hc₁_eq : c₁ = c₀ / (8 * 16 ^ 4 : ℝ))
    (hc_final_eq : c_final = c₁ ^ 2 / (2 ^ 25 : ℝ))
    (hpow1 : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x)
    (hlog2 : 1 + Real.log (2 * x) ≤ 2 * Real.log x)
    (hcr : x ^ (1249 / 40000 : ℝ) / 16 ≤ (Ir.card : ℝ))
    (hcs : x ^ (1247 / 80000 : ℝ) / 16 ≤ (Is.card : ℝ))
    (hcm : x ^ (293 / 625 : ℝ) / 16 ≤ (Im.card : ℝ))
    (hIr_mem : ∀ r ∈ Ir, x ^ (1249 / 40000 : ℝ) < (r : ℝ) ∧
      (r : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ) ∧ (r : ℝ) ≤ x ^ (0.2844 : ℝ))
    (hIs_mem : ∀ s ∈ Is, x ^ (1247 / 80000 : ℝ) < (s : ℝ) ∧
      (s : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) ∧ (s : ℝ) ≤ x ^ (0.2844 : ℝ))
    (hIm_mem : ∀ m ∈ Im, x ^ (293 / 625 : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (9 / 8 : ℝ) * x ^ (293 / 625 : ℝ))
    (hx1 : (1 - ε) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
        ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
      ((((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
        (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime)).card : ℕ) : ℝ))
    (hx2 : ((((Ir ×ˢ (Is ×ˢ (Is ×ˢ (Im ×ˢ Im)))).filter (fun u =>
          (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
          ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)).card : ℕ) : ℝ) ≤
        (1 + ε / 2) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
          ∑ u ∈ (Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) +
        (ε / 4) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
          ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)))
    (hx3 : ∑ u ∈ (Ir ×ˢ (Is ×ˢ (Is ×ˢ Im))).filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) ≤
        (L + ε / 2) * ∑ u ∈ Ir ×ˢ (Is ×ˢ (Is ×ˢ Im)),
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
            ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) :
    c_final * x / Real.log x ^ (26 : ℝ) ≤
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ (0.2844 : ℝ)}.ncard : ℕ) : ℝ) := by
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
    ∃ q ∈ u.2.2.2.1.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
  let N2 := box5.filter (fun u =>
    (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime ∧
    ∃ q ∈ u.2.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q)
  let Nprime := Nset.filter (fun u =>
    ∀ q ∈ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2).primeFactors, q ≤ ⌊x ^ (0.2844 : ℝ)⌋₊)
  let sum4 : ℝ := ∑ u ∈ box4,
    ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
      ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)
  let mainT : ℝ := (x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * sum4
  have hsum4_ge : (box4.card : ℝ) ≤ sum4 := by
    have hcard_eq : (box4.card : ℝ) = ∑ _u ∈ box4, (1 : ℝ) := by simp
    rw [hcard_eq]
    refine Finset.sum_le_sum (fun u hu => ?_)
    have hu1 := (Finset.mem_product.mp hu).1
    have hu2 := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    set d := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    have hd_pos : 0 < d :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hIr_pos _ hu1) (hIs_pos _ hu2)) (hIs_pos _ hu3)) (hIm_pos _ hu4)
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    rw [one_le_div hphi_pos]
    exact_mod_cast Nat.totient_le d
  have hmain_lb : (1 / (8 * 16 ^ 4 : ℝ)) * (x / Real.log x) ≤ mainT := by
    have hbox4_card : (box4.card : ℝ) = (Ir.card : ℝ) * (Is.card : ℝ) * (Is.card : ℝ) * (Im.card : ℝ) := by
      simp only [box4, Finset.card_product, Nat.cast_mul]; ring
    have hprod_ge : (x ^ (1249 / 40000 : ℝ) / 16) * (x ^ (1247 / 80000 : ℝ) / 16) *
        (x ^ (1247 / 80000 : ℝ) / 16) * (x ^ (293 / 625 : ℝ) / 16) ≤ (box4.card : ℝ) := by
      rw [hbox4_card]
      exact prod4_le_prod4 (by positivity) (by positivity) (by positivity) (by positivity) hcr hcs hcs hcm
    have hfac_nn : 0 ≤ x ^ (293 / 625 : ℝ) / (8 * Real.log x) := by positivity
    calc (1 / (8 * 16 ^ 4 : ℝ)) * (x / Real.log x)
        = (x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
            ((x ^ (1249 / 40000 : ℝ) / 16) * (x ^ (1247 / 80000 : ℝ) / 16) *
              (x ^ (1247 / 80000 : ℝ) / 16) * (x ^ (293 / 625 : ℝ) / 16)) := by
          field_simp; linarith
      _ ≤ (x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * (box4.card : ℝ) :=
          mul_le_mul_of_nonneg_left hprod_ge hfac_nn
      _ ≤ mainT := mul_le_mul_of_nonneg_left hsum4_ge hfac_nn
  have hmain_nn : 0 ≤ mainT := le_trans (by positivity) hmain_lb
  have hcover : Nset ⊆ Nprime ∪ (N1 ∪ N2) := by
    intro u hu
    by_cases hsm : ∀ q ∈ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2).primeFactors, q ≤ ⌊x ^ (0.2844 : ℝ)⌋₊
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hsm⟩)
    · push Not at hsm
      obtain ⟨q, hqmem, hqgt_fl⟩ := hsm
      have hqp : q.Prime := (Nat.mem_primeFactors.mp hqmem).1
      have hqdvd : q ∣ u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 := (Nat.mem_primeFactors.mp hqmem).2.1
      have hqgt : x ^ (0.2844 : ℝ) < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hqgt_fl
      have hubox : u ∈ box5 := (Finset.mem_filter.mp hu).1
      have huprime : (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1).Prime :=
        (Finset.mem_filter.mp hu).2
      have hu1 := (Finset.mem_product.mp hubox).1
      have hu2 := (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).1
      have hu3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).1
      have hu4 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).1
      have hu5 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).2
      have hq_not_r : ¬ q ∣ u.1 := fun hd => by
        have h1' : (q : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd (hIr_pos _ hu1) hd
        linarith [(hIr_mem _ hu1).2.2]
      have hq_not_s : ¬ q ∣ u.2.1 := fun hd => by
        have h1' : (q : ℝ) ≤ (u.2.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd (hIs_pos _ hu2) hd
        linarith [(hIs_mem _ hu2).2.2]
      have hq_not_t : ¬ q ∣ u.2.2.1 := fun hd => by
        have h1' : (q : ℝ) ≤ (u.2.2.1 : ℝ) := by exact_mod_cast Nat.le_of_dvd (hIs_pos _ hu3) hd
        linarith [(hIs_mem _ hu3).2.2]
      have hmn : q ∣ u.2.2.2.1 ∨ q ∣ u.2.2.2.2 := by
        rcases hqp.dvd_mul.mp hqdvd with hleft | hn
        · rcases hqp.dvd_mul.mp hleft with hleft2 | hm
          · rcases hqp.dvd_mul.mp hleft2 with hleft3 | ht
            · rcases hqp.dvd_mul.mp hleft3 with hr | hs'
              · exact absurd hr hq_not_r
              · exact absurd hs' hq_not_s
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
    have hN2_eq : N2.card = N1.card := swap_mn_card Ir Is Im x
    have hcard_r : (Nset.card : ℝ) - 2 * (N1.card : ℝ) ≤ (Nprime.card : ℝ) := by
      have hcr' : (Nset.card : ℝ) ≤ (Nprime.card : ℝ) + (N1.card : ℝ) + (N2.card : ℝ) := by
        exact_mod_cast hcard_le
      rw [hN2_eq] at hcr'; linarith
    have hN1_ub : (N1.card : ℝ) ≤ ((1 + ε / 2) * (L + ε / 2) + ε / 4) * mainT := by
      have hfac_nn : 0 ≤ x ^ (293 / 625 : ℝ) / (8 * Real.log x) := by positivity
      have hx3' : (x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
          (∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q),
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
              ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ)) ≤
          (L + ε / 2) * mainT := by
        calc _ ≤ (x ^ (293 / 625 : ℝ) / (8 * Real.log x)) * ((L + ε / 2) * sum4) :=
              mul_le_mul_of_nonneg_left hx3 hfac_nn
          _ = (L + ε / 2) * mainT := by dsimp [mainT]; ring
      calc (N1.card : ℝ)
          ≤ (1 + ε / 2) * ((x ^ (293 / 625 : ℝ) / (8 * Real.log x)) *
              (∑ u ∈ box4.filter (fun u => ∃ q ∈ u.2.2.2.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q),
                ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) /
                  ((Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ))) +
            (ε / 4) * mainT := hx2
        _ ≤ (1 + ε / 2) * ((L + ε / 2) * mainT) + (ε / 4) * mainT := by
            have : 0 ≤ 1 + ε / 2 := by linarith
            linarith [mul_le_mul_of_nonneg_left hx3' this]
        _ = ((1 + ε / 2) * (L + ε / 2) + ε / 4) * mainT := by ring
    calc c₁ * (x / Real.log x)
        = c₀ * ((1 / (8 * 16 ^ 4 : ℝ)) * (x / Real.log x)) := by rw [hc₁_eq]; ring
      _ ≤ c₀ * mainT := mul_le_mul_of_nonneg_left hmain_lb (le_of_lt hc₀_pos)
      _ ≤ ((1 - ε) - 2 * ((1 + ε / 2) * (L + ε / 2) + ε / 4)) * mainT :=
          mul_le_mul_of_nonneg_right hcomb_coeff hmain_nn
      _ = (1 - ε) * mainT - 2 * (((1 + ε / 2) * (L + ε / 2) + ε / 4) * mainT) := by ring
      _ ≤ (Nset.card : ℝ) - 2 * (N1.card : ℝ) := by linarith
      _ ≤ (Nprime.card : ℝ) := hcard_r
  let fprod : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ :=
    fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 + 1
  let Sfin : Finset ℕ := Nprime.image fprod
  have hSfin_sub : (Sfin : Set ℕ) ⊆
      {p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ (0.2844 : ℝ)} := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have huN : u ∈ Nset := (Finset.mem_filter.mp hu).1
    have huSm : ∀ q ∈ (u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2).primeFactors, q ≤ ⌊x ^ (0.2844 : ℝ)⌋₊ :=
      (Finset.mem_filter.mp hu).2
    have hubox : u ∈ box5 := (Finset.mem_filter.mp huN).1
    have hp_prime : (fprod u).Prime := (Finset.mem_filter.mp huN).2
    have hu1 := (Finset.mem_product.mp hubox).1
    have hu2 := (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).1
    have hu3 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).1
    have hu4 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).1
    have hu5 := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hubox).2).2).2).2
    have hprod_gt : x < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 : ℕ) : ℝ) := by
      push_cast; rw [← hpow1]
      have h4 := prod4_lt_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
        (hIr_mem _ hu1).1 (hIs_mem _ hu2).1 (hIs_mem _ hu3).1 (hIm_mem _ hu4).1
      exact mul_lt_mul'' h4 (hIm_mem _ hu5).1 (by positivity) (by positivity)
    have hprod_le : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 : ℕ) : ℝ) ≤ (9 / 8 : ℝ) ^ 5 * x := by
      push_cast
      have h4 := prod4_le_prod4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (hIr_mem _ hu1).2.1 (hIs_mem _ hu2).2.1 (hIs_mem _ hu3).2.1 (hIm_mem _ hu4).2
      have h5 := mul_le_mul h4 (hIm_mem _ hu5).2 (Nat.cast_nonneg _) (by positivity)
      calc (u.1 : ℝ) * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2
          ≤ _ := h5
        _ = (9 / 8 : ℝ) ^ 5 * (x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
            x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) * x ^ (293 / 625 : ℝ)) := by ring
        _ = (9 / 8 : ℝ) ^ 5 * x := by rw [hpow1]
    refine ⟨hp_prime, ?_, ?_, ?_⟩
    · simp only [fprod, Nat.cast_add, Nat.cast_one]; linarith
    · simp only [fprod, Nat.cast_add, Nat.cast_one]; nlinarith
    · intro q hqp hqdvd
      simp only [fprod, Nat.add_sub_cancel] at hqdvd
      have hprod_ne : u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 ≠ 0 := by
        have h1' : (0 : ℝ) < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2.1 * u.2.2.2.2 : ℕ) : ℝ) := by linarith
        exact_mod_cast ne_of_gt h1'
      have hqle_fl : q ≤ ⌊x ^ (0.2844 : ℝ)⌋₊ := huSm q (Nat.mem_primeFactors.mpr ⟨hqp, hqdvd, hprod_ne⟩)
      exact (Nat.le_floor_iff (by positivity)).mp hqle_fl
  have htarget_fin : {p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ (0.2844 : ℝ)}.Finite := by
    refine Set.Finite.subset (Set.finite_Iic ⌊2 * x⌋₊) ?_
    intro p hp; exact (Nat.le_floor_iff (by positivity)).mpr hp.2.2.1
  have hSfin_le_ncard : (Sfin.card : ℝ) ≤
      (({p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ x ^ (0.2844 : ℝ)}.ncard : ℕ) : ℝ) := by
    exact_mod_cast (by rw [← Set.ncard_coe_finset Sfin]; exact Set.ncard_le_ncard hSfin_sub htarget_fin)
  let Γ : ℕ → ℝ := fun p => ((Nprime.filter (fun u => fprod u = p)).card : ℝ)
  have hsum_Γ : ∑ p ∈ Sfin, Γ p = (Nprime.card : ℝ) := by
    have hnat : ∑ p ∈ Sfin, (Nprime.filter (fun u => fprod u = p)).card = Nprime.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u
        simp only [Finset.mem_biUnion, Sfin, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hu, _⟩ => hu, fun hu => ⟨fprod u, ⟨u, hu, rfl⟩, hu, rfl⟩⟩
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u h1' h2'; simp only [Finset.mem_filter] at h1' h2'
        exact hne (h1'.2.symm.trans h2'.2)
    dsimp [Γ]; exact_mod_cast hnat
  have hcs' : (Nprime.card : ℝ) ^ 2 ≤ (Sfin.card : ℝ) * ∑ p ∈ Sfin, Γ p ^ 2 := by
    rw [← hsum_Γ]; exact sq_sum_le_card_mul_sum_sq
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
        dsimp [fprod] at hu; omega
      have hcard_le : (Nprime.filter (fun u => fprod u = p)).card ≤ tau 4 (p - 1) :=
        le_trans (Finset.card_le_card hfib_sub)
          (card_box5_fiber_le tau htau0 htaus Ir Is Im hIr_pos hIs_pos hIm_pos (p - 1) hp1_ne)
      have hsq_nat : (Nprime.filter (fun u => fprod u = p)).card ^ 2 ≤ tau 24 (p - 1) := by
        calc (Nprime.filter (fun u => fprod u = p)).card ^ 2
            ≤ tau 4 (p - 1) ^ 2 := Nat.pow_le_pow_left hcard_le 2
          _ = tau 4 (p - 1) * tau 4 (p - 1) := sq _
          _ ≤ tau (4 * (4 + 1) + 4) (p - 1) := tau_mul_tau_le tau htau0 htaus 4 4 (p - 1)
          _ = tau 24 (p - 1) := rfl
      dsimp [Γ]; exact_mod_cast hsq_nat
    calc ∑ p ∈ Sfin, Γ p ^ 2
        ≤ ∑ p ∈ Sfin, (tau 24 (p - 1) : ℝ) := Finset.sum_le_sum hterm
      _ = ∑ k ∈ Sfin.image (fun p => p - 1), (tau 24 k : ℝ) := by
          symm; rw [Finset.sum_image]
          intro p₁ hp₁ p₂ hp₂ heq
          have h1' : 1 ≤ p₁ := (hSfin_sub (Finset.mem_coe.mpr hp₁)).1.one_lt.le
          have h2' : 1 ≤ p₂ := (hSfin_sub (Finset.mem_coe.mpr hp₂)).1.one_lt.le
          dsimp only at heq; omega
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
      have := Real.log_le_log hfl_pos hfl_le; linarith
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
          ≤ (Nprime.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hNprime_lb 2
        _ ≤ (Sfin.card : ℝ) * ∑ p ∈ Sfin, Γ p ^ 2 := hcs'
        _ ≤ (Sfin.card : ℝ) * ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) :=
            mul_le_mul_of_nonneg_left (le_trans hΓ_sq_le hdiv_ub) (Nat.cast_nonneg _)
    rw [show Real.log x ^ (26 : ℝ) = Real.log x ^ (26 : ℕ) by norm_cast]
    rw [div_le_iff₀ (by positivity)]
    have hdiv := (div_le_iff₀ hden_pos).mpr hsq_lb
    have heq : c_final * x = (c₁ * (x / Real.log x)) ^ 2 / ((2 ^ 25 : ℝ) * x * Real.log x ^ 24) * Real.log x ^ (26 : ℕ) := by
      rw [hc_final_eq]; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  exact le_trans hSfin_lb hSfin_le_ncard

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2.H2 := by
  intro h1 h2
  let tau : ℕ → ℕ → ℕ :=
    Nat.rec (fun n => if n = 0 then 0 else 1) (fun _ prev n => ∑ d ∈ n.divisors, prev d)
  have htau0 : ∀ n, tau 0 n = if n = 0 then 0 else 1 := fun _ => rfl
  have htaus : ∀ k n, tau (k + 1) n = ∑ d ∈ n.divisors, tau k d := fun _ _ => rfl
  set L : ℝ := Real.log ((293 / 625 : ℝ) / (0.2844 : ℝ))
  have hL_lt : L < 1 / 2 := by
    have hsq : ((293 / 625 : ℝ) / (0.2844 : ℝ)) ^ 2 < Real.exp 1 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hnum : ((293 / 625 : ℝ) / (0.2844 : ℝ)) ^ 2 < (2.7182818283 : ℝ) := by norm_num
      linarith
    have hpos : 0 < (293 / 625 : ℝ) / (0.2844 : ℝ) := by norm_num
    have hlt := Real.log_lt_log (by positivity) hsq
    rw [Real.log_pow, Real.log_exp] at hlt
    push_cast at hlt
    dsimp [L]
    linarith
  have hL_nn : 0 ≤ L := Real.log_nonneg (by norm_num)
  set ε : ℝ := min (1 / 10 : ℝ) ((1 - 2 * L) / 12)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 10 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - 2 * L) / 12 := min_le_right _ _
  set c₀ : ℝ := (1 - 2 * L) / 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hcomb_coeff : c₀ ≤ (1 - ε) - 2 * ((1 + ε / 2) * (L + ε / 2) + ε / 4) := by
    dsimp [c₀]; nlinarith
  set c₁ : ℝ := c₀ / (8 * 16 ^ 4 : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  set c_final : ℝ := c₁ ^ 2 / (2 ^ 25 : ℝ)
  have hc_final_pos : 0 < c_final := by positivity
  refine ⟨26, by norm_num, c_final, hc_final_pos, ?_⟩
  have hr_small : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ) ≤ x ^ (0.2844 : ℝ) := by
    have hdiff : (0 : ℝ) < (0.2844 : ℝ) - 1249 / 40000 := by norm_num
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hdiff).eventually_ge_atTop (9 / 8 : ℝ)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    calc (9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)
        ≤ x ^ ((0.2844 : ℝ) - 1249 / 40000) * x ^ (1249 / 40000 : ℝ) :=
          mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = x ^ (0.2844 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
  have hs_small : ∀ᶠ x : ℝ in atTop, (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) ≤ x ^ (0.2844 : ℝ) := by
    have hdiff : (0 : ℝ) < (0.2844 : ℝ) - 1247 / 80000 := by norm_num
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop hdiff).eventually_ge_atTop (9 / 8 : ℝ)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    calc (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)
        ≤ x ^ ((0.2844 : ℝ) - 1247 / 80000) * x ^ (1247 / 80000 : ℝ) :=
          mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = x ^ (0.2844 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf
  have hlog2x : ∀ᶠ x : ℝ in atTop, 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
    have hlogx : 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 2) hx
      rwa [Real.log_exp] at this
    rw [Real.log_mul (by norm_num) (ne_of_gt hx0)]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  filter_upwards [box5_lower_from_H1 tau htau0 htaus h1 ε hε_pos hε_le1,
    box5_rough_upper_from_H1 h1 ε hε_pos hε_le1,
    h2 (ε / 2) (by linarith),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1249 / 40000)).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1247 / 80000)).eventually_ge_atTop (16 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 293 / 625)).eventually_ge_atTop (16 : ℝ),
    hr_small, hs_small, hlog2x, eventually_ge_atTop (64 : ℝ)] with
    x hx1 hx2 hx3 hxr hxs hxm hrx hsx hlog2 hx64
  have hx0 : 0 < x := by linarith
  have hpow1 : x ^ (1249 / 40000 : ℝ) * x ^ (1247 / 80000 : ℝ) *
      x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ) * x ^ (293 / 625 : ℝ) = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  refine main_pointwise tau htau0 htaus x L ε c₀ c₁ c_final
    (Finset.Ioc ⌊x ^ (1249 / 40000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)⌋₊)
    (Finset.Ioc ⌊x ^ (1247 / 80000 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)⌋₊)
    (Finset.Ioc ⌊x ^ (293 / 625 : ℝ)⌋₊ ⌊(9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)⌋₊)
    hx64 hc₀_pos hε_pos hcomb_coeff rfl rfl hpow1 hlog2
    (ioc_card_ge _ hxr) (ioc_card_ge _ hxs) (ioc_card_ge _ hxm) ?_ ?_ ?_ hx1 hx2 hx3
  · intro r hr
    have hgt : x ^ (1249 / 40000 : ℝ) < (r : ℝ) := (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hr).1
    have hle : (r : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hr).2
    exact ⟨hgt, hle, le_trans hle hrx⟩
  · intro s hs
    have hgt : x ^ (1247 / 80000 : ℝ) < (s : ℝ) := (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hs).1
    have hle : (s : ℝ) ≤ (9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ) := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hs).2
    exact ⟨hgt, hle, le_trans hle hsx⟩
  · intro m hm
    exact ⟨(Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1,
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hm).2⟩

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1
