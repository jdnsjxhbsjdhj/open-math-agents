import OMAReductions.R_RiemannZetaValues_transcendental_three_R1

-- Proof of RiemannZetaValues.transcendental_three.R1.H2
-- Credit: @longvvy

/-!
# Irrationality of Apéry's constant `ζ(3)` (Apéry 1978, via Beukers 1979)

We prove `OMA.R_RiemannZetaValues_transcendental_three_R1.H2`:
`Irrational (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3)`.

The proof is completely self-contained in five short sections:
1. **Chebyshev's 12-identity bound on `lcm(1, ..., n)`**:
   Using `g12(m) = m - m/2 - m/3 - m/4 + m/12` (which is `≥ 0` for all `m : ℕ` and `= 1` for
   `1 ≤ m ≤ 3`) and elementary `log_le_sub_one_of_pos` bounds on `log(n!)`, we obtain
   `ψ(n) - ψ(n/4) ≤ ((5/6) log 2 + (1/4) log 3) * n + O(log n)`.
   Since `2^10 * 3^3 = 27648 < 35937 = 33^3`, strong induction yields
   `(Nat.lcmUpto n : ℝ) ^ 3 ≤ C * 33 ^ n` for some constant `C > 0`.
2. **Exact rational / `ζ(3)` evaluation of Beukers's moments**:
   For `r, s : ℕ`, define
   `J(r, s) = ∫_{(0,1)^3} x^r y^s / (1 - (1 - xy)z) dx dy dz`.
   Expanding `-log(xy) / (1 - xy) = ∑'_k (-log(xy)) (xy)^k` and applying Tonelli gives
   `J(r, s) = ∑'_k (1/((k+r+1)^2 (k+s+1)) + 1/((k+r+1)(k+s+1)^2))`.
   When `r = s`, this is `2 ζ(3) - 2 ∑_{m=1}^r 1/m^3`.
   When `r > s`, partial fractions telescope the series to `(1/(r-s)) ∑_{m=s+1}^r 1/m^2`.
   In both cases, `(lcmUpto n)^3 * J(r, s) ∈ ℤ + ℤ * ζ(3)` for all `r, s ≤ n`.
3. **Shifted Legendre polynomials and 1D integration by parts**:
   For `P_n(x) = ∑_{k=0}^n (-1)^k C(n, k) C(n+k, k) x^k = (1/n!) (d^n/dx^n)(x^n (1-x)^n)`,
   n-fold integration by parts gives
   `∫_0^1 P_n(x) / (a + b x) dx = ∫_0^1 x^n (1-x)^n b^n / (a + b x)^(n+1) dx`
   whenever `a + b x > 0` on `[0, 1]`.
4. **Beukers's triple integral identity**:
   Applying IBP in `x`, substituting `z = (1-w)/(1-(1-xy)w)`, and applying IBP in `y` yields
   `I_n := ∑_{r,s=0}^n c_n(r) c_n(s) J(r, s) = ∫_{(0,1)^3} (x(1-x)y(1-y)w(1-w))^n / (1-(1-xy)w)^(n+1)`.
5. **Pointwise bound and irrationality**:
   Two completing-the-square inequalities show
   `0 < x(1-x)y(1-y)w(1-w) / (1 - (1-xy)w) ≤ (√2 - 1)^4 = 17 - 12 √2` on `(0, 1)^3`,
   so `0 < I_n ≤ 2 ζ(3) * (17 - 12 √2)^n`.
   Since `33 * (17 - 12 √2) < 1`, if `ζ(3) = p / q` then `q * (lcmUpto n)^3 * I_n` is a
   strictly positive integer tending to `0`, contradiction.
-/

namespace OMA.P_RiemannZetaValues_transcendental_three_R1_H2

open MeasureTheory Finset Real Filter Topology
open ArithmeticFunction hiding log
open scoped Nat BigOperators

noncomputable def zeta3 : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3

lemma summable_inv_add_one_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ k) := by
  have h := Real.summable_one_div_nat_pow.mpr hk
  have hshift := h.comp_injective (Nat.succ_injective)
  refine hshift.congr fun n => ?_
  simp [Function.comp, Nat.cast_add, Nat.cast_one]

lemma summable_zeta3 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) :=
  summable_inv_add_one_pow (by norm_num)

lemma zeta3_pos : 0 < zeta3 := by
  have h0 : (0 : ℝ) < (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 3 := by norm_num
  have hle : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ 3 ≤ zeta3 :=
    summable_zeta3.le_tsum 0 (fun n _ => by positivity)
  linarith

/- ### Section 1: Chebyshev's 12-identity and `(lcmUpto n)^3 ≤ C * 33^n` -/

private def g12 (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 4 : ℕ) + (m / 12 : ℕ)

private lemma g12_nonneg (m : ℕ) : 0 ≤ g12 m := by
  unfold g12; omega

private lemma g12_cast (m : ℕ) :
    (g12 m : ℝ) = (m : ℝ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 4 : ℕ) + (m / 12 : ℕ) := by
  unfold g12; push_cast; rfl

private lemma g12_eq_one_of_le_three {m : ℕ} (h1 : 1 ≤ m) (h3 : m ≤ 3) : g12 m = 1 := by
  unfold g12; omega

private noncomputable def chebT (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, log (k : ℝ)

private lemma chebT_eq_sum_psi (n : ℕ) :
    chebT n = ∑ d ∈ Icc 1 n, (n / d : ℕ) * Λ d := by
  calc
    chebT n = ∑ k ∈ Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
      refine sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      have h := ArithmeticFunction.vonMangoldt_sum (n := k)
      rw [h]
    _ = ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 n, if d ∣ k then Λ d else 0 := by
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := (mem_Icc.mp hk).2
      have hkpos : 0 < k := (mem_Icc.mp hk).1
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hkpos, (Nat.le_of_dvd hkpos hd).trans hkn⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, hkpos.ne'⟩
    _ = ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if d ∣ k then Λ d else 0 := sum_comm
    _ = ∑ d ∈ Icc 1 n, ((Icc 1 n).filter (fun k => d ∣ k)).card * Λ d := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = ∑ d ∈ Icc 1 n, (n / d : ℕ) * Λ d := by
      refine sum_congr rfl fun d hd => ?_
      have hdpos : 0 < d := (mem_Icc.mp hd).1
      congr 2
      have hbij : ((Icc 1 n).filter (fun k => d ∣ k)).card = (Icc 1 (n / d)).card := by
        refine card_bij (fun k _ => k / d) ?_ ?_ ?_
        · intro k hk
          simp only [mem_filter, mem_Icc] at hk ⊢
          obtain ⟨⟨hk1, hkn⟩, ⟨m, rfl⟩⟩ := hk
          have hm1 : 1 ≤ m := by nlinarith
          have hmn : m ≤ n / d := (Nat.le_div_iff_mul_le hdpos).mpr (by linarith)
          rw [Nat.mul_div_cancel_left _ hdpos]
          exact ⟨hm1, hmn⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [mem_filter] at hk₁ hk₂
          have h1 := Nat.mul_div_cancel' hk₁.2
          have h2 := Nat.mul_div_cancel' hk₂.2
          calc k₁ = d * (k₁ / d) := h1.symm
            _ = d * (k₂ / d) := by rw [heq]
            _ = k₂ := h2
        · intro m hm
          simp only [mem_Icc] at hm
          refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hdpos⟩
          simp only [mem_filter, mem_Icc]
          refine ⟨⟨Nat.mul_pos hdpos hm.1, ?_⟩, dvd_mul_right d m⟩
          have := (Nat.le_div_iff_mul_le hdpos).mp hm.2
          linarith
      rw [hbij, Nat.card_Icc]
      exact Nat.add_sub_cancel (n / d) 1

private lemma chebT_div_eq_sum (n c : ℕ) :
    chebT (n / c) = ∑ d ∈ Icc 1 n, ((n / d) / c : ℕ) * Λ d := by
  rw [chebT_eq_sum_psi]
  have hsub : Icc 1 (n / c) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self n c)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm c d]
  · intro d hd hnot
    simp only [mem_Icc] at hd hnot
    have hgt : n / c < d := by omega
    have hzero : (n / d) / c = 0 := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hgt
    simp [hzero]

private lemma psi_sub_psi_div_four_le_cheb12 (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi (n / 4 : ℕ) ≤
      chebT n - chebT (n / 2) - chebT (n / 3) - chebT (n / 4) + chebT (n / 12) := by
  have hsum :
      chebT n - chebT (n / 2) - chebT (n / 3) - chebT (n / 4) + chebT (n / 12) =
      ∑ d ∈ Icc 1 n, (g12 (n / d) : ℝ) * Λ d := by
    rw [chebT_eq_sum_psi n,
      chebT_div_eq_sum n 2,
      chebT_div_eq_sum n 3,
      chebT_div_eq_sum n 4,
      chebT_div_eq_sum n 12]
    simp_rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [g12_cast]
    ring
  rw [hsum]
  have hpsi_eq : ∀ m : ℕ, Chebyshev.psi (m : ℝ) = ∑ d ∈ Icc 1 m, Λ d := by
    intro m
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, ← Icc_add_one_left_eq_Ioc, zero_add]
  rw [hpsi_eq n, hpsi_eq (n / 4)]
  have hsub : Icc 1 (n / 4) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self n 4)
  have hdiff : ∑ d ∈ Icc 1 n, Λ d - ∑ d ∈ Icc 1 (n / 4), Λ d =
      ∑ d ∈ Icc 1 n \ Icc 1 (n / 4), Λ d := by
    rw [← sum_sdiff hsub]; ring
  rw [hdiff]
  calc
    ∑ d ∈ Icc 1 n \ Icc 1 (n / 4), Λ d
        = ∑ d ∈ Icc 1 n \ Icc 1 (n / 4), (g12 (n / d) : ℝ) * Λ d := by
          refine sum_congr rfl fun d hd => ?_
          simp only [Finset.mem_sdiff, mem_Icc] at hd
          have hq1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd.1.1).mpr (by linarith [hd.1.2])
          have hq3 : n / d ≤ 3 := by
            by_contra h
            push Not at h
            have h4 : 4 * d ≤ n := by
              have := (Nat.le_div_iff_mul_le hd.1.1).mp (by omega : 4 ≤ n / d)
              linarith
            have : d ≤ n / 4 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr (by linarith)
            exact hd.2 ⟨hd.1.1, this⟩
          rw [g12_eq_one_of_le_three hq1 hq3]
          simp
    _ ≤ ∑ d ∈ Icc 1 n, (g12 (n / d) : ℝ) * Λ d := by
          refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun d _ _ => ?_
          exact mul_nonneg (by exact_mod_cast g12_nonneg (n / d)) vonMangoldt_nonneg

private lemma chebT_lower (m : ℕ) : (m : ℝ) * log (m : ℝ) - (m : ℝ) ≤ chebT m := by
  induction m with
  | zero => simp [chebT]
  | succ m ih =>
    have hstep : chebT (m + 1) = chebT m + log ((m : ℝ) + 1) := by
      unfold chebT
      rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      push_cast
      rfl
    rw [hstep]
    rcases m with _ | m
    · norm_num [chebT]
    · have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm)
      rw [Real.log_div hm1.ne' hm.ne'] at hlog
      have hmul : ((m + 1 : ℕ) : ℝ) * (log (((m + 1 : ℕ) : ℝ) + 1) - log ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hm.le
        have hrhs : ((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp [hm.ne']; ring
        linarith
      push_cast at ih hmul ⊢
      linarith

private lemma chebT_upper_exact (m : ℕ) (hm : 1 ≤ m) :
    chebT m ≤ (m : ℝ) * log (m : ℝ) - (m : ℝ) + log (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [chebT]
    · have hstep : chebT (m + 2) = chebT (m + 1) + log ((m : ℝ) + 2) := by
        unfold chebT
        rw [sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
        push_cast; ring_nf
      rw [hstep]
      have ih' := ih (by omega)
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
      rw [Real.log_div hm1.ne' hm2.ne'] at hlog
      have hmul : ((m + 2 : ℕ) : ℝ) * (log ((m + 1 : ℕ) : ℝ) - log ((m + 2 : ℕ) : ℝ)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hlog hm2.le
        have hrhs : ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1) = -1 := by
          field_simp [hm2.ne']; push_cast; ring
        linarith
      have h1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have h2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have h3 : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [h1, h2] at hmul
      rw [h1] at ih'
      rw [h3]
      linarith

private lemma chebT_upper (m : ℕ) :
    chebT m ≤ (m : ℝ) * log (m : ℝ) - (m : ℝ) + log ((m : ℝ) + 1) + 1 := by
  rcases m with _ | m
  · simp [chebT]
  · have h1 := chebT_upper_exact (m + 1) (by omega)
    have hmono : log ((m + 1 : ℕ) : ℝ) ≤ log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

private lemma stirling_shift_bound (x : ℝ) (c : ℕ) (hc : 1 ≤ c) (hx : (c : ℝ) ≤ x) :
    let m : ℕ := ⌊x / c⌋₊
    |(m : ℝ) * log (m : ℝ) - (m : ℝ) - ((x / c) * log (x / c) - (x / c))| ≤ log x + 1 := by
  intro m
  have hc_pos : (0 : ℝ) < c := by positivity
  have hxc_ge1 : (1 : ℝ) ≤ x / c := (one_le_div hc_pos).mpr hx
  have hx_ge1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have hm_ge1 : 1 ≤ m := Nat.one_le_floor_iff (x / c) |>.mpr hxc_ge1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_le : (m : ℝ) ≤ x / c := Nat.floor_le (by linarith)
  have hm_gt : x / c - 1 < (m : ℝ) := Nat.sub_one_lt_floor (x / c)
  have hxc_le_x : x / c ≤ x := div_le_self (by linarith) (by exact_mod_cast hc)
  have hlog_m_le : log (m : ℝ) ≤ log x := Real.log_le_log hm_pos (hm_le.trans hxc_le_x)
  have hlog_xc_le : log (x / c) ≤ log x := Real.log_le_log (by linarith) hxc_le_x
  have hlog_m_nonneg : 0 ≤ log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_ge1)
  have hlog_xc_nonneg : 0 ≤ log (x / c) := Real.log_nonneg hxc_ge1
  have hdiff_upper : (m : ℝ) * log (m : ℝ) - (m : ℝ) ≤ (x / c) * log (x / c) - (x / c) + 1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x / c) hm_pos)
    rw [Real.log_div (by linarith) hm_pos.ne'] at hlog
    have h1 : (m : ℝ) * log (x / c) - (m : ℝ) * log (m : ℝ) ≥ 0 := by
      have := Real.log_le_log hm_pos hm_le
      nlinarith
    have h2 : (m : ℝ) * log (x / c) ≤ (x / c) * log (x / c) := by nlinarith
    have h3 : (x / c) - (m : ℝ) ≤ 1 := by linarith
    linarith
  have hdiff_lower : (x / c) * log (x / c) - (x / c) ≤ (m : ℝ) * log (m : ℝ) - (m : ℝ) + log x + 1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x / c) hm_pos)
    rw [Real.log_div (by linarith) hm_pos.ne'] at hlog
    have hmul : (m : ℝ) * (log (x / c) - log (m : ℝ)) ≤ x / c - (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog hm_pos.le
      have hrhs : (m : ℝ) * ((x / c) / (m : ℝ) - 1) = x / c - (m : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
    have hsplit : (x / c) * log (x / c) - (m : ℝ) * log (m : ℝ) =
        (x / c - (m : ℝ)) * log (x / c) + (m : ℝ) * (log (x / c) - log (m : ℝ)) := by ring
    have hbound1 : (x / c - (m : ℝ)) * log (x / c) ≤ 1 * log x := by
      nlinarith
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma chebT_real_approx (n c : ℕ) (hc : 1 ≤ c) (hn : c ≤ n) :
    |chebT (n / c) - (((n : ℝ) / c) * log ((n : ℝ) / c) - (n : ℝ) / c)| ≤
      2 * log (n : ℝ) + 3 := by
  have hfloor : n / c = ⌊(n : ℝ) / c⌋₊ := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [hfloor]
  have hn_cast : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hst := stirling_shift_bound (n : ℝ) c hc hn_cast
  have hst' := abs_le.mp hst
  set m : ℕ := ⌊(n : ℝ) / c⌋₊
  have hc_pos : (0 : ℝ) < c := by positivity
  have hm_le_n : (m : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by exact_mod_cast hc))
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hc.trans hn
    linarith
  have hlog_m1 : log ((m : ℝ) + 1) ≤ log (n : ℝ) + 1 := by
    have hn_pos : (0 : ℝ) < n := by
      have : (1 : ℝ) ≤ c := by exact_mod_cast hc
      linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 1) hm1_le
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    have hlog2 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hlo := chebT_lower m
  have hup := chebT_upper m
  have hlog_n_nonneg : 0 ≤ log (n : ℝ) := by
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    exact Real.log_nonneg (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cheb12_upper (n : ℕ) (hn : 12 ≤ n) :
    Chebyshev.psi n - Chebyshev.psi (n / 4 : ℕ) ≤
      (log 33 / 4) * (n : ℝ) - (log 33 / 4 - ((5 / 6) * log 2 + (1 / 4) * log 3)) * (n : ℝ) +
        10 * log (n : ℝ) + 15 := by
  have h0 := psi_sub_psi_div_four_le_cheb12 n
  have h1 := abs_le.mp (chebT_real_approx n 1 (by norm_num) (by omega))
  have h2 := abs_le.mp (chebT_real_approx n 2 (by norm_num) (by omega))
  have h3 := abs_le.mp (chebT_real_approx n 3 (by norm_num) (by omega))
  have h4 := abs_le.mp (chebT_real_approx n 4 (by norm_num) (by omega))
  have h12 := abs_le.mp (chebT_real_approx n 12 (by norm_num) (by omega))
  have hn_pos : (0 : ℝ) < n := by positivity
  have halg :
      ((n : ℝ) / 1 * log ((n : ℝ) / 1) - (n : ℝ) / 1)
      - ((n : ℝ) / 2 * log ((n : ℝ) / 2) - (n : ℝ) / 2)
      - ((n : ℝ) / 3 * log ((n : ℝ) / 3) - (n : ℝ) / 3)
      - ((n : ℝ) / 4 * log ((n : ℝ) / 4) - (n : ℝ) / 4)
      + ((n : ℝ) / 12 * log ((n : ℝ) / 12) - (n : ℝ) / 12) =
      ((5 / 6) * log 2 + (1 / 4) * log 3) * (n : ℝ) := by
    rw [div_one,
      Real.log_div hn_pos.ne' (by norm_num),
      Real.log_div hn_pos.ne' (by norm_num),
      Real.log_div hn_pos.ne' (by norm_num),
      Real.log_div hn_pos.ne' (by norm_num)]
    have hlog4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog12 : log (12 : ℝ) = 2 * log 2 + log 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    rw [hlog4, hlog12]
    ring
  simp only [Nat.cast_one, Nat.cast_ofNat, Nat.div_one] at h1 h2 h3 h4 h12
  simp only [div_one] at halg
  have h1' := abs_le.mp (show |chebT n - ((n : ℝ) * log (n : ℝ) - (n : ℝ))| ≤ 2 * log (n : ℝ) + 3 from by
    simpa [Nat.cast_one, Nat.div_one, div_one] using chebT_real_approx n 1 (by norm_num) (by omega))
  linarith [h0, h1', h2, h3, h4, h12, halg]

private lemma A12_lt_log33_div_4 :
    (5 / 6 : ℝ) * log 2 + (1 / 4 : ℝ) * log 3 < log 33 / 4 := by
  have hpow : (2 : ℝ) ^ 10 * (3 : ℝ) ^ 3 < (33 : ℝ) ^ 3 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma psi_le_log33_div_3 :
    ∃ C : ℝ, ∀ n : ℕ, Chebyshev.psi (n : ℝ) ≤ (log 33 / 3) * (n : ℝ) + C := by
  set δ : ℝ := log 33 / 4 - ((5 / 6) * log 2 + (1 / 4) * log 3)
  have hδ : 0 < δ := sub_pos.mpr A12_lt_log33_div_4
  -- Choose threshold N ≥ 12 so that 10 * log n + 15 ≤ δ * n for all n ≥ N
  have hlim : Tendsto (fun x : ℝ => (10 * log x + 15) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => (15 : ℝ) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun x : ℝ => 10 * (log x / x) + 15 / x) atTop (𝓝 (10 * 0 + 0)) :=
      (h1.const_mul 10).add h2
    simpa [add_div, mul_div_assoc] using h3
  have hev : ∀ᶠ x : ℝ in atTop, (10 * log x + 15) / x < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  let N : ℕ := max 12 ⌈R⌉₊
  let C : ℝ := Chebyshev.psi (N : ℝ) + 1
  refine ⟨C, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · have hmono : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi (N : ℝ) :=
        Chebyshev.psi_mono (by exact_mod_cast hn.le)
      have hnonneg : 0 ≤ (log 33 / 3) * (n : ℝ) := by
        have : 0 ≤ log 33 := Real.log_nonneg (by norm_num)
        positivity
      linarith
    · push Not at hn
      have hn12 : 12 ≤ n := (le_max_left 12 ⌈R⌉₊).trans hn
      have hnR : R ≤ (n : ℝ) := by
        calc R ≤ ⌈R⌉₊ := Nat.le_ceil R
          _ ≤ (N : ℝ) := by exact_mod_cast le_max_right 12 ⌈R⌉₊
          _ ≤ (n : ℝ) := by exact_mod_cast hn
      have hfrac : (10 * log (n : ℝ) + 15) / (n : ℝ) < δ := hR (n : ℝ) hnR
      have hnpos : (0 : ℝ) < n := by positivity
      have hlin : 10 * log (n : ℝ) + 15 ≤ δ * (n : ℝ) := ((div_lt_iff₀ hnpos).mp hfrac).le
      have hcheb := cheb12_upper n hn12
      have hih := ih (n / 4) (Nat.div_lt_self (by omega) (by norm_num))
      have hdiv_le : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
        have hnat : 4 * (n / 4) ≤ n := Nat.mul_div_le n 4
        have hreal : (4 : ℝ) * (n / 4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hnat
        linarith
      have hlog33_pos : 0 ≤ log 33 := Real.log_nonneg (by norm_num)
      have hih2 : Chebyshev.psi ((n / 4 : ℕ) : ℝ) ≤ (log 33 / 3) * ((n : ℝ) / 4) + C := by
        have := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ log 33 / 3)
        linarith
      have halg_n : log 33 / 4 * (n : ℝ) + log 33 / 3 * ((n : ℝ) / 4) = log 33 / 3 * (n : ℝ) := by
        ring
      have hcheb' : Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 4 : ℕ) : ℝ) ≤
          log 33 / 4 * (n : ℝ) - δ * (n : ℝ) + 10 * log (n : ℝ) + 15 := hcheb
      linarith

private lemma lcmUpto_cube_le :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ((Nat.lcmUpto n : ℝ) ^ 3) ≤ K * (33 : ℝ) ^ n := by
  obtain ⟨C, hC⟩ := psi_le_log33_div_3
  refine ⟨Real.exp (3 * C), Real.exp_pos _, fun n => ?_⟩
  have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have hpsi : log (Nat.lcmUpto n : ℝ) = Chebyshev.psi (n : ℝ) :=
    (Chebyshev.psi_eq_log_lcmUpto n).symm
  have hbound : 3 * log (Nat.lcmUpto n : ℝ) ≤ (n : ℝ) * log 33 + 3 * C := by
    have := hC n
    linarith
  have hexp := Real.exp_le_exp.mpr hbound
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 33)] at hexp
  have hlhs : Real.exp (3 * log (Nat.lcmUpto n : ℝ)) = (Nat.lcmUpto n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hpos]
  rw [hlhs] at hexp
  linarith

/- ### Section 2: Exact evaluation of Beukers's moments `J(r, s)` -/

private noncomputable def unitMeas : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance : SigmaFinite unitMeas := by
  unfold unitMeas; infer_instance

private lemma denom_pos {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - (1 - x * y) * w := by
  have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
  have hxy_lt1 : x * y < 1 := mul_lt_one_of_nonneg_of_lt_one_left hx.1.le hx.2 hy.2.le
  nlinarith [hw.1, hw.2]

private lemma denom_pos_Icc {x y w : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hxy_pos : 0 < x * y) :
    0 < 1 - (1 - x * y) * w := by
  have hxy_le1 : x * y ≤ 1 := mul_le_one₀ hx.2 hy.1 hy.2
  nlinarith [hw.1, hw.2]

private lemma denom_pos_Icc_w {x y w : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - (1 - x * y) * w := by
  have hxy_nn : 0 ≤ x * y := mul_nonneg hx.1 hy.1
  have hxy_le1 : x * y ≤ 1 := mul_le_one₀ hx.2 hy.1 hy.2
  nlinarith [hw.1, hw.2]

private lemma unitMeas_integral_eq_interval (f : ℝ → ℝ) :
    ∫ x, f x ∂unitMeas = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitMeas, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

private lemma ae_unitMeas_prod3 :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂(unitMeas.prod (unitMeas.prod unitMeas)),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂unitMeas, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have h2 : ∀ᵐ q : ℝ × ℝ ∂(unitMeas.prod unitMeas),
      q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (by filter_upwards [h1] with x hx; filter_upwards [h1] with y hy; exact ⟨hx, hy⟩)
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))).mpr
    (by filter_upwards [h1] with x hx; filter_upwards [h2] with q hq; exact ⟨hx, hq⟩)

private lemma ae_unitMeas_prod2 :
    ∀ᵐ p : ℝ × ℝ ∂(unitMeas.prod unitMeas),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂unitMeas, x ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
    (by filter_upwards [h1] with x hx; filter_upwards [h1] with y hy; exact ⟨hx, hy⟩)

private lemma lintegral_pow_unitMeas (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (x ^ m) ∂unitMeas = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
  have hint : ∫ x in Set.Ioo (0 : ℝ) 1, x ^ m = 1 / ((m : ℝ) + 1) := by
    rw [show ∫ x in Set.Ioo (0 : ℝ) 1, x ^ m = ∫ x, x ^ m ∂unitMeas from rfl,
      unitMeas_integral_eq_interval, integral_pow]
    norm_num
  have h_int : Integrable (fun x : ℝ => x ^ m) unitMeas :=
    ((continuous_pow m).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have h_nn : 0 ≤ᵐ[unitMeas] fun x : ℝ => x ^ m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact pow_nonneg hx.1.le m
  rw [← hint, show ∫ x in Set.Ioo (0 : ℝ) 1, x ^ m = ∫ x, x ^ m ∂unitMeas from rfl,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int h_nn]

private lemma integral_neg_log_mul_pow_Icc (m : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ x in ε..1, (-log x) * x ^ m =
      1 / ((m : ℝ) + 1) ^ 2 - (ε ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - ε ^ (m + 1) * log ε / ((m : ℝ) + 1)) := by
  let F : ℝ → ℝ := fun x => x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - x ^ (m + 1) * log x / ((m : ℝ) + 1)
  have hderiv : ∀ x ∈ Set.uIcc ε 1, HasDerivAt F ((-log x) * x ^ m) x := by
    intro x hx
    rw [Set.uIcc_of_le hε1.le] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hε0 hx.1
    have hpow : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m : ℝ) + 1) * x ^ m) x := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (m + 1) x
    have hlog : HasDerivAt log x⁻¹ x := Real.hasDerivAt_log hxpos.ne'
    have h1 := hpow.div_const (((m : ℝ) + 1) ^ 2)
    have h2 := (hpow.mul hlog).div_const ((m : ℝ) + 1)
    refine (h1.sub h2).congr_deriv ?_
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm1, hxpos.ne']
    ring
  have hcont : ContinuousOn (fun x => (-log x) * x ^ m) (Set.uIcc ε 1) := by
    rw [Set.uIcc_of_le hε1.le]
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hε0 hx.1
    exact ((Real.continuousAt_log hxpos.ne').neg.mul (continuous_pow m).continuousAt).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  simp only [F, one_pow, log_one, mul_zero, zero_div, sub_zero]

private lemma lintegral_neg_log_mul_pow_unitMeas (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((-log x) * x ^ m) ∂unitMeas =
      ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) := by
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  have hε_lt1 : ∀ k, ε k < 1 := fun k => by
    dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hε_anti : Antitone ε := fun i j hij => by
    dsimp [ε]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
          |>.congr fun k => by simp
      exact h0
    · exact Eventually.of_forall hε_pos
  have hf_meas : Measurable (fun x : ℝ => ENNReal.ofReal ((-log x) * x ^ m)) :=
    ((Real.measurable_log.neg).mul (measurable_id.pow_const m)).ennreal_ofReal
  have hmono : ∀ k, ∫⁻ x in Set.Ioo (ε k) 1, ENNReal.ofReal ((-log x) * x ^ m) =
      ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2 -
        ((ε k) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - (ε k) ^ (m + 1) * log (ε k) / ((m : ℝ) + 1))) := by
    intro k
    rw [← integral_neg_log_mul_pow_Icc m (ε k) (hε_pos k) (hε_lt1 k),
      intervalIntegral.integral_of_le (hε_lt1 k).le,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · have hcont : ContinuousOn (fun x => (-log x) * x ^ m) (Set.Icc (ε k) 1) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le (hε_pos k) hx.1
        exact ((Real.continuousAt_log hxpos.ne').neg.mul (continuous_pow m).continuousAt).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hlog : log x ≤ 0 := Real.log_nonpos (lt_trans (hε_pos k) hx.1).le hx.2.le
      exact mul_nonneg (neg_nonneg.mpr hlog) (pow_nonneg (lt_trans (hε_pos k) hx.1).le m)
  have hunion : Set.Ioo (0 : ℝ) 1 = ⋃ k : ℕ, Set.Ioo (ε k) 1 := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
      refine ⟨k, ?_, hx1⟩
      dsimp [ε]
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hx0).mp hk
      linarith
    · rintro ⟨k, hx0, hx1⟩
      exact ⟨lt_trans (hε_pos k) hx0, hx1⟩
  have hset_mono : Monotone (fun k : ℕ => Set.Ioo (ε k) 1) := fun i j hij x hx =>
    ⟨lt_of_le_of_lt (hε_anti hij) hx.1, hx.2⟩
  have htend_lhs :
      Tendsto (fun k : ℕ => ∫⁻ x in Set.Ioo (ε k) 1, ENNReal.ofReal ((-log x) * x ^ m))
        atTop (𝓝 (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-log x) * x ^ m))) := by
    let g : ℕ → ℝ → ENNReal := fun k => (Set.Ioo (ε k) 1).indicator (fun x => ENNReal.ofReal ((-log x) * x ^ m))
    have hg_meas : ∀ k, Measurable (g k) := fun k => hf_meas.indicator measurableSet_Ioo
    have hg_mono : Monotone g := fun i j hij x => by
      dsimp [g]
      by_cases hx : x ∈ Set.Ioo (ε i) 1
      · have hx' : x ∈ Set.Ioo (ε j) 1 := hset_mono hij hx
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · simp [Set.indicator_of_notMem hx]
    have hsup_eq : ∀ x, (⨆ k, g k x) = (Set.Ioo (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((-log x) * x ^ m)) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        have hx' : x ∈ ⋃ k, Set.Ioo (ε k) 1 := hunion ▸ hx
        obtain ⟨k0, hk0⟩ := Set.mem_iUnion.mp hx'
        refine le_antisymm (iSup_le fun k => by
          dsimp [g]; by_cases h : x ∈ Set.Ioo (ε k) 1
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]) ?_
        calc ENNReal.ofReal ((-log x) * x ^ m) = g k0 x := by simp [g, Set.indicator_of_mem hk0]
          _ ≤ ⨆ k, g k x := le_iSup (fun k => g k x) k0
      · rw [Set.indicator_of_notMem hx]
        refine le_antisymm (iSup_le fun k => ?_) bot_le
        have hnot : x ∉ Set.Ioo (ε k) 1 := fun h => hx (hunion.symm ▸ Set.mem_iUnion.mpr ⟨k, h⟩)
        simp [g, Set.indicator_of_notMem hnot]
    have heq_k : ∀ k, ∫⁻ x in Set.Ioo (ε k) 1, ENNReal.ofReal ((-log x) * x ^ m) = ∫⁻ x, g k x :=
      fun k => (lintegral_indicator measurableSet_Ioo _).symm
    have heq_lim : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((-log x) * x ^ m) = ∫⁻ x, ⨆ k, g k x := by
      rw [← lintegral_indicator measurableSet_Ioo]
      exact lintegral_congr fun x => (hsup_eq x).symm
    simp_rw [heq_k, heq_lim, lintegral_iSup hg_meas hg_mono]
    exact tendsto_atTop_iSup (fun i j hij => lintegral_mono (hg_mono hij))
  have hlim_err :
      Tendsto (fun k : ℕ =>
        (ε k) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - (ε k) ^ (m + 1) * log (ε k) / ((m : ℝ) + 1))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (ε k) ^ (m + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto ε atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε_lim
      simpa [zero_pow (Nat.succ_ne_zero m)] using h0.pow (m + 1)
    have h2 : Tendsto (fun k : ℕ => (ε k) ^ (m + 1) * log (ε k)) atTop (𝓝 0) := by
      have hr := _root_.tendsto_log_mul_rpow_nhdsGT_zero (r := ((m + 1 : ℕ) : ℝ)) (by positivity)
      have hc := hr.comp hε_lim
      refine hc.congr fun k => ?_
      simp only [Function.comp_apply, Real.rpow_natCast, mul_comm]
    simpa using (h1.div_const (((m : ℝ) + 1) ^ 2)).sub (h2.div_const ((m : ℝ) + 1))
  have htend_rhs :
      Tendsto (fun k : ℕ =>
        ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2 -
          ((ε k) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - (ε k) ^ (m + 1) * log (ε k) / ((m : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2))) := by
    have hsub : Tendsto (fun k : ℕ =>
        1 / ((m : ℝ) + 1) ^ 2 -
          ((ε k) ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - (ε k) ^ (m + 1) * log (ε k) / ((m : ℝ) + 1)))
        atTop (𝓝 (1 / ((m : ℝ) + 1) ^ 2)) := by
      simpa using tendsto_const_nhds.sub hlim_err
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  simp_rw [hmono] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma lintegral_inv_one_sub_mul_unitMeas {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ z, ENNReal.ofReal (1 / (1 - (1 - x * y) * z)) ∂unitMeas =
      ENNReal.ofReal ((-log (x * y)) / (1 - x * y)) := by
  set a : ℝ := 1 - x * y
  have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
  have hxy_lt1 : x * y < 1 := mul_lt_one_of_nonneg_of_lt_one_left hx.1.le hx.2 hy.2.le
  have ha_pos : 0 < a := by linarith
  have ha_lt1 : a < 1 := by linarith
  have hint : ∫ z in (0 : ℝ)..1, 1 / (1 - a * z) = (-log (x * y)) / (1 - x * y) := by
    let F : ℝ → ℝ := fun z => -(1 / a) * log (1 - a * z)
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 / (1 - a * z)) z := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num)] at hz
      have hden_pos : 0 < 1 - a * z := by nlinarith [hz.1, hz.2]
      have hlin : HasDerivAt (fun t : ℝ => 1 - a * t) (-a) z :=
        ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).const_mul a)).congr_deriv (by ring)
      have hlog := hlin.log hden_pos.ne'
      refine (hlog.const_mul (-(1 / a))).congr_deriv ?_
      field_simp [ha_pos.ne', hden_pos.ne']
    have hcont : ContinuousOn (fun z : ℝ => 1 / (1 - a * z)) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      intro z hz
      have hden_pos : 0 < 1 - a * z := by nlinarith [hz.1, hz.2]
      exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        hden_pos.ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp [F]
    rw [mul_one, mul_zero, sub_zero, log_one, mul_zero, sub_zero]
    have h1a : 1 - a = x * y := by dsimp [a]; ring
    rw [h1a]
    dsimp [a]
    ring
  have hIoo : ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - a * z) = (-log (x * y)) / (1 - x * y) := by
    rw [show ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - a * z) = ∫ z, 1 / (1 - a * z) ∂unitMeas from rfl,
      unitMeas_integral_eq_interval, hint]
  have h_int : Integrable (fun z : ℝ => 1 / (1 - a * z)) unitMeas := by
    have hcont : ContinuousOn (fun z : ℝ => 1 / (1 - a * z)) (Set.Icc (0 : ℝ) 1) := by
      intro z hz
      have hden_pos : 0 < 1 - a * z := by nlinarith [hz.1, hz.2]
      exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        hden_pos.ne').continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_nn : 0 ≤ᵐ[unitMeas] fun z : ℝ => 1 / (1 - a * z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hden_pos : 0 < 1 - a * z := by nlinarith [hz.1, hz.2]
    exact div_nonneg (by norm_num) hden_pos.le
  rw [← hIoo, show ∫ z in Set.Ioo (0 : ℝ) 1, 1 / (1 - a * z) = ∫ z, 1 / (1 - a * z) ∂unitMeas from rfl,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int h_nn]

private lemma moment_term_summable (r s : ℕ) :
    Summable (fun k : ℕ =>
      (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) ^ 2 * ((k + s + 1 : ℕ) : ℝ)) +
      (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (summable_zeta3.mul_left 2)
  have h1 : (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) ^ 2 * ((k + s + 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / ((k : ℝ) + 1) ^ 3 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hr : (k : ℝ) + 1 ≤ ((k + r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + r + 1)
    have hs : (k : ℝ) + 1 ≤ ((k + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + s + 1)
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k + r + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by ring
      _ ≤ ((k + r + 1 : ℕ) : ℝ) ^ 2 * ((k + s + 1 : ℕ) : ℝ) := by gcongr
  have h2 : (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) ^ 2) ≤
      (1 : ℝ) / ((k : ℝ) + 1) ^ 3 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hr : (k : ℝ) + 1 ≤ ((k + r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + r + 1)
    have hs : (k : ℝ) + 1 ≤ ((k + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + s + 1)
    have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((k + s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    calc ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by ring
      _ ≤ ((k + r + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) ^ 2 := by gcongr
  linarith

private noncomputable def momentJ (r s : ℕ) : ℝ :=
  ∑' k : ℕ,
    ((1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) ^ 2 * ((k + s + 1 : ℕ) : ℝ)) +
     (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) ^ 2))

private lemma momentJ_eq_lintegral (r s : ℕ) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z,
      ENNReal.ofReal (x ^ r * y ^ s / (1 - (1 - x * y) * z)) ∂unitMeas ∂unitMeas ∂unitMeas =
    ENNReal.ofReal (momentJ r s) := by
  have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ z, ENNReal.ofReal (x ^ r * y ^ s / (1 - (1 - x * y) * z)) ∂unitMeas =
      ENNReal.ofReal (x ^ r * y ^ s * ((-log (x * y)) / (1 - x * y))) := by
    intro x hx y hy
    have hpull : ∀ z : ℝ,
        ENNReal.ofReal (x ^ r * y ^ s / (1 - (1 - x * y) * z)) =
        ENNReal.ofReal (x ^ r * y ^ s) * ENNReal.ofReal (1 / (1 - (1 - x * y) * z)) := by
      intro z
      rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hx.1.le r) (pow_nonneg hy.1.le s))]
      congr 1; ring
    simp_rw [hpull]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_one_sub_mul_unitMeas hx hy,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hx.1.le r) (pow_nonneg hy.1.le s))]
  have hxy_congr :
      ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (x ^ r * y ^ s / (1 - (1 - x * y) * z))
          ∂unitMeas ∂unitMeas ∂unitMeas =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (x ^ r * y ^ s * ((-log (x * y)) / (1 - x * y)))
          ∂unitMeas ∂unitMeas := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hinner x hx y hy
  rw [hxy_congr]
  have hseries : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (x ^ r * y ^ s * ((-log (x * y)) / (1 - x * y))) =
      ∑' k : ℕ,
        (ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (y ^ (k + s)) +
         ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal ((-log y) * y ^ (k + s))) := by
    intro x hx y hy
    have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
    have hxy_lt1 : x * y < 1 := mul_lt_one_of_nonneg_of_lt_one_left hx.1.le hx.2 hy.2.le
    have hgeom : (1 - x * y)⁻¹ = ∑' k : ℕ, (x * y) ^ k :=
      (tsum_geometric_of_lt_one hxy_pos.le hxy_lt1).symm
    have hsum : Summable (fun k : ℕ => (x * y) ^ k) :=
      summable_geometric_of_lt_one hxy_pos.le hxy_lt1
    have hlog_xy : -log (x * y) = (-log x) + (-log y) := by
      rw [Real.log_mul hx.1.ne' hy.1.ne']; ring
    have heq :
        x ^ r * y ^ s * ((-log (x * y)) / (1 - x * y)) =
        ∑' k : ℕ,
          ((-log x) * x ^ (k + r) * y ^ (k + s) + x ^ (k + r) * ((-log y) * y ^ (k + s))) := by
      rw [div_eq_mul_inv, hgeom, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [hlog_xy, mul_pow, pow_add, pow_add]
      ring
    rw [heq]
    have hterm_nonneg : ∀ k : ℕ,
        0 ≤ (-log x) * x ^ (k + r) * y ^ (k + s) + x ^ (k + r) * ((-log y) * y ^ (k + s)) := by
      intro k
      have hlx : 0 ≤ -log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
      have hly : 0 ≤ -log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)
      exact add_nonneg (mul_nonneg (mul_nonneg hlx (pow_nonneg hx.1.le _)) (pow_nonneg hy.1.le _))
        (mul_nonneg (pow_nonneg hx.1.le _) (mul_nonneg hly (pow_nonneg hy.1.le _)))
    have hterm_sum : Summable (fun k : ℕ =>
        (-log x) * x ^ (k + r) * y ^ (k + s) + x ^ (k + r) * ((-log y) * y ^ (k + s))) := by
      have := hsum.mul_left (x ^ r * y ^ s * (-log (x * y)))
      refine this.congr fun k => ?_
      rw [hlog_xy, mul_pow, pow_add, pow_add]; ring
    rw [ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hterm_sum]
    refine tsum_congr fun k => ?_
    have hlx : 0 ≤ -log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    have hly : 0 ≤ -log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)
    have hp1 : 0 ≤ (-log x) * x ^ (k + r) := mul_nonneg hlx (pow_nonneg hx.1.le _)
    have hp2 : 0 ≤ y ^ (k + s) := pow_nonneg hy.1.le _
    have hp3 : 0 ≤ x ^ (k + r) := pow_nonneg hx.1.le _
    have hp4 : 0 ≤ (-log y) * y ^ (k + s) := mul_nonneg hly (pow_nonneg hy.1.le _)
    rw [ENNReal.ofReal_add (mul_nonneg hp1 hp2) (mul_nonneg hp3 hp4),
      ENNReal.ofReal_mul hp1, ENNReal.ofReal_mul hp3]
  have hswap :
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (x ^ r * y ^ s * ((-log (x * y)) / (1 - x * y)))
          ∂unitMeas ∂unitMeas =
      ∫⁻ x, ∫⁻ y, ∑' k : ℕ,
        (ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (y ^ (k + s)) +
         ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal ((-log y) * y ^ (k + s)))
          ∂unitMeas ∂unitMeas := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hseries x hx y hy
  rw [hswap]
  have hmeas_y : ∀ k : ℕ, ∀ x : ℝ, Measurable (fun y : ℝ =>
      ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (y ^ (k + s)) +
      ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal ((-log y) * y ^ (k + s))) := fun k x =>
    Measurable.add
      (measurable_const.mul ((measurable_id.pow_const (k + s)).ennreal_ofReal))
      (measurable_const.mul (((Real.measurable_log.neg).mul (measurable_id.pow_const (k + s))).ennreal_ofReal))
  have hmeas_x : ∀ k : ℕ, Measurable (fun x : ℝ =>
      ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1)) +
      ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1) ^ 2)) := fun k =>
    Measurable.add
      ((((Real.measurable_log.neg).mul (measurable_id.pow_const (k + r))).ennreal_ofReal).mul measurable_const)
      (((measurable_id.pow_const (k + r)).ennreal_ofReal).mul measurable_const)
  calc
    ∫⁻ x, ∫⁻ y, ∑' k : ℕ,
        (ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (y ^ (k + s)) +
         ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal ((-log y) * y ^ (k + s)))
          ∂unitMeas ∂unitMeas
        = ∫⁻ x, ∑' k : ℕ,
          (ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1)) +
           ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1) ^ 2))
            ∂unitMeas := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
          rw [lintegral_tsum (fun k => (hmeas_y k x).aemeasurable)]
          refine tsum_congr fun k => ?_
          have hm1 : Measurable (fun y : ℝ =>
              ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (y ^ (k + s))) :=
            measurable_const.mul ((measurable_id.pow_const (k + s)).ennreal_ofReal)
          rw [lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_pow_unitMeas, lintegral_neg_log_mul_pow_unitMeas]
    _ = ∑' k : ℕ, ∫⁻ x,
          (ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1)) +
           ENNReal.ofReal (x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1) ^ 2))
            ∂unitMeas := lintegral_tsum (fun k => (hmeas_x k).aemeasurable)
    _ = ∑' k : ℕ, ENNReal.ofReal
          ((1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) ^ 2 * ((k + s + 1 : ℕ) : ℝ)) +
           (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) ^ 2)) := by
          refine tsum_congr fun k => ?_
          have hm1 : Measurable (fun x : ℝ =>
              ENNReal.ofReal ((-log x) * x ^ (k + r)) * ENNReal.ofReal (1 / (((k + s : ℕ) : ℝ) + 1))) :=
            (((Real.measurable_log.neg).mul (measurable_id.pow_const (k + r))).ennreal_ofReal).mul measurable_const
          rw [lintegral_add_left hm1,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
            lintegral_neg_log_mul_pow_unitMeas, lintegral_pow_unitMeas,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have ha : ((k + r + 1 : ℕ) : ℝ) = ((k + r : ℕ) : ℝ) + 1 := by push_cast; ring
          have hb : ((k + s + 1 : ℕ) : ℝ) = ((k + s : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [ha, hb]
          have hpa : ((k + r : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          have hpb : ((k + s : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpa, hpb]
    _ = ENNReal.ofReal (momentJ r s) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (moment_term_summable r s)).symm

private lemma momentJ_diag (r : ℕ) :
    momentJ r r = 2 * zeta3 - 2 * ∑ m ∈ Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 3 := by
  have h1 : momentJ r r = 2 * ∑' k : ℕ, (1 : ℝ) / ((k + r + 1 : ℕ) : ℝ) ^ 3 := by
    unfold momentJ
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  rw [h1]
  have hsplit :
      zeta3 = (∑ m ∈ range r, (1 : ℝ) / ((m : ℝ) + 1) ^ 3) +
        ∑' k : ℕ, (1 : ℝ) / ((k + r : ℕ) + 1 : ℝ) ^ 3 := by
    unfold zeta3
    exact (summable_zeta3.sum_add_tsum_nat_add r).symm
  have hfin : ∑ m ∈ range r, (1 : ℝ) / ((m : ℝ) + 1) ^ 3 = ∑ m ∈ Icc 1 r, (1 : ℝ) / (m : ℝ) ^ 3 := by
    refine sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [mem_range, mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; exact ⟨m - 1, by omega, by omega⟩
    · intro m _; push_cast; rfl
  have htail : ∑' k : ℕ, (1 : ℝ) / ((k + r + 1 : ℕ) : ℝ) ^ 3 =
      ∑' k : ℕ, (1 : ℝ) / ((k + r : ℕ) + 1 : ℝ) ^ 3 := by
    refine tsum_congr fun k => ?_; push_cast; rfl
  linarith

private lemma momentJ_symm (r s : ℕ) : momentJ r s = momentJ s r := by
  unfold momentJ
  refine tsum_congr fun k => by ring

private lemma momentJ_gt {r s : ℕ} (hrs : s < r) :
    momentJ r s = (1 / ((r : ℝ) - s)) * ∑ m ∈ Icc (s + 1) r, (1 : ℝ) / (m : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (r : ℝ) - s := sub_pos.mpr (by exact_mod_cast hrs)
  have htel : ∀ k : ℕ,
      (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) ^ 2 * ((k + s + 1 : ℕ) : ℝ)) +
      (1 : ℝ) / (((k + r + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) ^ 2) =
      (1 / ((r : ℝ) - s)) *
        ((1 : ℝ) / ((k + s + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + r + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    have ha : ((k + r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb : ((k + s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hd : (r : ℝ) - s ≠ 0 := hd_pos.ne'
    field_simp [ha, hb, hd]
    push_cast
    ring
  unfold momentJ
  simp_rw [htel, tsum_mul_left]
  congr 1
  have hs_sum : Summable (fun k : ℕ => (1 : ℝ) / ((k + s + 1 : ℕ) : ℝ) ^ 2) := by
    have h := summable_inv_add_one_pow (k := 2) (by norm_num)
    exact (h.comp_injective (add_left_injective s)).congr fun k => by
      simp [Function.comp, Nat.cast_add, Nat.cast_one, add_assoc]
  have hr_sum : Summable (fun k : ℕ => (1 : ℝ) / ((k + r + 1 : ℕ) : ℝ) ^ 2) := by
    have h := summable_inv_add_one_pow (k := 2) (by norm_num)
    exact (h.comp_injective (add_left_injective r)).congr fun k => by
      simp [Function.comp, Nat.cast_add, Nat.cast_one, add_assoc]
  rw [hs_sum.tsum_sub hr_sum]
  have hsplit := (hs_sum.sum_add_tsum_nat_add (r - s)).symm
  have hshift : ∑' k : ℕ, (1 : ℝ) / ((k + (r - s) + s + 1 : ℕ) : ℝ) ^ 2 =
      ∑' k : ℕ, (1 : ℝ) / ((k + r + 1 : ℕ) : ℝ) ^ 2 := by
    refine tsum_congr fun k => ?_
    congr 3; omega
  rw [hshift] at hsplit
  have hfin :
      ∑ k ∈ range (r - s), (1 : ℝ) / ((k + s + 1 : ℕ) : ℝ) ^ 2 =
      ∑ m ∈ Icc (s + 1) r, (1 : ℝ) / (m : ℝ) ^ 2 := by
    refine sum_bij (fun k _ => k + s + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ h; omega
    · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; exact ⟨m - (s + 1), by omega, by omega⟩
    · intro k _; rfl
  linarith

private lemma lcmUpto_cube_mul_momentJ_mem (n r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) :
    ∃ A B : ℤ, ((Nat.lcmUpto n : ℝ) ^ 3) * momentJ r s = (A : ℝ) + (B : ℝ) * zeta3 := by
  have hdvd_real : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ q : ℕ, (Nat.lcmUpto n : ℝ) / (m : ℝ) = (q : ℝ) := by
    intro m hm1 hmn
    obtain ⟨q, hq⟩ := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hm1, hmn⟩)
    refine ⟨q, ?_⟩
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have : (Nat.lcmUpto n : ℝ) = (m : ℝ) * (q : ℝ) := by
      unfold Nat.lcmUpto; exact_mod_cast hq
    rw [this]; field_simp [hm_ne]
  have hrat_sum : ∀ (S : Finset ℕ) (k : ℕ), (∀ m ∈ S, 1 ≤ m ∧ m ≤ n) →
      ∃ A : ℤ, ((Nat.lcmUpto n : ℝ) ^ k) * ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ k = (A : ℝ) := by
    intro S k hS
    rw [mul_sum]
    have hterm : ∀ m ∈ S, ∃ a : ℤ, ((Nat.lcmUpto n : ℝ) ^ k) * ((1 : ℝ) / (m : ℝ) ^ k) = (a : ℝ) := by
      intro m hm
      obtain ⟨q, hq⟩ := hdvd_real m (hS m hm).1 (hS m hm).2
      refine ⟨(q : ℤ) ^ k, ?_⟩
      rw [mul_one_div, ← div_pow, hq]
      push_cast; rfl
    choose f hf using hterm
    refine ⟨∑ m ∈ S.attach, f m.1 m.2, ?_⟩
    rw [← sum_attach S]
    push_cast
    exact sum_congr rfl fun m _ => hf m.1 m.2
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · rw [momentJ_symm, momentJ_gt hlt]
    obtain ⟨q, hq⟩ := hdvd_real (s - r) (by omega) (by omega)
    obtain ⟨A, hA⟩ := hrat_sum (Icc (r + 1) s) 2 (fun m hm => by
      simp only [mem_Icc] at hm; exact ⟨by omega, by omega⟩)
    refine ⟨(q : ℤ) * A, 0, ?_⟩
    have hsub : (s : ℝ) - r = ((s - r : ℕ) : ℝ) := (Nat.cast_sub hlt.le).symm
    have hfac :
        ((Nat.lcmUpto n : ℝ) ^ 3) * ((1 / ((s : ℝ) - r)) * ∑ m ∈ Icc (r + 1) s, (1 : ℝ) / (m : ℝ) ^ 2) =
        ((Nat.lcmUpto n : ℝ) / ((s - r : ℕ) : ℝ)) *
          (((Nat.lcmUpto n : ℝ) ^ 2) * ∑ m ∈ Icc (r + 1) s, (1 : ℝ) / (m : ℝ) ^ 2) := by
      rw [hsub]; ring
    rw [hfac, hq, hA]
    push_cast; ring
  · rw [momentJ_diag]
    obtain ⟨A, hA⟩ := hrat_sum (Icc 1 r) 3 (fun m hm => by
      simp only [mem_Icc] at hm; exact ⟨hm.1, hm.2.trans hr⟩)
    refine ⟨-2 * A, 2 * (Nat.lcmUpto n : ℤ) ^ 3, ?_⟩
    push_cast
    linarith
  · rw [momentJ_gt hgt]
    obtain ⟨q, hq⟩ := hdvd_real (r - s) (by omega) (by omega)
    obtain ⟨A, hA⟩ := hrat_sum (Icc (s + 1) r) 2 (fun m hm => by
      simp only [mem_Icc] at hm; exact ⟨by omega, by omega⟩)
    refine ⟨(q : ℤ) * A, 0, ?_⟩
    have hsub : (r : ℝ) - s = ((r - s : ℕ) : ℝ) := (Nat.cast_sub hgt.le).symm
    have hfac :
        ((Nat.lcmUpto n : ℝ) ^ 3) * ((1 / ((r : ℝ) - s)) * ∑ m ∈ Icc (s + 1) r, (1 : ℝ) / (m : ℝ) ^ 2) =
        ((Nat.lcmUpto n : ℝ) / ((r - s : ℕ) : ℝ)) *
          (((Nat.lcmUpto n : ℝ) ^ 2) * ∑ m ∈ Icc (s + 1) r, (1 : ℝ) / (m : ℝ) ^ 2) := by
      rw [hsub]; ring
    rw [hfac, hq, hA]
    push_cast; ring

/- ### Section 3: Shifted Legendre polynomials and 1D integration by parts -/

private def legCoeff (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n + k).choose k : ℤ)

private noncomputable def legPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (legCoeff n k : ℝ) * x ^ k

private def legBase (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * (1 - x) ^ n

private lemma legBase_expand (n : ℕ) (x : ℝ) :
    legBase n x = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * x ^ (n + k) := by
  unfold legBase
  have hbin : (1 - x) ^ n = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * x ^ k := by
    rw [show (1 - x : ℝ) = (-x) + 1 by ring, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, show (-x : ℝ) = (-1 : ℝ) * x by ring, mul_pow]
    ring
  rw [hbin, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add]; ring

private lemma iteratedDeriv_pow_eq (j m : ℕ) :
    iteratedDeriv j (fun x : ℝ => x ^ m) =
      fun x : ℝ => (Nat.descFactorial m j : ℝ) * x ^ (m - j) := by
  induction j with
  | zero =>
    ext x; simp
  | succ j ih =>
    ext x
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun t : ℝ => (Nat.descFactorial m j : ℝ) * t ^ (m - j))
        ((Nat.descFactorial m j : ℝ) * (((m - j : ℕ) : ℝ) * x ^ (m - j - 1))) x :=
      (hasDerivAt_pow (m - j) x).const_mul _
    rw [hd.deriv]
    rw [show m - (j + 1) = m - j - 1 by omega, Nat.descFactorial_succ]
    push_cast
    ring

private lemma iteratedDeriv_legBase (n j : ℕ) (x : ℝ) :
    iteratedDeriv j (legBase n) x =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        (Nat.descFactorial (n + k) j : ℝ) * x ^ (n + k - j) := by
  have hfn : legBase n = fun t : ℝ =>
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * t ^ (n + k) :=
    funext (legBase_expand n)
  rw [hfn]
  have hsum_deriv : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ k ∈ S, ContDiff ℝ j (f k)) →
      iteratedDeriv j (fun t => ∑ k ∈ S, f k t) x =
        ∑ k ∈ S, iteratedDeriv j (f k) x := by
    intro S f hf
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      have h1 : ContDiff ℝ j (f a) := hf a (mem_insert_self a S)
      have h2 : ContDiff ℝ j (fun t => ∑ k ∈ S, f k t) :=
        ContDiff.sum fun k hk => hf k (mem_insert_of_mem hk)
      have hfn' : (fun t => ∑ k ∈ insert a S, f k t) = (f a + fun t => ∑ k ∈ S, f k t) := by
        ext t; exact sum_insert ha
      rw [hfn', iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
        ih (fun k hk => hf k (mem_insert_of_mem hk)), sum_insert ha]
  rw [hsum_deriv _ _ (fun k _ => by fun_prop)]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq]
  ring

private lemma iteratedDeriv_legBase_self (n : ℕ) (x : ℝ) :
    iteratedDeriv n (legBase n) x = (n ! : ℝ) * legPoly n x := by
  rw [iteratedDeriv_legBase, legPoly, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show n + k - n = k by omega]
  have hfac : (Nat.descFactorial (n + k) n : ℝ) = (n ! : ℝ) * ((n + k).choose k : ℝ) := by
    have h1 : (n + k).choose n = (n + k).choose k := by
      have := Nat.choose_symm (by omega : n ≤ n + k)
      rw [Nat.add_sub_cancel_left] at this
      exact this.symm
    have h2 : (n + k).descFactorial n = n ! * (n + k).choose n :=
      Nat.descFactorial_eq_factorial_mul_choose (n + k) n
    rw [h1] at h2
    exact_mod_cast h2
  rw [hfac]
  unfold legCoeff
  push_cast
  ring

private lemma iteratedDeriv_legBase_zero {n j : ℕ} (hj : j < n) :
    iteratedDeriv j (legBase n) 0 = 0 := by
  rw [iteratedDeriv_legBase]
  refine sum_eq_zero fun k _ => ?_
  rw [zero_pow (by omega : n + k - j ≠ 0), mul_zero]

private lemma legBase_symm (n : ℕ) (x : ℝ) : legBase n (1 - x) = legBase n x := by
  unfold legBase; ring

private lemma iteratedDeriv_legBase_one {n j : ℕ} (hj : j < n) :
    iteratedDeriv j (legBase n) 1 = 0 := by
  have hcomp : ∀ x : ℝ, legBase n x = legBase n (1 - x) := fun x => (legBase_symm n x).symm
  have hsymm : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m (fun t => legBase n (1 - t)) x = (-1 : ℝ) ^ m * iteratedDeriv m (legBase n) (1 - x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun t => legBase n (1 - t)) =
          fun t => (-1 : ℝ) ^ m * iteratedDeriv m (legBase n) (1 - t) from funext ih]
      have hcd : DifferentiableAt ℝ (iteratedDeriv m (legBase n)) (1 - x) := by
        have hsmooth : ContDiff ℝ (↑(m + 1)) (legBase n) := by unfold legBase; fun_prop
        exact (hsmooth.differentiable_iteratedDeriv m (by norm_cast; omega)).differentiableAt
      have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ m * iteratedDeriv m (legBase n) (1 - t))
          ((-1 : ℝ) ^ m * (deriv (iteratedDeriv m (legBase n)) (1 - x) * (-1))) x :=
        (hcd.hasDerivAt.comp x hlin).const_mul ((-1 : ℝ) ^ m)
      rw [hd.deriv, iteratedDeriv_succ, pow_succ]
      ring
  have h := hsymm j 0
  rw [show (fun t => legBase n (1 - t)) = legBase n from funext (fun t => legBase_symm n t)] at h
  rw [iteratedDeriv_legBase_zero hj, sub_zero] at h
  have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  exact (mul_eq_zero.mp h.symm).resolve_left hne

private lemma legendre_ibp_linear (n : ℕ) {a b : ℝ}
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < a + b * x) :
    ∫ x in (0 : ℝ)..1, legPoly n x * (a + b * x)⁻¹ =
      ∫ x in (0 : ℝ)..1, legBase n x * b ^ n * (a + b * x)⁻¹ ^ (n + 1) := by
  let v : ℕ → ℝ → ℝ := fun k x => (k ! : ℝ) * b ^ k * (a + b * x)⁻¹ ^ (k + 1)
  have hv_deriv : ∀ k : ℕ, ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (v k) (-(v (k + 1) x)) x := by
    intro k x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hp : a + b * x ≠ 0 := (hpos x hx).ne'
    have hlin : HasDerivAt (fun t : ℝ => a + b * t) b x :=
      ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ => (a + b * t)⁻¹) (-b / (a + b * x) ^ 2) x :=
      (hlin.inv hp).congr_deriv (by field_simp [hp])
    have hpow : HasDerivAt (fun t : ℝ => (a + b * t)⁻¹ ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (a + b * x)⁻¹ ^ k * (-b / (a + b * x) ^ 2)) x := by
      have hp' := hinv.pow (k + 1)
      have hfn : ((fun t : ℝ => (a + b * t)⁻¹) ^ (k + 1)) = (fun t : ℝ => (a + b * t)⁻¹ ^ (k + 1)) := rfl
      rw [hfn, Nat.add_sub_cancel] at hp'
      exact hp'
    refine (hpow.const_mul ((k ! : ℝ) * b ^ k)).congr_deriv ?_
    dsimp [v]
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ b k, show (a + b * x)⁻¹ ^ (k + 1 + 1) = (a + b * x)⁻¹ ^ k * (a + b * x)⁻¹ ^ 2 by
      rw [← pow_add]]
    rw [div_eq_mul_inv, ← inv_pow (a + b * x) 2]
    ring
  have hv_cont : ∀ k : ℕ, ContinuousOn (v k) (Set.uIcc (0 : ℝ) 1) := by
    intro k x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hp : a + b * x ≠ 0 := (hpos x hx).ne'
    dsimp [v]
    have hlin_c : ContinuousAt (fun t : ℝ => a + b * t) x :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    exact (continuousAt_const.mul ((hlin_c.inv₀ hp).pow (k + 1))).continuousWithinAt
  have hu : ContDiff ℝ n (legBase n) := by unfold legBase; fun_prop
  have hstep : ∀ k ≤ n,
      ∫ x in (0 : ℝ)..1, iteratedDeriv n (legBase n) x * v 0 x =
        ∫ x in (0 : ℝ)..1, iteratedDeriv (n - k) (legBase n) x * v k x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih (by omega)]
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hu_d : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (iteratedDeriv (n - (k + 1)) (legBase n)) (iteratedDeriv (n - k) (legBase n) x) x := by
        intro x _
        rw [hsub, iteratedDeriv_succ]
        exact (hu.differentiable_iteratedDeriv (n - (k + 1)) (by norm_cast; omega)).differentiableAt.hasDerivAt
      have hu_cont : ContinuousOn (iteratedDeriv (n - k) (legBase n)) (Set.uIcc (0 : ℝ) 1) :=
        (hu.continuous_iteratedDeriv (n - k) (by norm_cast; omega)).continuousOn
      have hv_d := hv_deriv k
      have hv_c := hv_cont (k + 1)
      have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        (u := iteratedDeriv (n - (k + 1)) (legBase n)) (v := v k)
        (u' := iteratedDeriv (n - k) (legBase n)) (v' := fun x => -(v (k + 1) x))
        ((hu.continuous_iteratedDeriv _ (by norm_cast; omega)).continuousOn)
        (hv_cont k)
        (fun x hx => hu_d x (by
          rw [Set.uIcc_of_le (by norm_num)]
          exact Set.Ioo_subset_Icc_self (by simpa using hx)))
        (fun x hx => hv_d x (by
          rw [Set.uIcc_of_le (by norm_num)]
          exact Set.Ioo_subset_Icc_self (by simpa using hx)))
        hu_cont.intervalIntegrable hv_c.neg.intervalIntegrable
      have hb0 : iteratedDeriv (n - (k + 1)) (legBase n) 0 = 0 := iteratedDeriv_legBase_zero (by omega)
      have hb1 : iteratedDeriv (n - (k + 1)) (legBase n) 1 = 0 := iteratedDeriv_legBase_one (by omega)
      have hneg : ∫ x in (0 : ℝ)..1, iteratedDeriv (n - (k + 1)) (legBase n) x * (-(v (k + 1) x)) =
          -(∫ x in (0 : ℝ)..1, iteratedDeriv (n - (k + 1)) (legBase n) x * v (k + 1) x) := by
        simp_rw [mul_neg, intervalIntegral.integral_neg]
      rw [hb1, hb0, zero_mul, zero_mul, sub_self] at hibp
      have hadd := intervalIntegral.integral_add (μ := volume)
        (f := fun x => iteratedDeriv (n - k) (legBase n) x * v k x)
        (g := fun x => iteratedDeriv (n - (k + 1)) (legBase n) x * (-(v (k + 1) x)))
        (hu_cont.mul (hv_cont k)).intervalIntegrable
        ((hu.continuous_iteratedDeriv _ (by norm_cast; omega)).continuousOn.mul hv_c.neg).intervalIntegrable
      rw [hadd, hneg] at hibp
      linarith
  have h := hstep n le_rfl
  simp only [Nat.sub_self, iteratedDeriv_zero] at h
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  have hlhs : ∫ x in (0 : ℝ)..1, iteratedDeriv n (legBase n) x * v 0 x =
      (n ! : ℝ) * ∫ x in (0 : ℝ)..1, legPoly n x * (a + b * x)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [iteratedDeriv_legBase_self]; dsimp [v]; simp; ring
  have hrhs : ∫ x in (0 : ℝ)..1, legBase n x * v n x =
      (n ! : ℝ) * ∫ x in (0 : ℝ)..1, legBase n x * b ^ n * (a + b * x)⁻¹ ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp [v]; ring
  rw [hlhs, hrhs] at h
  exact mul_left_cancel₀ hfac_ne h

/- ### Section 4: Substitution `z = (1-w)/(1-(1-xy)w)` and Beukers's triple integral -/

private lemma beukers_z_subst (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z in (0 : ℝ)..1, (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) =
      ∫ w in (0 : ℝ)..1, (1 - w) ^ n / (x ^ n * (1 - (1 - x * y) * w)) := by
  set a : ℝ := 1 - x * y
  have hxy_pos : 0 < x * y := mul_pos hx.1 hy.1
  have hxy_lt1 : x * y < 1 := mul_lt_one_of_nonneg_of_lt_one_left hx.1.le hx.2 hy.2.le
  have ha_pos : 0 < a := by linarith
  have ha_lt1 : a < 1 := by linarith
  let substZ : ℝ → ℝ := fun w => (1 - w) / (1 - a * w)
  let substZ' : ℝ → ℝ := fun w => -(x * y) / (1 - a * w) ^ 2
  have hden : ∀ w ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - a * w := by
    intro w hw; rw [Set.uIcc_of_le (by norm_num)] at hw; nlinarith [hw.1, hw.2]
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt substZ (substZ' w) w := by
    intro w hw
    have hd := hden w hw
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) w :=
      ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 1 - a * t) (-a) w :=
      ((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_id w).const_mul a)).congr_deriv (by ring)
    refine (h1.div h2 hd.ne').congr_deriv ?_
    dsimp [substZ', a]
    field_simp [hd.ne']
    ring
  have hcont_φ' : ContinuousOn substZ' (Set.uIcc (0 : ℝ) 1) := by
    intro w hw
    have hd := hden w hw
    have hlin_c : ContinuousAt (fun t : ℝ => 1 - a * t) w :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    exact (continuousAt_const.div (hlin_c.pow 2) (pow_ne_zero 2 hd.ne')).continuousWithinAt
  have hφ_mem : ∀ w ∈ Set.uIcc (0 : ℝ) 1, substZ w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw; rw [Set.uIcc_of_le (by norm_num)] at hw
    have hd := hden w (by rwa [Set.uIcc_of_le (by norm_num)])
    exact ⟨div_nonneg (by linarith [hw.2]) hd.le, (div_le_one hd).mpr (by nlinarith [hw.1])⟩
  have hcont_f : ContinuousOn (fun z : ℝ => (y * z) ^ n / (1 - a * z) ^ (n + 1)) (substZ '' Set.uIcc 0 1) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hzm := hφ_mem w hw
    have hd : 0 < 1 - a * substZ w := by nlinarith [hzm.1, hzm.2]
    have hlin_c : ContinuousAt (fun t : ℝ => 1 - a * t) (substZ w) :=
      continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    have hnum_c : ContinuousAt (fun t : ℝ => (y * t) ^ n) (substZ w) :=
      (continuousAt_const.mul continuousAt_id).pow n
    exact (hnum_c.div (hlin_c.pow (n + 1)) (pow_ne_zero (n + 1) hd.ne')).continuousWithinAt
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_φ' hcont_f
  have hφ0 : substZ 0 = 1 := by simp [substZ]
  have hφ1 : substZ 1 = 0 := by simp [substZ]
  rw [hφ0, hφ1, intervalIntegral.integral_symm 1 0] at hsubst
  have hsubst' : ∫ z in (0 : ℝ)..1, (y * z) ^ n / (1 - a * z) ^ (n + 1) =
      -(∫ w in (0 : ℝ)..1, ((y * substZ w) ^ n / (1 - a * substZ w) ^ (n + 1)) * substZ' w) := by
    change -∫ x in (1 : ℝ)..0, ((y * substZ x) ^ n / (1 - a * substZ x) ^ (n + 1)) * substZ' x =
      ∫ x in (1 : ℝ)..0, (y * x) ^ n / (1 - a * x) ^ (n + 1) at hsubst
    rw [intervalIntegral.integral_symm 0 1, intervalIntegral.integral_symm 0 1] at hsubst
    linarith
  rw [hsubst', ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun w hw => ?_
  have hd := hden w hw
  have h1a : 1 - a * substZ w = x * y / (1 - a * w) := by
    dsimp [substZ, a]
    have hdw : 1 - (1 - x * y) * w ≠ 0 := by simpa [a] using hd.ne'
    field_simp [hdw]
    ring
  dsimp [substZ, substZ']
  rw [h1a]
  have hdne : 1 - a * w ≠ 0 := hd.ne'
  have hxne : x ≠ 0 := hx.1.ne'
  have hyne : y ≠ 0 := hy.1.ne'
  rw [show y * ((1 - w) / (1 - a * w)) = (y * (1 - w)) / (1 - a * w) by ring,
    div_pow, div_pow, pow_succ (x * y), pow_succ (1 - a * w),
    mul_pow y (1 - w), mul_pow x y]
  field_simp [hdne, hxne, hyne]
  rw [mul_comm w a]
  exact mul_div_mul_right ((1 - w) ^ n) (1 - a * w) (pow_ne_zero n hdne)

private noncomputable def beukersIntegral (n : ℕ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, ∫ y in Set.Ioo (0 : ℝ) 1, ∫ w in Set.Ioo (0 : ℝ) 1,
    (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1)

private noncomputable def beukersSum (n : ℕ) : ℝ :=
  ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
    (legCoeff n r : ℝ) * (legCoeff n s : ℝ) * momentJ r s

private lemma beukers_integrable_abs {f : ℝ → ℝ → ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas)))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      |f x y z| ≤ M / (1 - (1 - x * y) * z)) :
    Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas)) := by
  refine ⟨hf_meas, ?_⟩
  change ∫⁻ p : ℝ × ℝ × ℝ, ‖f p.1 p.2.1 p.2.2‖ₑ ∂(unitMeas.prod (unitMeas.prod unitMeas)) < ⊤
  have hnorm_eq : ∀ p : ℝ × ℝ × ℝ, ‖f p.1 p.2.1 p.2.2‖ₑ = ENNReal.ofReal ‖f p.1 p.2.1 p.2.2‖ :=
    fun p => (ofReal_norm (f p.1 p.2.1 p.2.2)).symm
  simp_rw [hnorm_eq]
  calc
    ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal ‖f p.1 p.2.1 p.2.2‖
        ∂(unitMeas.prod (unitMeas.prod unitMeas))
        ≤ ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (M / (1 - (1 - p.1 * p.2.1) * p.2.2))
            ∂(unitMeas.prod (unitMeas.prod unitMeas)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_unitMeas_prod3] with p hp
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hbound p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (M * (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * z)))
          ∂unitMeas ∂unitMeas ∂unitMeas := by
          have hmeas : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (M / (1 - (1 - p.1 * p.2.1) * p.2.2))) := by
            fun_prop
          rw [lintegral_prod _ hmeas.aemeasurable]
          refine lintegral_congr fun x => ?_
          have hm2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (M / (1 - (1 - x * q.1) * q.2))) := by
            fun_prop
          rw [lintegral_prod _ hm2.aemeasurable]
          refine lintegral_congr fun y => lintegral_congr fun z => by
            congr 1; simp [pow_zero, div_eq_mul_inv]
    _ = ENNReal.ofReal M * ENNReal.ofReal (momentJ 0 0) := by
          simp_rw [ENNReal.ofReal_mul hM]
          have hm_inner : ∀ x y : ℝ,
              ∫⁻ z, ENNReal.ofReal M *
                ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * z)) ∂unitMeas =
              ENNReal.ofReal M *
                ∫⁻ z, ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * z)) ∂unitMeas :=
            fun x y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          have hm_mid : ∀ x : ℝ,
              ∫⁻ y, ENNReal.ofReal M *
                ∫⁻ z, ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * z)) ∂unitMeas ∂unitMeas =
              ENNReal.ofReal M *
                ∫⁻ y, ∫⁻ z, ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * z)) ∂unitMeas ∂unitMeas :=
            fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          simp_rw [hm_inner, hm_mid]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, momentJ_eq_lintegral]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma legPoly_bounded (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, |legPoly n x| ≤ M := by
  refine ⟨∑ k ∈ range (n + 1), |(legCoeff n k : ℝ)|,
    sum_nonneg fun _ _ => abs_nonneg _, fun x hx => ?_⟩
  unfold legPoly
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1.le k)]
  have hpow : x ^ k ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
  nlinarith [abs_nonneg (legCoeff n k : ℝ)]

private lemma swap_outer_3 {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas))) :
    (∫ x, ∫ y, ∫ z, f x y z ∂unitMeas ∂unitMeas ∂unitMeas) =
    ∫ y, ∫ x, ∫ z, f x y z ∂unitMeas ∂unitMeas ∂unitMeas := by
  have hmp := MeasureTheory.measurePreserving_prodAssoc unitMeas unitMeas unitMeas
  have h1 : Integrable (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
      ((unitMeas.prod unitMeas).prod unitMeas) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.prodAssoc.measurableEmbedding)).mpr hf
  have h2 : Integrable (fun p : ℝ × ℝ => ∫ z, f p.1 p.2 z ∂unitMeas) (unitMeas.prod unitMeas) :=
    h1.integral_prod_left
  exact integral_integral_swap h2

private lemma swap_inner_3 {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas))) :
    (∫ x, ∫ y, ∫ z, f x y z ∂unitMeas ∂unitMeas ∂unitMeas) =
    ∫ x, ∫ z, ∫ y, f x y z ∂unitMeas ∂unitMeas ∂unitMeas := by
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with x hx
  exact integral_integral_swap hx

private lemma swap_outer_3_fn {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas))) :
    Integrable (fun p : ℝ × ℝ × ℝ => f p.2.1 p.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas)) := by
  have hmp := MeasureTheory.measurePreserving_prodAssoc unitMeas unitMeas unitMeas
  have h1 : Integrable (fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
      ((unitMeas.prod unitMeas).prod unitMeas) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.prodAssoc.measurableEmbedding)).mpr hf
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (unitMeas.prod unitMeas) (unitMeas.prod unitMeas) :=
    Measure.measurePreserving_swap
  have h2 : Integrable (fun q : (ℝ × ℝ) × ℝ => f q.1.2 q.1.1 q.2)
      ((unitMeas.prod unitMeas).prod unitMeas) :=
    ((hswap.prod (MeasurePreserving.id unitMeas)).integrable_comp_emb
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding)).mpr h1
  exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.prodAssoc.symm.measurableEmbedding)).mpr h2

private lemma swap_inner_3_fn {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
      (unitMeas.prod (unitMeas.prod unitMeas))) :
    Integrable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.2 p.2.1)
      (unitMeas.prod (unitMeas.prod unitMeas)) := by
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (unitMeas.prod unitMeas) (unitMeas.prod unitMeas) :=
    Measure.measurePreserving_swap
  exact ((MeasurePreserving.id unitMeas |>.prod hswap).integrable_comp_emb
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm).measurableEmbedding)).mpr hf

private lemma sqrt2_sub_one_pow_four : (√2 - 1 : ℝ) ^ 4 = 17 - 12 * √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (√2 - 1)]

private lemma beukers_pointwise_factor (n : ℕ) {x y w : ℝ} (hd : 0 < 1 - (1 - x * y) * w) :
    (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1) =
    ((x * (1 - x) * y * (1 - y) * w * (1 - w)) / (1 - (1 - x * y) * w)) ^ n *
      (1 / (1 - (1 - x * y) * w)) := by
  unfold legBase
  rw [div_pow, pow_succ]
  have hdne : 1 - (1 - x * y) * w ≠ 0 := hd.ne'
  have hnum : x ^ n * (1 - x) ^ n * (y ^ n * (1 - y) ^ n) * (w ^ n * (1 - w) ^ n) =
      (x * (1 - x) * y * (1 - y) * w * (1 - w)) ^ n := by
    repeat rw [mul_pow]
    ring
  rw [hnum]
  field_simp [hdne]

private lemma legBase_nonneg {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ legBase n x := by
  unfold legBase
  exact mul_nonneg (pow_nonneg hx.1.le n) (pow_nonneg (by linarith [hx.2]) n)

private lemma beukers_integrand_nonneg {n : ℕ} {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1) :=
  div_nonneg (mul_nonneg (mul_nonneg (legBase_nonneg hx) (legBase_nonneg hy)) (legBase_nonneg hw))
    (pow_nonneg (denom_pos hx hy hw).le (n + 1))

private lemma beukers_pointwise_bound {x y w : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    (x * (1 - x) * y * (1 - y) * w * (1 - w)) / (1 - (1 - x * y) * w) ≤ 17 - 12 * √2 := by
  have hden : 0 < 1 - (1 - x * y) * w := denom_pos hx hy hw
  set t : ℝ := √(x * y)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (mul_pos hx.1 hy.1)
  have ht_sq : t ^ 2 = x * y := Real.sq_sqrt (mul_pos hx.1 hy.1).le
  -- Bound 1: x(1-x)y(1-y) ≤ t^2 * (1 - t)^2
  have hb1 : x * (1 - x) * y * (1 - y) ≤ t ^ 2 * (1 - t) ^ 2 := by
    have hamgm : 2 * t ≤ x + y := by
      have hsx : √x ^ 2 = x := Real.sq_sqrt hx.1.le
      have hsy : √y ^ 2 = y := Real.sq_sqrt hy.1.le
      have hst : t = √x * √y := Real.sqrt_mul hx.1.le y
      nlinarith [sq_nonneg (√x - √y)]
    have heq : x * (1 - x) * y * (1 - y) = t ^ 2 * (1 + t ^ 2 - (x + y)) := by
      rw [ht_sq]; ring
    rw [heq]
    nlinarith [sq_nonneg t]
  -- Bound 2: w(1-w) / (1 - (1 - t^2) w) ≤ 1 / (1 + t)^2
  have hb2 : w * (1 - w) / (1 - (1 - t ^ 2) * w) ≤ 1 / (1 + t) ^ 2 := by
    have h1t : 0 < 1 + t := by linarith
    rw [div_le_div_iff₀ (by rw [ht_sq]; exact hden) (pow_pos h1t 2)]
    nlinarith [sq_nonneg (1 - (1 + t) * w)]
  -- Bound 3: t*(1-t)/(1+t) ≤ 3 - 2√2 = (√2 - 1)^2
  have hb3 : t * (1 - t) / (1 + t) ≤ 3 - 2 * √2 := by
    have h1t : 0 < 1 + t := by linarith
    rw [div_le_iff₀ h1t]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (t - (√2 - 1))]
  have h1t_pos : 0 < 1 + t := by linarith
  have hxy_nn : 0 ≤ x * (1 - x) * y * (1 - y) := mul_nonneg (mul_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) hy.1.le) (by linarith [hy.2])
  have hw_nn : 0 ≤ w * (1 - w) / (1 - (1 - t ^ 2) * w) := by
    rw [ht_sq]; exact div_nonneg (by nlinarith [hw.1, hw.2]) hden.le
  calc
    (x * (1 - x) * y * (1 - y) * w * (1 - w)) / (1 - (1 - x * y) * w)
        = (x * (1 - x) * y * (1 - y)) * (w * (1 - w) / (1 - (1 - t ^ 2) * w)) := by
          rw [ht_sq]; ring
    _ ≤ (t ^ 2 * (1 - t) ^ 2) * (1 / (1 + t) ^ 2) :=
          mul_le_mul hb1 hb2 hw_nn (by positivity)
    _ = (t * (1 - t) / (1 + t)) ^ 2 := by field_simp [h1t_pos.ne']
    _ ≤ (3 - 2 * √2) ^ 2 := by
          have ht_le1 : t ≤ 1 := by
            have : x * y ≤ 1 := mul_le_one₀ hx.2.le hy.1.le hy.2.le
            nlinarith [Real.sq_sqrt (mul_pos hx.1 hy.1).le]
          have hnn : 0 ≤ t * (1 - t) / (1 + t) :=
            div_nonneg (mul_nonneg ht_pos.le (by linarith)) h1t_pos.le
          exact pow_le_pow_left₀ hnn hb3 2
    _ = 17 - 12 * √2 := by
          have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          nlinarith

private lemma beukers_integrand_integrable (n : ℕ) :
    Integrable
      (fun p : ℝ × ℝ × ℝ => (legBase n p.1 * legBase n p.2.1 * legBase n p.2.2) / (1 - (1 - p.1 * p.2.1) * p.2.2) ^ (n + 1))
      (unitMeas.prod (unitMeas.prod unitMeas)) := by
  have hc_nn : 0 ≤ (17 - 12 * √2) ^ n := by rw [← sqrt2_sub_one_pow_four]; positivity
  have hmeas : Measurable
      (fun p : ℝ × ℝ × ℝ => (legBase n p.1 * legBase n p.2.1 * legBase n p.2.2) / (1 - (1 - p.1 * p.2.1) * p.2.2) ^ (n + 1)) := by
    unfold legBase; fun_prop
  refine beukers_integrable_abs
    (f := fun x y w => (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1))
    hmeas.aestronglyMeasurable hc_nn fun x hx y hy w hw => ?_
  have hd : 0 < 1 - (1 - x * y) * w := denom_pos hx hy hw
  have hpt := beukers_pointwise_bound hx hy hw
  have hpt_nn : 0 ≤ (x * (1 - x) * y * (1 - y) * w * (1 - w)) / (1 - (1 - x * y) * w) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.1.le (by linarith [hx.2]))
      hy.1.le) (by linarith [hy.2])) hw.1.le) (by linarith [hw.2])) hd.le
  rw [abs_of_nonneg (beukers_integrand_nonneg hx hy hw), beukers_pointwise_factor n hd,
    div_eq_mul_one_div ((17 - 12 * √2) ^ n)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpt_nn hpt n) (div_nonneg (by norm_num) hd.le)


private lemma beukersSum_eq_triple_integral (n : ℕ) :
    beukersSum n = beukersIntegral n := by
  -- Step 1: Rewrite beukersSum as ∫ x ∫ y ∫ z P_n(x) P_n(y) / (1 - (1-xy)z)
  have hstep1 :
      beukersSum n =
      ∫ x, ∫ y, ∫ z, (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z)
        ∂unitMeas ∂unitMeas ∂unitMeas := by
    have hJ_int : ∀ r s : ℕ,
        Integrable (fun p : ℝ × ℝ × ℝ => p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2))
          (unitMeas.prod (unitMeas.prod unitMeas)) := fun r s =>
      beukers_integrable_abs (f := fun x y z => x ^ r * y ^ s / (1 - (1 - x * y) * z))
        (show Measurable (fun p : ℝ × ℝ × ℝ => p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2)) by fun_prop).aestronglyMeasurable
        (by norm_num : (0 : ℝ) ≤ 1) fun x hx y hy z hz => by
        have hden : 0 < 1 - (1 - x * y) * z := denom_pos hx hy hz
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hx.1.le r) (pow_nonneg hy.1.le s)) hden.le)]
        refine div_le_div_of_nonneg_right ?_ hden.le
        exact mul_le_one₀ (pow_le_one₀ hx.1.le hx.2.le) (pow_nonneg hy.1.le s) (pow_le_one₀ hy.1.le hy.2.le)
    have hJ_eq : ∀ r s : ℕ,
        momentJ r s =
        ∫ p : ℝ × ℝ × ℝ, p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2)
          ∂(unitMeas.prod (unitMeas.prod unitMeas)) := by
      intro r s
      have hnn : ∀ᵐ p : ℝ × ℝ × ℝ ∂(unitMeas.prod (unitMeas.prod unitMeas)),
          0 ≤ p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2) := by
        filter_upwards [ae_unitMeas_prod3] with p hp
        exact div_nonneg (mul_nonneg (pow_nonneg hp.1.1.le r) (pow_nonneg hp.2.1.1.le s))
          (denom_pos hp.1 hp.2.1 hp.2.2).le
      have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hJ_int r s) hnn
      have hmeas : Measurable (fun p : ℝ × ℝ × ℝ =>
          ENNReal.ofReal (p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2))) := by fun_prop
      have heq_l : ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2))
            ∂(unitMeas.prod (unitMeas.prod unitMeas)) =
          ∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (x ^ r * y ^ s / (1 - (1 - x * y) * z))
            ∂unitMeas ∂unitMeas ∂unitMeas := by
        rw [lintegral_prod _ hmeas.aemeasurable]
        exact lintegral_congr fun x =>
          lintegral_prod _ (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      rw [heq_l] at hof
      rw [momentJ_eq_lintegral] at hof
      have hJ_nn : 0 ≤ momentJ r s := tsum_nonneg fun _ => by positivity
      have hint_nn : 0 ≤ ∫ p : ℝ × ℝ × ℝ, p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2)
          ∂(unitMeas.prod (unitMeas.prod unitMeas)) := integral_nonneg_of_ae hnn
      exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hJ_nn).mp hof |>.symm
    have hprod_eq :
        beukersSum n =
        ∫ p : ℝ × ℝ × ℝ, (legPoly n p.1 * legPoly n p.2.1) / (1 - (1 - p.1 * p.2.1) * p.2.2)
          ∂(unitMeas.prod (unitMeas.prod unitMeas)) := by
      unfold beukersSum
      simp_rw [hJ_eq, ← integral_const_mul]
      have hinner_eq : ∀ r ∈ range (n + 1),
          ∑ s ∈ range (n + 1),
            ∫ p : ℝ × ℝ × ℝ,
              ((legCoeff n r : ℝ) * (legCoeff n s : ℝ)) *
                (p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2))
              ∂(unitMeas.prod (unitMeas.prod unitMeas)) =
          ∫ p : ℝ × ℝ × ℝ,
            ∑ s ∈ range (n + 1),
              ((legCoeff n r : ℝ) * (legCoeff n s : ℝ)) *
                (p.1 ^ r * p.2.1 ^ s / (1 - (1 - p.1 * p.2.1) * p.2.2))
            ∂(unitMeas.prod (unitMeas.prod unitMeas)) := by
        intro r _
        exact (integral_finsetSum _ fun s _ => (hJ_int r s).const_mul _).symm
      rw [sum_congr rfl hinner_eq]
      rw [← integral_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun s _ => (hJ_int r s).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [legPoly]
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun s _ => by ring
    obtain ⟨M, hM, hMbound⟩ := legPoly_bounded n
    have hmeasP : Measurable (fun p : ℝ × ℝ × ℝ =>
        (legPoly n p.1 * legPoly n p.2.1) / (1 - (1 - p.1 * p.2.1) * p.2.2)) := by
      unfold legPoly; fun_prop
    have hint : Integrable (fun p : ℝ × ℝ × ℝ => (legPoly n p.1 * legPoly n p.2.1) / (1 - (1 - p.1 * p.2.1) * p.2.2))
        (unitMeas.prod (unitMeas.prod unitMeas)) :=
      beukers_integrable_abs (f := fun x y z => (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z))
        hmeasP.aestronglyMeasurable (mul_nonneg hM hM) fun x hx y hy z hz => by
        have hden : 0 < 1 - (1 - x * y) * z := denom_pos hx hy hz
        rw [abs_div, abs_of_pos hden, abs_mul]
        exact div_le_div_of_nonneg_right (mul_le_mul (hMbound x hx) (hMbound y hy) (abs_nonneg _) hM) hden.le
    rw [hprod_eq, integral_prod _ hint]
    refine integral_congr_ae ?_
    filter_upwards [hint.prod_right_ae] with x hx
    exact integral_prod _ hx
  rw [hstep1]
  -- Step 2: Swap to ∫ y ∫ z ∫ x, apply IBP in x, swap to ∫ y ∫ x ∫ z (nonneg Tonelli!)
  obtain ⟨M, hM, hMbound⟩ := legPoly_bounded n
  have hmeasP : Measurable (fun p : ℝ × ℝ × ℝ =>
      (legPoly n p.1 * legPoly n p.2.1) / (1 - (1 - p.1 * p.2.1) * p.2.2)) := by
    unfold legPoly; fun_prop
  have hint_Pxy : Integrable (fun p : ℝ × ℝ × ℝ => (legPoly n p.1 * legPoly n p.2.1) / (1 - (1 - p.1 * p.2.1) * p.2.2))
      (unitMeas.prod (unitMeas.prod unitMeas)) :=
    beukers_integrable_abs (f := fun x y z => (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z))
      hmeasP.aestronglyMeasurable (mul_nonneg hM hM) fun x hx y hy z hz => by
      have hden : 0 < 1 - (1 - x * y) * z := denom_pos hx hy hz
      rw [abs_div, abs_of_pos hden, abs_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul (hMbound x hx) (hMbound y hy) (abs_nonneg _) hM) hden.le
  -- Perform the chain: swap (x, y) then (x, z)
  have hswap1 :
      ∫ x, ∫ y, ∫ z, (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z) ∂unitMeas ∂unitMeas ∂unitMeas =
      ∫ y, ∫ z, ∫ x, (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z) ∂unitMeas ∂unitMeas ∂unitMeas := by
    have h1 := swap_outer_3 (f := fun x y z => (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z)) hint_Pxy
    have h2 := swap_inner_3 (f := fun y x z => (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z))
      (swap_outer_3_fn (f := fun x y z => (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z)) hint_Pxy)
    exact h1.trans h2
  rw [hswap1]
  -- Apply 1D IBP in x inside ∫ y ∫ z
  have hstep2 :
      ∫ y, ∫ z, ∫ x, (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z) ∂unitMeas ∂unitMeas ∂unitMeas =
      ∫ y, ∫ z, ∫ x, legPoly n y * (legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1))
        ∂unitMeas ∂unitMeas ∂unitMeas := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hlin_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - z) + (y * z) * x := fun x hx => by
      have hd := denom_pos_Icc_w hx (Set.Ioo_subset_Icc_self hy) hz
      linarith
    have hibp := legendre_ibp_linear n hlin_pos
    rw [unitMeas_integral_eq_interval, unitMeas_integral_eq_interval]
    have hl : ∫ x in (0 : ℝ)..1, (legPoly n x * legPoly n y) / (1 - (1 - x * y) * z) =
        legPoly n y * ∫ x in (0 : ℝ)..1, legPoly n x * ((1 - z) + y * z * x)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show 1 - (1 - x * y) * z = (1 - z) + y * z * x by ring, div_eq_mul_inv]
      ring
    have hr : ∫ x in (0 : ℝ)..1, legPoly n y * (legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)) =
        legPoly n y * ∫ x in (0 : ℝ)..1, legBase n x * (y * z) ^ n * ((1 - z) + y * z * x)⁻¹ ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show 1 - (1 - x * y) * z = (1 - z) + y * z * x by ring, inv_pow, div_eq_mul_inv]
    rw [hl, hr, hibp]
  rw [hstep2]
  -- Swap z and x (for fixed y ∈ (0,1), integrand is legPoly n y * nonneg!), then substitute z → w!
  have hstep3 :
      ∫ y, ∫ z, ∫ x, legPoly n y * (legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1))
        ∂unitMeas ∂unitMeas ∂unitMeas =
      ∫ y, ∫ x, ∫ w, legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))
        ∂unitMeas ∂unitMeas ∂unitMeas := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp_rw [integral_const_mul]
    congr 1
    -- Nonneg Tonelli swaps z and x!
    have hnn_xz : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) := by
      intro x hx z hz
      have hden : 0 < 1 - (1 - x * y) * z := denom_pos hx hy hz
      unfold legBase
      exact div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx.1.le n) (pow_nonneg (by linarith [hx.2]) n))
        (pow_nonneg (mul_nonneg hy.1.le hz.1.le) n)) (pow_nonneg hden.le (n + 1))
    have hswap_zx :
        ∫ z, ∫ x, legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ∂unitMeas ∂unitMeas =
        ∫ x, ∫ z, legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) ∂unitMeas ∂unitMeas := by
      let g : ℝ → ℝ → ℝ := fun x z => legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1)
      have hmeas_g : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.2 p.1)) := by
        dsimp [g, legBase]; fun_prop
      have hswap_lint :
          ∫⁻ z, ∫⁻ x, ENNReal.ofReal (g x z) ∂unitMeas ∂unitMeas =
          ∫⁻ x, ∫⁻ z, ENNReal.ofReal (g x z) ∂unitMeas ∂unitMeas :=
        lintegral_lintegral_swap hmeas_g.aemeasurable
      have hIoo_eq : ∀ f : ℝ → ℝ, ∫ t, f t ∂unitMeas = ∫ t in (0 : ℝ)..1, f t := unitMeas_integral_eq_interval
      have hinner_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          ∫⁻ z, ENNReal.ofReal (g x z) ∂unitMeas =
          ENNReal.ofReal (∫ w in (0 : ℝ)..1, (1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w)) := by
        intro x hx
        have hcont_z : ContinuousOn (g x) (Set.Icc (0 : ℝ) 1) := by
          intro z hz
          have hden : 0 < 1 - (1 - x * y) * z := denom_pos_Icc (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hz (mul_pos hx.1 hy.1)
          dsimp [g, legBase]
          have hnum_c : ContinuousAt (fun t : ℝ => legBase n x * (y * t) ^ n) z :=
            continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).pow n)
          have hden_c : ContinuousAt (fun t : ℝ => (1 - (1 - x * y) * t) ^ (n + 1)) z :=
            (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow (n + 1)
          exact (hnum_c.div hden_c (pow_ne_zero (n + 1) hden.ne')).continuousWithinAt
        have hnn_z : ∀ᵐ z ∂unitMeas, 0 ≤ g x z := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
          exact hnn_xz x hx z hz
        have h_int_z : Integrable (g x) unitMeas := hcont_z.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_z hnn_z, hIoo_eq]
        congr 1
        have hl : ∫ z in (0 : ℝ)..1, g x z =
            legBase n x * ∫ z in (0 : ℝ)..1, (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) := by
          dsimp [g]; rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun z _ => by ring
        rw [hl, beukers_z_subst n hx hy, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun w _ => ?_
        unfold legBase
        field_simp [pow_ne_zero n hx.1.ne']
      have hfin : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (g x z) ∂unitMeas ∂unitMeas < ⊤ := by
        calc ∫⁻ x, ∫⁻ z, ENNReal.ofReal (g x z) ∂unitMeas ∂unitMeas
            ≤ ∫⁻ x, ENNReal.ofReal (((-log x) + (-log y)) / (1 - y)) ∂unitMeas := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              rw [hinner_eq x hx]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1y : 0 < 1 - y := by linarith [hy.2]
              have hle1 : ∫ w in (0 : ℝ)..1, (1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w) ≤
                  ∫ w in (0 : ℝ)..1, 1 / (1 - (1 - x * y) * w) := by
                refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun w hw => ?_
                · refine ContinuousOn.intervalIntegrable ?_
                  rw [Set.uIcc_of_le (by norm_num)]
                  intro w hw
                  have hd : 0 < 1 - (1 - x * y) * w := denom_pos_Icc (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hw (mul_pos hx.1 hy.1)
                  have hnum_c : ContinuousAt (fun t : ℝ => (1 - x) ^ n * (1 - t) ^ n) w :=
                    continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow n)
                  have hden_c : ContinuousAt (fun t : ℝ => 1 - (1 - x * y) * t) w :=
                    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
                  exact (hnum_c.div hden_c hd.ne').continuousWithinAt
                · refine ContinuousOn.intervalIntegrable ?_
                  rw [Set.uIcc_of_le (by norm_num)]
                  intro w hw
                  have hd : 0 < 1 - (1 - x * y) * w := denom_pos_Icc (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hw (mul_pos hx.1 hy.1)
                  have hden_c : ContinuousAt (fun t : ℝ => 1 - (1 - x * y) * t) w :=
                    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
                  exact (continuousAt_const.div hden_c hd.ne').continuousWithinAt
                · have hd : 0 < 1 - (1 - x * y) * w := denom_pos_Icc (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hw (mul_pos hx.1 hy.1)
                  refine div_le_div_of_nonneg_right ?_ hd.le
                  exact mul_le_one₀ (pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1]))
                    (pow_nonneg (by linarith [hw.2]) n) (pow_le_one₀ (by linarith [hw.2]) (by linarith [hw.1]))
              have heval : ∫ w in (0 : ℝ)..1, 1 / (1 - (1 - x * y) * w) = (-log (x * y)) / (1 - x * y) := by
                have hof := lintegral_inv_one_sub_mul_unitMeas hx hy
                have hcont : ContinuousOn (fun w : ℝ => 1 / (1 - (1 - x * y) * w)) (Set.Icc (0 : ℝ) 1) := by
                  intro w hw
                  have hd : 0 < 1 - (1 - x * y) * w := denom_pos_Icc (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hw (mul_pos hx.1 hy.1)
                  have hden_c : ContinuousAt (fun t : ℝ => 1 - (1 - x * y) * t) w :=
                    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
                  exact (continuousAt_const.div hden_c hd.ne').continuousWithinAt
                have hnn_w : ∀ᵐ w ∂unitMeas, 0 ≤ 1 / (1 - (1 - x * y) * w) := by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
                  have hd : 0 < 1 - (1 - x * y) * w := denom_pos hx hy hw
                  exact div_nonneg (by norm_num) hd.le
                have h_int_w : Integrable (fun w : ℝ => 1 / (1 - (1 - x * y) * w)) unitMeas :=
                  hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
                rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_w hnn_w, hIoo_eq] at hof
                have h1 : 0 ≤ (-log (x * y)) / (1 - x * y) := by
                  have hxy1 : x * y < 1 := mul_lt_one_of_nonneg_of_lt_one_left hx.1.le hx.2 hy.2.le
                  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (mul_pos hx.1 hy.1).le hxy1.le)) (by linarith)
                have h2 : 0 ≤ ∫ w in (0 : ℝ)..1, 1 / (1 - (1 - x * y) * w) := by
                  rw [← hIoo_eq]; exact integral_nonneg_of_ae hnn_w
                exact (ENNReal.ofReal_eq_ofReal_iff h2 h1).mp hof
              have hbound_xy : (-log (x * y)) / (1 - x * y) ≤ ((-log x) + (-log y)) / (1 - y) := by
                rw [Real.log_mul hx.1.ne' hy.1.ne']
                have hnum : 0 ≤ (-log x) + (-log y) := by
                  have := Real.log_nonpos hx.1.le hx.2.le
                  have := Real.log_nonpos hy.1.le hy.2.le
                  linarith
                rw [show -(log x + log y) = (-log x) + (-log y) by ring]
                exact div_le_div_of_nonneg_left hnum h1y (by nlinarith [hx.2, hy.1])
              exact hle1.trans (heval.le.trans hbound_xy)
          _ < ⊤ := by
              have h1y : 0 < 1 - y := by linarith [hy.2]
              have hly : 0 ≤ -log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)
              have hrew : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
                  ENNReal.ofReal (((-log x) + (-log y)) / (1 - y)) =
                  ENNReal.ofReal (1 / (1 - y)) *
                    (ENNReal.ofReal ((-log x) * x ^ 0) + ENNReal.ofReal ((-log y) * x ^ 0)) := by
                intro x hx
                have hlx : 0 ≤ -log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
                rw [pow_zero, mul_one, mul_one, ← ENNReal.ofReal_add hlx hly,
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
              have hcongr : ∫⁻ x, ENNReal.ofReal (((-log x) + (-log y)) / (1 - y)) ∂unitMeas =
                  ENNReal.ofReal (1 / (1 - y)) *
                    (∫⁻ x, ENNReal.ofReal ((-log x) * x ^ 0) ∂unitMeas +
                     ENNReal.ofReal (-log y) * ∫⁻ x, ENNReal.ofReal (x ^ 0) ∂unitMeas) := by
                rw [lintegral_congr_ae (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                  rw [hrew x hx, ENNReal.ofReal_mul hly, pow_zero, mul_one])]
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                have hm_lx : Measurable (fun x : ℝ => ENNReal.ofReal ((-log x) * x ^ 0)) :=
                  ((Real.measurable_log.neg).mul (measurable_id.pow_const 0)).ennreal_ofReal
                have heq_f : (fun a : ℝ => ENNReal.ofReal (-log a) + ENNReal.ofReal (-log y) * ENNReal.ofReal 1) =
                    (fun a : ℝ => ENNReal.ofReal ((-log a) * a ^ 0) + ENNReal.ofReal (-log y) * ENNReal.ofReal (a ^ 0)) := by
                  ext a; simp
                rw [heq_f, lintegral_add_left hm_lx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              rw [hcongr, lintegral_neg_log_mul_pow_unitMeas, lintegral_pow_unitMeas]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
                  ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)
      have hint_xz : Integrable (fun p : ℝ × ℝ => g p.1 p.2) (unitMeas.prod unitMeas) := by
        have hmeas_xz : Measurable (fun p : ℝ × ℝ => g p.1 p.2) := by dsimp [g, legBase]; fun_prop
        refine ⟨hmeas_xz.aestronglyMeasurable, ?_⟩
        change ∫⁻ p : ℝ × ℝ, ‖g p.1 p.2‖ₑ ∂(unitMeas.prod unitMeas) < ⊤
        have hcongr_xz : ∫⁻ p : ℝ × ℝ, ‖g p.1 p.2‖ₑ ∂(unitMeas.prod unitMeas) =
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g p.1 p.2) ∂(unitMeas.prod unitMeas) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_unitMeas_prod2] with p hp
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hnn_xz p.1 hp.1 p.2 hp.2)]
        rw [hcongr_xz, lintegral_prod _ hmeas_xz.ennreal_ofReal.aemeasurable]
        exact hfin
      exact (integral_integral_swap hint_xz).symm
    rw [hswap_zx]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hIoo_eq : ∀ f : ℝ → ℝ, ∫ t, f t ∂unitMeas = ∫ t in (0 : ℝ)..1, f t := unitMeas_integral_eq_interval
    rw [hIoo_eq, hIoo_eq]
    have hl : ∫ z in (0 : ℝ)..1, legBase n x * (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) =
        legBase n x * ∫ z in (0 : ℝ)..1, (y * z) ^ n / (1 - (1 - x * y) * z) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => by ring
    rw [hl, beukers_z_subst n hx hy, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    unfold legBase
    have hx_ne : x ^ n ≠ 0 := pow_ne_zero n hx.1.ne'
    field_simp [hx_ne]
  rw [hstep3]
  -- Step 4: Swap to ∫ x ∫ w ∫ y, apply IBP in y!
  have hint_mid : Integrable
      (fun p : ℝ × ℝ × ℝ => legPoly n p.1 * ((1 - p.2.1) ^ n * (1 - p.2.2) ^ n / (1 - (1 - p.2.1 * p.1) * p.2.2)))
      (unitMeas.prod (unitMeas.prod unitMeas)) := by
    obtain ⟨M1, hM1, hM1b⟩ := legPoly_bounded n
    have hmeas_mid : Measurable (fun p : ℝ × ℝ × ℝ =>
        legPoly n p.1 * ((1 - p.2.1) ^ n * (1 - p.2.2) ^ n / (1 - (1 - p.2.1 * p.1) * p.2.2))) := by
      unfold legPoly; fun_prop
    refine beukers_integrable_abs
      (f := fun y x w => legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w)))
      hmeas_mid.aestronglyMeasurable hM1 fun y hy x hx w hw => ?_
    have hd : 0 < 1 - (1 - x * y) * w := denom_pos hx hy hw
    rw [abs_mul, abs_div, abs_of_pos hd,
      abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) n)
        (pow_nonneg (sub_nonneg.mpr hw.2.le) n))]
    have hpow : (1 - x) ^ n * (1 - w) ^ n ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]))
        (pow_nonneg (sub_nonneg.mpr hw.2.le) n)
        (pow_le_one₀ (sub_nonneg.mpr hw.2.le) (by linarith [hw.1]))
    calc |legPoly n y| * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))
        ≤ M1 * (1 / (1 - (1 - x * y) * w)) :=
          mul_le_mul (hM1b y hy) (div_le_div_of_nonneg_right hpow hd.le)
            (div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) n)
              (pow_nonneg (sub_nonneg.mpr hw.2.le) n)) hd.le) hM1
      _ = M1 / (1 - (1 - y * x) * w) := by ring
  have hstep4 :
      ∫ y, ∫ x, ∫ w, legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))
        ∂unitMeas ∂unitMeas ∂unitMeas =
      ∫ x, ∫ w, ∫ y, legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))
        ∂unitMeas ∂unitMeas ∂unitMeas := by
    have h1 := swap_outer_3 (f := fun y x w => legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))) hint_mid
    have h2 := swap_inner_3 (f := fun x y w => legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w)))
      (swap_outer_3_fn (f := fun y x w => legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))) hint_mid)
    exact h1.trans h2
  rw [hstep4]
  have hstep5 :
      ∫ x, ∫ w, ∫ y, legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w))
        ∂unitMeas ∂unitMeas ∂unitMeas =
      ∫ x, ∫ w, ∫ y, (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1)
        ∂unitMeas ∂unitMeas ∂unitMeas := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hlin_pos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - w) + (x * w) * y := fun y hy => by
      have hd := denom_pos_Icc_w (Set.Ioo_subset_Icc_self hx) hy hw
      linarith
    have hibp := legendre_ibp_linear n hlin_pos
    have hIoo_eq : ∀ f : ℝ → ℝ, ∫ t, f t ∂unitMeas = ∫ t in (0 : ℝ)..1, f t := unitMeas_integral_eq_interval
    rw [hIoo_eq, hIoo_eq]
    have hl : ∫ y in (0 : ℝ)..1, legPoly n y * ((1 - x) ^ n * (1 - w) ^ n / (1 - (1 - x * y) * w)) =
        ((1 - x) ^ n * (1 - w) ^ n) * ∫ y in (0 : ℝ)..1, legPoly n y * ((1 - w) + x * w * y)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [show 1 - (1 - x * y) * w = (1 - w) + x * w * y by ring, div_eq_mul_inv]
      ring
    have hr : ∫ y in (0 : ℝ)..1, (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1) =
        ((1 - x) ^ n * (1 - w) ^ n) * ∫ y in (0 : ℝ)..1, legBase n y * (x * w) ^ n * ((1 - w) + x * w * y)⁻¹ ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [show 1 - (1 - x * y) * w = (1 - w) + x * w * y by ring, inv_pow, div_eq_mul_inv]
      unfold legBase
      rw [mul_pow]
      ring
    rw [hl, hr, hibp]
  rw [hstep5]
  -- Step 5: Final swap ∫ x ∫ w ∫ y -> ∫ x ∫ y ∫ w
  have hint_final : Integrable
      (fun p : ℝ × ℝ × ℝ => (legBase n p.1 * legBase n p.2.2 * legBase n p.2.1) / (1 - (1 - p.1 * p.2.2) * p.2.1) ^ (n + 1))
      (unitMeas.prod (unitMeas.prod unitMeas)) :=
    swap_inner_3_fn (f := fun x y w => (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1))
      (beukers_integrand_integrable n)
  unfold beukersIntegral
  exact swap_inner_3 hint_final

/- ### Section 5: Pointwise bound `(√2 - 1)^4` and positivity -/

private lemma beukersIntegral_pos (n : ℕ) : 0 < beukersIntegral n := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p =>
    (legBase n p.1 * legBase n p.2.1 * legBase n p.2.2) / (1 - (1 - p.1 * p.2.1) * p.2.2) ^ (n + 1)
  have hmin : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∀ y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      ∀ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ((1 / 16 : ℝ) ^ (3 * n)) ≤ f (x, y, w) := by
    intro x hx y hy w hw
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hw' : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hden_pos : 0 < 1 - (1 - x * y) * w := denom_pos hx' hy' hw'
    have hden_le1 : 1 - (1 - x * y) * w ≤ 1 := by
      have : x * y ≤ 1 := mul_le_one₀ hx'.2.le hy'.1.le hy'.2.le
      nlinarith [hw'.1]
    have hden_pow : (1 - (1 - x * y) * w) ^ (n + 1) ≤ 1 := pow_le_one₀ hden_pos.le hden_le1
    have hbx : (1 / 16 : ℝ) ^ n ≤ legBase n x := by
      unfold legBase; rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith [hx.1, hx.2]) n
    have hby : (1 / 16 : ℝ) ^ n ≤ legBase n y := by
      unfold legBase; rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith [hy.1, hy.2]) n
    have hbw : (1 / 16 : ℝ) ^ n ≤ legBase n w := by
      unfold legBase; rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith [hw.1, hw.2]) n
    dsimp [f]
    calc
      (1 / 16 : ℝ) ^ (3 * n) = (1 / 16 : ℝ) ^ n * (1 / 16 : ℝ) ^ n * (1 / 16 : ℝ) ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ legBase n x * legBase n y * legBase n w := by
        have h1 : (1 / 16 : ℝ) ^ n * (1 / 16 : ℝ) ^ n ≤ legBase n x * legBase n y :=
          mul_le_mul hbx hby (by positivity) (legBase_nonneg hx')
        exact mul_le_mul h1 hbw (by positivity) (mul_nonneg (legBase_nonneg hx') (legBase_nonneg hy'))
      _ ≤ (legBase n x * legBase n y * legBase n w) / (1 - (1 - x * y) * w) ^ (n + 1) := by
        rw [le_div_iff₀ (pow_pos hden_pos (n + 1))]
        have hprod_nn : 0 ≤ legBase n x * legBase n y * legBase n w :=
          mul_nonneg (mul_nonneg (legBase_nonneg hx') (legBase_nonneg hy')) (legBase_nonneg hw')
        nlinarith
  have hS_meas : MeasurableSet (Set.Icc (1 / 4 : ℝ) (3 / 4)) := measurableSet_Icc
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hvol : unitMeas (Set.Icc (1 / 4 : ℝ) (3 / 4)) = ENNReal.ofReal (1 / 2) := by
    rw [unitMeas, Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    norm_num
  have hlint_le :
      ENNReal.ofReal (((1 / 16 : ℝ) ^ (3 * n)) * (1 / 8)) ≤
      ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas := by
    have h1 : ENNReal.ofReal ((1 / 16 : ℝ) ^ (3 * n)) * ENNReal.ofReal (1 / 2) *
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) =
        ENNReal.ofReal ((1 / 16 : ℝ) ^ (3 * n) * (1 / 8)) := by
      have hnn1 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (3 * n) := by positivity
      have hnn2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hnn1 hnn2) hnn2)]
      norm_num [mul_assoc]
    have hf_meas : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (f p)) := by
      dsimp [f, legBase]; fun_prop
    rw [← h1]
    calc
      ENNReal.ofReal ((1 / 16 : ℝ) ^ (3 * n)) * ENNReal.ofReal (1 / 2) *
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2)
          = ∫⁻ x in Set.Icc (1 / 4 : ℝ) (3 / 4),
              ∫⁻ y in Set.Icc (1 / 4 : ℝ) (3 / 4),
                ∫⁻ w in Set.Icc (1 / 4 : ℝ) (3 / 4),
                  ENNReal.ofReal ((1 / 16 : ℝ) ^ (3 * n)) ∂unitMeas ∂unitMeas ∂unitMeas := by
            simp_rw [lintegral_const, Measure.restrict_apply_univ, hvol]
      _ ≤ ∫⁻ x in Set.Icc (1 / 4 : ℝ) (3 / 4),
            ∫⁻ y in Set.Icc (1 / 4 : ℝ) (3 / 4),
              ∫⁻ w in Set.Icc (1 / 4 : ℝ) (3 / 4),
                ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hS_meas] with x hx
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hS_meas] with y hy
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hS_meas] with w hw
            exact ENNReal.ofReal_le_ofReal (hmin x hx y hy w hw)
      _ ≤ ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas := by
            calc ∫⁻ x in Set.Icc (1 / 4 : ℝ) (3 / 4),
                  ∫⁻ y in Set.Icc (1 / 4 : ℝ) (3 / 4),
                    ∫⁻ w in Set.Icc (1 / 4 : ℝ) (3 / 4),
                      ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas
                ≤ ∫⁻ x in Set.Icc (1 / 4 : ℝ) (3 / 4),
                    ∫⁻ y in Set.Icc (1 / 4 : ℝ) (3 / 4),
                      ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas :=
                  lintegral_mono fun x => lintegral_mono fun y => setLIntegral_le_lintegral _ _
              _ ≤ ∫⁻ x in Set.Icc (1 / 4 : ℝ) (3 / 4),
                    ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas :=
                  lintegral_mono fun x => setLIntegral_le_lintegral _ _
              _ ≤ ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas :=
                  setLIntegral_le_lintegral _ _
  have hint := beukers_integrand_integrable n
  have hnn_ae : ∀ᵐ p : ℝ × ℝ × ℝ ∂(unitMeas.prod (unitMeas.prod unitMeas)), 0 ≤ f p := by
    filter_upwards [ae_unitMeas_prod3] with p hp
    exact beukers_integrand_nonneg hp.1 hp.2.1 hp.2.2
  have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn_ae
  have hprod_int : beukersIntegral n = ∫ p : ℝ × ℝ × ℝ, f p ∂(unitMeas.prod (unitMeas.prod unitMeas)) := by
    rw [integral_prod _ hint]
    unfold beukersIntegral
    refine integral_congr_ae ?_
    filter_upwards [hint.prod_right_ae] with x hx
    exact (integral_prod _ hx).symm
  have hf_meas : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (f p)) := by
    dsimp [f, legBase]; fun_prop
  have hlt_top : ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas ≠ ⊤ := by
    have hle : ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (f p) ∂(unitMeas.prod (unitMeas.prod unitMeas)) < ⊤ := by
      rw [← hof]; exact ENNReal.ofReal_lt_top
    rw [lintegral_prod _ hf_meas.aemeasurable] at hle
    have heq : ∀ x, ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (f (x, q)) ∂(unitMeas.prod unitMeas) =
        ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas :=
      fun x => lintegral_prod _ (hf_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [heq] at hle
    exact hle.ne
  have hpos_real : (0 : ℝ) < (1 / 16 : ℝ) ^ (3 * n) * (1 / 8) := by positivity
  have heq_l : ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (f p) ∂(unitMeas.prod (unitMeas.prod unitMeas)) =
      ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas := by
    rw [lintegral_prod _ hf_meas.aemeasurable]
    exact lintegral_congr fun x =>
      lintegral_prod _ (hf_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hprod_int, ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_ae), hof, heq_l]
  calc
    (0 : ℝ) < (1 / 16 : ℝ) ^ (3 * n) * (1 / 8) := hpos_real
    _ = (ENNReal.ofReal ((1 / 16 : ℝ) ^ (3 * n) * (1 / 8))).toReal :=
          (ENNReal.toReal_ofReal hpos_real.le).symm
    _ ≤ (∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas).toReal :=
          ENNReal.toReal_mono hlt_top hlint_le

private lemma beukersIntegral_le (n : ℕ) :
    beukersIntegral n ≤ 2 * zeta3 * (17 - 12 * √2) ^ n := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p =>
    (legBase n p.1 * legBase n p.2.1 * legBase n p.2.2) / (1 - (1 - p.1 * p.2.1) * p.2.2) ^ (n + 1)
  have hc_nn : 0 ≤ (17 - 12 * √2) ^ n := by rw [← sqrt2_sub_one_pow_four]; positivity
  have hint := beukers_integrand_integrable n
  have hnn_ae : ∀ᵐ p : ℝ × ℝ × ℝ ∂(unitMeas.prod (unitMeas.prod unitMeas)), 0 ≤ f p := by
    filter_upwards [ae_unitMeas_prod3] with p hp
    exact beukers_integrand_nonneg hp.1 hp.2.1 hp.2.2
  have hprod_int : beukersIntegral n = ∫ p : ℝ × ℝ × ℝ, f p ∂(unitMeas.prod (unitMeas.prod unitMeas)) := by
    rw [integral_prod _ hint]
    unfold beukersIntegral
    refine integral_congr_ae ?_
    filter_upwards [hint.prod_right_ae] with x hx
    exact (integral_prod _ hx).symm
  have hJ0 : momentJ 0 0 = 2 * zeta3 := by rw [momentJ_diag]; simp
  have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn_ae
  have hf_meas : Measurable (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (f p)) := by
    dsimp [f, legBase]; fun_prop
  rw [hprod_int]
  have hle_lint :
      ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (f p) ∂(unitMeas.prod (unitMeas.prod unitMeas)) ≤
      ENNReal.ofReal (2 * zeta3 * (17 - 12 * √2) ^ n) := by
    have heq_l : ∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (f p) ∂(unitMeas.prod (unitMeas.prod unitMeas)) =
        ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas := by
      rw [lintegral_prod _ hf_meas.aemeasurable]
      exact lintegral_congr fun x =>
        lintegral_prod _ (hf_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [heq_l]
    calc
      ∫⁻ x, ∫⁻ y, ∫⁻ w, ENNReal.ofReal (f (x, y, w)) ∂unitMeas ∂unitMeas ∂unitMeas
          ≤ ∫⁻ x, ∫⁻ y, ∫⁻ w,
              ENNReal.ofReal ((17 - 12 * √2) ^ n * (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * w)))
                ∂unitMeas ∂unitMeas ∂unitMeas := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
            have hden : 0 < 1 - (1 - x * y) * w := denom_pos hx hy hw
            have hpt := beukers_pointwise_bound hx hy hw
            have hpt_nn : 0 ≤ (x * (1 - x) * y * (1 - y) * w * (1 - w)) / (1 - (1 - x * y) * w) :=
              div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hx.1.le (by linarith [hx.2]))
                hy.1.le) (by linarith [hy.2])) hw.1.le) (by linarith [hw.2])) hden.le
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [f]
            rw [beukers_pointwise_factor n hden, pow_zero, pow_zero, one_mul]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpt_nn hpt n) (div_nonneg (by norm_num) hden.le)
      _ = ENNReal.ofReal ((17 - 12 * √2) ^ n) * ENNReal.ofReal (momentJ 0 0) := by
            simp_rw [ENNReal.ofReal_mul hc_nn]
            have hm_inner : ∀ x y : ℝ,
                ∫⁻ w, ENNReal.ofReal ((17 - 12 * √2) ^ n) *
                  ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * w)) ∂unitMeas =
                ENNReal.ofReal ((17 - 12 * √2) ^ n) *
                  ∫⁻ w, ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * w)) ∂unitMeas :=
              fun x y => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            have hm_mid : ∀ x : ℝ,
                ∫⁻ y, ENNReal.ofReal ((17 - 12 * √2) ^ n) *
                  ∫⁻ w, ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * w)) ∂unitMeas ∂unitMeas =
                ENNReal.ofReal ((17 - 12 * √2) ^ n) *
                  ∫⁻ y, ∫⁻ w, ENNReal.ofReal (x ^ 0 * y ^ 0 / (1 - (1 - x * y) * w)) ∂unitMeas ∂unitMeas :=
              fun x => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            simp_rw [hm_inner, hm_mid]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, momentJ_eq_lintegral]
      _ = ENNReal.ofReal (2 * zeta3 * (17 - 12 * √2) ^ n) := by
            rw [hJ0, ← ENNReal.ofReal_mul hc_nn]; congr 1; ring
  rw [← hof] at hle_lint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) zeta3_pos.le) hc_nn)).mp hle_lint

/- ### Section 6: Final irrationality conclusion -/

private lemma beukersSum_int_comb (n : ℕ) :
    ∃ A B : ℤ, ((Nat.lcmUpto n : ℝ) ^ 3) * beukersSum n = (A : ℝ) + (B : ℝ) * zeta3 := by
  unfold beukersSum
  have hterm : ∀ r ∈ range (n + 1), ∀ s ∈ range (n + 1),
      ∃ A B : ℤ, ((Nat.lcmUpto n : ℝ) ^ 3) * ((legCoeff n r : ℝ) * (legCoeff n s : ℝ) * momentJ r s) =
        (A : ℝ) + (B : ℝ) * zeta3 := by
    intro r hr s hs
    obtain ⟨A, B, hAB⟩ := lcmUpto_cube_mul_momentJ_mem n r s
      (Nat.lt_succ_iff.mp (mem_range.mp hr))
      (Nat.lt_succ_iff.mp (mem_range.mp hs))
    refine ⟨legCoeff n r * legCoeff n s * A, legCoeff n r * legCoeff n s * B, ?_⟩
    push_cast
    calc ((Nat.lcmUpto n : ℝ) ^ 3) * ((legCoeff n r : ℝ) * (legCoeff n s : ℝ) * momentJ r s)
        = (legCoeff n r : ℝ) * (legCoeff n s : ℝ) * (((Nat.lcmUpto n : ℝ) ^ 3) * momentJ r s) := by ring
      _ = (legCoeff n r : ℝ) * (legCoeff n s : ℝ) * ((A : ℝ) + (B : ℝ) * zeta3) := by rw [hAB]
      _ = _ := by ring
  have hinner : ∀ r ∈ range (n + 1),
      ∃ A B : ℤ, ((Nat.lcmUpto n : ℝ) ^ 3) *
          ∑ s ∈ range (n + 1), (legCoeff n r : ℝ) * (legCoeff n s : ℝ) * momentJ r s =
        (A : ℝ) + (B : ℝ) * zeta3 := by
    intro r hr
    choose A B hAB using fun s (hs : s ∈ range (n + 1)) => hterm r hr s hs
    refine ⟨∑ s ∈ (range (n + 1)).attach, A s.1 s.2, ∑ s ∈ (range (n + 1)).attach, B s.1 s.2, ?_⟩
    rw [mul_sum, ← sum_attach (range (n + 1))]
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => hAB s.1 s.2
  choose A B hAB using hinner
  refine ⟨∑ r ∈ (range (n + 1)).attach, A r.1 r.2, ∑ r ∈ (range (n + 1)).attach, B r.1 r.2, ?_⟩
  rw [mul_sum, ← sum_attach (range (n + 1))]
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => hAB r.1 r.2

end OMA.P_RiemannZetaValues_transcendental_three_R1_H2

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R1.H2 := by
  open OMA.P_RiemannZetaValues_transcendental_three_R1_H2 in
  show Irrational zeta3
  rintro ⟨q, hq⟩
  obtain ⟨K, hKpos, hK⟩ := lcmUpto_cube_le
  have hratio_nonneg : 0 ≤ 33 * (17 - 12 * √2) := by
    have : 0 ≤ 17 - 12 * √2 := by
      rw [← sqrt2_sub_one_pow_four]; positivity
    positivity
  have hratio_lt1 : 33 * (17 - 12 * √2) < 1 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hlim : Filter.Tendsto
      (fun n : ℕ => (q.den : ℝ) * (2 * zeta3 * K) * (33 * (17 - 12 * √2)) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1).const_mul
      ((q.den : ℝ) * (2 * zeta3 * K))
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨A, B, hAB⟩ := beukersSum_int_comb n
  have hbeq : beukersSum n = beukersIntegral n := beukersSum_eq_triple_integral n
  have hpos : 0 < beukersIntegral n := beukersIntegral_pos n
  have hle : beukersIntegral n ≤ 2 * zeta3 * (17 - 12 * √2) ^ n := beukersIntegral_le n
  have hden_pos : (0 : ℝ) < q.den := by positivity
  have hq_eq : (q.den : ℝ) * zeta3 = (q.num : ℝ) := by
    rw [← hq, Rat.cast_def]
    field_simp [hden_pos.ne']
  have hint_eq : (q.den : ℝ) * (((Nat.lcmUpto n : ℝ) ^ 3) * beukersIntegral n) =
      (((q.den : ℤ) * A + B * q.num : ℤ) : ℝ) := by
    rw [← hbeq, hAB]
    push_cast
    rw [mul_add, ← mul_assoc, mul_comm (q.den : ℝ) (B : ℝ), mul_assoc, hq_eq]
  have hpos_val : 0 < (q.den : ℝ) * (((Nat.lcmUpto n : ℝ) ^ 3) * beukersIntegral n) := by
    have hdpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
    positivity
  have hge1 : (1 : ℝ) ≤ (q.den : ℝ) * (((Nat.lcmUpto n : ℝ) ^ 3) * beukersIntegral n) := by
    rw [hint_eq] at hpos_val ⊢
    have : (0 : ℤ) < (q.den : ℤ) * A + B * q.num := by exact_mod_cast hpos_val
    exact_mod_cast this
  have hup : (q.den : ℝ) * (((Nat.lcmUpto n : ℝ) ^ 3) * beukersIntegral n) ≤
      (q.den : ℝ) * (2 * zeta3 * K) * (33 * (17 - 12 * √2)) ^ n := by
    have hd_nn : 0 ≤ (Nat.lcmUpto n : ℝ) ^ 3 := by positivity
    have h1 : ((Nat.lcmUpto n : ℝ) ^ 3) * beukersIntegral n ≤
        (K * (33 : ℝ) ^ n) * (2 * zeta3 * (17 - 12 * √2) ^ n) :=
      mul_le_mul (hK n) hle hpos.le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hden_pos.le
    calc (q.den : ℝ) * (((Nat.lcmUpto n : ℝ) ^ 3) * beukersIntegral n)
        ≤ (q.den : ℝ) * ((K * (33 : ℝ) ^ n) * (2 * zeta3 * (17 - 12 * √2) ^ n)) := h2
      _ = (q.den : ℝ) * (2 * zeta3 * K) * (33 * (17 - 12 * √2)) ^ n := by
          rw [mul_pow]; ring
  linarith
