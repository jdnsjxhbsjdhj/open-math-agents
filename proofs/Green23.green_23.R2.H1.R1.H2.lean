-- Credit: @GusEllerm
import OMAReductions.R_Green23_green_23_R2_H1_R1
import Mathlib

/-!
# Proof of `Green23.green_23.R2.H1.R1.H2`

Pretentious concentration along `Q * t + 1` via a self-contained proof of Halász's theorem
and elementary Turán–Kubilius second-moment concentration.
-/

namespace Green23H2

open Filter MeasureTheory Complex Real Finset BigOperators Topology
open scoped ArithmeticFunction.Moebius

/- Section 1: Dirichlet series, finite Euler product bound, and compactness -/

private noncomputable def dirSeries (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else a n * (n : ℂ) ^ (-s)

private noncomputable def L (F : ℕ → ℂ) (s : ℂ) : ℂ := dirSeries F s

private noncomputable def D (F : ℕ → ℂ) (s : ℂ) : ℂ :=
  dirSeries (fun n => F n * (Real.log n : ℂ)) s

private noncomputable def M (F : ℕ → ℂ) (s : ℂ) : ℂ :=
  dirSeries (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) s

private noncomputable def zetaR (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else (n : ℝ) ^ (-σ)

private lemma nat_mul_cpow (a b : ℕ) (z : ℂ) :
    ((a * b : ℕ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

private lemma norm_natCast_cpow_neg {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

private lemma summable_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow_inv.mpr hσ
  refine h.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp [hn, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_log_mul_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Real.log n * (n : ℝ) ^ (-σ)) := by
  set δ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ' : 1 < σ - δ := by dsimp [δ]; linarith
  have hbase := (summable_rpow_neg hσ').mul_left (1 / δ)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := by
        have h1 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ :=
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)).trans (by linarith)
        rw [Real.log_rpow hpos] at h1
        exact (le_div_iff₀ hδ).mpr (by linarith)
      calc
        Real.log (n : ℝ) * (n : ℝ) ^ (-σ)
            ≤ ((n : ℝ) ^ δ / δ) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hpos.le _)
        _ = (1 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (-σ)) := by ring
        _ = (1 / δ) * (n : ℝ) ^ (-(σ - δ)) := by
          rw [← Real.rpow_add hpos]
          congr 2; ring

private lemma summable_dirSeries_of_bound {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖if n = 0 then (0 : ℂ) else a n * (n : ℂ) ^ (-s)‖) := by
  have hsum : Summable (fun n : ℕ =>
      C * (if n = 0 then (0 : ℝ) else Real.log n * (n : ℝ) ^ (-s.re)) +
      C * (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s.re))) :=
    ((summable_log_mul_rpow_neg hs).mul_left C).add ((summable_rpow_neg hs).mul_left C)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, norm_mul, norm_natCast_cpow_neg (Nat.pos_of_ne_zero hn)]
    have h1 := ha n (Nat.pos_of_ne_zero hn)
    have h2 : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc
      ‖a n‖ * (n : ℝ) ^ (-s.re)
          ≤ (C * (Real.log n + 1)) * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right h1 h2
      _ = C * (Real.log n * (n : ℝ) ^ (-s.re)) + C * (n : ℝ) ^ (-s.re) := by ring

private lemma zetaR_pos {σ : ℝ} (hσ : 1 < σ) : 0 < zetaR σ := by
  unfold zetaR
  have hsum := summable_rpow_neg hσ
  have h1 : (if (1 : ℕ) = 0 then (0 : ℝ) else ((1 : ℕ) : ℝ) ^ (-σ)) ≤
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) :=
    hsum.le_tsum 1 fun n _ => by
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Real.one_rpow] at h1
  linarith

private lemma zetaR_le {σ : ℝ} (hσ : 1 < σ) : zetaR σ ≤ 1 + 1 / (σ - 1) := by
  unfold zetaR
  have hsum := summable_rpow_neg hσ
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1),
      (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
    intro N
    have hsplit : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; simp
    rw [hsplit]
    cases N with
    | zero =>
      simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
      have : 0 ≤ 1 / (σ - 1) := by positivity
      linarith
    | succ M =>
      have h1 : ∑ n ∈ Finset.Icc 1 (M + 1), (n : ℝ) ^ (-σ) =
          1 + ∑ n ∈ Finset.Icc 2 (M + 1), (n : ℝ) ^ (-σ) := by
        have hmem : (1 : ℕ) ∈ Finset.Icc 1 (M + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have her : (Finset.Icc 1 (M + 1)).erase 1 = Finset.Icc 2 (M + 1) := by
          ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [her]
        simp only [Nat.cast_one, Real.one_rpow]
      rw [h1]
      have h2 : ∑ n ∈ Finset.Icc 2 (M + 1), (n : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
        have hstep : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (-σ) ≤
            ((n - 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - (n : ℝ) ^ (1 - σ) / (σ - 1) := by
          intro n hn
          have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          have hpos2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hint : ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-σ) =
              ((n : ℝ) ^ (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ)) / (1 - σ) := by
            rw [integral_rpow]
            · ring_nf
            · right
              refine ⟨by linarith, ?_⟩
              rw [Set.uIcc_of_le (by exact_mod_cast (Nat.sub_le n 1) : ((n - 1 : ℕ) : ℝ) ≤ n)]
              intro h0
              linarith [h0.1]
          have hle : (n : ℝ) ^ (-σ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-σ) := by
            have hle_ab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
            have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
            calc
              (n : ℝ) ^ (-σ) = ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-σ) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
              _ ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-σ) := by
                apply intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
                · apply ContinuousOn.intervalIntegrable
                  intro t ht
                  rw [Set.uIcc_of_le hle_ab] at ht
                  exact (Real.continuousAt_rpow_const t (-σ) (Or.inl (by linarith [ht.1]))).continuousWithinAt
                · intro t ht
                  exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by linarith)
          rw [hint] at hle
          have hrew : ((n : ℝ) ^ (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ)) / (1 - σ) =
              ((n - 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - (n : ℝ) ^ (1 - σ) / (σ - 1) := by
            have hne : σ - 1 ≠ 0 := by linarith
            have hne' : 1 - σ ≠ 0 := by linarith
            field_simp; ring
          linarith
        have htele : ∑ n ∈ Finset.Icc 2 (M + 1),
            (((n - 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - (n : ℝ) ^ (1 - σ) / (σ - 1)) =
            1 / (σ - 1) - ((M + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
          clear hstep hsplit h1
          induction M with
          | zero => simp
          | succ k ih =>
            have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            rw [ih]
            simp only [show k + 2 - 1 = k + 1 by omega]
            ring
        calc
          ∑ n ∈ Finset.Icc 2 (M + 1), (n : ℝ) ^ (-σ)
              ≤ ∑ n ∈ Finset.Icc 2 (M + 1),
                  (((n - 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) - (n : ℝ) ^ (1 - σ) / (σ - 1)) :=
            Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.mp hn).1
          _ = 1 / (σ - 1) - ((M + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := htele
          _ ≤ 1 / (σ - 1) := by
            have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) := by
              exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
            linarith
      linarith
  have htend := hsum.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
      (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) atTop
      (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
    htend.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto hsub (Eventually.of_forall hbound)

private lemma dirSeries_mul_vonMangoldt {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    D F s = L F s * M F s := by
  let fL : ℕ → ℂ := fun a => if a = 0 then 0 else F a * (a : ℂ) ^ (-s)
  let fM : ℕ → ℂ := fun b =>
    if b = 0 then 0 else F b * (ArithmeticFunction.vonMangoldt b : ℂ) * (b : ℂ) ^ (-s)
  have hL : Summable (fun n : ℕ => ‖fL n‖) :=
    summable_dirSeries_of_bound (C := 1)
      (fun n hn => by
        have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        linarith [hFbd n hn]) hs
  have hM : Summable (fun n : ℕ => ‖fM n‖) :=
    summable_dirSeries_of_bound (C := 1)
      (fun n hn => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := hFbd n hn
        have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log
        have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) hs
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖fL p.1 * fM p.2‖) := by
    simp only [norm_mul]
    rw [summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨fun a => hM.mul_left ‖fL a‖, ?_⟩
    simp_rw [tsum_mul_left]
    exact hL.mul_right _
  let h : ℕ → ℕ → ℂ := fun n d => if d ∣ n ∧ n ≠ 0 then fL (n / d) * fM d else 0
  have hsum_h : Summable (Function.uncurry h) := by
    refine Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _)
      (c := ∑' q : ℕ × ℕ, ‖fL q.1 * fM q.2‖) fun s => ?_)
    let s' := s.filter (fun p : ℕ × ℕ => p.2 ∣ p.1 ∧ p.1 ≠ 0)
    have hfilt : ∑ p ∈ s, ‖Function.uncurry h p‖ = ∑ p ∈ s', ‖fL (p.1 / p.2) * fM p.2‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun p : ℕ × ℕ => p.2 ∣ p.1 ∧ p.1 ≠ 0)]
      have hz : ∑ p ∈ s.filter (fun p : ℕ × ℕ => ¬ (p.2 ∣ p.1 ∧ p.1 ≠ 0)), ‖Function.uncurry h p‖ = 0 :=
        Finset.sum_eq_zero fun ⟨n, d⟩ hp => by
          simp only [Function.uncurry_apply_pair, h, (Finset.mem_filter.mp hp).2, ↓reduceIte, norm_zero]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun ⟨n, d⟩ hp => by
        dsimp only [Function.uncurry_apply_pair, h]; rw [if_pos (Finset.mem_filter.mp hp).2]
    rw [hfilt]
    let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 / p.2, p.2)
    have hinj : Set.InjOn φ s' := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      dsimp only [φ] at heq
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      have hn1 : p₁.1 = (p₁.1 / p₁.2) * p₁.2 := (Nat.div_mul_cancel h1.1).symm
      have hn2 : p₂.1 = (p₂.1 / p₂.2) * p₂.2 := (Nat.div_mul_cancel h2.1).symm
      exact Prod.ext (by rw [hn1, hn2, hfst, hsnd]) hsnd
    have himg : ∑ p ∈ s', ‖fL (p.1 / p.2) * fM p.2‖ = ∑ q ∈ s'.image φ, ‖fL q.1 * fM q.2‖ :=
      (Finset.sum_image (f := fun q : ℕ × ℕ => ‖fL q.1 * fM q.2‖) hinj).symm
    rw [himg]
    exact hprod_norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hD_eq : D F s = ∑' n : ℕ, ∑' d : ℕ, h n d := by
    unfold D dirSeries
    congr 1; funext n
    by_cases hn : n = 0
    · subst hn; simp [h]
    · simp only [hn, ↓reduceIte]
      have htsum : ∑' d : ℕ, h n d = ∑ d ∈ n.divisors, fL (n / d) * fM d := by
        rw [tsum_eq_sum (s := n.divisors)]
        · refine Finset.sum_congr rfl fun d hd => by
            simp only [h, Nat.dvd_of_mem_divisors hd, hn, ne_eq, not_false_eq_true, and_self,
              ↓reduceIte]
        · intro d hd
          have hndvd : ¬ d ∣ n := fun hdiv => hd (Nat.mem_divisors.mpr ⟨hdiv, hn⟩)
          simp [h, hndvd]
      rw [htsum]
      have hlog : (Real.log n : ℂ) = ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ) := by
        rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
      rw [hlog, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdvd
      have hq0 : n / d ≠ 0 := by
        intro hq; have := Nat.div_mul_cancel hdvd; rw [hq, zero_mul] at this; exact hn this.symm
      dsimp only [fL, fM]
      simp only [hq0, hd0, ↓reduceIte]
      have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
      have hFn : F n = F (n / d) * F d := by
        conv_lhs => rw [← hmul]
        exact hFmul (n / d) d (Nat.pos_of_ne_zero hq0) (Nat.pos_of_ne_zero hd0)
      have hnp : (n : ℂ) ^ (-s) = ((n / d : ℕ) : ℂ) ^ (-s) * (d : ℂ) ^ (-s) := by
        conv_lhs => rw [← hmul]
        exact nat_mul_cpow (n / d) d (-s)
      rw [hFn, hnp]
      ring
  rw [hD_eq, ← Summable.tsum_comm hsum_h]
  have hinner : ∀ d : ℕ, (∑' n : ℕ, h n d) = (∑' a : ℕ, fL a) * fM d := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0
      have h0 : ∀ n, h n 0 = 0 := fun n => by
        dsimp only [h]; split_ifs with hc
        · exact absurd (zero_dvd_iff.mp hc.1) hc.2
        · rfl
      simp [h0, fM]
    · rw [← tsum_mul_right]
      refine tsum_eq_tsum_of_ne_zero_bij (fun a => a.1 * d) ?_ ?_ ?_
      · intro ⟨a₁, _⟩ ⟨a₂, _⟩ heq
        exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0) heq)
      · intro n hn
        simp only [Function.mem_support, ne_eq, h, ite_eq_right_iff, Classical.not_imp] at hn
        obtain ⟨⟨hdvd, hn0⟩, hne⟩ := hn
        refine ⟨⟨n / d, ?_⟩, Nat.div_mul_cancel hdvd⟩
        simp only [Function.mem_support, ne_eq]
        exact hne
      · intro ⟨a, ha⟩
        simp only [Function.mem_support, ne_eq] at ha
        have ha0 : a ≠ 0 := fun h0 => ha (by simp [fL, h0])
        have had0 : a * d ≠ 0 := mul_ne_zero ha0 hd0
        simp only [h, dvd_mul_left, had0, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd0)]
  simp_rw [hinner]
  rw [tsum_mul_left]
  rfl

private lemma euler_factor_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 - r) / ‖1 - (r : ℂ) * z‖ ≤ Real.exp (-(1 / 2 : ℝ) * r * (1 - z.re)) := by
  have hzre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hzre_ge : -1 ≤ z.re := by
    have := Complex.abs_re_le_norm z
    linarith [(abs_le.mp (this.trans hz)).1]
  have hre_pos : 0 < 1 - r * z.re := by nlinarith
  have hre_le : 1 - r * z.re ≤ 2 := by nlinarith
  have hnorm_ge : 1 - r * z.re ≤ ‖1 - (r : ℂ) * z‖ := by
    calc
      1 - r * z.re = (1 - (r : ℂ) * z).re := by simp
      _ ≤ ‖1 - (r : ℂ) * z‖ := Complex.re_le_norm _
  have h1 : (1 - r) / ‖1 - (r : ℂ) * z‖ ≤ (1 - r) / (1 - r * z.re) :=
    div_le_div_of_nonneg_left (by linarith) hre_pos hnorm_ge
  have h2 : (1 - r) / (1 - r * z.re) = 1 - r * (1 - z.re) / (1 - r * z.re) := by
    field_simp; ring
  have h3 : (1 / 2 : ℝ) * r * (1 - z.re) ≤ r * (1 - z.re) / (1 - r * z.re) := by
    rw [le_div_iff₀ hre_pos]
    have hnn : 0 ≤ r * (1 - z.re) := mul_nonneg hr0.le (by linarith)
    nlinarith
  have h4 : 1 - r * (1 - z.re) / (1 - r * z.re) ≤ 1 - (1 / 2 : ℝ) * r * (1 - z.re) := by linarith
  have h5 : 1 - (1 / 2 : ℝ) * r * (1 - z.re) ≤ Real.exp (-(1 / 2 : ℝ) * r * (1 - z.re)) := by
    have := Real.add_one_le_exp (-(1 / 2 : ℝ) * r * (1 - z.re))
    linarith
  linarith

private lemma dirSeries_finite_euler_split {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) (P : ℕ) :
    L F s = (∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 - F p * (p : ℂ) ^ (-s))⁻¹) *
      ∑' n : ℕ, if n = 0 ∨ ∃ p ≤ P, p.Prime ∧ p ∣ n then 0 else F n * (n : ℂ) ^ (-s) := by
  induction P with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.filter_empty, Finset.prod_empty,
      one_mul]
    unfold L dirSeries
    congr 1; funext n
    by_cases hn : n = 0
    · simp [hn]
    · have : ¬ ∃ p ≤ 0, p.Prime ∧ p ∣ n := by
        rintro ⟨p, hp0, hp, _⟩; exact absurd hp.two_le (by omega)
      simp [hn]
  | succ P ih =>
    have hIcc : (Finset.Icc 1 (P + 1)).filter Nat.Prime =
        if (P + 1).Prime then insert (P + 1) ((Finset.Icc 1 P).filter Nat.Prime)
        else (Finset.Icc 1 P).filter Nat.Prime := by
      ext p
      split_ifs with hp
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · left; rfl
          · right; exact ⟨⟨h1, by omega⟩, hpr⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hpr⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hp⟩
          · exact ⟨⟨h1, by omega⟩, hpr⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          have hne : p ≠ P + 1 := fun h => hp (h ▸ hpr)
          exact ⟨⟨h1, by omega⟩, hpr⟩
        · rintro ⟨⟨h1, h2⟩, hpr⟩
          exact ⟨⟨h1, by omega⟩, hpr⟩
    rw [hIcc]
    by_cases hP : (P + 1).Prime
    · simp only [hP, ↓reduceIte]
      have hnotmem : P + 1 ∉ (Finset.Icc 1 P).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [ih, Finset.prod_insert hnotmem, mul_assoc, mul_left_comm]
      congr 1
      -- Show `R_P = (1 - F(p) p^{-s})⁻¹ * R_{P+1}` where `p = P + 1`
      set p := P + 1
      set x : ℂ := F p * (p : ℂ) ^ (-s)
      have hx_norm : ‖x‖ < 1 := by
        dsimp [x]
        rw [norm_mul, norm_natCast_cpow_neg hP.pos]
        have h1 : ‖F p‖ ≤ 1 := hFbd p hP.pos
        have h2 : (p : ℝ) ^ (-s.re) < 1 := by
          rw [Real.rpow_neg (Nat.cast_nonneg p)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hP.one_lt) (by linarith))
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-s.re)]
      have h1x : 1 - x ≠ 0 := by
        intro h
        have : x = 1 := sub_eq_zero.mp h |>.symm
        rw [this, norm_one] at hx_norm
        exact lt_irrefl 1 hx_norm
      -- Multiply both sides by `1 - x`
      rw [eq_inv_mul_iff_mul_eq₀ h1x]
      set gP : ℕ → ℂ := fun n =>
        if n = 0 ∨ ∃ q ≤ P, q.Prime ∧ q ∣ n then 0 else F n * (n : ℂ) ^ (-s)
      set gP1 : ℕ → ℂ := fun n =>
        if n = 0 ∨ ∃ q ≤ P + 1, q.Prime ∧ q ∣ n then 0 else F n * (n : ℂ) ^ (-s)
      have hsum_gP : Summable gP := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (summable_rpow_neg hs))
        dsimp [gP]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, false_or, ↓reduceIte]
          split_ifs
          · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
          · rw [norm_mul, norm_natCast_cpow_neg (Nat.pos_of_ne_zero hn)]
            have := hFbd n (Nat.pos_of_ne_zero hn)
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-s.re)]
      have hsum_gP1 : Summable gP1 := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (summable_rpow_neg hs))
        dsimp [gP1]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, false_or, ↓reduceIte]
          split_ifs
          · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
          · rw [norm_mul, norm_natCast_cpow_neg (Nat.pos_of_ne_zero hn)]
            have := hFbd n (Nat.pos_of_ne_zero hn)
            nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-s.re)]
      -- Show `x * ∑' n, gP n = ∑' n, (if p ∣ n then gP n else 0)`
      have hshift : x * ∑' n, gP n = ∑' n, (if p ∣ n then gP n else 0) := by
        rw [← tsum_mul_left]
        have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => Nat.eq_of_mul_eq_mul_left hP.pos h
        rw [← tsum_eq_tsum_of_ne_zero_bij (fun n => p * n.1)]
        · intro ⟨n₁, _⟩ ⟨n₂, _⟩ h; exact Subtype.ext (hinj h)
        · intro n hn
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
          obtain ⟨hdvd, hgP⟩ := hn
          obtain ⟨m, rfl⟩ := hdvd
          refine ⟨⟨m, ?_⟩, rfl⟩
          simp only [Function.mem_support, ne_eq]
          intro hzero
          apply hgP
          dsimp [gP] at hzero ⊢
          by_cases hm : m = 0
          · simp [hm]
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
            have hpm0 : p * m ≠ 0 := mul_ne_zero hP.ne_zero hm
            by_cases hex : ∃ q ≤ P, q.Prime ∧ q ∣ m
            · obtain ⟨q, hqP, hq, hqm⟩ := hex
              rw [if_pos (Or.inr ⟨q, hqP, hq, dvd_mul_of_dvd_right hqm p⟩)]
            · rw [if_neg (not_or.mpr ⟨hm, hex⟩)] at hzero
              have hnotex : ¬ ∃ q ≤ P, q.Prime ∧ q ∣ p * m := by
                rintro ⟨q, hqP, hq, hqpm⟩
                rcases hq.dvd_mul.mp hqpm with hqp | hqm
                · have := (Nat.prime_dvd_prime_iff_eq hq hP).mp hqp
                  omega
                · exact hex ⟨q, hqP, hq, hqm⟩
              rw [if_neg (not_or.mpr ⟨hpm0, hnotex⟩)]
              rw [hFmul p m hP.pos hm_pos, nat_mul_cpow]
              have : x * (F m * (m : ℂ) ^ (-s)) = (F p * F m) * ((p : ℂ) ^ (-s) * (m : ℂ) ^ (-s)) := by
                dsimp [x]; ring
              rw [← this, hzero]
        · intro ⟨m, hm⟩
          dsimp [gP]
          have hdvd : p ∣ p * m := dvd_mul_right p m
          rw [if_pos hdvd]
          by_cases hm0 : m = 0
          · simp [hm0]
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hpm0 : p * m ≠ 0 := mul_ne_zero hP.ne_zero hm0
            by_cases hex : ∃ q ≤ P, q.Prime ∧ q ∣ m
            · obtain ⟨q, hqP, hq, hqm⟩ := hex
              rw [if_pos (Or.inr ⟨q, hqP, hq, dvd_mul_of_dvd_right hqm p⟩),
                if_pos (Or.inr ⟨q, hqP, hq, hqm⟩), mul_zero]
            · have hnotex : ¬ ∃ q ≤ P, q.Prime ∧ q ∣ p * m := by
                rintro ⟨q, hqP, hq, hqpm⟩
                rcases hq.dvd_mul.mp hqpm with hqp | hqm
                · have := (Nat.prime_dvd_prime_iff_eq hq hP).mp hqp
                  omega
                · exact hex ⟨q, hqP, hq, hqm⟩
              rw [if_neg (not_or.mpr ⟨hpm0, hnotex⟩), if_neg (not_or.mpr ⟨hm0, hex⟩)]
              rw [hFmul p m hP.pos hm_pos, nat_mul_cpow]
              dsimp [x]; ring
      have hsum_div : Summable (fun n => if p ∣ n then gP n else 0) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by split_ifs <;> simp [norm_nonneg]) hsum_gP.norm)
      calc
        (1 - x) * ∑' n, gP n = (∑' n, gP n) - x * ∑' n, gP n := by ring
        _ = (∑' n, gP n) - ∑' n, (if p ∣ n then gP n else 0) := by rw [hshift]
        _ = ∑' n, (gP n - if p ∣ n then gP n else 0) := (hsum_gP.tsum_sub hsum_div).symm
        _ = ∑' n, gP1 n := by
          congr 1; funext n
          dsimp [gP, gP1]
          by_cases hp_dvd : p ∣ n
          · rw [if_pos hp_dvd, sub_self, if_pos (Or.inr ⟨p, le_rfl, hP, hp_dvd⟩)]
          · rw [if_neg hp_dvd, sub_zero]
            have hiff : (n = 0 ∨ ∃ q ≤ P, q.Prime ∧ q ∣ n) ↔
                (n = 0 ∨ ∃ q ≤ P + 1, q.Prime ∧ q ∣ n) := by
              constructor
              · rintro (rfl | ⟨q, hqP, hq, hqn⟩)
                · exact Or.inl rfl
                · exact Or.inr ⟨q, by omega, hq, hqn⟩
              · rintro (rfl | ⟨q, hqP, hq, hqn⟩)
                · exact Or.inl rfl
                · rcases eq_or_lt_of_le hqP with rfl | hlt
                  · exact absurd hqn hp_dvd
                  · exact Or.inr ⟨q, by omega, hq, hqn⟩
            simp [hiff]
    · simp only [hP, ↓reduceIte]
      rw [ih]
      congr 2; funext n
      have hiff : (n = 0 ∨ ∃ q ≤ P, q.Prime ∧ q ∣ n) ↔
          (n = 0 ∨ ∃ q ≤ P + 1, q.Prime ∧ q ∣ n) := by
        constructor
        · rintro (rfl | ⟨q, hqP, hq, hqn⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨q, by omega, hq, hqn⟩
        · rintro (rfl | ⟨q, hqP, hq, hqn⟩)
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hqP with rfl | hlt
            · exact absurd hq hP
            · exact Or.inr ⟨q, by omega, hq, hqn⟩
      simp [hiff]

private lemma euler_bound_finite {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) (P : ℕ) :
    ‖L F ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
        (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ) * zetaR σ := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by simp [s, hσ]
  have hsplitF := dirSeries_finite_euler_split hFmul hFbd hs P
  have hsplit1 := dirSeries_finite_euler_split (F := fun _ => (1 : ℂ))
    (fun _ _ _ _ => by simp) (fun _ _ => by simp) (s := (σ : ℂ)) (by simp [hσ]) P
  set R_F := ∑' n : ℕ, if n = 0 ∨ ∃ p ≤ P, p.Prime ∧ p ∣ n then (0 : ℂ) else F n * (n : ℂ) ^ (-s)
  set R_R := ∑' n : ℕ, if n = 0 ∨ ∃ p ≤ P, p.Prime ∧ p ∣ n then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hsum_RR : Summable (fun n : ℕ =>
      if n = 0 ∨ ∃ p ≤ P, p.Prime ∧ p ∣ n then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_rpow_neg hσ)
    · split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    · by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        split_ifs
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
        · exact le_rfl
  have hRF_le : ‖R_F‖ ≤ R_R := by
    refine norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => ?_) hsum_RR) |>.trans (Summable.tsum_le_tsum (fun n => ?_)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_RR) hsum_RR)
    all_goals
      split_ifs with h
      · simp
      · push Not at h
        rw [norm_mul, norm_natCast_cpow_neg (Nat.pos_of_ne_zero h.1)]
        have hsre : s.re = σ := by simp [s]
        rw [hsre]
        have := hFbd n (Nat.pos_of_ne_zero h.1)
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-σ)]
  have hzeta_eq : zetaR σ = (∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹) * R_R := by
    have hL1 : L (fun _ => (1 : ℂ)) (σ : ℂ) = (zetaR σ : ℂ) := by
      unfold L dirSeries zetaR
      rw [Complex.ofReal_tsum]
      congr 1; funext n
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, one_mul]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hR1 : (∑' n : ℕ, if n = 0 ∨ ∃ p ≤ P, p.Prime ∧ p ∣ n then (0 : ℂ) else (1 : ℂ) * (n : ℂ) ^ (-(σ : ℂ))) =
        (R_R : ℂ) := by
      dsimp [R_R]
      rw [Complex.ofReal_tsum]
      congr 1; funext n
      split_ifs with h
      · simp
      · push Not at h
        rw [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have hprod1 : (∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 - (1 : ℂ) * (p : ℂ) ^ (-(σ : ℂ)))⁻¹) =
        ((∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hpos]
    rw [hL1, hprod1, hR1] at hsplit1
    exact_mod_cast hsplit1
  have hprod_le : ‖∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 - F p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
        (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ) *
      ∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [norm_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hr0 : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpr.pos) _
    have hr1 : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
      rw [Real.rpow_neg (Nat.cast_nonneg p), one_div]
      exact inv_anti₀ (by norm_num) (calc
        (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) hσ.le)
    have h1r : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    have hz : ‖F p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hpr.pos)]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.rpow_zero,
        mul_one]
      exact hFbd p hpr.pos
    have hcpow : (p : ℂ) ^ (-s) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * I) := by
      have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have h1 : (p : ℂ) ^ (-s) = ((p : ℝ) : ℂ) ^ ((-(σ : ℂ)) + (-(t : ℂ) * I)) := by
        rw [Complex.ofReal_natCast]; congr 1; dsimp [s]; ring
      rw [h1, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
      congr 1
      · rw [← Complex.ofReal_neg, Complex.ofReal_cpow hpos.le]
    have hbd := euler_factor_bound hr0 hr1 hz
    rw [norm_inv, le_mul_inv_iff₀ h1r]
    calc
      ‖1 - F p * (p : ℂ) ^ (-s)‖⁻¹ * (1 - (p : ℝ) ^ (-σ))
          = (1 - (p : ℝ) ^ (-σ)) / ‖1 - (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * (F p * (p : ℂ) ^ (-(t : ℂ) * I))‖ := by
        rw [div_eq_inv_mul, hcpow]; ring_nf
      _ ≤ Real.exp (-(1 / 2 : ℝ) * (p : ℝ) ^ (-σ) * (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re)) := hbd
      _ = Real.exp (-(1 / 2 : ℝ) * ((1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ)) := by
        congr 1
        rw [Real.rpow_neg (Nat.cast_nonneg p)]
        ring
  have hRR_nn : 0 ≤ R_R := tsum_nonneg fun n => by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [hsplitF, norm_mul, hzeta_eq, ← mul_assoc]
  exact mul_le_mul hprod_le hRF_le (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun p hp => by
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hlt : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (Nat.cast_nonneg p)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hpr.one_lt) (by linarith))
      exact inv_nonneg.mpr (by linarith)))

private lemma uniform_L_bound {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    (hdiv : ∀ t : ℝ, ¬ Summable (fun p : Nat.Primes =>
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)))
    {K ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ σ₀ : ℝ, 1 < σ₀ ∧ ∀ σ ∈ Set.Ioo 1 σ₀, ∀ t ∈ Set.Icc (-K) K,
      ‖L F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ε₀ * zetaR σ := by
  set M₀ : ℝ := max 1 (2 * Real.log (1 / ε₀) + 2)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let g : ℕ → ℝ → ℝ := fun P t =>
    ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)
  have hg_cont : ∀ P : ℕ, Continuous (g P) := by
    intro P
    refine continuous_finsetSum _ fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hcp : Continuous (fun t : ℝ => (p : ℂ) ^ (-(t : ℂ) * I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hpne)
    exact (continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul hcp))).div_const _
  have hterm_nn : ∀ (p : ℕ) (t : ℝ), 0 < p →
      0 ≤ (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) := by
    intro p t hp
    refine div_nonneg ?_ (Nat.cast_nonneg p)
    have hz : ‖F p * (p : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp)]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.rpow_zero,
        mul_one]
      exact hFbd p hp
    linarith [Complex.re_le_norm (F p * (p : ℂ) ^ (-(t : ℂ) * I))]
  have hcov : Set.Icc (-K) K ⊆ ⋃ P : ℕ, {t : ℝ | M₀ + 1 < g P t} := by
    intro t _
    rw [Set.mem_iUnion]
    by_contra h
    push Not at h
    apply hdiv t
    refine summable_of_sum_le (fun p => hterm_nn p.1 t p.2.pos) (c := M₀ + 1) fun s => ?_
    set P := s.sup (fun p : Nat.Primes => (p : ℕ))
    have hle : ∑ p ∈ s, (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ≤ g P t := by
      let val : Nat.Primes → ℕ := fun p => (p : ℕ)
      have hval_inj : Function.Injective val := fun _ _ h => Subtype.ext h
      have hsub : s.image val ⊆ (Finset.Icc 1 P).filter Nat.Prime := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2.one_lt.le,
          Finset.le_sup (f := val) hp⟩, p.2⟩
      calc
        ∑ p ∈ s, (1 - (F (val p) * ((val p : ℕ) : ℂ) ^ (-(t : ℂ) * I)).re) / ((val p : ℕ) : ℝ)
            = ∑ q ∈ s.image val, (1 - (F q * (q : ℂ) ^ (-(t : ℂ) * I)).re) / (q : ℝ) := by
          rw [Finset.sum_image (fun _ _ _ _ h => hval_inj h)]
        _ ≤ g P t := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
          hterm_nn q t (Finset.mem_filter.mp hq).2.pos
    have hP_le : g P t ≤ M₀ + 1 := not_lt.mp (h P)
    exact hle.trans hP_le
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover (fun P : ℕ => {t : ℝ | M₀ + 1 < g P t})
    (fun P => isOpen_lt continuous_const (hg_cont P)) hcov
  set P := S.sup id
  have hP_ge : ∀ t ∈ Set.Icc (-K) K, M₀ + 1 < g P t := by
    intro t ht
    have hmem := hS ht
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨Q, hQS, hQt⟩ := hmem
    have hQP : Q ≤ P := Finset.le_sup (f := id) hQS
    have hmono : g Q t ≤ g P t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
        hterm_nn q t (Finset.mem_filter.mp hq).2.pos
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.trans hQP⟩, hq.2⟩
    linarith
  -- Choose `σ₀ > 1` so that `(max P 2) ^ (σ₀ - 1) ≤ (M₀ + 1) / M₀`
  set B : ℝ := max (P : ℝ) 2
  have hB1 : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  have hrat : 1 < (M₀ + 1) / M₀ := by rw [one_lt_div hM₀_pos]; linarith
  set δ := Real.log ((M₀ + 1) / M₀) / Real.log B
  have hδ : 0 < δ := div_pos (Real.log_pos hrat) hlogB
  refine ⟨1 + δ, by linarith, fun σ hσ t ht => ?_⟩
  have hσ1 : 1 < σ := hσ.1
  have hσlt : σ - 1 < δ := by linarith [hσ.2]
  have hBpow : B ^ (σ - 1) ≤ (M₀ + 1) / M₀ := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < B)]
    calc
      Real.exp (Real.log B * (σ - 1)) ≤ Real.exp (Real.log B * δ) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hσlt.le hlogB.le
      _ = Real.exp (Real.log ((M₀ + 1) / M₀)) := by
        congr 1; dsimp [δ]; field_simp
      _ = (M₀ + 1) / M₀ := Real.exp_log (by positivity)
  have hsum_ge : M₀ ≤ ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ := by
    have hstep : (M₀ / (M₀ + 1)) * g P t ≤ ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
        (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ := by
      dsimp [g]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hpP : (p : ℝ) ≤ B := (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ P).trans (le_max_left _ _)
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpow_le : (p : ℝ) ^ (σ - 1) ≤ (M₀ + 1) / M₀ :=
        (Real.rpow_le_rpow hp_pos.le hpP (by linarith)).trans hBpow
      have hinv : M₀ / (M₀ + 1) ≤ ((p : ℝ) ^ (σ - 1))⁻¹ := by
        rw [← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
        have h1 : (M₀ / (M₀ + 1)) * (p : ℝ) ^ (σ - 1) ≤ (M₀ / (M₀ + 1)) * ((M₀ + 1) / M₀) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have h2 : (M₀ / (M₀ + 1)) * ((M₀ + 1) / M₀) = 1 := by field_simp
        linarith
      have hnum_nn : 0 ≤ (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) := by
        have hdiv_nn := hterm_nn p t hpr.pos
        exact (div_nonneg_iff.mp hdiv_nn).elim And.left fun hc => absurd hc.2 (not_le.mpr hp_pos)
      have hrpow_eq : (p : ℝ) ^ σ = (p : ℝ) * (p : ℝ) ^ (σ - 1) := by
        rw [← Real.rpow_one_add' hp_pos.le (by linarith)]; congr 1; ring
      rw [hrpow_eq, ← div_div, div_eq_mul_inv _ ((p : ℝ) ^ (σ - 1))]
      calc
        M₀ / (M₀ + 1) * ((1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ))
            = ((1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) * (M₀ / (M₀ + 1)) := by ring
        _ ≤ ((1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) * ((p : ℝ) ^ (σ - 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (div_nonneg hnum_nn hp_pos.le)
    have h1 := hP_ge t ht
    have h2 : M₀ ≤ (M₀ / (M₀ + 1)) * g P t := by
      have hM1 : 0 < M₀ + 1 := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hM1]
      nlinarith
    linarith
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ) ≤ ε₀ := by
    calc
      Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
          (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ)
          ≤ Real.exp (-(1 / 2 : ℝ) * M₀) := by
        apply Real.exp_le_exp.mpr; linarith
      _ ≤ Real.exp (-Real.log (1 / ε₀)) := by
        apply Real.exp_le_exp.mpr
        have : 2 * Real.log (1 / ε₀) + 2 ≤ M₀ := le_max_right _ _
        linarith
      _ = ε₀ := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  calc
    ‖L F ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ Real.exp (-(1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
            (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ) ^ σ) * zetaR σ :=
      euler_bound_finite hFmul hFbd hσ1 t P
    _ ≤ ε₀ * zetaR σ := mul_le_mul_of_nonneg_right hexp_le (zetaR_pos hσ1).le

/- Section 2: Gaussian Parseval for Dirichlet series and Gaussian tail bound -/

private noncomputable def partSum (a : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n

private noncomputable def stepFn (a : ℕ → ℂ) (σ v : ℝ) : ℂ :=
  if 0 ≤ v then partSum a (Real.exp v) * (Real.exp (-σ * v) : ℂ) else 0

private lemma partSum_norm_le {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {u : ℝ} (hu : 1 ≤ u) :
    ‖partSum a u‖ ≤ C * (Real.log u + 1) * u := by
  unfold partSum
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊u⌋₊, C * (Real.log u + 1) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h2 : (n : ℝ) ≤ u := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
        (Nat.floor_le (by linarith))
      have hlog : Real.log n ≤ Real.log u := Real.log_le_log (by exact_mod_cast h1) h2
      calc
        ‖a n‖ ≤ C * (Real.log n + 1) := ha n (by omega)
        _ ≤ C * (Real.log u + 1) := by gcongr
    _ = ((Finset.Icc 1 ⌊u⌋₊).card : ℝ) * (C * (Real.log u + 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ u * (C * (Real.log u + 1)) := by
      have hcard : ((Finset.Icc 1 ⌊u⌋₊).card : ℝ) ≤ u := by
        rw [Nat.card_Icc]
        have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
        have : ⌊u⌋₊ + 1 - 1 = ⌊u⌋₊ := by omega
        rw [this]; exact hfl
      have hnn : 0 ≤ C * (Real.log u + 1) :=
        mul_nonneg hC (by linarith [Real.log_nonneg hu])
      exact mul_le_mul_of_nonneg_right hcard hnn
    _ = C * (Real.log u + 1) * u := by ring

private lemma stepFn_exp_bound {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {σ : ℝ} (hσ : 1 < σ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ v : ℝ,
      ‖stepFn a σ v‖ ≤ if 0 ≤ v then M₀ * Real.exp (-((σ - 1) / 2) * v) else 0 := by
  set α := (σ - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  refine ⟨C * (1 / α + 1), by positivity, fun v => ?_⟩
  unfold stepFn
  split_ifs with hv
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp1 : 1 ≤ Real.exp v := Real.one_le_exp hv
    have hps := partSum_norm_le hC ha hexp1
    rw [Real.log_exp] at hps
    have hv_le : v + 1 ≤ (1 / α + 1) * Real.exp (α * v) := by
      have h1 : α * v + 1 ≤ Real.exp (α * v) := by linarith [Real.add_one_le_exp (α * v)]
      have h2 : v ≤ (1 / α) * Real.exp (α * v) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]
        nlinarith
      have h3 : (1 : ℝ) ≤ Real.exp (α * v) := Real.one_le_exp (mul_nonneg hα.le hv)
      nlinarith
    calc
      ‖partSum a (Real.exp v)‖ * Real.exp (-σ * v)
          ≤ (C * (v + 1) * Real.exp v) * Real.exp (-σ * v) :=
        mul_le_mul_of_nonneg_right hps (Real.exp_pos _).le
      _ = C * (v + 1) * Real.exp (-(σ - 1) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      _ ≤ C * ((1 / α + 1) * Real.exp (α * v)) * Real.exp (-(σ - 1) * v) := by
        gcongr
      _ = C * (1 / α + 1) * Real.exp (-α * v) := by
        rw [← mul_assoc C (1 / α + 1), mul_assoc (C * (1 / α + 1)), ← Real.exp_add]
        congr 2; dsimp [α]; ring
  · simp

private lemma measurable_stepFn (a : ℕ → ℂ) (σ : ℝ) : Measurable (stepFn a σ) := by
  have hps : Measurable (fun v : ℝ => partSum a (Real.exp v)) := by
    have hfl : Measurable (fun v : ℝ => ⌊Real.exp v⌋₊) :=
      Nat.measurable_floor.comp Real.continuous_exp.measurable
    have hnat : Measurable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) := measurable_from_nat
    exact hnat.comp hfl
  exact Measurable.ite measurableSet_Ici
    (hps.mul (Complex.continuous_ofReal.measurable.comp (by fun_prop))) measurable_const

private lemma integrable_stepFn {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (stepFn a σ) := by
  obtain ⟨M₀, _, hbd⟩ := stepFn_exp_bound hC ha hσ
  have hdom : Integrable (fun v : ℝ => if 0 ≤ v then M₀ * Real.exp (-((σ - 1) / 2) * v) else 0) := by
    have h1 : IntegrableOn (fun v : ℝ => M₀ * Real.exp (-((σ - 1) / 2) * v)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -((σ - 1) / 2) < 0) 0).const_mul M₀
    have h2 : IntegrableOn (fun v : ℝ => M₀ * Real.exp (-((σ - 1) / 2) * v)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr h1
    rw [← integrable_indicator_iff measurableSet_Ici] at h2
    exact h2.congr (Eventually.of_forall fun v => by simp [Set.indicator])
  exact hdom.mono' (measurable_stepFn a σ).aestronglyMeasurable (Eventually.of_forall hbd)

private lemma integrable_stepFn_norm_sq {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun v : ℝ => ‖stepFn a σ v‖ ^ 2) := by
  obtain ⟨M₀, hM₀, hbd⟩ := stepFn_exp_bound hC ha hσ
  have hdom := (integrable_stepFn hC ha hσ).norm.const_mul M₀
  refine hdom.mono' ((measurable_stepFn a σ).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  have hle : ‖stepFn a σ v‖ ≤ M₀ := by
    have hv := hbd v
    split_ifs at hv with h0
    · exact hv.trans (mul_le_of_le_one_right hM₀ (Real.exp_le_one_iff.mpr (by nlinarith)))
    · linarith
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma stepFn_continuousAt_ae (a : ℕ → ℂ) (σ : ℝ) :
    ∀ᵐ v : ℝ, ContinuousAt (stepFn a σ) v := by
  let bad : Set ℝ := Set.range (fun n : ℕ => Real.log n)
  have hbad : volume bad = 0 := (Set.countable_range _).measure_zero volume
  have hae : ∀ᵐ v : ℝ, v ∉ bad := by
    rw [ae_iff]; simpa using hbad
  filter_upwards [hae] with v hv
  have hv0 : v ≠ 0 := fun h => hv ⟨1, by simp [h]⟩
  rcases lt_or_gt_of_ne hv0 with hlt | hgt
  · have hev : stepFn a σ =ᶠ[𝓝 v] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with w hw
      simp only [stepFn, if_neg (not_le.mpr (Set.mem_Iio.mp hw))]
    exact continuousAt_const.congr hev.symm
  · set k := ⌊Real.exp v⌋₊
    have hlt1 : (k : ℝ) < Real.exp v := by
      refine lt_of_le_of_ne (Nat.floor_le (Real.exp_pos v).le) ?_
      intro heq
      apply hv
      refine ⟨k, ?_⟩
      change Real.log (k : ℝ) = v
      rw [heq, Real.log_exp]
    have hlt2 : Real.exp v < (k + 1 : ℝ) := Nat.lt_floor_add_one (Real.exp v)
    have hopen : IsOpen {w : ℝ | 0 < w ∧ (k : ℝ) < Real.exp w ∧ Real.exp w < (k + 1 : ℝ)} :=
      (isOpen_lt continuous_const continuous_id).inter
        ((isOpen_lt continuous_const Real.continuous_exp).inter
          (isOpen_lt Real.continuous_exp continuous_const))
    have hev : stepFn a σ =ᶠ[𝓝 v] fun w => partSum a (k : ℝ) * (Real.exp (-σ * w) : ℂ) := by
      filter_upwards [hopen.mem_nhds ⟨hgt, hlt1, hlt2⟩] with w hw
      have hfl : ⌊Real.exp w⌋₊ = k := (Nat.floor_eq_iff (Real.exp_pos w).le).mpr ⟨hw.2.1.le, hw.2.2⟩
      simp only [stepFn, if_pos hw.1.le, partSum, hfl, Nat.floor_natCast]
    have hcont : ContinuousAt (fun w : ℝ => partSum a (k : ℝ) * (Real.exp (-σ * w) : ℂ)) v := by
      fun_prop
    exact hcont.congr hev.symm

private lemma fourier_stepFn_eq {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ∫ v : ℝ, stepFn a σ v * Complex.exp (-(t : ℂ) * v * I) =
      dirSeries a ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ]
  let term : ℕ → ℝ → ℂ := fun n v =>
    if n = 0 then 0 else if Real.log n ≤ v then a n * Complex.exp (-s * v) else 0
  have hpoint : ∀ v : ℝ, stepFn a σ v * Complex.exp (-(t : ℂ) * v * I) = ∑' n : ℕ, term n v := by
    intro v
    by_cases hv : 0 ≤ v
    · simp only [stepFn, if_pos hv, partSum, Finset.sum_mul]
      symm
      rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp v⌋₊)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h2 : (n : ℝ) ≤ Real.exp v :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos v).le)
        have hlog : Real.log n ≤ v := by
          rw [Real.log_le_iff_le_exp (by exact_mod_cast h1)]; exact h2
        simp only [term, show n ≠ 0 by omega, ↓reduceIte, hlog]
        rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; dsimp [s]; push_cast; ring
      · intro n hn
        dsimp only [term]
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte]
          split_ifs with hlog
          · exfalso
            apply hn
            refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, Nat.le_floor ?_⟩
            exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mp hlog
          · rfl
    · simp only [stepFn, if_neg hv, zero_mul]
      have hzero : ∀ n : ℕ, term n v = 0 := fun n => by
        dsimp only [term]
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte]
          have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn0)
          rw [if_neg (by linarith)]
      simp [hzero]
  have hint_term : ∀ n : ℕ, ∫ v : ℝ, term n v =
      (if n = 0 then 0 else a n * (n : ℂ) ^ (-s)) / s := by
    intro n
    by_cases hn0 : n = 0
    · simp [term, hn0]
    · simp only [term, hn0, ↓reduceIte]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hrew : (fun v : ℝ => if Real.log n ≤ v then a n * Complex.exp (-s * v) else 0) =
          Set.indicator (Set.Ici (Real.log n)) (fun v : ℝ => a n * Complex.exp (-s * v)) := by
        ext v; simp [Set.indicator]
      rw [hrew, integral_indicator measurableSet_Ici,
        integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp [s]; linarith : (-s).re < 0) (Real.log n)]
      have hcpow : Complex.exp (-s * (Real.log n : ℂ)) = (n : ℂ) ^ (-s) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn0),
          ← Complex.ofReal_natCast, Complex.ofReal_log hpos.le, mul_comm]
      rw [hcpow]
      ring
  have hlint_term : ∀ n : ℕ, ∫⁻ v : ℝ, ‖term n v‖ₑ =
      ENNReal.ofReal (if n = 0 then 0 else ‖a n‖ * (n : ℝ) ^ (-σ) / σ) := by
    intro n
    by_cases hn0 : n = 0
    · simp [term, hn0]
    · simp only [term, hn0, ↓reduceIte]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hnorm : ∀ v : ℝ, ‖if Real.log n ≤ v then a n * Complex.exp (-s * v) else 0‖ =
          Set.indicator (Set.Ici (Real.log n)) (fun v : ℝ => ‖a n‖ * Real.exp (-σ * v)) v := by
        intro v
        by_cases hv : Real.log n ≤ v
        · simp only [hv, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ici.mpr hv), norm_mul,
            Complex.norm_exp]
          congr 2; simp [s]
        · simp only [hv, ↓reduceIte, norm_zero, Set.indicator_of_notMem (show v ∉ Set.Ici (Real.log n) from hv)]
      have hnn : ∀ v : ℝ, 0 ≤ Set.indicator (Set.Ici (Real.log n)) (fun v : ℝ => ‖a n‖ * Real.exp (-σ * v)) v := by
        intro v; by_cases hv : Real.log n ≤ v <;> simp [Set.indicator, hv, mul_nonneg (norm_nonneg _) (Real.exp_pos _).le]
      have hint : Integrable (Set.indicator (Set.Ici (Real.log n)) (fun v : ℝ => ‖a n‖ * Real.exp (-σ * v))) := by
        rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_exp_mul_Ioi (by linarith : -σ < 0) (Real.log n)).const_mul ‖a n‖
      have h1 : ∫⁻ v : ℝ, ‖if Real.log n ≤ v then a n * Complex.exp (-s * v) else 0‖ₑ =
          ENNReal.ofReal (∫ v : ℝ, Set.indicator (Set.Ici (Real.log n)) (fun v : ℝ => ‖a n‖ * Real.exp (-σ * v)) v) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
        refine lintegral_congr fun v => ?_
        rw [← ofReal_norm, hnorm v]
      rw [h1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_const_mul, integral_exp_mul_Ioi (by linarith : -σ < 0) (Real.log n)]
      congr 1
      have hrpow : Real.exp (-σ * Real.log n) = (n : ℝ) ^ (-σ) := by
        rw [Real.rpow_def_of_pos hpos, mul_comm]
      rw [hrpow]; ring
  have hsum_ne_top : (∑' n : ℕ, ∫⁻ v : ℝ, ‖term n v‖ₑ) ≠ ⊤ := by
    simp_rw [hlint_term]
    have hsumR : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ‖a n‖ * (n : ℝ) ^ (-σ) / σ) := by
      have hbase := (summable_dirSeries_of_bound ha hs_re).div_const σ
      refine hbase.congr fun n => ?_
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte, norm_mul, norm_natCast_cpow_neg (Nat.pos_of_ne_zero hn0)]
        have hsre : s.re = σ := by simp [s]
        rw [hsre]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]; positivity) hsumR]
    exact ENNReal.ofReal_ne_top
  simp_rw [hpoint]
  rw [MeasureTheory.integral_tsum (fun n => by
    by_cases hn0 : n = 0
    · simp only [term, hn0, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [term, hn0, ↓reduceIte]
      exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable)
    hsum_ne_top]
  simp_rw [hint_term]
  rw [tsum_div_const]
  rfl

private lemma gaussian_parseval_identity {g : ℝ → ℂ} (hg_meas : Measurable g)
    (hg_int : Integrable g) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t : ℝ, Real.exp (-δ * t ^ 2) * ‖∫ v : ℝ, g v * Complex.exp (-(t : ℂ) * v * I)‖ ^ 2 =
      Real.sqrt (Real.pi / δ) *
        ∫ v : ℝ, ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re *
          Real.exp (-(v - w) ^ 2 / (4 * δ)) := by
  let gh : ℝ → ℂ := fun t => ∫ v : ℝ, g v * Complex.exp (-(t : ℂ) * v * I)
  have hgh_bd : ∀ t : ℝ, ‖gh t‖ ≤ ∫ v : ℝ, ‖g v‖ := by
    intro t
    calc
      ‖gh t‖ ≤ ∫ v : ℝ, ‖g v * Complex.exp (-(t : ℂ) * v * I)‖ := norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, ‖g v‖ := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [norm_mul, show -(t : ℂ) * v * I = ((-t * v : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Prove the complex identity first, then take `.re`
  have hC : (∫ t : ℝ, (Real.exp (-δ * t ^ 2) : ℂ) * (gh t * starRingEnd ℂ (gh t))) =
      ((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) *
        ∫ v : ℝ, ∫ w : ℝ, g v * starRingEnd ℂ (g w) *
          (Real.exp (-(v - w) ^ 2 / (4 * δ)) : ℂ) := by
    have hconj : ∀ t : ℝ, starRingEnd ℂ (gh t) = ∫ w : ℝ, starRingEnd ℂ (g w) * Complex.exp ((t : ℂ) * w * I) := by
      intro t
      dsimp only [gh]
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj]
      congr 2; simp
    have hprod_eq : ∀ t : ℝ, (Real.exp (-δ * t ^ 2) : ℂ) * (gh t * starRingEnd ℂ (gh t)) =
        ∫ p : ℝ × ℝ, g p.1 * starRingEnd ℂ (g p.2) *
          (Complex.exp (I * ((p.2 - p.1 : ℝ) : ℂ) * t) * Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2)) ∂(volume.prod volume) := by
      intro t
      rw [hconj t]
      dsimp only [gh]
      have h1 : (∫ v : ℝ, g v * Complex.exp (-(t : ℂ) * v * I)) *
          (∫ w : ℝ, starRingEnd ℂ (g w) * Complex.exp ((t : ℂ) * w * I)) =
          ∫ p : ℝ × ℝ, (g p.1 * Complex.exp (-(t : ℂ) * p.1 * I)) *
            (starRingEnd ℂ (g p.2) * Complex.exp ((t : ℂ) * p.2 * I)) ∂(volume.prod volume) :=
        (integral_prod_mul (fun v => g v * Complex.exp (-(t : ℂ) * v * I))
          (fun w => starRingEnd ℂ (g w) * Complex.exp ((t : ℂ) * w * I))).symm
      rw [h1, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      have hexp1 : Complex.exp (-(t : ℂ) * p.1 * I) * Complex.exp ((t : ℂ) * p.2 * I) =
          Complex.exp (I * ((p.2 - p.1 : ℝ) : ℂ) * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : (Real.exp (-δ * t ^ 2) : ℂ) = Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp2, ← hexp1]; ring
    simp_rw [hprod_eq]
    -- Fubini swap between `t : ℝ` and `p : ℝ × ℝ`
    have hint_triple : Integrable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
        g p.1 * starRingEnd ℂ (g p.2) *
          (Complex.exp (I * ((p.2 - p.1 : ℝ) : ℂ) * t) * Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2)))
        (volume.prod (volume.prod volume)) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) =>
          g p.1 * starRingEnd ℂ (g p.2) *
            (Complex.exp (I * ((p.2 - p.1 : ℝ) : ℂ) * t) * Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2)))
          (volume.prod (volume.prod volume)) := by
        have h1 : Measurable (fun x : ℝ × (ℝ × ℝ) => g x.2.1) := hg_meas.comp (measurable_fst.comp measurable_snd)
        have h2 : Measurable (fun x : ℝ × (ℝ × ℝ) => starRingEnd ℂ (g x.2.2)) :=
          Complex.continuous_conj.measurable.comp (hg_meas.comp (measurable_snd.comp measurable_snd))
        have h3 : Measurable (fun x : ℝ × (ℝ × ℝ) =>
            Complex.exp (I * ((x.2.2 - x.2.1 : ℝ) : ℂ) * x.1) * Complex.exp (-(δ : ℂ) * (x.1 : ℂ) ^ 2)) := by
          fun_prop
        exact ((h1.mul h2).mul h3).aestronglyMeasurable
      have hdom : Integrable (fun x : ℝ × (ℝ × ℝ) =>
          Real.exp (-δ * x.1 ^ 2) * (‖g x.2.1‖ * ‖g x.2.2‖)) (volume.prod (volume.prod volume)) :=
        (integrable_exp_neg_mul_sq hδ).mul_prod (hg_int.norm.mul_prod hg_int.norm)
      refine hdom.mono' hmeas (Eventually.of_forall fun ⟨t, v, w⟩ => ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_conj]
      have hn1 : ‖Complex.exp (I * ((w - v : ℝ) : ℂ) * t)‖ = 1 := by
        rw [show I * ((w - v : ℝ) : ℂ) * t = (((w - v) * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2)‖ = Real.exp (-δ * t ^ 2) := by
        rw [show -(δ : ℂ) * (t : ℂ) ^ 2 = ((-δ * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal]
      rw [hn1, hn2, one_mul]; ring_nf; exact le_rfl
    rw [integral_integral_swap hint_triple]
    have hgauss : ∀ p : ℝ × ℝ, ∫ t : ℝ,
        g p.1 * starRingEnd ℂ (g p.2) *
          (Complex.exp (I * ((p.2 - p.1 : ℝ) : ℂ) * t) * Complex.exp (-(δ : ℂ) * (t : ℂ) ^ 2)) =
        ((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) *
          (g p.1 * starRingEnd ℂ (g p.2) * (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ)) := by
      intro ⟨v, w⟩
      rw [integral_const_mul,
        fourierIntegral_gaussian (by simp [hδ] : 0 < (δ : ℂ).re) ((w - v : ℝ) : ℂ)]
      have hsqrt : ((Real.pi : ℂ) / (δ : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / δ), Real.sqrt_eq_rpow]
      have hexp : Complex.exp (-((w - v : ℝ) : ℂ) ^ 2 / (4 * (δ : ℂ))) =
          (Real.exp (-(v - w) ^ 2 / (4 * δ)) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hsqrt, hexp]; ring
    simp_rw [hgauss]
    rw [integral_const_mul]
    congr 1
    have hint_vw : Integrable (fun p : ℝ × ℝ =>
        g p.1 * starRingEnd ℂ (g p.2) * (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          g p.1 * starRingEnd ℂ (g p.2) * (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ))
          (volume.prod volume) := by
        have h1 : Measurable (fun p : ℝ × ℝ => g p.1) := hg_meas.comp measurable_fst
        have h2 : Measurable (fun p : ℝ × ℝ => starRingEnd ℂ (g p.2)) :=
          Complex.continuous_conj.measurable.comp (hg_meas.comp measurable_snd)
        have h3 : Measurable (fun p : ℝ × ℝ => (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ)) := by
          fun_prop
        exact ((h1.mul h2).mul h3).aestronglyMeasurable
      refine (hg_int.norm.mul_prod hg_int.norm).mono' hmeas (Eventually.of_forall fun ⟨v, w⟩ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    exact integral_prod _ hint_vw
  -- Take real part of `hC`
  have hre := congrArg Complex.re hC
  have hLHS_int : Integrable (fun t : ℝ => (Real.exp (-δ * t ^ 2) : ℂ) * (gh t * starRingEnd ℂ (gh t))) := by
    have hcont : Continuous gh := by
      refine continuous_of_dominated (bound := fun v => ‖g v‖) ?_ ?_ hg_int.norm ?_
      · intro t; exact (hg_meas.mul (by fun_prop)).aestronglyMeasurable
      · intro t; exact Eventually.of_forall fun v => by
          rw [norm_mul, show -(t : ℂ) * v * I = ((-t * v : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      · exact Eventually.of_forall fun v => by fun_prop
    refine ((integrable_exp_neg_mul_sq hδ).const_mul ((∫ v : ℝ, ‖g v‖) ^ 2)).mono'
      (by fun_prop : Continuous fun t : ℝ =>
        (Real.exp (-δ * t ^ 2) : ℂ) * (gh t * starRingEnd ℂ (gh t))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_conj, ← sq]
    have h1 := hgh_bd t
    have h2 : ‖gh t‖ ^ 2 ≤ (∫ v : ℝ, ‖g v‖) ^ 2 := by nlinarith [norm_nonneg (gh t)]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-δ * t ^ 2)).le
    linarith
  have hLHS_re : (∫ t : ℝ, (Real.exp (-δ * t ^ 2) : ℂ) * (gh t * starRingEnd ℂ (gh t))).re =
      ∫ t : ℝ, Real.exp (-δ * t ^ 2) * ‖gh t‖ ^ 2 := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hLHS_int]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Complex.reCLM_apply, Complex.mul_conj', Complex.re_ofReal_mul]
    norm_cast
  have hRHS_re : (((Real.sqrt (Real.pi / δ) : ℝ) : ℂ) *
      ∫ v : ℝ, ∫ w : ℝ, g v * starRingEnd ℂ (g w) * (Real.exp (-(v - w) ^ 2 / (4 * δ)) : ℂ)).re =
      Real.sqrt (Real.pi / δ) *
        ∫ v : ℝ, ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ)) := by
    rw [Complex.re_ofReal_mul]
    congr 1
    have hint_vw : Integrable (fun p : ℝ × ℝ =>
        g p.1 * starRingEnd ℂ (g p.2) * (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          g p.1 * starRingEnd ℂ (g p.2) * (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ))
          (volume.prod volume) := by
        have h1 : Measurable (fun p : ℝ × ℝ => g p.1) := hg_meas.comp measurable_fst
        have h2 : Measurable (fun p : ℝ × ℝ => starRingEnd ℂ (g p.2)) :=
          Complex.continuous_conj.measurable.comp (hg_meas.comp measurable_snd)
        have h3 : Measurable (fun p : ℝ × ℝ => (Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) : ℂ)) := by
          fun_prop
        exact ((h1.mul h2).mul h3).aestronglyMeasurable
      refine (hg_int.norm.mul_prod hg_int.norm).mono' hmeas (Eventually.of_forall fun ⟨v, w⟩ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_vw.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hint_w : Integrable (fun w : ℝ =>
        g v * starRingEnd ℂ (g w) * (Real.exp (-(v - w) ^ 2 / (4 * δ)) : ℂ)) := by
      have hmeas : AEStronglyMeasurable (fun w : ℝ =>
          g v * starRingEnd ℂ (g w) * (Real.exp (-(v - w) ^ 2 / (4 * δ)) : ℂ)) volume := by
        have h2 : Measurable (fun w : ℝ => starRingEnd ℂ (g w)) :=
          Complex.continuous_conj.measurable.comp hg_meas
        have h3 : Measurable (fun w : ℝ => (Real.exp (-(v - w) ^ 2 / (4 * δ)) : ℂ)) := by fun_prop
        exact ((measurable_const.mul h2).mul h3).aestronglyMeasurable
      refine (hg_int.norm.const_mul ‖g v‖).mono' hmeas (Eventually.of_forall fun w => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_w]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hLHS_re, hRHS_re] at hre
  exact hre

private lemma parseval_stepFn_eq {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 < n → ‖a n‖ ≤ C * (Real.log n + 1)) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun t : ℝ => ‖dirSeries a ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ∧
    ∫ t : ℝ, ‖dirSeries a ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      2 * Real.pi * ∫ v : ℝ, ‖stepFn a σ v‖ ^ 2 := by
  let g := stepFn a σ
  have hg_meas : Measurable g := measurable_stepFn a σ
  have hg_int : Integrable g := integrable_stepFn hC ha hσ
  have hg_sq : Integrable (fun v : ℝ => ‖g v‖ ^ 2) := integrable_stepFn_norm_sq hC ha hσ
  obtain ⟨M₀, hM₀, hg_exp⟩ := stepFn_exp_bound hC ha hσ
  have hg_bd : ∀ v : ℝ, ‖g v‖ ≤ M₀ := fun v => by
    have h := hg_exp v
    split_ifs at h with hv
    · exact h.trans (mul_le_of_le_one_right hM₀ (Real.exp_le_one_iff.mpr (by nlinarith)))
    · linarith
  let gh : ℝ → ℂ := fun t => ∫ v : ℝ, g v * Complex.exp (-(t : ℂ) * v * I)
  have hgh_eq : ∀ t : ℝ, gh t = dirSeries a ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I) :=
    fun t => fourier_stepFn_eq ha hσ t
  have hgh_cont : Continuous gh := by
    refine continuous_of_dominated (bound := fun v => ‖g v‖) ?_ ?_ hg_int.norm ?_
    · intro t; exact (hg_meas.mul (by fun_prop)).aestronglyMeasurable
    · intro t; exact Eventually.of_forall fun v => by
        rw [norm_mul, show -(t : ℂ) * v * I = ((-t * v : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    · exact Eventually.of_forall fun v => by fun_prop
  -- Uniform upper bound for every δ > 0
  have hle_delta : ∀ δ : ℝ, 0 < δ →
      ∫ t : ℝ, Real.exp (-δ * t ^ 2) * ‖gh t‖ ^ 2 ≤ 2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2 := by
    intro δ hδ
    rw [gaussian_parseval_identity hg_meas hg_int hδ]
    have hK_int : ∀ x : ℝ, ∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * δ)) = 2 * Real.sqrt (Real.pi * δ) := by
      intro x
      have h1 : (fun y : ℝ => Real.exp (-(x - y) ^ 2 / (4 * δ))) =
          fun y => Real.exp (-(1 / (4 * δ)) * (y - x) ^ 2) := by
        ext y; congr 1; ring
      rw [h1, integral_sub_right_eq_self (fun u => Real.exp (-(1 / (4 * δ)) * u ^ 2)) x,
        integral_gaussian]
      have h2 : Real.pi / (1 / (4 * δ)) = 4 * (Real.pi * δ) := by field_simp
      rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    have hmul_const : Real.sqrt (Real.pi / δ) * (2 * Real.sqrt (Real.pi * δ)) = 2 * Real.pi := by
      calc
        Real.sqrt (Real.pi / δ) * (2 * Real.sqrt (Real.pi * δ))
            = 2 * (Real.sqrt (Real.pi / δ) * Real.sqrt (Real.pi * δ)) := by ring
        _ = 2 * Real.sqrt ((Real.pi / δ) * (Real.pi * δ)) := by
          rw [← Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (Real.pi ^ 2) := by congr 2; field_simp
        _ = 2 * Real.pi := by rw [Real.sqrt_sq Real.pi_pos.le]
    have hpt : ∀ v w : ℝ,
        (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ)) ≤
          ((‖g v‖ ^ 2 + ‖g w‖ ^ 2) / 2) * Real.exp (-(v - w) ^ 2 / (4 * δ)) := by
      intro v w
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : (g v * starRingEnd ℂ (g w)).re ≤ ‖g v‖ * ‖g w‖ := by
        calc
          (g v * starRingEnd ℂ (g w)).re ≤ ‖g v * starRingEnd ℂ (g w)‖ := Complex.re_le_norm _
          _ = ‖g v‖ * ‖g w‖ := by rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖g v‖ - ‖g w‖)]
    have hdom1 : Integrable (fun p : ℝ × ℝ => ‖g p.1‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖g p.1‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)))
          (volume.prod volume) :=
        (((hg_meas.norm.pow_const 2).comp measurable_fst).mul (by fun_prop)).aestronglyMeasurable
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
      · dsimp only
        have h1 : (fun w : ℝ => ‖g v‖ ^ 2 * Real.exp (-(v - w) ^ 2 / (4 * δ))) =
            fun w => ‖g v‖ ^ 2 * Real.exp (-(1 / (4 * δ)) * (w - v) ^ 2) := by
          ext w; congr 2; ring
        rw [h1]
        exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * δ))).comp_sub_right v).const_mul _
      · have heq : (fun v : ℝ => ∫ w : ℝ, ‖‖g v‖ ^ 2 * Real.exp (-(v - w) ^ 2 / (4 * δ))‖) =
            fun v : ℝ => ‖g v‖ ^ 2 * (2 * Real.sqrt (Real.pi * δ)) := by
          ext v
          simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          rw [integral_const_mul, hK_int v]
        rw [heq]
        exact hg_sq.mul_const _
    have hdom2 : Integrable (fun p : ℝ × ℝ => ‖g p.2‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)))
        (volume.prod volume) := by
      have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap
      have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr hdom1
      refine h2.congr (Eventually.of_forall fun ⟨v, w⟩ => ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk]
      congr 2; ring
    have hdom_sum : Integrable (fun p : ℝ × ℝ =>
        ((‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) / 2) * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)))
        (volume.prod volume) := by
      have h := (hdom1.add hdom2).div_const 2
      refine h.congr (Eventually.of_forall fun p => by simp [Pi.add_apply]; ring)
    have hint_lhs : Integrable (fun p : ℝ × ℝ =>
        (g p.1 * starRingEnd ℂ (g p.2)).re * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          (g p.1 * starRingEnd ℂ (g p.2)).re * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)))
          (volume.prod volume) := by
        have h1 : Measurable (fun p : ℝ × ℝ => g p.1) := hg_meas.comp measurable_fst
        have h2 : Measurable (fun p : ℝ × ℝ => starRingEnd ℂ (g p.2)) :=
          Complex.continuous_conj.measurable.comp (hg_meas.comp measurable_snd)
        exact ((Complex.continuous_re.measurable.comp (h1.mul h2)).mul (by fun_prop)).aestronglyMeasurable
      refine (hg_int.norm.mul_prod hg_int.norm).mono' hmeas (Eventually.of_forall fun ⟨v, w⟩ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |(g v * starRingEnd ℂ (g w)).re| ≤ ‖g v‖ * ‖g w‖ := by
        calc
          |(g v * starRingEnd ℂ (g w)).re| ≤ ‖g v * starRingEnd ℂ (g w)‖ := Complex.abs_re_le_norm _
          _ = ‖g v‖ * ‖g w‖ := by rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    have hint_le : ∫ v : ℝ, ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ)) ≤
        ∫ v : ℝ, ∫ w : ℝ, ((‖g v‖ ^ 2 + ‖g w‖ ^ 2) / 2) * Real.exp (-(v - w) ^ 2 / (4 * δ)) := by
      rw [← integral_prod _ hint_lhs, ← integral_prod _ hdom_sum]
      exact integral_mono hint_lhs hdom_sum fun ⟨v, w⟩ => hpt v w
    have hrhs_eval : ∫ v : ℝ, ∫ w : ℝ, ((‖g v‖ ^ 2 + ‖g w‖ ^ 2) / 2) * Real.exp (-(v - w) ^ 2 / (4 * δ)) =
        (2 * Real.sqrt (Real.pi * δ)) * ∫ v : ℝ, ‖g v‖ ^ 2 := by
      rw [← integral_prod _ hdom_sum]
      have hrew : (fun p : ℝ × ℝ => ((‖g p.1‖ ^ 2 + ‖g p.2‖ ^ 2) / 2) * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ))) =
          fun p => (‖g p.1‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) +
            ‖g p.2‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ))) / 2 := by ext p; ring
      rw [hrew, integral_div, integral_add hdom1 hdom2]
      have hev1 : ∫ p : ℝ × ℝ, ‖g p.1‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) ∂(volume.prod volume) =
          (2 * Real.sqrt (Real.pi * δ)) * ∫ v : ℝ, ‖g v‖ ^ 2 := by
        rw [integral_prod _ hdom1]
        simp_rw [integral_const_mul, hK_int]
        rw [integral_mul_const]; ring
      have hev2 : ∫ p : ℝ × ℝ, ‖g p.2‖ ^ 2 * Real.exp (-(p.1 - p.2) ^ 2 / (4 * δ)) ∂(volume.prod volume) =
          (2 * Real.sqrt (Real.pi * δ)) * ∫ v : ℝ, ‖g v‖ ^ 2 := by
        rw [integral_prod_symm _ hdom2]
        have hK_int' : ∀ w : ℝ, ∫ v : ℝ, Real.exp (-(v - w) ^ 2 / (4 * δ)) = 2 * Real.sqrt (Real.pi * δ) := by
          intro w
          have : (fun v : ℝ => Real.exp (-(v - w) ^ 2 / (4 * δ))) =
              fun v => Real.exp (-(w - v) ^ 2 / (4 * δ)) := by ext v; congr 2; ring
          rw [this, hK_int w]
        simp_rw [integral_const_mul, hK_int']
        rw [integral_mul_const]; ring
      rw [hev1, hev2]; ring
    calc
      Real.sqrt (Real.pi / δ) * ∫ v : ℝ, ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ))
          ≤ Real.sqrt (Real.pi / δ) * ((2 * Real.sqrt (Real.pi * δ)) * ∫ v : ℝ, ‖g v‖ ^ 2) := by
        rw [← hrhs_eval]
        exact mul_le_mul_of_nonneg_left hint_le (Real.sqrt_nonneg _)
      _ = 2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2 := by rw [← mul_assoc, hmul_const]
  -- Monotone convergence as δ = 1/(k+1) → 0 gives integrability and ≤
  have hlint_le : ∫⁻ t : ℝ, ENNReal.ofReal (‖gh t‖ ^ 2) ≤ ENNReal.ofReal (2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2) := by
    let fn : ℕ → ℝ → ENNReal := fun k t =>
      ENNReal.ofReal (Real.exp (-(1 / ((k : ℝ) + 1)) * t ^ 2) * ‖gh t‖ ^ 2)
    have hmeas : ∀ k, Measurable (fn k) := fun k => by
      dsimp only [fn]; fun_prop
    have hmono : Monotone fn := by
      intro k₁ k₂ hk t
      dsimp only [fn]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      have h1 : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      nlinarith [sq_nonneg t]
    have htend : ∀ t : ℝ, Tendsto (fun k => fn k t) atTop (𝓝 (ENNReal.ofReal (‖gh t‖ ^ 2))) := by
      intro t
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hinv : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1)) * t ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (h1.neg).mul_const (t ^ 2)
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp hinv).mul_const (‖gh t‖ ^ 2)
    rw [← lintegral_tendsto_of_tendsto_of_monotone (fun k => (hmeas k).aemeasurable)
      (Eventually.of_forall fun t => fun k₁ k₂ hk => hmono hk t)
      (Eventually.of_forall htend) |> tendsto_nhds_unique <|
      lintegral_tendsto_of_tendsto_of_monotone (fun k => (hmeas k).aemeasurable)
        (Eventually.of_forall fun t => fun k₁ k₂ hk => hmono hk t)
        (Eventually.of_forall htend)]
    -- Cleaner: use `le_of_tendsto` directly on `lintegral_tendsto_of_tendsto_of_monotone`!
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone
      (fun k => (hmeas k).aemeasurable)
      (Eventually.of_forall fun t => fun k₁ k₂ hk => hmono hk t)
      (Eventually.of_forall htend)) (Eventually.of_forall fun k => ?_)
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hint_k : Integrable (fun t : ℝ => Real.exp (-(1 / ((k : ℝ) + 1)) * t ^ 2) * ‖gh t‖ ^ 2) := by
      have hgh_bd : ∀ t : ℝ, ‖gh t‖ ≤ ∫ v : ℝ, ‖g v‖ := fun t =>
        (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun v => by
          dsimp only
          rw [norm_mul, show -(t : ℂ) * v * I = ((-t * v : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]))
      refine ((integrable_exp_neg_mul_sq hδ).const_mul ((∫ v : ℝ, ‖g v‖) ^ 2)).mono'
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-(1 / ((k : ℝ) + 1)) * t ^ 2) * ‖gh t‖ ^ 2).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have h1 : ‖gh t‖ ^ 2 ≤ (∫ v : ℝ, ‖g v‖) ^ 2 := by nlinarith [norm_nonneg (gh t), hgh_bd t]
      nlinarith [Real.exp_pos (-(1 / ((k : ℝ) + 1)) * t ^ 2)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hle_delta _ hδ)
  have hgh_sq_int : Integrable (fun t : ℝ => ‖gh t‖ ^ 2) := by
    refine ⟨(hgh_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hle_final : ∫ t : ℝ, ‖gh t‖ ^ 2 ≤ 2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2 := by
    have h1 : ENNReal.ofReal (∫ t : ℝ, ‖gh t‖ ^ 2) ≤ ENNReal.ofReal (2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgh_sq_int (Eventually.of_forall fun t => sq_nonneg _)]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun _ => sq_nonneg _))).mp h1
  -- Reverse inequality `2π ∫ ‖g‖² ≤ ∫ ‖gh‖²` by substituting `w = v + 2√δ u` and letting δ → 0⁺
  have hge_final : 2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2 ≤ ∫ t : ℝ, ‖gh t‖ ^ 2 := by
    let δn : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hδn_pos : ∀ k, 0 < δn k := fun k => by dsimp [δn]; positivity
    have hstep_le : ∀ k : ℕ,
        2 * Real.sqrt Real.pi * ∫ u : ℝ, Real.exp (-u ^ 2) *
          ∫ v : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re ≤
          ∫ t : ℝ, ‖gh t‖ ^ 2 := by
      intro k
      set δ := δn k
      have hδ : 0 < δ := hδn_pos k
      have h1 : ∫ t : ℝ, Real.exp (-δ * t ^ 2) * ‖gh t‖ ^ 2 ≤ ∫ t : ℝ, ‖gh t‖ ^ 2 := by
        refine integral_mono ?_ hgh_sq_int fun t =>
          mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
        exact hgh_sq_int.mono' (by fun_prop : Continuous fun t : ℝ =>
            Real.exp (-δ * t ^ 2) * ‖gh t‖ ^ 2).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
            exact mul_le_of_le_one_left (sq_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])))
      rw [gaussian_parseval_identity hg_meas hg_int hδ] at h1
      have hsub : Real.sqrt (Real.pi / δ) *
          ∫ v : ℝ, ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ)) =
          2 * Real.sqrt Real.pi * ∫ u : ℝ, Real.exp (-u ^ 2) *
            ∫ v : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))).re := by
        have hc : 0 < 2 * Real.sqrt δ := by positivity
        have hinner : ∀ v : ℝ,
            ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ)) =
            (2 * Real.sqrt δ) *
              ∫ u : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))).re * Real.exp (-u ^ 2) := by
          intro v
          have hshift : ∫ w : ℝ, (g v * starRingEnd ℂ (g w)).re * Real.exp (-(v - w) ^ 2 / (4 * δ)) =
              ∫ z : ℝ, (g v * starRingEnd ℂ (g (v + z))).re * Real.exp (-(v - (v + z)) ^ 2 / (4 * δ)) :=
            (MeasureTheory.integral_add_left_eq_self (G := ℝ) (E := ℝ)
              (fun y : ℝ => (g v * starRingEnd ℂ (g y)).re * Real.exp (-(v - y) ^ 2 / (4 * δ))) v).symm
          rw [hshift]
          have hscale := (Measure.integral_comp_mul_left
            (fun z : ℝ => (g v * starRingEnd ℂ (g (v + z))).re * Real.exp (-(v - (v + z)) ^ 2 / (4 * δ)))
            (2 * Real.sqrt δ))
          have hsc2 : ∫ u : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))).re *
              Real.exp (-(v - (v + 2 * Real.sqrt δ * u)) ^ 2 / (4 * δ)) =
              (2 * Real.sqrt δ)⁻¹ * ∫ z : ℝ,
                (g v * starRingEnd ℂ (g (v + z))).re * Real.exp (-(v - (v + z)) ^ 2 / (4 * δ)) := by
            simpa [abs_of_pos hc, abs_of_pos (Real.sqrt_pos.mpr hδ), smul_eq_mul] using hscale
          have hexp_eq : ∀ u : ℝ, -(v - (v + 2 * Real.sqrt δ * u)) ^ 2 / (4 * δ) = -u ^ 2 := by
            intro u
            have hsq : (2 * Real.sqrt δ * u) ^ 2 = 4 * δ * u ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]; ring
            have : (v - (v + 2 * Real.sqrt δ * u)) ^ 2 = 4 * δ * u ^ 2 := by
              rw [show v - (v + 2 * Real.sqrt δ * u) = -(2 * Real.sqrt δ * u) by ring, neg_sq, hsq]
            rw [this]; field_simp
          simp_rw [hexp_eq] at hsc2
          rw [hsc2, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        simp_rw [hinner]
        rw [integral_const_mul, ← mul_assoc]
        have hconst : Real.sqrt (Real.pi / δ) * (2 * Real.sqrt δ) = 2 * Real.sqrt Real.pi := by
          rw [Real.sqrt_div Real.pi_pos.le]; field_simp
        rw [hconst]
        congr 1
        -- Swap `v` and `u` via Fubini
        have hint_vu : Integrable (Function.uncurry fun (v u : ℝ) =>
            (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))).re * Real.exp (-u ^ 2))
            (volume.prod volume) := by
          have hmeas : AEStronglyMeasurable (Function.uncurry fun (v u : ℝ) =>
              (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))).re * Real.exp (-u ^ 2))
              (volume.prod volume) := by
            have h1 : Measurable (fun p : ℝ × ℝ => g p.1) := hg_meas.comp measurable_fst
            have h2 : Measurable (fun p : ℝ × ℝ => starRingEnd ℂ (g (p.1 + 2 * Real.sqrt δ * p.2))) :=
              Complex.continuous_conj.measurable.comp (hg_meas.comp (by fun_prop))
            exact ((Complex.continuous_re.measurable.comp (h1.mul h2)).mul (by fun_prop)).aestronglyMeasurable
          have hdom : Integrable (fun p : ℝ × ℝ => (M₀ * ‖g p.1‖) * Real.exp (-p.2 ^ 2))
              (volume.prod volume) :=
            (hg_int.norm.const_mul M₀).mul_prod (by simpa using integrable_exp_neg_mul_sq zero_lt_one)
          refine hdom.mono' hmeas (Eventually.of_forall fun ⟨v, u⟩ => ?_)
          simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc
            |(g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))).re|
                ≤ ‖g v * starRingEnd ℂ (g (v + 2 * Real.sqrt δ * u))‖ := Complex.abs_re_le_norm _
            _ = ‖g v‖ * ‖g (v + 2 * Real.sqrt δ * u)‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ ‖g v‖ * M₀ := mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)
            _ = M₀ * ‖g v‖ := mul_comm _ _
        rw [integral_integral_swap hint_vu]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [integral_mul_const, mul_comm]
      linarith
    -- Take limit as k → ∞ by double Dominated Convergence
    have hinner_tend : ∀ u : ℝ, Tendsto (fun k : ℕ =>
        ∫ v : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re)
        atTop (𝓝 (∫ v : ℝ, ‖g v‖ ^ 2)) := by
      intro u
      refine tendsto_integral_of_dominated_convergence (fun v => M₀ * ‖g v‖) ?_
        (hg_int.norm.const_mul M₀) ?_ ?_
      · intro k
        have h2 : Measurable (fun v : ℝ => starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))) :=
          Complex.continuous_conj.measurable.comp (hg_meas.comp (by fun_prop))
        exact (Complex.continuous_re.measurable.comp (hg_meas.mul h2)).aestronglyMeasurable
      · intro k
        exact Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs]
          calc
            |(g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re|
                ≤ ‖g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))‖ := Complex.abs_re_le_norm _
            _ = ‖g v‖ * ‖g (v + 2 * Real.sqrt (δn k) * u)‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ ‖g v‖ * M₀ := mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)
            _ = M₀ * ‖g v‖ := mul_comm _ _
      · filter_upwards [stepFn_continuousAt_ae a σ] with v hv
        have hshift : Tendsto (fun k : ℕ => v + 2 * Real.sqrt (δn k) * u) atTop (𝓝 v) := by
          have hδ0 : Tendsto δn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have hsq0 : Tendsto (fun k => Real.sqrt (δn k)) atTop (𝓝 0) := by
            have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hδ0
            simpa [Function.comp_def] using h1
          simpa using tendsto_const_nhds.add ((hsq0.const_mul 2).mul_const u)
        have hgt : Tendsto (fun k => g (v + 2 * Real.sqrt (δn k) * u)) atTop (𝓝 (g v)) :=
          hv.tendsto.comp hshift
        have hmul : Tendsto (fun k => (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re)
            atTop (𝓝 ((g v * starRingEnd ℂ (g v)).re)) :=
          Complex.continuous_re.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul (Complex.continuous_conj.continuousAt.tendsto.comp hgt))
        have hlim : (g v * starRingEnd ℂ (g v)).re = ‖g v‖ ^ 2 := by
          rw [Complex.mul_conj']; norm_cast
        rwa [hlim] at hmul
    have houter_tend : Tendsto (fun k : ℕ =>
        2 * Real.sqrt Real.pi * ∫ u : ℝ, Real.exp (-u ^ 2) *
          ∫ v : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re)
        atTop (𝓝 (2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2)) := by
      have hgauss1 : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      have htarget : 2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2 =
          2 * Real.sqrt Real.pi * ∫ u : ℝ, Real.exp (-u ^ 2) * ∫ v : ℝ, ‖g v‖ ^ 2 := by
        rw [integral_mul_const, hgauss1]
        have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
        calc
          2 * Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2
              = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * ∫ v : ℝ, ‖g v‖ ^ 2 := by rw [hsq]
          _ = 2 * Real.sqrt Real.pi * (Real.sqrt Real.pi * ∫ v : ℝ, ‖g v‖ ^ 2) := by ring
      rw [htarget]
      have hgauss_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
        simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
      refine Tendsto.const_mul _ ?_
      refine tendsto_integral_of_dominated_convergence
        (fun u => Real.exp (-u ^ 2) * (M₀ * ∫ v : ℝ, ‖g v‖)) ?_
        (hgauss_int.mul_const _) ?_ ?_
      · intro k
        have hint_vu : Integrable (Function.uncurry fun (u v : ℝ) =>
            (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re * Real.exp (-u ^ 2))
            (volume.prod volume) := by
          have hmeas : AEStronglyMeasurable (Function.uncurry fun (u v : ℝ) =>
              (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re * Real.exp (-u ^ 2))
              (volume.prod volume) := by
            have h1 : Measurable (fun p : ℝ × ℝ => g p.2) := hg_meas.comp measurable_snd
            have h2 : Measurable (fun p : ℝ × ℝ => starRingEnd ℂ (g (p.2 + 2 * Real.sqrt (δn k) * p.1))) :=
              Complex.continuous_conj.measurable.comp (hg_meas.comp (by fun_prop))
            exact ((Complex.continuous_re.measurable.comp (h1.mul h2)).mul (by fun_prop)).aestronglyMeasurable
          have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-p.1 ^ 2) * (M₀ * ‖g p.2‖))
              (volume.prod volume) :=
            hgauss_int.mul_prod (hg_int.norm.const_mul M₀)
          refine hdom.mono' hmeas (Eventually.of_forall fun ⟨u, v⟩ => ?_)
          simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc
            |(g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re|
                ≤ ‖g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))‖ := Complex.abs_re_le_norm _
            _ = ‖g v‖ * ‖g (v + 2 * Real.sqrt (δn k) * u)‖ := by rw [norm_mul, Complex.norm_conj]
            _ ≤ ‖g v‖ * M₀ := mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)
            _ = M₀ * ‖g v‖ := mul_comm _ _
        have hm := hint_vu.integral_prod_left.aestronglyMeasurable
        refine hm.congr (Eventually.of_forall fun u => ?_)
        simp only [Function.uncurry_apply_pair]
        rw [integral_mul_const, mul_comm]
      · intro k
        exact Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc
            |∫ v : ℝ, (g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re|
                ≤ ∫ v : ℝ, |(g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re| :=
              abs_integral_le_integral_abs
            _ ≤ ∫ v : ℝ, M₀ * ‖g v‖ := by
              refine integral_mono ?_ (hg_int.norm.const_mul M₀) fun v => ?_
              · refine (hg_int.norm.const_mul M₀).mono' ?_ (Eventually.of_forall fun v => ?_)
                · have h2 : Measurable (fun v : ℝ => starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))) :=
                    Complex.continuous_conj.measurable.comp (hg_meas.comp (by fun_prop))
                  exact ((Complex.continuous_re.measurable.comp (hg_meas.mul h2)).abs).aestronglyMeasurable
                · rw [Real.norm_of_nonneg (abs_nonneg _)]
                  calc
                    |(g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re|
                        ≤ ‖g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))‖ := Complex.abs_re_le_norm _
                    _ = ‖g v‖ * ‖g (v + 2 * Real.sqrt (δn k) * u)‖ := by rw [norm_mul, Complex.norm_conj]
                    _ ≤ ‖g v‖ * M₀ := mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)
                    _ = M₀ * ‖g v‖ := mul_comm _ _
              · calc
                  |(g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))).re|
                      ≤ ‖g v * starRingEnd ℂ (g (v + 2 * Real.sqrt (δn k) * u))‖ := Complex.abs_re_le_norm _
                  _ = ‖g v‖ * ‖g (v + 2 * Real.sqrt (δn k) * u)‖ := by rw [norm_mul, Complex.norm_conj]
                  _ ≤ ‖g v‖ * M₀ := mul_le_mul_of_nonneg_left (hg_bd _) (norm_nonneg _)
                  _ = M₀ * ‖g v‖ := mul_comm _ _
            _ = M₀ * ∫ v : ℝ, ‖g v‖ := integral_const_mul _ _
      · exact Eventually.of_forall fun u => (hinner_tend u).const_mul (Real.exp (-u ^ 2))
    exact le_of_tendsto houter_tend (Eventually.of_forall hstep_le)
  refine ⟨?_, ?_⟩
  · exact hgh_sq_int.congr (Eventually.of_forall fun t => by dsimp only; rw [hgh_eq t])
  · rw [show (fun t : ℝ => ‖dirSeries a ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) =
        (fun t : ℝ => ‖gh t‖ ^ 2) by ext t; rw [hgh_eq t]]
    linarith

/- Section 2b: Gaussian tail bound for `D F` -/

private lemma unit_interval_D_bound {F : ℕ → ℂ} (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (n : ℤ) :
    ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
        ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      16 * Real.exp (17 / 4) * Real.sqrt Real.pi / (σ - 1) ^ 3 := by
  let c : ℕ → ℂ := fun m =>
    if m = 0 then 0 else F m * (Real.log m : ℂ) * (m : ℂ) ^ (-((σ : ℂ) + (n : ℂ) * I))
  have hc_norm : ∀ m : ℕ, ‖c m‖ ≤ if m = 0 then 0 else Real.log m * (m : ℝ) ^ (-σ) := by
    intro m
    by_cases hm : m = 0
    · simp [c, hm]
    · simp only [c, hm, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm : (1 : ℝ) ≤ m)),
        norm_natCast_cpow_neg (Nat.pos_of_ne_zero hm)]
      have hre : ((σ : ℂ) + (n : ℂ) * I).re = σ := by simp
      rw [hre]
      have h1 := hFbd m (Nat.pos_of_ne_zero hm)
      have hnn : 0 ≤ Real.log m * (m : ℝ) ^ (-σ) :=
        mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm : (1 : ℝ) ≤ m))
          (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      nlinarith
  have hc_sum : Summable (fun m : ℕ => ‖c m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc_norm (summable_log_mul_rpow_neg hσ1)
  have hD_shift : ∀ u : ℝ,
      D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I) =
        ∑' m : ℕ, c m * Complex.exp (-(u : ℂ) * Real.log m * I) := by
    intro u
    unfold D dirSeries
    congr 1; funext m
    by_cases hm : m = 0
    · simp [c, hm]
    · simp only [c, hm, ↓reduceIte]
      have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hcpow : (m : ℂ) ^ (-((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)) =
          (m : ℂ) ^ (-((σ : ℂ) + (n : ℂ) * I)) * Complex.exp (-(u : ℂ) * Real.log m * I) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hm),
          ← Complex.ofReal_natCast, Complex.ofReal_log hpos.le, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hcpow]; ring
  -- Bound `‖D F (σ + it)‖` uniformly by `∑' m, ‖c m‖`
  have hD_bd : ∀ u : ℝ, ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ≤ ∑' m : ℕ, ‖c m‖ := by
    intro u
    rw [hD_shift u]
    have hsum_u : Summable (fun m : ℕ => ‖c m * Complex.exp (-(u : ℂ) * Real.log m * I)‖) := by
      refine hc_sum.congr fun m => ?_
      rw [norm_mul, show -(u : ℂ) * Real.log m * I = ((-u * Real.log m : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    calc
      ‖∑' m : ℕ, c m * Complex.exp (-(u : ℂ) * Real.log m * I)‖
          ≤ ∑' m : ℕ, ‖c m * Complex.exp (-(u : ℂ) * Real.log m * I)‖ := norm_tsum_le_tsum_norm hsum_u
      _ = ∑' m : ℕ, ‖c m‖ := by
        congr 1; funext m
        rw [norm_mul, show -(u : ℂ) * Real.log m * I = ((-u * Real.log m : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
  have hD_cont : Continuous (fun u : ℝ => D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)) := by
    simp_rw [hD_shift]
    refine continuous_tsum (fun m => by fun_prop) hc_sum (fun m u => ?_)
    rw [norm_mul, show -(u : ℂ) * Real.log m * I = ((-u * Real.log m : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Step 1: compare interval integral to Gaussian-weighted integral on ℝ
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2) *
      ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    refine (h1.mul_const ((∑' m : ℕ, ‖c m‖) ^ 2)).mono'
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-u ^ 2) *
        ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hbd := hD_bd u
    have hsq : ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 ≤ (∑' m : ℕ, ‖c m‖) ^ 2 := by
      nlinarith [norm_nonneg (D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I))]
    exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
  have hstep1 : ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
      ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      Real.exp (1 / 4) * ∫ u : ℝ, Real.exp (-u ^ 2) *
        ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 := by
    have hshift_int : ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
        ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ∫ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      rw [← MeasureTheory.integral_add_left_eq_self (G := ℝ) (E := ℝ)
        (fun t : ℝ => Set.indicator (Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2))
          (fun t => ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) t) (n : ℝ)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      by_cases hu : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · have hnu : (n : ℝ) + u ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
          simp only [Set.mem_Icc] at hu ⊢; constructor <;> linarith
        rw [Set.indicator_of_mem hnu, Set.indicator_of_mem hu]
      · have hnu : (n : ℝ) + u ∉ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
          intro h; apply hu; simp only [Set.mem_Icc] at h ⊢; constructor <;> linarith
        rw [Set.indicator_of_notMem hnu, Set.indicator_of_notMem hu]
    rw [hshift_int, ← integral_const_mul]
    calc
      ∫ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2
          ≤ ∫ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
              Real.exp (1 / 4) * (Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2) := by
        refine setIntegral_mono_on ?_ (hgauss_int.const_mul _).integrableOn measurableSet_Icc fun u hu => ?_
        · exact (hD_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
        · have hu2 : u ^ 2 ≤ 1 / 4 := by
            nlinarith [hu.1, hu.2]
          have he : 1 ≤ Real.exp (1 / 4) * Real.exp (-u ^ 2) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (sq_nonneg _) he
      _ ≤ ∫ u : ℝ, Real.exp (1 / 4) * (Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2) :=
        setIntegral_le_integral (hgauss_int.const_mul _)
          (Eventually.of_forall fun u => by positivity)
  -- Step 2: evaluate Gaussian integral term-by-term via `fourierIntegral_gaussian`
  have hprod_c : Summable (fun p : ℕ × ℕ => ‖c p.1‖ * ‖c p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨fun a => hc_sum.mul_left ‖c a‖, ?_⟩
    simp_rw [tsum_mul_left]
    exact hc_sum.mul_right _
  have hstep2 : ∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 ≤
      Real.sqrt Real.pi * ∑' p : ℕ × ℕ,
        ‖c p.1‖ * ‖c p.2‖ * Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) := by
    let term : ℕ × ℕ → ℝ → ℂ := fun p u =>
      c p.1 * starRingEnd ℂ (c p.2) *
        (Complex.exp (I * ((Real.log p.2 - Real.log p.1 : ℝ) : ℂ) * u) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2))
    have hpoint : ∀ u : ℝ, ((Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, term p u := by
      intro u
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hD_shift u]
      have hsum_u : Summable (fun m : ℕ => c m * Complex.exp (-(u : ℂ) * Real.log m * I)) :=
        Summable.of_norm (hc_sum.congr fun m => by
          rw [norm_mul, show -(u : ℂ) * Real.log m * I = ((-u * Real.log m : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
      have hconj : starRingEnd ℂ (∑' k : ℕ, c k * Complex.exp (-(u : ℂ) * Real.log k * I)) =
          ∑' k : ℕ, starRingEnd ℂ (c k) * Complex.exp ((u : ℂ) * Real.log k * I) := by
        rw [Complex.conj_tsum]
        congr 1; funext k
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj]
      have hsum_u' : Summable (fun k : ℕ => starRingEnd ℂ (c k) * Complex.exp ((u : ℂ) * Real.log k * I)) :=
        Summable.of_norm (hc_sum.congr fun k => by
          rw [norm_mul, Complex.norm_conj,
            show (u : ℂ) * Real.log k * I = ((u * Real.log k : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
      have hprod_u : Summable (fun p : ℕ × ℕ =>
          (c p.1 * Complex.exp (-(u : ℂ) * Real.log p.1 * I)) *
          (starRingEnd ℂ (c p.2) * Complex.exp ((u : ℂ) * Real.log p.2 * I))) :=
        Summable.of_norm (hprod_c.congr fun p => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
            show -(u : ℂ) * Real.log p.1 * I = ((-u * Real.log p.1 : ℝ) : ℂ) * I by push_cast; ring,
            show (u : ℂ) * Real.log p.2 * I = ((u * Real.log p.2 : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one])
      rw [hsum_u.tsum_mul_tsum hsum_u' hprod_u, ← tsum_mul_left]
      congr 1; funext ⟨m, k⟩
      dsimp only [term]
      have hexp1 : Complex.exp (-(u : ℂ) * Real.log m * I) * Complex.exp ((u : ℂ) * Real.log k * I) =
          Complex.exp (I * ((Real.log k - Real.log m : ℝ) : ℂ) * u) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 : (Real.exp (-u ^ 2) : ℂ) = Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp2, ← hexp1]; ring
    have hlint_term : ∀ p : ℕ × ℕ, ∫⁻ u : ℝ, ‖term p u‖ₑ =
        ENNReal.ofReal (Real.sqrt Real.pi * (‖c p.1‖ * ‖c p.2‖)) := by
      intro ⟨m, k⟩
      have hnorm : ∀ u : ℝ, ‖term (m, k) u‖ = ‖c m‖ * ‖c k‖ * Real.exp (-u ^ 2) := by
        intro u
        dsimp only [term]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj,
          show I * ((Real.log k - Real.log m : ℝ) : ℂ) * u = (((Real.log k - Real.log m) * u : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul,
          show -(1 : ℂ) * (u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal]
      have hg1 : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
        simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
      have hint : Integrable (fun u : ℝ => ‖c m‖ * ‖c k‖ * Real.exp (-u ^ 2)) :=
        hg1.const_mul _
      calc
        ∫⁻ u : ℝ, ‖term (m, k) u‖ₑ
            = ∫⁻ u : ℝ, ENNReal.ofReal (‖c m‖ * ‖c k‖ * Real.exp (-u ^ 2)) := by
          refine lintegral_congr fun u => by rw [← ofReal_norm, hnorm u]
        _ = ENNReal.ofReal (∫ u : ℝ, ‖c m‖ * ‖c k‖ * Real.exp (-u ^ 2)) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun u => by positivity)).symm
        _ = ENNReal.ofReal (Real.sqrt Real.pi * (‖c m‖ * ‖c k‖)) := by
          rw [integral_const_mul, show ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi by
            simpa using integral_gaussian (1 : ℝ)]
          congr 1; ring
    have hsum_ne_top : (∑' p : ℕ × ℕ, ∫⁻ u : ℝ, ‖term p u‖ₑ) ≠ ⊤ := by
      simp_rw [hlint_term]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hprod_c.mul_left _)]
      exact ENNReal.ofReal_ne_top
    have hint_C : ((∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : ℕ × ℕ, ∫ u : ℝ, term p u := by
      have hof : ((∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
          ∫ u : ℝ, ((Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) :=
        (ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hgauss_int).symm
      rw [hof]
      simp_rw [hpoint]
      exact MeasureTheory.integral_tsum (fun p => (by fun_prop : Continuous (term p)).aestronglyMeasurable) hsum_ne_top
    have hterm_eval : ∀ p : ℕ × ℕ, ∫ u : ℝ, term p u =
        c p.1 * starRingEnd ℂ (c p.2) *
          ((Real.sqrt Real.pi : ℂ) * (Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) : ℂ)) := by
      intro ⟨m, k⟩
      dsimp only [term]
      rw [integral_const_mul,
        fourierIntegral_gaussian (by simp : (0 : ℝ) < (1 : ℂ).re) ((Real.log k - Real.log m : ℝ) : ℂ)]
      congr 1
      have hsqrt : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
        rw [div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
      have hexp : Complex.exp (-((Real.log k - Real.log m : ℝ) : ℂ) ^ 2 / (4 * 1)) =
          (Real.exp (-(Real.log m - Real.log k) ^ 2 / 4) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hsqrt, hexp]
    simp_rw [hterm_eval] at hint_C
    have hsum_norm : Summable (fun p : ℕ × ℕ => ‖c p.1 * starRingEnd ℂ (c p.2) *
        ((Real.sqrt Real.pi : ℂ) * (Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) : ℂ))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        (hprod_c.mul_left (Real.sqrt Real.pi))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
      have he1 : Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log p.1 - Real.log p.2)])
      calc
        ‖c p.1‖ * ‖c p.2‖ * (Real.sqrt Real.pi * Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4))
            ≤ ‖c p.1‖ * ‖c p.2‖ * (Real.sqrt Real.pi * 1) := by gcongr
        _ = Real.sqrt Real.pi * (‖c p.1‖ * ‖c p.2‖) := by ring
    have hnorm_le : ∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 ≤
        ∑' p : ℕ × ℕ, ‖c p.1 * starRingEnd ℂ (c p.2) *
          ((Real.sqrt Real.pi : ℂ) * (Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) : ℂ))‖ := by
      have hnn : 0 ≤ ∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 :=
        integral_nonneg fun u => by positivity
      calc
        ∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2
            = ‖((∫ u : ℝ, Real.exp (-u ^ 2) * ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑' p : ℕ × ℕ, c p.1 * starRingEnd ℂ (c p.2) *
            ((Real.sqrt Real.pi : ℂ) * (Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) : ℂ))‖ := by
          rw [hint_C]
        _ ≤ _ := norm_tsum_le_tsum_norm hsum_norm
    refine hnorm_le.trans_eq ?_
    rw [← tsum_mul_left]
    congr 1; funext ⟨m, k⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  -- Step 3: bound the double sum using `exp(-u^2/4) ≤ exp(4) * (k/m)^2` for `1 ≤ k ≤ m`
  have hstep3 : ∑' p : ℕ × ℕ, ‖c p.1‖ * ‖c p.2‖ * Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4) ≤
      16 * Real.exp 4 / (σ - 1) ^ 3 := by
    let term_R : ℕ × ℕ → ℝ := fun p =>
      ‖c p.1‖ * ‖c p.2‖ * Real.exp (-(Real.log p.1 - Real.log p.2) ^ 2 / 4)
    have hsum_R : Summable term_R :=
      Summable.of_nonneg_of_le (fun _ => by dsimp [term_R]; positivity)
        (fun p => mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log p.1 - Real.log p.2)])))
        hprod_c
    let half_R : ℕ × ℕ → ℝ := fun p => if p.2 ≤ p.1 then term_R p else 0
    have hsum_half : Summable half_R :=
      Summable.of_nonneg_of_le (fun p => by dsimp [half_R]; split_ifs <;> positivity)
        (fun p => by dsimp [half_R]; split_ifs; exact le_rfl; exact by dsimp [term_R]; positivity)
        hsum_R
    have hsum_half_swap : Summable (fun p : ℕ × ℕ => half_R p.swap) :=
      ((Equiv.prodComm ℕ ℕ).summable_iff (f := half_R)).mpr hsum_half
    have hsym : ∑' p : ℕ × ℕ, term_R p ≤ 2 * ∑' p : ℕ × ℕ, half_R p := by
      have hpt : ∀ p : ℕ × ℕ, term_R p ≤ half_R p + half_R p.swap := by
        intro ⟨m, k⟩
        dsimp only [half_R, Prod.swap]
        have hsym_t : term_R (k, m) = term_R (m, k) := by
          dsimp only [term_R]
          have : (Real.log k - Real.log m) ^ 2 = (Real.log m - Real.log k) ^ 2 := by ring
          rw [this]; ring
        rcases le_total k m with h | h
        · rw [if_pos h]; split_ifs <;> linarith [show 0 ≤ term_R (k, m) by dsimp [term_R]; positivity]
        · rw [if_pos h, hsym_t]; split_ifs <;> linarith [show 0 ≤ term_R (m, k) by dsimp [term_R]; positivity]
      have h1 : ∑' p : ℕ × ℕ, term_R p ≤ ∑' p : ℕ × ℕ, (half_R p + half_R p.swap) :=
        hsum_R.tsum_le_tsum hpt (hsum_half.add hsum_half_swap)
      have hswap_eq : (∑' b : ℕ × ℕ, half_R b.swap) = ∑' p : ℕ × ℕ, half_R p :=
        (Equiv.prodComm ℕ ℕ).tsum_eq half_R
      rw [hsum_half.tsum_add hsum_half_swap, hswap_eq] at h1
      linarith
    -- Compute inner sum over k ≤ m
    have hrow : ∀ m : ℕ, ∑' k : ℕ, half_R (m, k) ≤
        if m = 0 then 0 else Real.exp 4 * (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (-σ) := by
      intro m
      by_cases hm : m = 0
      · subst hm
        have h0 : ∀ k, half_R (0, k) = 0 := fun k => by
          dsimp only [half_R, term_R, c]; split_ifs <;> simp
        simp [h0]
      · simp only [hm, ↓reduceIte]
        have hpos_m : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [tsum_eq_sum (s := Finset.Icc 1 m)]
        · have hterm_le : ∀ k ∈ Finset.Icc 1 m, half_R (m, k) ≤
              Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (-2 * σ) := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
            have hk0 : k ≠ 0 := by omega
            have hpos_k : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            dsimp only [half_R, term_R]
            rw [if_pos hkm]
            have hc1 : ‖c m‖ ≤ Real.log m * (m : ℝ) ^ (-σ) := by simpa [hm] using hc_norm m
            have hc2 : ‖c k‖ ≤ Real.log k * (k : ℝ) ^ (-σ) := by simpa [hk0] using hc_norm k
            have hlog_k : Real.log k ≤ Real.log m := Real.log_le_log hpos_k (by exact_mod_cast hkm)
            have hexp_le : Real.exp (-(Real.log m - Real.log k) ^ 2 / 4) ≤
                Real.exp 4 * ((k : ℝ) / (m : ℝ)) ^ 2 := by
              set u := Real.log m - Real.log k
              have hu : -(u ^ 2 / 4) ≤ 4 - 2 * u := by nlinarith [sq_nonneg (u / 2 - 2)]
              calc
                Real.exp (-u ^ 2 / 4) = Real.exp (-(u ^ 2 / 4)) := by congr 1; ring
                _ ≤ Real.exp (4 - 2 * u) := Real.exp_le_exp.mpr hu
                _ = Real.exp 4 * Real.exp (-2 * u) := by rw [← Real.exp_add]; congr 1; ring
                _ = Real.exp 4 * ((k : ℝ) / (m : ℝ)) ^ 2 := by
                  congr 1
                  have h1 : Real.exp (-u) = (k : ℝ) / (m : ℝ) := by
                    dsimp [u]; rw [neg_sub, Real.exp_sub, Real.exp_log hpos_k, Real.exp_log hpos_m]
                  rw [show -2 * u = ((2 : ℕ) : ℝ) * (-u) by push_cast; ring, Real.exp_nat_mul, h1]
            have hk_pow : (k : ℝ) ^ (-σ) * (k : ℝ) ^ 2 ≤ (m : ℝ) ^ (2 - σ) := by
              rw [show (k : ℝ) ^ (2 : ℕ) = (k : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hpos_k,
                show -σ + 2 = 2 - σ by ring]
              exact Real.rpow_le_rpow hpos_k.le (by exact_mod_cast hkm) (by linarith)
            have hm_pow : (m : ℝ) ^ (-σ) * (m : ℝ) ^ (2 - σ) / (m : ℝ) ^ 2 = (m : ℝ) ^ (-2 * σ) := by
              rw [← Real.rpow_add hpos_m, show (m : ℝ) ^ (2 : ℕ) = (m : ℝ) ^ (2 : ℝ) by norm_cast,
                ← Real.rpow_sub hpos_m]
              congr 1; ring
            calc
              ‖c m‖ * ‖c k‖ * Real.exp (-(Real.log m - Real.log k) ^ 2 / 4)
                  ≤ (Real.log m * (m : ℝ) ^ (-σ)) * (Real.log m * (k : ℝ) ^ (-σ)) *
                      (Real.exp 4 * ((k : ℝ) / (m : ℝ)) ^ 2) := by
                have hnn1 : 0 ≤ Real.log k * (k : ℝ) ^ (-σ) :=
                  mul_nonneg (Real.log_nonneg (by exact_mod_cast hk1)) (Real.rpow_nonneg hpos_k.le _)
                have hc2' : ‖c k‖ ≤ Real.log m * (k : ℝ) ^ (-σ) :=
                  hc2.trans (mul_le_mul_of_nonneg_right hlog_k (Real.rpow_nonneg hpos_k.le _))
                exact mul_le_mul (mul_le_mul hc1 hc2' (norm_nonneg _)
                  (mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm))
                    (Real.rpow_nonneg hpos_m.le _)))
                  hexp_le (Real.exp_pos _).le (by positivity)
              _ = Real.exp 4 * (Real.log m) ^ 2 * ((m : ℝ) ^ (-σ) * ((k : ℝ) ^ (-σ) * (k : ℝ) ^ 2) / (m : ℝ) ^ 2) := by
                rw [div_pow]; ring
              _ ≤ Real.exp 4 * (Real.log m) ^ 2 * ((m : ℝ) ^ (-σ) * (m : ℝ) ^ (2 - σ) / (m : ℝ) ^ 2) := by
                gcongr
              _ = Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (-2 * σ) := by rw [hm_pow]
          calc
            ∑ k ∈ Finset.Icc 1 m, half_R (m, k)
                ≤ ∑ _k ∈ Finset.Icc 1 m, Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (-2 * σ) :=
              Finset.sum_le_sum hterm_le
            _ = (m : ℝ) * (Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (-2 * σ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show m + 1 - 1 = m by omega]
            _ = Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (1 - 2 * σ) := by
              have h1 : (m : ℝ) * (m : ℝ) ^ (-2 * σ) = (m : ℝ) ^ (1 - 2 * σ) := by
                rw [← Real.rpow_one_add' hpos_m.le (by linarith)]; congr 1; ring
              calc
                (m : ℝ) * (Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (-2 * σ))
                    = Real.exp 4 * (Real.log m) ^ 2 * ((m : ℝ) * (m : ℝ) ^ (-2 * σ)) := by ring
                _ = Real.exp 4 * (Real.log m) ^ 2 * (m : ℝ) ^ (1 - 2 * σ) := by rw [h1]
            _ ≤ Real.exp 4 * ((4 / (σ - 1) ^ 2) * (m : ℝ) ^ (σ - 1)) * (m : ℝ) ^ (1 - 2 * σ) := by
              have hα : 0 < (σ - 1) / 2 := by linarith
              have hlog_le : Real.log (m : ℝ) ≤ (2 / (σ - 1)) * (m : ℝ) ^ ((σ - 1) / 2) := by
                have h1 : Real.log ((m : ℝ) ^ ((σ - 1) / 2)) ≤ (m : ℝ) ^ ((σ - 1) / 2) :=
                  (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos_m _)).trans (by linarith)
                rw [Real.log_rpow hpos_m] at h1
                have h2 : Real.log (m : ℝ) ≤ (m : ℝ) ^ ((σ - 1) / 2) / ((σ - 1) / 2) :=
                  (le_div_iff₀ hα).mpr (by linarith)
                have h3 : (m : ℝ) ^ ((σ - 1) / 2) / ((σ - 1) / 2) = (2 / (σ - 1)) * (m : ℝ) ^ ((σ - 1) / 2) := by
                  field_simp
                linarith
              have hsq_le : (Real.log (m : ℝ)) ^ 2 ≤ (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (σ - 1) := by
                have hln_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm)
                have hsq1 : (Real.log (m : ℝ)) ^ 2 ≤ ((2 / (σ - 1)) * (m : ℝ) ^ ((σ - 1) / 2)) ^ 2 := by
                  nlinarith
                have hsq2 : ((2 / (σ - 1)) * (m : ℝ) ^ ((σ - 1) / 2)) ^ 2 =
                    (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (σ - 1) := by
                  rw [mul_pow, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
                    ← Real.rpow_natCast ((m : ℝ) ^ ((σ - 1) / 2)) 2, ← Real.rpow_mul hpos_m.le]
                  congr 2; push_cast; ring
                linarith
              gcongr
            _ = Real.exp 4 * (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (-σ) := by
              rw [mul_assoc (Real.exp 4), mul_assoc _ ((m : ℝ) ^ (σ - 1)), ← Real.rpow_add hpos_m,
                show σ - 1 + (1 - 2 * σ) = -σ by ring]
              ring
        · intro k hk
          dsimp only [half_R, term_R, c]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hgt : ¬ k ≤ m := fun hle => hk (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hle⟩)
            simp [hgt]
    have hhalf_le : ∑' p : ℕ × ℕ, half_R p ≤ 8 * Real.exp 4 / (σ - 1) ^ 3 := by
      rw [hsum_half.tsum_prod]
      have hsum_rhs : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else
          Real.exp 4 * (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (-σ)) := by
        refine ((summable_rpow_neg hσ1).mul_left (Real.exp 4 * (4 / (σ - 1) ^ 2))).congr fun m => ?_
        by_cases hm : m = 0 <;> simp [hm]
      have hsum_row : Summable (fun m : ℕ => ∑' k : ℕ, half_R (m, k)) :=
        ((summable_prod_of_nonneg (fun p => by dsimp [half_R]; split_ifs <;> positivity)).mp hsum_half).2
      have h1 : ∑' m : ℕ, ∑' k : ℕ, half_R (m, k) ≤
          ∑' m : ℕ, if m = 0 then (0 : ℝ) else Real.exp 4 * (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (-σ) :=
        hsum_row.tsum_le_tsum hrow hsum_rhs
      have h2 : (∑' m : ℕ, if m = 0 then (0 : ℝ) else Real.exp 4 * (4 / (σ - 1) ^ 2) * (m : ℝ) ^ (-σ)) =
          Real.exp 4 * (4 / (σ - 1) ^ 2) * zetaR σ := by
        unfold zetaR
        rw [← tsum_mul_left]
        congr 1; funext m; by_cases hm : m = 0 <;> simp [hm]
      have hzeta : zetaR σ ≤ 2 / (σ - 1) := by
        have hz := zetaR_le hσ1
        have h1s : (1 : ℝ) ≤ 1 / (σ - 1) := by
          rw [one_le_div (by linarith)]; linarith
        have hsum2 : 1 / (σ - 1) + 1 / (σ - 1) = 2 / (σ - 1) := by ring
        linarith
      calc
        ∑' m : ℕ, ∑' k : ℕ, half_R (m, k)
            ≤ Real.exp 4 * (4 / (σ - 1) ^ 2) * zetaR σ := h2 ▸ h1
        _ ≤ Real.exp 4 * (4 / (σ - 1) ^ 2) * (2 / (σ - 1)) := by
          exact mul_le_mul_of_nonneg_left hzeta (by positivity)
        _ = 8 * Real.exp 4 / (σ - 1) ^ 3 := by field_simp; ring
    have h2eq : 2 * (8 * Real.exp 4 / (σ - 1) ^ 3) = 16 * Real.exp 4 / (σ - 1) ^ 3 := by ring
    exact hsym.trans (by linarith)
  calc
    ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2), ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ Real.exp (1 / 4) * ∫ u : ℝ, Real.exp (-u ^ 2) *
            ‖D F ((σ : ℂ) + (((n : ℝ) + u : ℝ) : ℂ) * I)‖ ^ 2 := hstep1
    _ ≤ Real.exp (1 / 4) * (Real.sqrt Real.pi * (16 * Real.exp 4 / (σ - 1) ^ 3)) := by
      gcongr
      exact hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (Real.sqrt_nonneg _))
    _ = 16 * Real.exp (17 / 4) * Real.sqrt Real.pi / (σ - 1) ^ 3 := by
      have hexp : Real.exp (1 / 4) * Real.exp 4 = Real.exp (17 / 4) := by
        rw [← Real.exp_add]; congr 1; norm_num
      calc
        Real.exp (1 / 4) * (Real.sqrt Real.pi * (16 * Real.exp 4 / (σ - 1) ^ 3))
            = 16 * (Real.exp (1 / 4) * Real.exp 4) * Real.sqrt Real.pi / (σ - 1) ^ 3 := by ring
        _ = 16 * Real.exp (17 / 4) * Real.sqrt Real.pi / (σ - 1) ^ 3 := by rw [hexp]

private lemma tail_D_bound {F : ℕ → ℂ} (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) {K : ℕ} (hK : 2 ≤ K) :
    ∫ t in {t : ℝ | (K : ℝ) ≤ |t|},
        ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      256 * Real.exp (17 / 4) * Real.sqrt Real.pi / ((K : ℝ) * (σ - 1) ^ 3) := by
  have hint_full : Integrable (fun t : ℝ =>
      ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
    (parseval_stepFn_eq (a := fun n => F n * (Real.log n : ℂ)) (C := 1) zero_le_one
      (fun n hn => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
        have := hFbd n hn
        nlinarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]) hσ1).1
  set C₀ : ℝ := 16 * Real.exp (17 / 4) * Real.sqrt Real.pi / (σ - 1) ^ 3
  have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
  -- Cover `{t | K ≤ |t|}` by `⋃ m ≥ K, (Icc (m - 1/2) (m + 1/2) ∪ Icc (-m - 1/2) (-m + 1/2))`
  let U : ℕ → Set ℝ := fun m =>
    if K ≤ m then Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ∪
      Set.Icc (-(m : ℝ) - 1 / 2) (-(m : ℝ) + 1 / 2) else ∅
  have hcov : {t : ℝ | (K : ℝ) ≤ |t|} ⊆ ⋃ m : ℕ, U m := by
    intro t ht
    rw [Set.mem_iUnion]
    set m : ℕ := ⌊|t| + 1 / 2⌋₊
    have htK : (K : ℝ) ≤ |t| := ht
    have hm_ge : K ≤ m := Nat.le_floor (by linarith)
    refine ⟨m, ?_⟩
    simp only [U, hm_ge, ↓reduceIte, Set.mem_union, Set.mem_Icc]
    have hfl1 : (m : ℝ) ≤ |t| + 1 / 2 := Nat.floor_le (by positivity)
    have hfl2 : |t| + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rcases le_or_gt 0 t with h0 | h0
    · left; rw [abs_of_nonneg h0] at hfl1 hfl2; constructor <;> linarith
    · right; rw [abs_of_neg h0] at hfl1 hfl2; constructor <;> linarith
  have hpiece : ∀ m : ℕ, ∫ t in U m,
      ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      if K ≤ m then 8 * C₀ / (m : ℝ) ^ 2 else 0 := by
    intro m
    by_cases hm : K ≤ m
    · simp only [U, hm, ↓reduceIte]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hbd_int : ∀ (n : ℤ), (m : ℝ) = |(n : ℝ)| →
          ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
            ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
            4 * C₀ / (m : ℝ) ^ 2 := by
        intro n hnm
        have hpt : ∀ t ∈ Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
            ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
              (4 / (m : ℝ) ^ 2) * ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
          intro t ht
          rw [norm_div, div_pow, div_eq_mul_inv, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have ht_abs : (m : ℝ) / 2 ≤ |t| := by
            have hdist : |(n : ℝ)| - |t| ≤ |(n : ℝ) - t| := abs_sub_abs_le_abs_sub _ _
            have hle12 : |(n : ℝ) - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
            linarith
          have hnorm_sq : (m : ℝ) ^ 2 / 4 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
            have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
            have him : ((σ : ℂ) + (t : ℂ) * I).im = t := by simp
            rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
            have h1 : (m : ℝ) ^ 2 / 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
            nlinarith
          have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 / 4 := by positivity
          calc
            (‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hm2 hnorm_sq
            _ = 4 / (m : ℝ) ^ 2 := by field_simp
        have hdom_int : IntegrableOn (fun t : ℝ => (4 / (m : ℝ) ^ 2) * ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
            (Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)) := by
          -- Use continuity of `D F (σ + it)` on the compact interval
          have hcont : Continuous (fun t : ℝ => D F ((σ : ℂ) + (t : ℂ) * I)) := by
            unfold D dirSeries
            refine continuous_tsum (fun k => by
              by_cases hk : k = 0
              · simp only [hk, ↓reduceIte]; exact continuous_const
              · simp only [hk, ↓reduceIte]
                have hne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
                exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hne)))
              (summable_log_mul_rpow_neg hσ1) (fun k t => ?_)
            by_cases hk : k = 0
            · simp [hk]
            · simp only [hk, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk : (1 : ℝ) ≤ k)),
                norm_natCast_cpow_neg (Nat.pos_of_ne_zero hk)]
              have hre : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp
              rw [hre]
              have hFk := hFbd k (Nat.pos_of_ne_zero hk)
              rw [mul_assoc]
              exact mul_le_of_le_one_left
                (mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk : (1 : ℝ) ≤ k))
                  (Real.rpow_nonneg (Nat.cast_nonneg k) (-σ))) hFk
          exact ((hcont.norm.pow 2).const_mul _).continuousOn.integrableOn_compact isCompact_Icc
        calc
          ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
              ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
              ≤ ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
                  (4 / (m : ℝ) ^ 2) * ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
            setIntegral_mono_on hint_full.integrableOn hdom_int measurableSet_Icc hpt
          _ = (4 / (m : ℝ) ^ 2) * ∫ t in Set.Icc ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2),
                ‖D F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := integral_const_mul _ _
          _ ≤ (4 / (m : ℝ) ^ 2) * C₀ :=
            mul_le_mul_of_nonneg_left (unit_interval_D_bound hFbd hσ1 hσ2 n) (by positivity)
          _ = 4 * C₀ / (m : ℝ) ^ 2 := by ring
      have hpos := hbd_int (m : ℤ) (by simp)
      have hneg := hbd_int (-(m : ℤ)) (by simp)
      have hdisj : Disjoint (Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2))
          (Set.Icc (-(m : ℝ) - 1 / 2) (-(m : ℝ) + 1 / 2)) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        linarith [ht1.1, ht2.2, hm1]
      have hunion : ∫ t in Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) ∪
            Set.Icc (-(m : ℝ) - 1 / 2) (-(m : ℝ) + 1 / 2),
            ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
          (∫ t in Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2),
            ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (∫ t in Set.Icc (-(m : ℝ) - 1 / 2) (-(m : ℝ) + 1 / 2),
            ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
        setIntegral_union hdisj measurableSet_Icc hint_full.integrableOn hint_full.integrableOn
      have hpos' : ∫ t in Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2),
          ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ 4 * C₀ / (m : ℝ) ^ 2 := by
        simpa using hpos
      have hneg' : ∫ t in Set.Icc (-(m : ℝ) - 1 / 2) (-(m : ℝ) + 1 / 2),
          ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ 4 * C₀ / (m : ℝ) ^ 2 := by
        simpa using hneg
      have hadd : 4 * C₀ / (m : ℝ) ^ 2 + 4 * C₀ / (m : ℝ) ^ 2 = 8 * C₀ / (m : ℝ) ^ 2 := by ring
      linarith
    · simp [U, hm]
  -- Subadditivity of lintegral over `⋃ m, U m`
  have hsum_inv : Summable (fun m : ℕ => if K ≤ m then 8 * C₀ / (m : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (8 * C₀))
    split_ifs
    · rw [div_eq_mul_inv]
    · exact mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _))
  have hsum_tail_le : (∑' m : ℕ, if K ≤ m then 8 * C₀ / (m : ℝ) ^ 2 else 0) ≤ 16 * C₀ / (K : ℝ) := by
    have htele : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), (if K ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) ≤
        2 / (K : ℝ) := by
      intro N
      have hle1 : ∀ m : ℕ, K ≤ m → (1 : ℝ) / (m : ℝ) ^ 2 ≤
          1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
        have h1 : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          field_simp; linarith
        rw [h1]
        refine one_div_le_one_div_of_le (mul_pos hm1 hm0) ?_
        have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        nlinarith
      have h2 : ∑ m ∈ Finset.range (N + 1), (if K ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) ≤
          ∑ m ∈ Finset.Icc K N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (N + 1)).filter (fun m => K ≤ m) = Finset.Icc K N := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [hfilt]
        exact Finset.sum_le_sum fun m hm => hle1 m (Finset.mem_Icc.mp hm).1
      have h3 : ∑ m ∈ Finset.Icc K N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
          1 / ((K - 1 : ℕ) : ℝ) := by
        by_cases hKN : N < K
        · have hemp : Finset.Icc K N = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; positivity
        · have htele_eq : ∑ m ∈ Finset.Icc K N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
              1 / ((K - 1 : ℕ) : ℝ) - 1 / (N : ℝ) := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hKN)
            clear h2 hle1 hKN
            induction d with
            | zero => simp
            | succ d ih =>
              have hIcc : Finset.Icc K (K + (d + 1)) = insert (K + d + 1) (Finset.Icc K (K + d)) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih,
                show K + d + 1 - 1 = K + d by omega]
              ring
          rw [htele_eq]
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
      have h4 : 1 / ((K - 1 : ℕ) : ℝ) ≤ 2 / (K : ℝ) := by
        have hK1 : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 1 by omega)
        have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        rw [div_le_div_iff₀ hK1 hK0]
        have : (K : ℝ) ≤ 2 * ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ 2 * (K - 1))
        linarith
      linarith
    have hsum1 : Summable (fun m : ℕ => if K ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) := by
      refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
        (Real.summable_nat_pow_inv.mpr one_lt_two)
      split_ifs <;> simp [one_div]
    have htsum1 : (∑' m : ℕ, if K ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0) ≤ 2 / (K : ℝ) :=
      le_of_tendsto (hsum1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
        (Eventually.of_forall htele)
    have hfact : (∑' m : ℕ, if K ≤ m then 8 * C₀ / (m : ℝ) ^ 2 else 0) =
        8 * C₀ * ∑' m : ℕ, if K ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0 := by
      rw [← tsum_mul_left]; congr 1; funext m; split_ifs <;> ring
    rw [hfact]
    calc
      8 * C₀ * ∑' m : ℕ, (if K ≤ m then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
          ≤ 8 * C₀ * (2 / (K : ℝ)) := mul_le_mul_of_nonneg_left htsum1 (by positivity)
      _ = 16 * C₀ / (K : ℝ) := by ring
  have hlint : ENNReal.ofReal (∫ t in {t : ℝ | (K : ℝ) ≤ |t|},
      ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      ENNReal.ofReal (16 * C₀ / (K : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]
    calc
      ∫⁻ t in {t : ℝ | (K : ℝ) ≤ |t|}, ENNReal.ofReal (‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
          ≤ ∫⁻ t in ⋃ m : ℕ, U m, ENNReal.ofReal (‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
        lintegral_mono_set hcov
      _ ≤ ∑' m : ℕ, ∫⁻ t in U m, ENNReal.ofReal (‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
        lintegral_iUnion_le _ _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (if K ≤ m then 8 * C₀ / (m : ℝ) ^ 2 else 0) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpiece m)
      _ = ENNReal.ofReal (∑' m : ℕ, if K ≤ m then 8 * C₀ / (m : ℝ) ^ 2 else 0) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m => by split_ifs <;> positivity) hsum_inv).symm
      _ ≤ ENNReal.ofReal (16 * C₀ / (K : ℝ)) := ENNReal.ofReal_le_ofReal hsum_tail_le
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 16 * C₀ / (K : ℝ))).mp hlint
  refine hfin.trans_eq ?_
  dsimp [C₀]; field_simp; ring

/- Section 3: Halász's theorem -/

private lemma halasz_L2_T {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    (hdiv : ∀ t : ℝ, ¬ Summable (fun p : Nat.Primes =>
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₁ : ℝ, 1 < σ₁ ∧ σ₁ ≤ 2 ∧ ∀ σ ∈ Set.Ioo 1 σ₁,
      ∫ v : ℝ, ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 ≤ ε / (σ - 1) ^ 3 := by
  set C_tail : ℝ := 256 * Real.exp (17 / 4) * Real.sqrt Real.pi
  have hC_tail_pos : 0 < C_tail := by dsimp [C_tail]; positivity
  set K : ℕ := max 2 (⌈C_tail / (Real.pi * ε)⌉₊ + 1)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_bd : C_tail / (K : ℝ) ≤ Real.pi * ε := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [div_le_iff₀ hKpos]
    have h1 : C_tail / (Real.pi * ε) ≤ (K : ℝ) := by
      calc
        C_tail / (Real.pi * ε) ≤ (⌈C_tail / (Real.pi * ε)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ ((⌈C_tail / (Real.pi * ε)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        _ ≤ (K : ℝ) := by exact_mod_cast le_max_right 2 _
    have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
    exact ((div_le_iff₀ hpe).mp h1).trans_eq (mul_comm _ _)
  set C_psi : ℝ := Real.log 4 + 4
  have hC_psi_pos : 0 < C_psi := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C_psi]; linarith
  set ε₀ : ℝ := Real.sqrt (ε / (4 * C_psi ^ 2))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨σ₀, hσ₀, hL_bd⟩ := uniform_L_bound hFmul hFbd hdiv (K := (K : ℝ)) hε₀_pos
  refine ⟨min σ₀ 2, lt_min hσ₀ one_lt_two, min_le_right _ _, fun σ hσ => ?_⟩
  have hσ1 : 1 < σ := hσ.1
  have hσ2 : σ ≤ 2 := hσ.2.le.trans (min_le_right _ _)
  have hσ0 : σ ∈ Set.Ioo 1 σ₀ := ⟨hσ1, hσ.2.trans_le (min_le_left _ _)⟩
  -- Parseval for `D F` and `M F`
  have hparse_D := parseval_stepFn_eq (a := fun n => F n * (Real.log n : ℂ)) (C := 1) zero_le_one
    (fun n hn => by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))]
      have h1 := hFbd n hn
      have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      nlinarith) hσ1
  have hparse_M := parseval_stepFn_eq
    (a := fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) (C := 1) zero_le_one
    (fun n hn => by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 := hFbd n hn
      have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) hσ1
  -- Bound `∫ ‖stepFn M σ v‖² ≤ C_psi² / (2 (σ - 1))`
  have hM_step_le : ∫ v : ℝ, ‖stepFn (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) σ v‖ ^ 2 ≤
      C_psi ^ 2 / (2 * (σ - 1)) := by
    have hpt : ∀ v : ℝ, ‖stepFn (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) σ v‖ ^ 2 ≤
        Set.indicator (Set.Ici 0) (fun v => C_psi ^ 2 * Real.exp (-2 * (σ - 1) * v)) v := by
      intro v
      unfold stepFn
      by_cases hv : 0 ≤ v
      · rw [if_pos hv, Set.indicator_of_mem (Set.mem_Ici.mpr hv), norm_mul, mul_pow,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hps_le : ‖partSum (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) (Real.exp v)‖ ≤
            C_psi * Real.exp v := by
          unfold partSum
          calc
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, F n * (ArithmeticFunction.vonMangoldt n : ℂ)‖
                ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, ‖F n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
              norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, ArithmeticFunction.vonMangoldt n := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
                (hFbd n (Finset.mem_Icc.mp hn).1)
            _ = Chebyshev.psi (Real.exp v) := by
              unfold Chebyshev.psi
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
            _ ≤ C_psi * Real.exp v := Chebyshev.psi_le_const_mul_self (Real.exp_pos v).le
        have hsq : ‖partSum (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) (Real.exp v)‖ ^ 2 ≤
            (C_psi * Real.exp v) ^ 2 := by nlinarith [norm_nonneg (partSum (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) (Real.exp v))]
        calc
          ‖partSum (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) (Real.exp v)‖ ^ 2 *
              Real.exp (-σ * v) ^ 2
              ≤ (C_psi * Real.exp v) ^ 2 * Real.exp (-σ * v) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = C_psi ^ 2 * (Real.exp v * Real.exp (-σ * v)) ^ 2 := by ring
          _ = C_psi ^ 2 * Real.exp (-2 * (σ - 1) * v) := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            congr 2; push_cast; ring
      · rw [if_neg hv, norm_zero, zero_pow two_ne_zero,
          Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hv)]
    have hdom : Integrable (Set.indicator (Set.Ici (0 : ℝ))
        (fun v : ℝ => C_psi ^ 2 * Real.exp (-2 * (σ - 1) * v))) := by
      rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -2 * (σ - 1) < 0) 0).const_mul _
    have hint_lhs : Integrable (fun v : ℝ =>
        ‖stepFn (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) σ v‖ ^ 2) :=
      integrable_stepFn_norm_sq (C := 1) zero_le_one (fun n hn => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := hFbd n hn
        have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
        have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]) hσ1
    calc
      ∫ v : ℝ, ‖stepFn (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) σ v‖ ^ 2
          ≤ ∫ v : ℝ, Set.indicator (Set.Ici 0) (fun v => C_psi ^ 2 * Real.exp (-2 * (σ - 1) * v)) v :=
        integral_mono hint_lhs hdom hpt
      _ = C_psi ^ 2 * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-2 * (σ - 1) * v) := by
        rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
      _ = C_psi ^ 2 / (2 * (σ - 1)) := by
        rw [integral_exp_mul_Ioi (by linarith : -2 * (σ - 1) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        have : σ - 1 ≠ 0 := by linarith
        field_simp
  -- Split the frequency integral into `|t| < K` and `K ≤ |t|`
  let S_in : Set ℝ := {t : ℝ | |t| < (K : ℝ)}
  let S_out : Set ℝ := {t : ℝ | (K : ℝ) ≤ |t|}
  have hS_meas : MeasurableSet S_out := measurableSet_le measurable_const continuous_abs.measurable
  have hS_compl : S_outᶜ = S_in := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_out, S_in, not_le]
  have hsplit_int : ∫ t : ℝ, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      (∫ t in S_in, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) +
      (∫ t in S_out, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
    rw [← hS_compl, add_comm]
    exact (integral_add_compl hS_meas hparse_D.1).symm
  -- Inner region `|t| < K`
  have hzeta_le2 : zetaR σ ≤ 2 / (σ - 1) := by
    have hz := zetaR_le hσ1
    have h1s : (1 : ℝ) ≤ 1 / (σ - 1) := by rw [one_le_div (by linarith)]; linarith
    have h2 : 1 / (σ - 1) + 1 / (σ - 1) = 2 / (σ - 1) := by ring
    linarith
  have h_in_le : ∫ t in S_in, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      Real.pi * ε / (σ - 1) ^ 3 := by
    have hpt : ∀ t ∈ S_in,
        ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          (4 * ε₀ ^ 2 / (σ - 1) ^ 2) *
            ‖M F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (-(K : ℝ)) (K : ℝ) := abs_le.mp (le_of_lt ht)
      have hsre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ1]
      rw [dirSeries_mul_vonMangoldt hFmul hFbd hsre, mul_div_assoc, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hL1 := hL_bd σ hσ0 t ht_icc
      have hL2 : ‖L F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 2 * ε₀ / (σ - 1) := by
        calc
          ‖L F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ε₀ * zetaR σ := hL1
          _ ≤ ε₀ * (2 / (σ - 1)) := mul_le_mul_of_nonneg_left hzeta_le2 hε₀_pos.le
          _ = 2 * ε₀ / (σ - 1) := by ring
      have hsq : ‖L F ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ (2 * ε₀ / (σ - 1)) ^ 2 := by
        nlinarith [norm_nonneg (L F ((σ : ℂ) + (t : ℂ) * I))]
      exact hsq.trans_eq (by rw [div_pow, mul_pow]; norm_num)
    calc
      ∫ t in S_in, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
          ≤ ∫ t in S_in, (4 * ε₀ ^ 2 / (σ - 1) ^ 2) *
              ‖M F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        setIntegral_mono_on hparse_D.1.integrableOn (hparse_M.1.const_mul _).integrableOn
          (hS_compl ▸ hS_meas.compl) hpt
      _ ≤ ∫ t : ℝ, (4 * ε₀ ^ 2 / (σ - 1) ^ 2) *
            ‖M F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        setIntegral_le_integral (hparse_M.1.const_mul _) (Eventually.of_forall fun _ => by positivity)
      _ = (4 * ε₀ ^ 2 / (σ - 1) ^ 2) *
            (2 * Real.pi * ∫ v : ℝ, ‖stepFn (fun n => F n * (ArithmeticFunction.vonMangoldt n : ℂ)) σ v‖ ^ 2) := by
        rw [integral_const_mul]; exact congrArg _ hparse_M.2
      _ ≤ (4 * ε₀ ^ 2 / (σ - 1) ^ 2) * (2 * Real.pi * (C_psi ^ 2 / (2 * (σ - 1)))) := by
        gcongr
      _ = Real.pi * ε / (σ - 1) ^ 3 := by
        have hε₀_sq : ε₀ ^ 2 = ε / (4 * C_psi ^ 2) := Real.sq_sqrt (by positivity)
        rw [hε₀_sq]
        have : σ - 1 ≠ 0 := by linarith
        field_simp
  -- Outer region `K ≤ |t|`
  have h_out_le : ∫ t in S_out, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      Real.pi * ε / (σ - 1) ^ 3 := by
    calc
      ∫ t in S_out, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
          ≤ C_tail / ((K : ℝ) * (σ - 1) ^ 3) := tail_D_bound hFbd hσ1 hσ2 hK2
      _ = (C_tail / (K : ℝ)) / (σ - 1) ^ 3 := by rw [div_div]
      _ ≤ (Real.pi * ε) / (σ - 1) ^ 3 := div_le_div_of_nonneg_right hK_bd (by positivity)
  -- Combine via Parseval for D
  have hD_eq : 2 * Real.pi * ∫ v : ℝ, ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 =
      ∫ t : ℝ, ‖D F ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := hparse_D.2.symm
  have htot : 2 * Real.pi * ∫ v : ℝ, ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 ≤
      2 * Real.pi * (ε / (σ - 1) ^ 3) := by
    rw [hD_eq, hsplit_int]
    have hadd : Real.pi * ε / (σ - 1) ^ 3 + Real.pi * ε / (σ - 1) ^ 3 =
        2 * Real.pi * (ε / (σ - 1) ^ 3) := by ring
    linarith
  exact le_of_mul_le_mul_left htot (by positivity : 0 < 2 * Real.pi)

private lemma sum_log_div_le (N : ℕ) {u : ℝ} (hu : (N : ℝ) ≤ u) (hu1 : 1 ≤ u) :
    ∑ n ∈ Finset.Icc 1 N, (Real.log u - Real.log n) ≤ u := by
  cases N with
  | zero =>
    simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
    linarith
  | succ M =>
    set K := M + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    -- Lower bound `∑ n ∈ Icc 1 K, log n ≥ K * log K - K` via integral of `log`
    have hlog_sum : (K : ℝ) * Real.log K - (K : ℝ) ≤ ∑ n ∈ Finset.Icc 1 K, Real.log n := by
      have hstep : ∀ n : ℕ, 2 ≤ n →
          ((n : ℝ) * Real.log n - (n : ℝ)) - (((n - 1 : ℕ) : ℝ) * Real.log (n - 1 : ℕ) - ((n - 1 : ℕ) : ℝ)) ≤
            Real.log n := by
        intro n hn
        have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hpos2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have h1 : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        rw [Real.log_div hpos2.ne' hpos1.ne'] at h1
        have h2 : ((n - 1 : ℕ) : ℝ) * (Real.log n - Real.log (n - 1 : ℕ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left h1 hpos1.le
          have hrhs : ((n - 1 : ℕ) : ℝ) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1) = 1 := by
            field_simp; linarith
          linarith
        have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by linarith
        rw [hn_eq] at h2 ⊢
        linarith
      have htele : ∀ k : ℕ, 1 ≤ k →
          (k : ℝ) * Real.log k - (k : ℝ) ≤ ∑ n ∈ Finset.Icc 1 k, Real.log n := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hm1 : 1 ≤ m := by omega
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hst := hstep (m + 1) (by omega)
            simp only [Nat.add_sub_cancel] at hst
            linarith [ih hm1]
      exact htele K (by omega)
    have hsum_eq : ∑ n ∈ Finset.Icc 1 K, (Real.log u - Real.log n) =
        (K : ℝ) * Real.log u - ∑ n ∈ Finset.Icc 1 K, Real.log n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
        show K + 1 - 1 = K by omega]
    rw [hsum_eq]
    have hratio : (K : ℝ) * (Real.log u - Real.log K + 1) ≤ u := by
      have h1 : Real.log (u / (K : ℝ)) ≤ u / (K : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) hK_pos)
      rw [Real.log_div (by linarith) hK_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hK_pos.le
      have hrhs : (K : ℝ) * (u / (K : ℝ) - 1) = u - (K : ℝ) := by field_simp
      linarith
    linarith

private lemma halasz_log_avg_tendsto_zero {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    (hdiv : ∀ t : ℝ, ¬ Summable (fun p : Nat.Primes =>
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ))) :
    Tendsto (fun X : ℝ => (1 / X) * ∫ v in Set.Icc (0 : ℝ) X,
      ‖partSum F (Real.exp v)‖ * Real.exp (-v)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (1 / 2) (ε / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  set ε_T : ℝ := η ^ 4 / (8 * Real.exp 2)
  have hεT_pos : 0 < ε_T := by positivity
  obtain ⟨σ₁, hσ₁, _, hL2⟩ := halasz_L2_T hFmul hFbd hdiv hεT_pos
  -- Choose `X₀` large enough so `1 + 1 / X < σ₁` and `2 / (η ^ 2 * X ^ 2) ≤ η ^ 2 / 4`
  set X₀ : ℝ := max 2 (max (1 / (σ₁ - 1) + 1) (4 / η ^ 2))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hσ_mem : 1 + 1 / X ∈ Set.Ioo 1 σ₁ := by
    refine ⟨by linarith [div_pos one_pos hX_pos], ?_⟩
    have h1 : 1 / (σ₁ - 1) + 1 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
    have h2 : 1 / (σ₁ - 1) < X := by linarith
    have h3 : 1 / X < σ₁ - 1 := by
      rw [div_lt_iff₀ hX_pos]
      have := (div_lt_iff₀ (by linarith : 0 < σ₁ - 1)).mp h2
      linarith
    linarith
  set σ : ℝ := 1 + 1 / X
  have hσ1 : 1 < σ := hσ_mem.1
  have hσ_sub : σ - 1 = 1 / X := by dsimp [σ]; ring
  let m : ℝ → ℝ := fun v => ‖partSum F (Real.exp v)‖ * Real.exp (-v)
  have hm_meas : Measurable m := by
    have hps : Measurable (fun v : ℝ => partSum F (Real.exp v)) := by
      have hfl : Measurable (fun v : ℝ => ⌊Real.exp v⌋₊) :=
        Nat.measurable_floor.comp Real.continuous_exp.measurable
      have hnat : Measurable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, F n) := measurable_from_nat
      exact hnat.comp hfl
    exact hps.norm.mul (by fun_prop)
  have hm_nn : ∀ v : ℝ, 0 ≤ m v := fun v => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hm_le1 : ∀ v : ℝ, 0 ≤ v → m v ≤ 1 := by
    intro v hv
    dsimp only [m]
    have h1 : ‖partSum F (Real.exp v)‖ ≤ Real.exp v := by
      unfold partSum
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, F n‖
            ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, ‖F n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => hFbd n (Finset.mem_Icc.mp hn).1
        _ = (⌊Real.exp v⌋₊ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
            show ⌊Real.exp v⌋₊ + 1 - 1 = ⌊Real.exp v⌋₊ by omega]
        _ ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
    calc
      ‖partSum F (Real.exp v)‖ * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hm_int_Icc : ∀ a b : ℝ, 0 ≤ a → IntegrableOn m (Set.Icc a b) := by
    intro a b ha
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hm_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv => by
      rw [Real.norm_of_nonneg (hm_nn v)]
      exact hm_le1 v (ha.trans hv.1)
  have hm_sq_int_Icc : ∀ a b : ℝ, 0 ≤ a → IntegrableOn (fun v => m v ^ 2) (Set.Icc a b) := by
    intro a b ha
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (hm_meas.pow_const 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun v hv => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := hm_le1 v (ha.trans hv.1)
      nlinarith [hm_nn v]
  -- Split `Icc 0 X` at `η * X`
  have hsplit_v : ∫ v in Set.Icc (0 : ℝ) X, m v =
      (∫ v in Set.Icc (0 : ℝ) (η * X), m v) + (∫ v in Set.Icc (η * X) X, m v) := by
    have hI : Set.Icc (0 : ℝ) X = Set.Icc 0 (η * X) ∪ Set.Ioc (η * X) X := by
      ext v; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt v (η * X) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans (by nlinarith)⟩
        · exact ⟨by nlinarith, h2⟩
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (η * X)) (Set.Ioc (η * X) X) := by
      rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
    rw [hI, setIntegral_union hdisj measurableSet_Ioc (hm_int_Icc 0 (η * X) le_rfl)
      ((hm_int_Icc (η * X) X (by positivity)).mono_set Set.Ioc_subset_Icc_self),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  -- Bound the small piece `[0, η * X]`
  have hsmall : ∫ v in Set.Icc (0 : ℝ) (η * X), m v ≤ η * X := by
    calc
      ∫ v in Set.Icc (0 : ℝ) (η * X), m v
          ≤ ∫ _v in Set.Icc (0 : ℝ) (η * X), (1 : ℝ) :=
        setIntegral_mono_on (hm_int_Icc 0 (η * X) le_rfl)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
          (fun v hv => hm_le1 v hv.1)
      _ = η * X := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by positivity)]
        ring
  -- Bound `∫_{η X}^X m(v)^2 dv` using `halasz_L2_T`
  have hL2_big : ∫ v in Set.Icc (η * X) X, m v ^ 2 ≤ η ^ 2 * X / 2 := by
    have hpt : ∀ v ∈ Set.Icc (η * X) X,
        (η * X) ^ 2 * m v ^ 2 ≤
          2 * Real.exp 2 * ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 + 2 := by
      intro v hv
      have hv0 : 0 ≤ v := by nlinarith [hv.1]
      have hv_ge : η * X ≤ v := hv.1
      have hv_le : v ≤ X := hv.2
      have hdiff : ‖partSum F (Real.exp v) * (v : ℂ) -
          partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ ≤ Real.exp v := by
        unfold partSum
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        calc
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (F n * (v : ℂ) - F n * (Real.log n : ℂ))‖
              ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, ‖F n * (v : ℂ) - F n * (Real.log n : ℂ)‖ :=
            norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (v - Real.log n) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have h2 : (n : ℝ) ≤ Real.exp v :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (Real.exp_pos v).le)
            have hlog_le : Real.log n ≤ v := by
              rw [Real.log_le_iff_le_exp (by exact_mod_cast h1)]; exact h2
            rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (by linarith)]
            exact mul_le_of_le_one_left (by linarith) (hFbd n (by omega))
          _ = ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (Real.log (Real.exp v) - Real.log n) := by
            simp only [Real.log_exp]
          _ ≤ Real.exp v := sum_log_div_le ⌊Real.exp v⌋₊ (Nat.floor_le (Real.exp_pos v).le)
            (Real.one_le_exp hv0)
      have htri : v * m v ≤ ‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v) + 1 := by
        have h1 : ‖partSum F (Real.exp v)‖ * v ≤
            ‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ + Real.exp v := by
          have hnorm_v : ‖partSum F (Real.exp v) * (v : ℂ)‖ = ‖partSum F (Real.exp v)‖ * v := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0]
          rw [← hnorm_v]
          have htri2 : ‖partSum F (Real.exp v) * (v : ℂ)‖ ≤
              ‖partSum F (Real.exp v) * (v : ℂ) - partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ +
              ‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ := by
            simpa using norm_add_le
              (partSum F (Real.exp v) * (v : ℂ) - partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v))
              (partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v))
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-v)).le
        have hexp_c : Real.exp v * Real.exp (-v) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        dsimp only [m]
        nlinarith
      have hsq1 : (η * X) ^ 2 * m v ^ 2 ≤
          2 * (‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v)) ^ 2 + 2 := by
        have hle_v : η * X * m v ≤ v * m v := mul_le_mul_of_nonneg_right hv_ge (hm_nn v)
        have hle2 : η * X * m v ≤ ‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v) + 1 :=
          hle_v.trans htri
        have hnn_l : 0 ≤ η * X * m v := mul_nonneg (by positivity) (hm_nn v)
        nlinarith [sq_nonneg (‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v) - 1)]
      have hstep_eq : ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 =
          (‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v)) ^ 2 *
            Real.exp (-2 * v / X) := by
        unfold stepFn
        rw [if_pos hv0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_pow, mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 2; push_cast; dsimp [σ]; field_simp; ring
      have hexp_ge : Real.exp (-2) ≤ Real.exp (-2 * v / X) := by
        apply Real.exp_le_exp.mpr
        have : v / X ≤ 1 := (div_le_one hX_pos).mpr hv_le
        rw [mul_div_assoc]; linarith
      have hexp_inv : (‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v)) ^ 2 ≤
          Real.exp 2 * ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 := by
        rw [hstep_eq]
        have h1 : 1 ≤ Real.exp 2 * Real.exp (-2 * v / X) := by
          calc
            (1 : ℝ) = Real.exp 2 * Real.exp (-2) := by rw [← Real.exp_add]; simp
            _ ≤ Real.exp 2 * Real.exp (-2 * v / X) := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
        have hnn : 0 ≤ (‖partSum (fun n => F n * (Real.log n : ℂ)) (Real.exp v)‖ * Real.exp (-v)) ^ 2 :=
          sq_nonneg _
        nlinarith
      linarith
    have hstep_int : Integrable (fun v : ℝ => ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2) :=
      integrable_stepFn_norm_sq (C := 1) zero_le_one (fun n hn => by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))]
        have h1 := hFbd n hn
        have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
        nlinarith) hσ1
    have hint_rhs : IntegrableOn (fun v : ℝ =>
        2 * Real.exp 2 * ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 + 2)
        (Set.Icc (η * X) X) :=
      (hstep_int.const_mul _).integrableOn.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hmono : (η * X) ^ 2 * ∫ v in Set.Icc (η * X) X, m v ^ 2 ≤
        2 * Real.exp 2 * (ε_T / (σ - 1) ^ 3) + 2 * X := by
      calc
        (η * X) ^ 2 * ∫ v in Set.Icc (η * X) X, m v ^ 2
            = ∫ v in Set.Icc (η * X) X, (η * X) ^ 2 * m v ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ v in Set.Icc (η * X) X,
              (2 * Real.exp 2 * ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 + 2) :=
          setIntegral_mono_on ((hm_sq_int_Icc (η * X) X (by positivity)).const_mul _)
            hint_rhs measurableSet_Icc hpt
        _ = (2 * Real.exp 2 * ∫ v in Set.Icc (η * X) X,
              ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2) +
            ∫ _v in Set.Icc (η * X) X, (2 : ℝ) := by
          rw [integral_add (hstep_int.const_mul _).integrableOn
            (integrableOn_const (hs := measure_Icc_lt_top.ne)), integral_const_mul]
        _ ≤ 2 * Real.exp 2 * (∫ v : ℝ, ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2) + 2 * X := by
          have h1 : ∫ v in Set.Icc (η * X) X, ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 ≤
              ∫ v : ℝ, ‖stepFn (fun n => F n * (Real.log n : ℂ)) σ v‖ ^ 2 :=
            setIntegral_le_integral hstep_int (Eventually.of_forall fun _ => sq_nonneg _)
          have h2 : ∫ _v in Set.Icc (η * X) X, (2 : ℝ) ≤ 2 * X := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by nlinarith)]
            nlinarith
          nlinarith [Real.exp_pos (2 : ℝ)]
        _ ≤ 2 * Real.exp 2 * (ε_T / (σ - 1) ^ 3) + 2 * X := by
          gcongr
          exact hL2 σ hσ_mem
    have hterm1 : 2 * Real.exp 2 * (ε_T / (σ - 1) ^ 3) = η ^ 4 * X ^ 3 / 4 := by
      rw [hσ_sub]; dsimp [ε_T]; field_simp; ring
    have hterm2 : 2 * X ≤ η ^ 4 * X ^ 3 / 4 := by
      have hX_big : 4 / η ^ 2 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
      have h1 : 4 ≤ X * η ^ 2 := (div_le_iff₀ (by positivity : 0 < η ^ 2)).mp hX_big
      have h2 : 16 ≤ η ^ 4 * X ^ 2 := by nlinarith
      nlinarith
    have hηX_pos : 0 < (η * X) ^ 2 := by positivity
    rw [hterm1] at hmono
    have htot : (η * X) ^ 2 * ∫ v in Set.Icc (η * X) X, m v ^ 2 ≤ (η * X) ^ 2 * (η ^ 2 * X / 2) := by
      nlinarith
    exact le_of_mul_le_mul_left htot hηX_pos
  -- Cauchy–Schwarz on `Icc (η * X) X` via `0 ≤ ∫ (m v - c)^2`
  have hbig : ∫ v in Set.Icc (η * X) X, m v ≤ η * X := by
    set L_len : ℝ := X - η * X
    have hL_pos : 0 < L_len := by dsimp [L_len]; nlinarith
    have hL_le : L_len ≤ X := by dsimp [L_len]; nlinarith
    set c : ℝ := (∫ v in Set.Icc (η * X) X, m v) / L_len
    have h0 : 0 ≤ ∫ v in Set.Icc (η * X) X, (m v - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hexp : ∫ v in Set.Icc (η * X) X, (m v - c) ^ 2 =
        (∫ v in Set.Icc (η * X) X, m v ^ 2) - 2 * c * (∫ v in Set.Icc (η * X) X, m v) +
          c ^ 2 * L_len := by
      have h1 : ∀ v : ℝ, (m v - c) ^ 2 = (m v ^ 2 - (2 * c) * m v) + c ^ 2 := fun v => by ring
      simp_rw [h1]
      have hint_sub : IntegrableOn (fun v => m v ^ 2 - (2 * c) * m v) (Set.Icc (η * X) X) :=
        Integrable.sub (hm_sq_int_Icc (η * X) X (by positivity))
          ((hm_int_Icc (η * X) X (by positivity)).const_mul (2 * c))
      rw [integral_add (f := fun v => m v ^ 2 - (2 * c) * m v) (g := fun _ => c ^ 2)
        hint_sub (integrableOn_const (hs := measure_Icc_lt_top.ne)),
        integral_sub (f := fun v => m v ^ 2) (g := fun v => (2 * c) * m v)
          (hm_sq_int_Icc (η * X) X (by positivity))
          ((hm_int_Icc (η * X) X (by positivity)).const_mul (2 * c)),
        integral_const_mul, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by nlinarith)]
      dsimp [L_len]; ring
    rw [hexp] at h0
    have hcs : (∫ v in Set.Icc (η * X) X, m v) ^ 2 ≤ L_len * ∫ v in Set.Icc (η * X) X, m v ^ 2 := by
      have hrew : 2 * c * (∫ v in Set.Icc (η * X) X, m v) - c ^ 2 * L_len =
          (∫ v in Set.Icc (η * X) X, m v) ^ 2 / L_len := by
        dsimp [c]; field_simp; ring
      have hle_div : (∫ v in Set.Icc (η * X) X, m v) ^ 2 / L_len ≤ ∫ v in Set.Icc (η * X) X, m v ^ 2 := by
        linarith
      exact (div_le_iff₀ hL_pos).mp hle_div |>.trans_eq (mul_comm _ _)
    have hsq_le : (∫ v in Set.Icc (η * X) X, m v) ^ 2 ≤ (η * X) ^ 2 := by
      calc
        (∫ v in Set.Icc (η * X) X, m v) ^ 2 ≤ L_len * ∫ v in Set.Icc (η * X) X, m v ^ 2 := hcs
        _ ≤ X * (η ^ 2 * X / 2) :=
          mul_le_mul hL_le hL2_big (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) hX_pos.le
        _ ≤ (η * X) ^ 2 := by nlinarith
    have hnn_int : 0 ≤ ∫ v in Set.Icc (η * X) X, m v :=
      setIntegral_nonneg measurableSet_Icc fun v _ => hm_nn v
    nlinarith
  -- Combine `[0, η * X]` and `[η * X, X]`
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Icc fun v _ => hm_nn v))]
  have htot : (1 / X) * ∫ v in Set.Icc (0 : ℝ) X, m v ≤ 2 * η := by
    rw [hsplit_v, one_div, inv_mul_le_iff₀ hX_pos]
    linarith
  have hη_eps : 2 * η ≤ ε / 2 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
  linarith

private lemma sum_vonMangoldt_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      (Real.log 4 + 4) * (Real.log N + 1) := by
  let ψ : ℕ → ℝ := fun k => ∑ d ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt d
  have hψ_le : ∀ k : ℕ, ψ k ≤ (Real.log 4 + 4) * (k : ℝ) := by
    intro k
    have heq : ψ k = Chebyshev.psi (k : ℝ) := by
      unfold ψ Chebyshev.psi
      rw [Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [heq]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k)
  have habel : ∀ n : ℕ, 1 ≤ n →
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
        ψ n / (n : ℝ) + ∑ k ∈ Finset.Ico 1 n, ψ k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [ψ]
      · have hm : 1 ≤ m := by omega
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.sum_insert hnotmem, ih hm, Finset.sum_Ico_succ_top hm]
        have hψ_succ : ψ (m + 1) = ArithmeticFunction.vonMangoldt (m + 1) + ψ m := by
          dsimp only [ψ]
          rw [hIcc, Finset.sum_insert hnotmem]
        rw [hψ_succ]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hm10 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
  rw [habel N hN]
  have hC_nn : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hterm1 : ψ N / (N : ℝ) ≤ Real.log 4 + 4 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hNpos]
    exact hψ_le N
  have hterm2 : ∑ k ∈ Finset.Ico 1 N, ψ k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
      (Real.log 4 + 4) * Real.log N := by
    have hstep : ∀ k ∈ Finset.Ico 1 N,
        ψ k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
          (Real.log 4 + 4) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hdiff_eq : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp; ring
      have h1 : ψ k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤ (Real.log 4 + 4) * (1 / ((k : ℝ) + 1)) := by
        rw [hdiff_eq]
        have hle := mul_le_mul_of_nonneg_right (hψ_le k) (by positivity : 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)))
        have hsim : (Real.log 4 + 4) * (k : ℝ) * (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
            (Real.log 4 + 4) * (1 / ((k : ℝ) + 1)) := by field_simp
        linarith
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
        have h2 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hkpos.ne' (by positivity)] at h2
        have h3 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hlog hC_nn)
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Ico 1 n, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) = Real.log n := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m), ih (by omega)]
          push_cast; ring
    calc
      ∑ k ∈ Finset.Ico 1 N, ψ k * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))
          ≤ ∑ k ∈ Finset.Ico 1 N, (Real.log 4 + 4) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) :=
        Finset.sum_le_sum hstep
      _ = (Real.log 4 + 4) * ∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
      _ = (Real.log 4 + 4) * Real.log N := by rw [htele N hN]
  linarith

private lemma halasz_block_avg {F : ℕ → ℂ} (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    {δ X : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    {k d : ℕ} (_hd1 : 1 ≤ d)
    (hkd1 : (k : ℝ) * Real.log (1 + δ) ≤ Real.log d)
    (hkd2 : Real.log d ≤ ((k : ℝ) + 1) * Real.log (1 + δ))
    (hkub : ((k : ℝ) + 1) * Real.log (1 + δ) ≤ X - Real.log (1 / δ)) :
    let m : ℝ → ℝ := fun v => ‖partSum F (Real.exp v)‖ * Real.exp (-v)
    let h : ℝ := Real.log (1 + δ)
    m (X - Real.log d) ≤ ((1 / h) * ∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) + 3 * δ := by
  intro m h
  have hh_pos : 0 < h := Real.log_pos (by linarith)
  have hexph : Real.exp h = 1 + δ := Real.exp_log (by linarith)
  have hm_osc : ∀ v w : ℝ, Real.log (1 / δ) ≤ w → w ≤ v → v ≤ w + h → m v ≤ m w + 3 * δ := by
    intro v w hw hle1 hle2
    dsimp only [m]
    have hw_exp : 1 / δ ≤ Real.exp w := (Real.log_le_iff_le_exp (by positivity)).mp hw
    have hdiff_exp : Real.exp v - Real.exp w ≤ δ * Real.exp w := by
      have h1 : Real.exp v ≤ Real.exp (w + h) := Real.exp_le_exp.mpr hle2
      rw [Real.exp_add, hexph] at h1
      linarith
    have hdiff_ps : ‖partSum F (Real.exp v) - partSum F (Real.exp w)‖ ≤ δ * Real.exp w + 1 := by
      unfold partSum
      have hfl_le : ⌊Real.exp w⌋₊ ≤ ⌊Real.exp v⌋₊ := Nat.floor_mono (Real.exp_le_exp.mpr hle1)
      have hsub : Finset.Icc 1 ⌊Real.exp w⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp v⌋₊ :=
        Finset.Icc_subset_Icc_right hfl_le
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊ \ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖
            ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊ \ Finset.Icc 1 ⌊Real.exp w⌋₊, ‖F n‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊ \ Finset.Icc 1 ⌊Real.exp w⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => hFbd n (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
        _ = ((⌊Real.exp v⌋₊ - ⌊Real.exp w⌋₊ : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard := Finset.card_sdiff_add_card_eq_card hsub
          rw [Nat.card_Icc, Nat.card_Icc] at hcard
          exact_mod_cast (by omega : (Finset.Icc 1 ⌊Real.exp v⌋₊ \ Finset.Icc 1 ⌊Real.exp w⌋₊).card =
            ⌊Real.exp v⌋₊ - ⌊Real.exp w⌋₊)
        _ ≤ Real.exp v - Real.exp w + 1 := by
          rw [Nat.cast_sub hfl_le]
          linarith [Nat.floor_le (Real.exp_pos v).le, Nat.lt_floor_add_one (Real.exp w)]
        _ ≤ δ * Real.exp w + 1 := by linarith
    have h1 : ‖partSum F (Real.exp v)‖ ≤ ‖partSum F (Real.exp w)‖ + δ * Real.exp w + 1 := by
      have htri2 : ‖partSum F (Real.exp v)‖ ≤
          ‖partSum F (Real.exp v) - partSum F (Real.exp w)‖ + ‖partSum F (Real.exp w)‖ := by
        simpa using norm_add_le (partSum F (Real.exp v) - partSum F (Real.exp w)) (partSum F (Real.exp w))
      linarith
    have h2 : Real.exp (-v) ≤ Real.exp (-w) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-w) ≤ δ := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos w) hδ_pos]; rwa [← one_div]
    have h4 : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      ‖partSum F (Real.exp v)‖ * Real.exp (-v)
          ≤ (‖partSum F (Real.exp w)‖ + δ * Real.exp w + 1) * Real.exp (-w) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = ‖partSum F (Real.exp w)‖ * Real.exp (-w) + δ * (Real.exp w * Real.exp (-w)) + Real.exp (-w) := by ring
      _ ≤ ‖partSum F (Real.exp w)‖ * Real.exp (-w) + 3 * δ := by rw [h4]; linarith
  have hpt : ∀ w ∈ Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h),
      m (X - Real.log d) ≤ m w + 3 * δ := by
    intro w hw
    have hw_ge : Real.log (1 / δ) ≤ w := by linarith [hw.1]
    rcases le_total w (X - Real.log d) with hle | hle
    · exact hm_osc (X - Real.log d) w hw_ge hle (by linarith [hw.1])
    · have hv_ge : Real.log (1 / δ) ≤ X - Real.log d := by linarith
      have hv_exp : 1 / δ ≤ Real.exp (X - Real.log d) :=
        (Real.log_le_iff_le_exp (by positivity)).mp hv_ge
      have hdiff_exp : Real.exp w - Real.exp (X - Real.log d) ≤ δ * Real.exp (X - Real.log d) := by
        have h1 : Real.exp w ≤ Real.exp ((X - Real.log d) + h) :=
          Real.exp_le_exp.mpr (by linarith [hw.2])
        rw [Real.exp_add, hexph] at h1; linarith
      have hdiff_ps : ‖partSum F (Real.exp w) - partSum F (Real.exp (X - Real.log d))‖ ≤
          δ * Real.exp (X - Real.log d) + 1 := by
        unfold partSum
        have hfl_le : ⌊Real.exp (X - Real.log d)⌋₊ ≤ ⌊Real.exp w⌋₊ :=
          Nat.floor_mono (Real.exp_le_exp.mpr hle)
        have hsub : Finset.Icc 1 ⌊Real.exp (X - Real.log d)⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp w⌋₊ :=
          Finset.Icc_subset_Icc_right hfl_le
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
        calc
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊ \ Finset.Icc 1 ⌊Real.exp (X - Real.log d)⌋₊, F n‖
              ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊ \ Finset.Icc 1 ⌊Real.exp (X - Real.log d)⌋₊, ‖F n‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊ \ Finset.Icc 1 ⌊Real.exp (X - Real.log d)⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun n hn => hFbd n (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
          _ = ((⌊Real.exp w⌋₊ - ⌊Real.exp (X - Real.log d)⌋₊ : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard := Finset.card_sdiff_add_card_eq_card hsub
            rw [Nat.card_Icc, Nat.card_Icc] at hcard
            exact_mod_cast (by omega :
              (Finset.Icc 1 ⌊Real.exp w⌋₊ \ Finset.Icc 1 ⌊Real.exp (X - Real.log d)⌋₊).card =
                ⌊Real.exp w⌋₊ - ⌊Real.exp (X - Real.log d)⌋₊)
          _ ≤ Real.exp w - Real.exp (X - Real.log d) + 1 := by
            rw [Nat.cast_sub hfl_le]
            linarith [Nat.floor_le (Real.exp_pos w).le, Nat.lt_floor_add_one (Real.exp (X - Real.log d))]
          _ ≤ δ * Real.exp (X - Real.log d) + 1 := by linarith
      have h1 : ‖partSum F (Real.exp (X - Real.log d))‖ ≤
          ‖partSum F (Real.exp w)‖ + δ * Real.exp (X - Real.log d) + 1 := by
        have htri2 : ‖partSum F (Real.exp (X - Real.log d))‖ ≤
            ‖partSum F (Real.exp (X - Real.log d)) - partSum F (Real.exp w)‖ +
            ‖partSum F (Real.exp w)‖ := by
          simpa using norm_add_le
            (partSum F (Real.exp (X - Real.log d)) - partSum F (Real.exp w))
            (partSum F (Real.exp w))
        rw [norm_sub_rev] at htri2; linarith
      have hratio : Real.exp (-(X - Real.log d)) ≤ (1 + δ) * Real.exp (-w) := by
        rw [← hexph, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hw.2])
      have hmw1 : ‖partSum F (Real.exp w)‖ * Real.exp (-w) ≤ 1 := by
        unfold partSum
        have hps1 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ ≤ Real.exp w := by
          calc
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, ‖F n‖ :=
              norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun n hn => hFbd n (Finset.mem_Icc.mp hn).1
            _ = (⌊Real.exp w⌋₊ : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
                show ⌊Real.exp w⌋₊ + 1 - 1 = ⌊Real.exp w⌋₊ by omega]
            _ ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
        calc
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ * Real.exp (-w) ≤ Real.exp w * Real.exp (-w) :=
            mul_le_mul_of_nonneg_right hps1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp (-(X - Real.log d)) ≤ δ := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hδ_pos]; rwa [← one_div]
      have h4 : Real.exp (X - Real.log d) * Real.exp (-(X - Real.log d)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [m]
      have hstep1 : ‖partSum F (Real.exp (X - Real.log d))‖ * Real.exp (-(X - Real.log d)) ≤
          ‖partSum F (Real.exp w)‖ * Real.exp (-(X - Real.log d)) +
            (δ * Real.exp (X - Real.log d) + 1) * Real.exp (-(X - Real.log d)) := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(X - Real.log d))).le
        linarith
      have hstep2 : ‖partSum F (Real.exp w)‖ * Real.exp (-(X - Real.log d)) ≤
          ‖partSum F (Real.exp w)‖ * Real.exp (-w) + δ := by
        have := mul_le_mul_of_nonneg_left hratio (norm_nonneg (partSum F (Real.exp w)))
        nlinarith
      nlinarith
  have hm_int : IntegrableOn m (Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h)) := by
    have hm_meas : Measurable m := by
      have hps : Measurable (fun v : ℝ => partSum F (Real.exp v)) := by
        have hfl : Measurable (fun v : ℝ => ⌊Real.exp v⌋₊) :=
          Nat.measurable_floor.comp Real.continuous_exp.measurable
        have hnat : Measurable (fun j : ℕ => ∑ n ∈ Finset.Icc 1 j, F n) := measurable_from_nat
        exact hnat.comp hfl
      exact hps.norm.mul (by fun_prop)
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hm_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun w _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      unfold partSum
      have hps1 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ ≤ Real.exp w := by
        calc
          ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, ‖F n‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun n hn => hFbd n (Finset.mem_Icc.mp hn).1
          _ = (⌊Real.exp w⌋₊ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
              show ⌊Real.exp w⌋₊ + 1 - 1 = ⌊Real.exp w⌋₊ by omega]
          _ ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
      calc
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ * Real.exp (-w) ≤ Real.exp w * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right hps1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hint_le : h * m (X - Real.log d) ≤
      (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) + h * (3 * δ) := by
    have hvol : volume.real (Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h)) = h := by
      rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    calc
      h * m (X - Real.log d)
          = ∫ _w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m (X - Real.log d) := by
        rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), (m w + 3 * δ) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hm_int.add (integrableOn_const (hs := measure_Icc_lt_top.ne))) measurableSet_Icc hpt
      _ = (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) + h * (3 * δ) := by
        rw [integral_add hm_int (integrableOn_const (hs := measure_Icc_lt_top.ne)),
          setIntegral_const, smul_eq_mul, hvol]
  have hdiv := div_le_div_of_nonneg_right hint_le hh_pos.le
  rw [mul_div_cancel_left₀ _ hh_pos.ne', add_div, mul_div_cancel_left₀ _ hh_pos.ne'] at hdiv
  rw [one_div, inv_mul_eq_div]
  exact hdiv

private lemma halasz_theorem {F : ℕ → ℂ}
    (hFmul : ∀ a b, 0 < a → 0 < b → F (a * b) = F a * F b)
    (hFbd : ∀ n, 0 < n → ‖F n‖ ≤ 1)
    (hdiv : ∀ t : ℝ, ¬ Summable (fun p : Nat.Primes =>
      (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, F n) / (N : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_psi : ℝ := Real.log 4 + 4
  have hC_psi_pos : 0 < C_psi := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C_psi]; linarith
  -- Choose step width `h > 0` small so `(exp h - 1)` is tiny
  set δ : ℝ := min (1 / 2) (ε / (24 * C_psi))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  set h : ℝ := Real.log (1 + δ)
  have hh_pos : 0 < h := Real.log_pos (by linarith)
  have hexph : Real.exp h = 1 + δ := Real.exp_log (by linarith)
  have havg := halasz_log_avg_tendsto_zero hFmul hFbd hdiv
  rw [Metric.tendsto_atTop] at havg
  set ε_avg : ℝ := h * ε / (8 * C_psi * (1 + δ))
  obtain ⟨X₁, hX₁⟩ := havg ε_avg (by positivity)
  -- Also need `X = log N` large enough that tail terms `O_δ(1 / X)` are `< ε / 4`
  set X₂ : ℝ := max (max X₁ 4) (max (Real.log (1 / δ) + h + 2)
    (8 * (1 + C_psi / δ + C_psi * (1 + δ) + 3 * δ * C_psi) / ε))
  refine ⟨⌈Real.exp X₂⌉₊ + 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set X : ℝ := Real.log N
  have hX_ge : X₂ ≤ X := by
    have h1 : Real.exp X₂ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp X₂⌉₊ ≤ N))
    exact (Real.le_log_iff_exp_le hN_pos).mpr h1
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hX_ge)
  -- Step 1: `‖S(N)‖ * X ≤ ∑ d ∈ Icc 1 N, Λ(d) * ‖S(N / d)‖ + N`
  have hlog_id : partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, F d * (ArithmeticFunction.vonMangoldt d : ℂ) *
        partSum F ((N : ℝ) / d) := by
    unfold partSum
    rw [Nat.floor_natCast]
    have h1 : ∀ n ∈ Finset.Icc 1 N, F n * (Real.log n : ℂ) =
        ∑ d ∈ n.divisors, F d * (ArithmeticFunction.vonMangoldt d : ℂ) * F (n / d) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog : (Real.log n : ℂ) = ∑ d ∈ n.divisors, (ArithmeticFunction.vonMangoldt d : ℂ) := by
        rw [← Complex.ofReal_sum, ArithmeticFunction.vonMangoldt_sum]
      rw [hlog, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd
      have hq0 : n / d ≠ 0 := by
        intro hq; have := Nat.div_mul_cancel hdvd; rw [hq, zero_mul] at this; omega
      have hFn : F n = F d * F (n / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
        exact hFmul d (n / d) (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero hq0)
      rw [hFn]; ring
    rw [Finset.sum_congr rfl h1]
    -- Double-sum swap over `(n, d)` with `d ∣ n` and `1 ≤ n ≤ N`
    have hfl_div : ∀ d ∈ Finset.Icc 1 N, ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := fun d _ => by
      rw [Nat.floor_div_eq_div]
    calc
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, F d * (ArithmeticFunction.vonMangoldt d : ℂ) * F (n / d)
          = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
              if d ∣ n then F d * (ArithmeticFunction.vonMangoldt d : ℂ) * F (n / d) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hnN := (Finset.mem_Icc.mp hn).2
        constructor
        · rintro ⟨hdvd, _⟩
          have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd
          exact ⟨⟨Nat.pos_of_ne_zero hd0, (Nat.le_of_dvd (by omega) hdvd).trans hnN⟩, hdvd⟩
        · rintro ⟨⟨_, _⟩, hdvd⟩
          exact ⟨hdvd, by omega⟩
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            if d ∣ n then F d * (ArithmeticFunction.vonMangoldt d : ℂ) * F (n / d) else 0 :=
        Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 N, F d * (ArithmeticFunction.vonMangoldt d : ℂ) *
            ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, F k := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hfl_div d hd, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
        · intro n hn
          have h1 := (Finset.mem_filter.mp hn).1
          have hdvd := (Finset.mem_filter.mp hn).2
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hq0 : n / d ≠ 0 := by
            intro hq; have := Nat.div_mul_cancel hdvd; rw [hq, zero_mul] at this
            have := (Finset.mem_Icc.mp h1).1; omega
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq0, Nat.div_le_div_right (Finset.mem_Icc.mp h1).2⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hkN := (Finset.mem_Icc.mp hk).2
          have hd1 := (Finset.mem_Icc.mp hd).1
          refine ⟨k * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
            (Nat.mul_le_mul_right d hkN).trans (Nat.div_mul_le_self N d)⟩, dvd_mul_left d k⟩,
            Nat.mul_div_cancel k (by omega)⟩
        · intro _ _; rfl
  have hmain_ineq : ‖(∑ n ∈ Finset.Icc 1 N, F n) / (N : ℂ)‖ * X ≤
      (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))) + 1 := by
    have hdiff : ‖(∑ n ∈ Finset.Icc 1 N, F n) * (X : ℂ) -
        partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ)‖ ≤ (N : ℝ) := by
      unfold partSum
      rw [Nat.floor_natCast, Finset.sum_mul, ← Finset.sum_sub_distrib]
      calc
        ‖∑ n ∈ Finset.Icc 1 N, (F n * (X : ℂ) - F n * (Real.log n : ℂ))‖
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖F n * (X : ℂ) - F n * (Real.log n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log N - Real.log n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := (Finset.mem_Icc.mp hn).1
          have h2 := (Finset.mem_Icc.mp hn).2
          have hlog : Real.log n ≤ Real.log N := Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
          dsimp [X]
          rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          exact mul_le_of_le_one_left (by linarith) (hFbd n (by omega))
        _ ≤ (N : ℝ) := sum_log_div_le N le_rfl (by exact_mod_cast (show 1 ≤ N by omega))
    have hT_le : ‖partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ)‖ ≤
        ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ‖partSum F ((N : ℝ) / d)‖ := by
      rw [hlog_id]
      calc
        ‖∑ d ∈ Finset.Icc 1 N, F d * (ArithmeticFunction.vonMangoldt d : ℂ) * partSum F ((N : ℝ) / d)‖
            ≤ ∑ d ∈ Finset.Icc 1 N, ‖F d * (ArithmeticFunction.vonMangoldt d : ℂ) * partSum F ((N : ℝ) / d)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ‖partSum F ((N : ℝ) / d)‖ := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have h1 := hFbd d (Finset.mem_Icc.mp hd).1
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg h1) (norm_nonneg _)
    have htri : ‖∑ n ∈ Finset.Icc 1 N, F n‖ * X ≤
        (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ‖partSum F ((N : ℝ) / d)‖) + (N : ℝ) := by
      have h1 : ‖(∑ n ∈ Finset.Icc 1 N, F n) * (X : ℂ)‖ = ‖∑ n ∈ Finset.Icc 1 N, F n‖ * X := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_pos.le]
      rw [← h1]
      have htri2 : ‖(∑ n ∈ Finset.Icc 1 N, F n) * (X : ℂ)‖ ≤
          ‖(∑ n ∈ Finset.Icc 1 N, F n) * (X : ℂ) - partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ)‖ +
          ‖partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ)‖ := by
        simpa using norm_add_le
          ((∑ n ∈ Finset.Icc 1 N, F n) * (X : ℂ) - partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ))
          (partSum (fun n => F n * (Real.log n : ℂ)) (N : ℝ))
      linarith
    rw [norm_div, Complex.norm_natCast, div_mul_eq_mul_div, div_le_iff₀ hN_pos]
    have hrew : ((∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))) + 1) * (N : ℝ) =
        (∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ‖partSum F ((N : ℝ) / d)‖) + (N : ℝ) := by
      rw [add_mul, one_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
      field_simp
    linarith
  -- Step 2: Split `d ∈ Icc 1 N` into `d ≤ δ * N` and `δ * N < d`
  let m : ℝ → ℝ := fun v => ‖partSum F (Real.exp v)‖ * Real.exp (-v)
  have hm_eq : ∀ d ∈ Finset.Icc 1 N,
      ‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)) = m (X - Real.log d) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    dsimp only [m, X]
    rw [Real.exp_sub, Real.exp_log hN_pos, Real.exp_log hd_pos, neg_sub,
      Real.exp_sub, Real.exp_log hd_pos, Real.exp_log hN_pos]
  -- Bound the tail `d > δ * N`
  have htail_d : ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => δ * (N : ℝ) < (d : ℝ)),
      (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) ≤ C_psi / δ := by
    calc
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => δ * (N : ℝ) < (d : ℝ)),
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))
          ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => δ * (N : ℝ) < (d : ℝ)),
              ArithmeticFunction.vonMangoldt d / (δ * (N : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdd : δ * (N : ℝ) < (d : ℝ) := (Finset.mem_filter.mp hd).2
        have hps_le : ‖partSum F ((N : ℝ) / d)‖ ≤ (N : ℝ) / d := by
          unfold partSum
          calc
            ‖∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, F k‖
                ≤ ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, ‖F k‖ := norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun k hk => hFbd k (Finset.mem_Icc.mp hk).1
            _ = (⌊(N : ℝ) / d⌋₊ : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
                show ⌊(N : ℝ) / d⌋₊ + 1 - 1 = ⌊(N : ℝ) / d⌋₊ by omega]
            _ ≤ (N : ℝ) / d := Nat.floor_le (by positivity)
        have hm1 : ‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hps_le (by positivity : 0 ≤ (d : ℝ) / (N : ℝ))
          have h1 : ((N : ℝ) / d) * ((d : ℝ) / (N : ℝ)) = 1 := by
            have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
            field_simp
          linarith
        calc
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))
              ≤ ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
            mul_le_of_le_one_right (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hm1
          _ ≤ ArithmeticFunction.vonMangoldt d / (δ * (N : ℝ)) :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hdd.le
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (δ * (N : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ = Chebyshev.psi (N : ℝ) / (δ * (N : ℝ)) := by
        rw [← Finset.sum_div]
        congr 1
        unfold Chebyshev.psi
        rw [Nat.floor_natCast]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      _ ≤ (C_psi * (N : ℝ)) / (δ * (N : ℝ)) :=
        div_le_div_of_nonneg_right (Chebyshev.psi_le_const_mul_self hN_pos.le) (by positivity)
      _ = C_psi / δ := by field_simp
  -- Step 3: Geometric blocks `k` for `d ≤ δ * N` (`log d ∈ [k * h, (k + 1) * h)`)
  set K_blk : ℕ := ⌊(X - Real.log (1 / δ)) / h⌋₊
  have hK_blk_le : (K_blk : ℝ) * h ≤ X - Real.log (1 / δ) := by
    have := Nat.floor_le (show 0 ≤ (X - Real.log (1 / δ)) / h by
      have h1 : Real.log (1 / δ) + h + 2 ≤ X :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hX_ge
      exact div_nonneg (by linarith) hh_pos.le)
    exact (le_div_iff₀ hh_pos).mp this
  -- Average `m` over block `k` via `halasz_block_avg`
  have hblk_avg : ∀ k : ℕ, k ≤ K_blk → ∀ d : ℕ, 1 ≤ d →
      (k : ℝ) * h ≤ Real.log d → Real.log d ≤ ((k : ℝ) + 1) * h →
      ((k : ℝ) + 1) * h ≤ X - Real.log (1 / δ) →
      m (X - Real.log d) ≤ ((1 / h) * ∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) + 3 * δ :=
    fun _ _ _ hd1 hkd1 hkd2 hkub =>
      halasz_block_avg hFbd hδ_pos (min_le_left _ _) hd1 hkd1 hkd2 hkub
  -- Sum over all blocks `k ∈ Finset.range K_blk` (plus boundary block `k = K_blk` bounded trivially by `C_psi * (1 + δ)`)
  have hblk_weight : ∀ k : ℕ,
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (k : ℝ) * h ≤ Real.log d ∧ Real.log d < ((k : ℝ) + 1) * h),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ C_psi * (1 + δ) := by
    intro k
    calc
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (k : ℝ) * h ≤ Real.log d ∧ Real.log d < ((k : ℝ) + 1) * h),
          ArithmeticFunction.vonMangoldt d / (d : ℝ)
          ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => (k : ℝ) * h ≤ Real.log d ∧ Real.log d < ((k : ℝ) + 1) * h),
              ArithmeticFunction.vonMangoldt d / Real.exp ((k : ℝ) * h) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hkd := (Finset.mem_filter.mp hd).2.1
        have hexp_le : Real.exp ((k : ℝ) * h) ≤ (d : ℝ) :=
          (Real.le_log_iff_exp_le (by exact_mod_cast hd1)).mp hkd
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _) hexp_le
      _ ≤ ∑ d ∈ Finset.Ioc 0 ⌊Real.exp (((k : ℝ) + 1) * h)⌋₊,
            ArithmeticFunction.vonMangoldt d / Real.exp ((k : ℝ) * h) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
        intro d hd
        have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hkd := (Finset.mem_filter.mp hd).2.2
        have hlt : (d : ℝ) < Real.exp (((k : ℝ) + 1) * h) :=
          (Real.log_lt_iff_lt_exp (by exact_mod_cast hd1)).mp hkd
        exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_floor hlt.le⟩
      _ = Chebyshev.psi (Real.exp (((k : ℝ) + 1) * h)) / Real.exp ((k : ℝ) * h) := by
        rw [← Finset.sum_div]; rfl
      _ ≤ (C_psi * Real.exp (((k : ℝ) + 1) * h)) / Real.exp ((k : ℝ) * h) :=
        div_le_div_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = C_psi * (1 + δ) := by
        have hr : Real.exp (((k : ℝ) + 1) * h) = Real.exp ((k : ℝ) * h) * (1 + δ) := by
          rw [show ((k : ℝ) + 1) * h = (k : ℝ) * h + h by ring, Real.exp_add, hexph]
        rw [hr]; field_simp
  -- Total bound on `d ≤ δ * N`
  have hsmall_d : ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ¬ δ * (N : ℝ) < (d : ℝ)),
      (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) ≤
      (C_psi * (1 + δ) / h) * (∫ w in Set.Icc (0 : ℝ) X, m w) +
        3 * δ * C_psi * (X + 1) + C_psi * (1 + δ) := by
    let B_set (k : ℕ) : Finset ℕ :=
      (Finset.Icc 1 N).filter (fun d : ℕ => (k : ℝ) * h ≤ Real.log d ∧ Real.log d < ((k : ℝ) + 1) * h)
    have hcov_d : (Finset.Icc 1 N).filter (fun d : ℕ => ¬ δ * (N : ℝ) < (d : ℝ)) ⊆
        (Finset.range (K_blk + 1)).biUnion B_set := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hd_le : (d : ℝ) ≤ δ * (N : ℝ) := not_lt.mp (Finset.mem_filter.mp hd).2
      have hlog_le : Real.log d ≤ X - Real.log (1 / δ) := by
        have h1 : Real.log (d : ℝ) ≤ Real.log (δ * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hd1) hd_le
        rw [Real.log_mul hδ_pos.ne' hN_pos.ne'] at h1
        rw [one_div, Real.log_inv]
        dsimp [X]; linarith
      set k := ⌊Real.log d / h⌋₊
      have hk_le : k ≤ K_blk := Nat.floor_mono (div_le_div_of_nonneg_right hlog_le hh_pos.le)
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdN⟩, ?_, ?_⟩
      · exact (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hd1)) hh_pos.le))
      · have := (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (Real.log d / h))
        linarith
    have hnn_term : ∀ d ∈ Finset.Icc 1 N, 0 ≤ (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) := fun d _ => by
      exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
        (mul_nonneg (norm_nonneg _) (by positivity))
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K_blk + 1)) : Set ℕ) B_set := by
      intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      have h1 := (Finset.mem_filter.mp hd1).2
      have h2 := (Finset.mem_filter.mp hd2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        nlinarith [h1.2, h2.1]
      · have : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        nlinarith [h2.2, h1.1]
    have hstep_bi : ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ¬ δ * (N : ℝ) < (d : ℝ)),
        (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) ≤
        ∑ k ∈ Finset.range (K_blk + 1), ∑ d ∈ B_set k,
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) := by
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg hcov_d fun d hd _ => ?_
      rcases Finset.mem_biUnion.mp hd with ⟨k, _, hdk⟩
      exact hnn_term d (Finset.mem_filter.mp hdk).1
    rw [Finset.sum_range_succ] at hstep_bi
    -- Boundary block `k = K_blk`: `m ≤ 1`, weight ≤ `C_psi * (1 + δ)`
    have hlast_blk : ∑ d ∈ B_set K_blk,
        (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) ≤ C_psi * (1 + δ) := by
      calc
        ∑ d ∈ B_set K_blk, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))
            ≤ ∑ d ∈ B_set K_blk, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_mem := (Finset.mem_filter.mp hd).1
          have hd1 := (Finset.mem_Icc.mp hd_mem).1
          have hps_le : ‖partSum F ((N : ℝ) / d)‖ ≤ (N : ℝ) / d := by
            unfold partSum
            calc
              ‖∑ j ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, F j‖ ≤ ∑ j ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, ‖F j‖ :=
                norm_sum_le _ _
              _ ≤ ∑ _j ∈ Finset.Icc 1 ⌊(N : ℝ) / d⌋₊, (1 : ℝ) :=
                Finset.sum_le_sum fun j hj => hFbd j (Finset.mem_Icc.mp hj).1
              _ = (⌊(N : ℝ) / d⌋₊ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
                  show ⌊(N : ℝ) / d⌋₊ + 1 - 1 = ⌊(N : ℝ) / d⌋₊ by omega]
              _ ≤ (N : ℝ) / d := Nat.floor_le (by positivity)
          have hm1 : ‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hps_le (by positivity : 0 ≤ (d : ℝ) / (N : ℝ))
            have h1 : ((N : ℝ) / d) * ((d : ℝ) / (N : ℝ)) = 1 := by
              have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
              field_simp
            linarith
          exact mul_le_of_le_one_right (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hm1
        _ ≤ C_psi * (1 + δ) := hblk_weight K_blk
    -- Interior blocks `k ∈ Finset.range K_blk`: keep `3 * δ * ∑_{d ∈ B_set k} Λ(d)/d` intact!
    have hinter_blk : ∀ k ∈ Finset.range K_blk,
        ∑ d ∈ B_set k, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) ≤
        (C_psi * (1 + δ) / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) +
          3 * δ * (∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
      intro k hk
      have hk_lt : k < K_blk := Finset.mem_range.mp hk
      have hkub : ((k : ℝ) + 1) * h ≤ X - Real.log (1 / δ) := by
        have h1 : ((k : ℝ) + 1) ≤ (K_blk : ℝ) := by exact_mod_cast hk_lt
        nlinarith [hK_blk_le]
      have hconst_bd : ∀ d ∈ B_set k,
          ‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)) ≤
            (1 / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) + 3 * δ := by
        intro d hd
        have hd_mem := (Finset.mem_filter.mp hd).1
        rw [hm_eq d hd_mem]
        exact hblk_avg k hk_lt.le d (Finset.mem_Icc.mp hd_mem).1
          (Finset.mem_filter.mp hd).2.1 (Finset.mem_filter.mp hd).2.2.le hkub
      have hint_nn : 0 ≤ (1 / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) :=
        mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
          mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      calc
        ∑ d ∈ B_set k, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))
            ≤ ∑ d ∈ B_set k, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
                ((1 / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) + 3 * δ) :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hconst_bd d hd)
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
        _ = (∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              ((1 / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w)) +
            3 * δ * (∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
          rw [← Finset.sum_mul]; ring
        _ ≤ (C_psi * (1 + δ)) *
              ((1 / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w)) +
            3 * δ * (∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by
          gcongr; exact hblk_weight k
        _ = (C_psi * (1 + δ) / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) +
              3 * δ * (∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by ring
    -- Sum of integrals over `k ∈ range K_blk` is `∫_{X - K_blk * h}^X m w ≤ ∫_0^X m w`
    have hint_sum : ∑ k ∈ Finset.range K_blk,
        ∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w ≤
        ∫ w in Set.Icc (0 : ℝ) X, m w := by
      have hmk_int : ∀ a b : ℝ, 0 ≤ a → IntegrableOn m (Set.Icc a b) := by
        intro a b ha
        have hm_meas : Measurable m := by
          have hps : Measurable (fun v : ℝ => partSum F (Real.exp v)) := by
            have hfl : Measurable (fun v : ℝ => ⌊Real.exp v⌋₊) :=
              Nat.measurable_floor.comp Real.continuous_exp.measurable
            have hnat : Measurable (fun j : ℕ => ∑ n ∈ Finset.Icc 1 j, F n) := measurable_from_nat
            exact hnat.comp hfl
          exact hps.norm.mul (by fun_prop)
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          hm_meas.aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun w _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
          unfold partSum
          have hps1 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ ≤ Real.exp w := by
            calc
              ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, ‖F n‖ :=
                norm_sum_le _ _
              _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, (1 : ℝ) :=
                Finset.sum_le_sum fun n hn => hFbd n (Finset.mem_Icc.mp hn).1
              _ = (⌊Real.exp w⌋₊ : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
                  show ⌊Real.exp w⌋₊ + 1 - 1 = ⌊Real.exp w⌋₊ by omega]
              _ ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
          calc
            ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, F n‖ * Real.exp (-w) ≤ Real.exp w * Real.exp (-w) :=
              mul_le_mul_of_nonneg_right hps1 (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlog_inv_nn : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ_pos]; linarith [min_le_left (1 / 2 : ℝ) (ε / (24 * C_psi))])
      have hrec : ∀ n : ℕ, (n : ℝ) * h ≤ X →
          ∑ k ∈ Finset.range n, ∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w =
          ∫ w in Set.Icc (X - (n : ℝ) * h) X, m w := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih (by push_cast at hn; linarith)]
          have hI : Set.Icc (X - ((n + 1 : ℕ) : ℝ) * h) X =
              Set.Icc (X - ((n : ℝ) + 1) * h) (X - (n : ℝ) * h) ∪ Set.Ioc (X - (n : ℝ) * h) X := by
            ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Nat.cast_add, Nat.cast_one]
            constructor
            · intro ⟨h1, h2⟩
              rcases le_or_gt w (X - (n : ℝ) * h) with hle | hgt
              · exact Or.inl ⟨h1, hle⟩
              · exact Or.inr ⟨hgt, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, by nlinarith⟩
              · exact ⟨by linarith, h2⟩
          have hdisj_I : Disjoint (Set.Icc (X - ((n : ℝ) + 1) * h) (X - (n : ℝ) * h))
              (Set.Ioc (X - (n : ℝ) * h) X) := by
            rw [Set.disjoint_left]; intro w h1 h2; linarith [h1.2, h2.1]
          rw [hI, setIntegral_union hdisj_I measurableSet_Ioc
            (hmk_int _ _ (by push_cast at hn; linarith))
            ((hmk_int _ _ (by push_cast at hn; linarith)).mono_set Set.Ioc_subset_Icc_self),
            ← MeasureTheory.integral_Icc_eq_integral_Ioc, add_comm]
      rw [hrec K_blk (by linarith)]
      refine setIntegral_mono_set (hmk_int 0 X le_rfl)
        (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (Eventually.of_forall fun w hw => ⟨by linarith [hw.1], hw.2⟩)
    -- Sum of `Λ(d) / d` over interior blocks `k < K_blk` is `≤ ∑_{d=1}^N Λ(d)/d ≤ C_psi * (X + 1)`!
    have hlam_sum : ∑ k ∈ Finset.range K_blk, ∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        C_psi * (X + 1) := by
      have hdisj' : Set.PairwiseDisjoint (↑(Finset.range K_blk) : Set ℕ) B_set :=
        hdisj.subset (by
          intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢; omega)
      rw [← Finset.sum_biUnion hdisj']
      calc
        ∑ d ∈ (Finset.range K_blk).biUnion B_set, ArithmeticFunction.vonMangoldt d / (d : ℝ)
            ≤ ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
          intro d hd
          rcases Finset.mem_biUnion.mp hd with ⟨k, _, hdk⟩
          exact (Finset.mem_filter.mp hdk).1
        _ ≤ C_psi * (X + 1) := sum_vonMangoldt_div_le (by omega)
    calc
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ¬ δ * (N : ℝ) < (d : ℝ)),
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))
          ≤ (∑ k ∈ Finset.range K_blk, ∑ d ∈ B_set k,
              (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
                (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))) + C_psi * (1 + δ) := by
        linarith
      _ ≤ (∑ k ∈ Finset.range K_blk,
            ((C_psi * (1 + δ) / h) * (∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) +
              3 * δ * (∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)))) + C_psi * (1 + δ) := by
        gcongr with k hk; exact hinter_blk k hk
      _ = (C_psi * (1 + δ) / h) * (∑ k ∈ Finset.range K_blk,
            ∫ w in Set.Icc (X - ((k : ℝ) + 1) * h) (X - (k : ℝ) * h), m w) +
          3 * δ * (∑ k ∈ Finset.range K_blk, ∑ d ∈ B_set k, ArithmeticFunction.vonMangoldt d / (d : ℝ)) +
          C_psi * (1 + δ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (C_psi * (1 + δ) / h) * (∫ w in Set.Icc (0 : ℝ) X, m w) +
          3 * δ * (C_psi * (X + 1)) + C_psi * (1 + δ) := by
        gcongr
      _ = (C_psi * (1 + δ) / h) * (∫ w in Set.Icc (0 : ℝ) X, m w) +
          3 * δ * C_psi * (X + 1) + C_psi * (1 + δ) := by ring
  -- Combine `small_d`, `tail_d`, and `havg`
  have hsum_split : ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
        (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ))) =
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => δ * (N : ℝ) < (d : ℝ)),
        (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))) +
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ => ¬ δ * (N : ℝ) < (d : ℝ)),
        (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
          (‖partSum F ((N : ℝ) / d)‖ * ((d : ℝ) / (N : ℝ)))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have havg_X : (1 / X) * ∫ w in Set.Icc (0 : ℝ) X, m w < ε_avg := by
    have hX1' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX_ge
    have h1 := hX₁ X hX1'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))] at h1
    exact h1
  have hdivX : ‖(∑ n ∈ Finset.Icc 1 N, F n) / (N : ℂ)‖ ≤
      (C_psi * (1 + δ) / h) * ((1 / X) * ∫ w in Set.Icc (0 : ℝ) X, m w) +
      3 * δ * C_psi +
      (1 + C_psi / δ + C_psi * (1 + δ) + 3 * δ * C_psi) / X := by
    have h1 : ‖(∑ n ∈ Finset.Icc 1 N, F n) / (N : ℂ)‖ * X ≤
        (C_psi * (1 + δ) / h) * (∫ w in Set.Icc (0 : ℝ) X, m w) +
        3 * δ * C_psi * (X + 1) + C_psi * (1 + δ) + C_psi / δ + 1 := by
      linarith [hmain_ineq, hsum_split, htail_d, hsmall_d]
    rw [← le_div_iff₀ hX_pos] at h1
    refine h1.trans_eq ?_
    field_simp; ring
  -- Bound each of the 3 terms by `ε / 4`
  have ht1 : (C_psi * (1 + δ) / h) * ((1 / X) * ∫ w in Set.Icc (0 : ℝ) X, m w) < ε / 4 := by
    have h1 := mul_lt_mul_of_pos_left havg_X (by positivity : 0 < C_psi * (1 + δ) / h)
    have h2 : (C_psi * (1 + δ) / h) * ε_avg = ε / 8 := by
      dsimp [ε_avg]; field_simp
    linarith
  have ht2 : 3 * δ * C_psi ≤ ε / 4 := by
    have hδ_le_eps : δ ≤ ε / (24 * C_psi) := min_le_right _ _
    have h1 : 3 * δ * C_psi ≤ 3 * (ε / (24 * C_psi)) * C_psi := by gcongr
    have h2 : 3 * (ε / (24 * C_psi)) * C_psi = ε / 8 := by field_simp; norm_num
    linarith
  have ht3 : (1 + C_psi / δ + C_psi * (1 + δ) + 3 * δ * C_psi) / X ≤ ε / 4 := by
    have hX_big : 8 * (1 + C_psi / δ + C_psi * (1 + δ) + 3 * δ * C_psi) / ε ≤ X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hX_ge
    rw [div_le_iff₀ hX_pos]
    have h1 : 8 * (1 + C_psi / δ + C_psi * (1 + δ) + 3 * δ * C_psi) ≤ X * ε :=
      (div_le_iff₀ hε).mp hX_big
    have hnn : 0 ≤ 1 + C_psi / δ + C_psi * (1 + δ) + 3 * δ * C_psi := by positivity
    linarith [mul_comm X ε]
  rw [dist_zero_right]
  linarith

/- Section 4: Character orthogonality extraction -/

private lemma dirichletChar_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ZMod q) : ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · rcases hu with ⟨u, rfl⟩
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have hle1 : ‖χ (u : ZMod q)‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : 1 < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hpos.ne'
      linarith
    exact hle1
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

private lemma dirichletChar_norm_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hu : IsUnit x) : ‖χ x‖ = 1 := by
  rcases hu with ⟨u, rfl⟩
  have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  rcases lt_trichotomy ‖χ (u : ZMod q)‖ 1 with hlt | heq | hgt
  · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 :=
      pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
    linarith
  · exact heq
  · have : 1 < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ := one_lt_pow₀ hgt hpos.ne'
    linarith

private lemma pretentious_of_not_aperiodic {f : ℕ → ℂ}
    (hf1 : ∀ n, 0 < n → ‖f n‖ = 1)
    (hfmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hnot : ¬ (∀ q : ℕ, 0 < q → ∀ b : ℕ, Tendsto
      (fun N : ℕ => 𝔼 i : Fin (N + 1), f (q * (i.val + 1) + b)) atTop (𝓝 0))) :
    ∃ q' : ℕ, 0 < q' ∧ ∃ χ : DirichletCharacter ℂ q', ∃ t : ℝ,
      Summable (fun p : Nat.Primes =>
        (1 - (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) := by
  push Not at hnot
  obtain ⟨q, hq, b, hnt⟩ := hnot
  set g : ℕ := Nat.gcd q b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b hq
  set q' : ℕ := q / g
  set b' : ℕ := b / g
  have hq_eq : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q b)).symm
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q b)) hg_pos
  have hcop : Nat.Coprime q' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have : NeZero q' := ⟨hq'_pos.ne'⟩
  -- Divide out `f g` from the non-vanishing average
  have hnt' : ¬ Tendsto (fun N : ℕ =>
      (∑ i : Fin (N + 1), f (q' * (i.val + 1) + b')) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    intro hlim
    apply hnt
    have hmul := hlim.const_mul (f g)
    rw [mul_zero] at hmul
    refine hmul.congr fun N => ?_
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, ← mul_div_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have harg : q * (i.val + 1) + b = g * (q' * (i.val + 1) + b') := by
      rw [hq_eq, hb_eq]; ring
    rw [harg, hfmul g (q' * (i.val + 1) + b') hg_pos (by nlinarith)]
  -- By contradiction: if every `(χ, t)` diverged, Halász would force the AP average to `0`
  by_contra hall
  push Not at hall
  have hdiv_all : ∀ χ : DirichletCharacter ℂ q', ∀ t : ℝ,
      ¬ Summable (fun p : Nat.Primes =>
        (1 - (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) :=
    fun χ t => hall q' hq'_pos χ t
  have hchar_zero : ∀ χ : DirichletCharacter ℂ q',
      Tendsto (fun M : ℕ => (∑ n ∈ Finset.Icc 1 M, f n * χ n) / (M : ℂ)) atTop (𝓝 0) := by
    intro χ
    refine halasz_theorem (F := fun n => f n * χ n) ?_ ?_ (hdiv_all χ)
    · intro a b ha hb
      rw [hfmul a b ha hb, Nat.cast_mul, map_mul]
      ring
    · intro n hn
      rw [norm_mul, hf1 n hn, one_mul]
      exact dirichletChar_norm_le_one χ (n : ZMod q')
  -- Apply character orthogonality at `a = (b' : ZMod q')`
  have ha_unit : IsUnit (b' : ZMod q') := (ZMod.isUnit_iff_coprime b' q').mpr hcop.symm
  have hphi_pos : 0 < q'.totient := Nat.totient_pos.mpr hq'_pos
  have hphi_ne : (q'.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hphi_pos.ne'
  -- Express AP sum via character sums on `Icc 1 (q' * (N + 1) + b')`
  have hap_eq : ∀ N : ℕ,
      (q'.totient : ℂ) * (∑ i : Fin (N + 1), f (q' * (i.val + 1) + b')) =
        (∑ χ : DirichletCharacter ℂ q', χ (b' : ZMod q')⁻¹ *
          ∑ n ∈ Finset.Icc 1 (q' * (N + 1) + b'), f n * χ n) -
        (q'.totient : ℂ) * ∑ n ∈ (Finset.Icc 1 b').filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')), f n := by
    intro N
    set M := q' * (N + 1) + b'
    have hchar_sum : ∑ χ : DirichletCharacter ℂ q', χ (b' : ZMod q')⁻¹ *
          ∑ n ∈ Finset.Icc 1 M, f n * χ n =
        (q'.totient : ℂ) * ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')), f n := by
      calc
        ∑ χ : DirichletCharacter ℂ q', χ (b' : ZMod q')⁻¹ * ∑ n ∈ Finset.Icc 1 M, f n * χ n
            = ∑ χ : DirichletCharacter ℂ q', ∑ n ∈ Finset.Icc 1 M, f n * (χ (b' : ZMod q')⁻¹ * χ n) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ n ∈ Finset.Icc 1 M, ∑ χ : DirichletCharacter ℂ q', f n * (χ (b' : ZMod q')⁻¹ * χ n) :=
          Finset.sum_comm
        _ = ∑ n ∈ Finset.Icc 1 M, f n * ∑ χ : DirichletCharacter ℂ q', χ (b' : ZMod q')⁻¹ * χ n := by
          refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ n ∈ Finset.Icc 1 M, f n * (if (b' : ZMod q') = (n : ZMod q') then (q'.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (ha := ha_unit) (b := (n : ZMod q'))]
        _ = (q'.totient : ℂ) * ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')), f n := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> ring
    -- Split `Icc 1 M` into `Icc 1 b'` and `Icc (b' + 1) M`
    have hsplit : (Finset.Icc 1 M).filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')) =
        ((Finset.Icc 1 b').filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q'))) ∪
        ((Finset.Icc (b' + 1) M).filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q'))) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
      have hbM : b' ≤ M := Nat.le_add_left b' _
      constructor
      · rintro ⟨⟨h1, h2⟩, heq⟩
        rcases le_or_gt n b' with hle | hgt
        · exact Or.inl ⟨⟨h1, hle⟩, heq⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, heq⟩
      · rintro (⟨⟨h1, h2⟩, heq⟩ | ⟨⟨h1, h2⟩, heq⟩)
        · exact ⟨⟨h1, h2.trans hbM⟩, heq⟩
        · exact ⟨⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le b')) h1, h2⟩, heq⟩
    have hdisj : Disjoint ((Finset.Icc 1 b').filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')))
        ((Finset.Icc (b' + 1) M).filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q'))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      omega
    -- Bijection between `Fin (N + 1)` and `(Icc (b' + 1) M).filter (b' = n [ZMod q'])`
    have hbij : ∑ i : Fin (N + 1), f (q' * (i.val + 1) + b') =
        ∑ n ∈ (Finset.Icc (b' + 1) M).filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')), f n := by
      refine Finset.sum_bij (fun (i : Fin (N + 1)) _ => q' * (i.val + 1) + b') ?_ ?_ ?_ ?_
      · intro i _
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_⟩
        · dsimp [M]; nlinarith [i.isLt]
        · push_cast; simp
      · intro i _ j _ heq
        ext; nlinarith
      · intro n hn
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hmod : (b' : ZMod q') = (n : ZMod q') := (Finset.mem_filter.mp hn).2
        have hdvd : q' ∣ (n - b') := by
          have hsub_z : ((n - b' : ℕ) : ZMod q') = 0 := by
            rw [Nat.cast_sub (by omega : b' ≤ n), ← hmod, sub_self]
          exact (ZMod.natCast_eq_zero_iff (n - b') q').mp hsub_z
        set k := (n - b') / q'
        have hnk : q' * k + b' = n := by
          have hmul_k := Nat.mul_div_cancel' hdvd
          have hb_le_n : b' ≤ n := by omega
          rw [hmul_k, Nat.sub_add_cancel hb_le_n]
        have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq'_pos
        have hk_le : k ≤ N + 1 := by
          dsimp [M] at h2; nlinarith
        refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only
        rw [show k - 1 + 1 = k by omega]; exact hnk
      · intro _ _; rfl
    rw [hchar_sum, hsplit, Finset.sum_union hdisj, ← hbij]
    ring
  -- Show `(∑ i : Fin (N + 1), f (q' * (i.val + 1) + b')) / (N + 1) → 0`
  apply hnt'
  have hlim_char : ∀ χ : DirichletCharacter ℂ q',
      Tendsto (fun N : ℕ => (χ (b' : ZMod q')⁻¹ *
        ∑ n ∈ Finset.Icc 1 (q' * (N + 1) + b'), f n * χ n) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    intro χ
    have hsub : Tendsto (fun N : ℕ => q' * (N + 1) + b') atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro K
      refine ⟨K, fun N hN => by nlinarith⟩
    have h1 := (hchar_zero χ).comp hsub
    have hratio : Tendsto (fun N : ℕ => ((q' * (N + 1) + b' : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))
        atTop (𝓝 (q' : ℂ)) := by
      have hrew : ∀ N : ℕ, ((q' * (N + 1) + b' : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ) =
          (q' : ℂ) + (b' : ℂ) / ((N + 1 : ℕ) : ℂ) := by
        intro N
        have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        push_cast at hne ⊢; field_simp
      simp_rw [hrew]
      have hinv : Tendsto (fun N : ℕ => (b' : ℂ) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        refine ⟨⌈(b' : ℝ) / ε⌉₊ + 1, fun N hN => ?_⟩
        rw [dist_zero_right, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : (b' : ℝ) / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(b' : ℝ) / ε⌉₊ ≤ N))
        have h2 : (b' : ℝ) ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp h1
        push_cast; nlinarith
      simpa using tendsto_const_nhds.add hinv
    have hprod := (h1.mul hratio).const_mul (χ (b' : ZMod q')⁻¹)
    simp only [zero_mul, mul_zero] at hprod
    refine hprod.congr fun N => ?_
    dsimp only [Function.comp_apply]
    have hMne : ((q' * (N + 1) + b' : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by nlinarith)
    have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp
  have hlim_sum : Tendsto (fun N : ℕ =>
      (∑ χ : DirichletCharacter ℂ q', χ (b' : ZMod q')⁻¹ *
        ∑ n ∈ Finset.Icc 1 (q' * (N + 1) + b'), f n * χ n) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun χ _ => hlim_char χ
    simp only [Finset.sum_const_zero] at h1
    refine h1.congr fun N => ?_
    rw [Finset.sum_div]
  have hlim_const : Tendsto (fun N : ℕ =>
      ((q'.totient : ℂ) * ∑ n ∈ (Finset.Icc 1 b').filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')), f n) /
        ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    set C : ℂ := (q'.totient : ℂ) * ∑ n ∈ (Finset.Icc 1 b').filter (fun n : ℕ => (b' : ZMod q') = (n : ZMod q')), f n
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈‖C‖ / ε⌉₊ + 1, fun N hN => ?_⟩
    rw [dist_zero_right, norm_div, Complex.norm_natCast]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 : ‖C‖ / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖C‖ / ε⌉₊ ≤ N))
    have h2 : ‖C‖ ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp h1
    push_cast; nlinarith
  have hlim_tot := (hlim_sum.sub hlim_const).div_const (q'.totient : ℂ)
  simp only [sub_zero, zero_div] at hlim_tot
  refine hlim_tot.congr fun N => ?_
  have h1 := congrArg (fun z : ℂ => z / ((N + 1 : ℕ) : ℂ) / (q'.totient : ℂ)) (hap_eq N)
  rw [sub_div] at h1
  rw [← h1]
  have hNne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  field_simp

/- Section 5: Elementary Turán–Kubilius concentration and main theorem -/

private lemma norm_exp_mul_I_sub_exp_mul_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have hfact : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((b : ℂ) * I) * (Complex.exp (((a - b : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set θ : ℝ := a - b
  have hsq : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im,
      sub_zero]
    have htrig : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hpyth := Real.sin_sq_add_cos_sq θ
    nlinarith
  have h1 : ‖Complex.exp ((θ : ℂ) * I) - 1‖ = |2 * Real.sin (θ / 2)| := by
    have := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at this
    exact this
  rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
  linarith

private lemma card_dvd_ap {Q m N : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m Q) :
    |((((Finset.Icc 1 N).filter (fun k : ℕ => m ∣ Q * k + 1)).card : ℕ) : ℝ) - (N : ℝ) / (m : ℝ)| ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hQunit : IsUnit (Q : ZMod m) := (ZMod.isUnit_iff_coprime Q m).mpr hcop.symm
  have hQinv : (Q : ZMod m)⁻¹ * (Q : ZMod m) = 1 := by
    rcases hQunit with ⟨u, hu⟩
    rw [← hu, ZMod.inv_coe_unit, Units.inv_mul]
  have hQinv' : (Q : ZMod m) * (Q : ZMod m)⁻¹ = 1 := by rw [mul_comm]; exact hQinv
  set k₀ : ℕ := ((-(Q : ZMod m)⁻¹ : ZMod m)).val
  have hk₀_lt : k₀ < m := ZMod.val_lt _
  have hk₀_eq : (k₀ : ZMod m) = -(Q : ZMod m)⁻¹ := ZMod.natCast_zmod_val _
  have hdvd_iff : ∀ k : ℕ, m ∣ Q * k + 1 ↔ k % m = k₀ := by
    intro k
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h0
      have h1 : (Q : ZMod m) * (k : ZMod m) = -1 := eq_neg_of_add_eq_zero_left h0
      have h2 : (k : ZMod m) = -(Q : ZMod m)⁻¹ := by
        calc
          (k : ZMod m) = ((Q : ZMod m)⁻¹ * (Q : ZMod m)) * (k : ZMod m) := by
            rw [hQinv, one_mul]
          _ = (Q : ZMod m)⁻¹ * ((Q : ZMod m) * (k : ZMod m)) := by ring
          _ = (Q : ZMod m)⁻¹ * (-1) := by rw [h1]
          _ = -(Q : ZMod m)⁻¹ := by ring
      rw [← hk₀_eq] at h2
      have h3 := congrArg ZMod.val h2
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk₀_lt] at h3
      exact h3
    · intro hmod
      have hcast : (k : ZMod m) = (k₀ : ZMod m) := by
        rw [← Nat.div_add_mod k m]
        push_cast
        simp [hmod]
      rw [hcast, hk₀_eq, mul_neg, hQinv', neg_add_cancel]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hk0 : k₀ = 0
  · -- Multiples of `m` in `Icc 1 N`: exact count is `N / m`
    have hcard : ((Finset.Icc 1 N).filter (fun k : ℕ => m ∣ Q * k + 1)).card = N / m := by
      have hbij : ((Finset.Icc 1 N).filter (fun k : ℕ => m ∣ Q * k + 1)).card =
          (Finset.Icc 1 (N / m)).card := by
        refine Finset.card_bij (fun k _ => k / m) ?_ ?_ ?_
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hkN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          have hmod : k % m = 0 := by rw [← hk0]; exact (hdvd_iff k).mp (Finset.mem_filter.mp hk).2
          have hd : m ∣ k := Nat.dvd_of_mod_eq_zero hmod
          have hqpos : 1 ≤ k / m := Nat.div_pos (Nat.le_of_dvd hk1 hd) hm
          exact Finset.mem_Icc.mpr ⟨hqpos, Nat.div_le_div_right hkN⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : m ∣ k₁ := Nat.dvd_of_mod_eq_zero (by rw [← hk0]; exact (hdvd_iff k₁).mp (Finset.mem_filter.mp hk₁).2)
          have h2 : m ∣ k₂ := Nat.dvd_of_mod_eq_zero (by rw [← hk0]; exact (hdvd_iff k₂).mp (Finset.mem_filter.mp hk₂).2)
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
        · intro j hj
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hjN := (Finset.mem_Icc.mp hj).2
          refine ⟨m * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_⟩,
            Nat.mul_div_cancel_left j hm⟩
          · exact (Nat.mul_le_mul_left m hjN).trans (Nat.mul_div_le N m)
          · rw [hdvd_iff, hk0, Nat.mul_mod_right]
      rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (N / m) 1
    rw [hcard, abs_le]
    have h1 : ((N / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N m
    have h2 : (N : ℝ) < (((N / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
      have := Nat.lt_div_mul_add (a := N) hm
      exact_mod_cast (by linarith : N < (N / m + 1) * m)
    constructor
    · rw [le_sub_iff_add_le, neg_add_le_iff_le_add, div_le_iff₀ hm_pos]; linarith
    · rw [sub_le_iff_le_add]
      have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr h1
      linarith
  · -- `0 < k₀ < m`: `k = m * j + k₀` in `Icc 1 N`
    by_cases hleN : k₀ ≤ N
    · have hcard : ((Finset.Icc 1 N).filter (fun k : ℕ => m ∣ Q * k + 1)).card = (N - k₀) / m + 1 := by
        have hbij : ((Finset.Icc 1 N).filter (fun k : ℕ => m ∣ Q * k + 1)).card =
            (Finset.range ((N - k₀) / m + 1)).card := by
          refine Finset.card_bij (fun k _ => k / m) ?_ ?_ ?_
          · intro k hk
            have hkN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
            have hmod : k % m = k₀ := (hdvd_iff k).mp (Finset.mem_filter.mp hk).2
            have hk_eq : m * (k / m) + k₀ = k := by rw [← hmod]; exact Nat.div_add_mod k m
            have hle : k / m ≤ (N - k₀) / m := by
              rw [Nat.le_div_iff_mul_le hm]
              have : (k / m) * m = m * (k / m) := mul_comm _ _
              omega
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 : k₁ % m = k₀ := (hdvd_iff k₁).mp (Finset.mem_filter.mp hk₁).2
            have h2 : k₂ % m = k₀ := (hdvd_iff k₂).mp (Finset.mem_filter.mp hk₂).2
            rw [← Nat.div_add_mod k₁ m, ← Nat.div_add_mod k₂ m, heq, h1, h2]
          · intro j hj
            have hj_le : j ≤ (N - k₀) / m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hmj : m * j ≤ N - k₀ := (Nat.mul_le_mul_left m hj_le).trans (Nat.mul_div_le (N - k₀) m)
            refine ⟨m * j + k₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
            · rw [hdvd_iff, Nat.mul_add_mod, Nat.mod_eq_of_lt hk₀_lt]
            · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hk₀_lt, add_zero]
        rw [hbij, Finset.card_range]
      rw [hcard, abs_le]
      have h1 : (((N - k₀) / m : ℕ) : ℝ) * (m : ℝ) ≤ (N : ℝ) - (k₀ : ℝ) := by
        rw [← Nat.cast_sub hleN]
        exact_mod_cast Nat.div_mul_le_self (N - k₀) m
      have h2 : (N : ℝ) - (k₀ : ℝ) < ((((N - k₀) / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
        have := Nat.lt_div_mul_add (a := N - k₀) hm
        have h3 : ((N - k₀ : ℕ) : ℝ) < ((((N - k₀) / m : ℕ) : ℝ) + 1) * (m : ℝ) := by
          exact_mod_cast (by linarith : N - k₀ < ((N - k₀) / m + 1) * m)
        rwa [Nat.cast_sub hleN] at h3
      have hk₀_le_m : (k₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk₀_lt.le
      have hk₀_nn : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
      push_cast
      constructor
      · rw [le_sub_iff_add_le, neg_add_le_iff_le_add, div_le_iff₀ hm_pos]; linarith
      · rw [sub_le_iff_le_add]
        have hdiv : (((N - k₀) / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr (by linarith)
        linarith
    · -- `N < k₀`: filter is empty!
      have hempty : (Finset.Icc 1 N).filter (fun k : ℕ => m ∣ Q * k + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk hdiv
        have hmod : k % m = k₀ := (hdvd_iff k).mp hdiv
        have hkN := (Finset.mem_Icc.mp hk).2
        have : k % m ≤ k := Nat.mod_le k m
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg N) hm_pos.le), div_le_one hm_pos]
      exact_mod_cast (by omega : N ≤ m)

private lemma prod_phase_eq {f : ℕ → ℂ} {q' : ℕ} [NeZero q'] {χ : DirichletCharacter ℂ q'} {t : ℝ}
    (hf1 : ∀ n, 0 < n → ‖f n‖ = 1)
    (hfmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) :
    let θ : ℕ → ℝ := fun p => Complex.arg (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I))
    ∀ n : ℕ, 0 < n → Nat.Coprime n q' →
      f n * χ n * (n : ℂ) ^ (-(t : ℂ) * I) =
        Complex.exp (((∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * θ p : ℝ) : ℂ) * I) := by
  intro θ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hcop
    by_cases hn1 : n = 1
    · subst hn1
      have hf_one : f 1 = 1 := by
        have h1 := hfmul 1 1 one_pos one_pos
        rw [one_mul] at h1
        have hne : f 1 ≠ 0 := by intro h0; have := hf1 1 one_pos; rw [h0, norm_zero] at this; norm_num at this
        exact mul_left_cancel₀ hne (by rw [mul_one]; exact h1.symm)
      simp [hf_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hnm : n = p * m := (Nat.mul_div_cancel' hpdvd).symm
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpdvd) hp.pos
      have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
      have hcop_p : Nat.Coprime p q' := hcop.coprime_dvd_left hpdvd
      have hcop_m : Nat.Coprime m q' := hcop.coprime_dvd_left (by rw [hnm]; exact dvd_mul_left m p)
      have hp_unit : IsUnit (p : ZMod q') := (ZMod.isUnit_iff_coprime p q').mpr hcop_p
      have hnorm_p : ‖f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
        rw [norm_mul, norm_mul, hf1 p hp.pos, dirichletChar_norm_eq_one χ hp_unit, one_mul,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos)]
        simp
      have hexp_p : f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I) = Complex.exp ((θ p : ℂ) * I) := by
        have harg := Complex.norm_mul_exp_arg_mul_I (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I))
        rw [hnorm_p, Complex.ofReal_one, one_mul] at harg
        exact harg.symm
      have hih := ih m hm_lt hm_pos hcop_m
      have hfac_sum : (∑ r ∈ n.primeFactors, (n.factorization r : ℝ) * θ r) =
          θ p + ∑ r ∈ m.primeFactors, (m.factorization r : ℝ) * θ r := by
        have hfac : ∀ r : ℕ, n.factorization r = (if r = p then 1 else 0) + m.factorization r := by
          intro r
          rw [hnm, Nat.factorization_mul hp.ne_zero hm_pos.ne', Finsupp.add_apply, hp.factorization,
            Finsupp.single_apply]
          by_cases hr : r = p
          · subst hr; simp
          · simp [hr, Ne.symm hr]
        have hsupp : n.primeFactors = insert p m.primeFactors := by
          rw [hnm, Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors]
          ext r; simp
        rw [hsupp]
        by_cases hpm : p ∈ m.primeFactors
        · rw [Finset.insert_eq_of_mem hpm]
          have hrew : ∀ r ∈ m.primeFactors,
              (n.factorization r : ℝ) * θ r = (if r = p then θ p else 0) + (m.factorization r : ℝ) * θ r := by
            intro r _
            rw [hfac r, Nat.cast_add]
            split_ifs with hr
            · subst hr; simp [add_mul]
            · simp
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' _ p, if_pos hpm]
        · rw [Finset.sum_insert hpm]
          have hm0 : m.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpm)
          have hp_val : n.factorization p = 1 := by rw [hfac p, if_pos rfl, hm0]
          rw [hp_val, Nat.cast_one, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrne : r ≠ p := fun h => hpm (h ▸ hr)
          rw [hfac r, if_neg hrne, zero_add]
      calc
        f n * χ n * (n : ℂ) ^ (-(t : ℂ) * I)
            = (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)) * (f m * χ m * (m : ℂ) ^ (-(t : ℂ) * I)) := by
          rw [hnm, hfmul p m hp.pos hm_pos, Nat.cast_mul, map_mul, nat_mul_cpow p m (-(t : ℂ) * I)]
          ring
        _ = Complex.exp ((θ p : ℂ) * I) *
              Complex.exp (((∑ r ∈ m.primeFactors, (m.factorization r : ℝ) * θ r : ℝ) : ℂ) * I) := by
          rw [hexp_p, hih]
        _ = Complex.exp (((∑ r ∈ n.primeFactors, (n.factorization r : ℝ) * θ r : ℝ) : ℂ) * I) := by
          rw [← Complex.exp_add, hfac_sum]; push_cast; ring_nf

private lemma tk_bound_A1 {θ : ℕ → ℝ} (hθ_bd : ∀ p : ℕ, |θ p| ≤ Real.pi)
    {Q P₀ Y N : ℕ} (hN_pos : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hvar_lt : ∑ p ∈ (Finset.Icc (P₀ + 1) Y).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q), (θ p) ^ 2 / (p : ℝ) < (ε / 12) ^ 2)
    (hY2_le : 4 * Real.pi ^ 2 * (Y : ℝ) ^ 2 ≤ ((ε / 6) ^ 2 - (ε / 12) ^ 2) * (N : ℝ)) :
    let S_small : Finset ℕ := (Finset.Icc (P₀ + 1) Y).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q)
    let m_avg : ℝ := ∑ p ∈ S_small, θ p / (p : ℝ)
    let A₁ : ℕ → ℝ := fun k => ∑ p ∈ S_small, if p ∣ Q * k + 1 then θ p else 0
    ∑ k ∈ Finset.Icc 1 N, |A₁ k - m_avg| ≤ (ε / 6) * (N : ℝ) := by
  intro S_small m_avg A₁
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hcard_S : (S_small.card : ℝ) ≤ (Y : ℝ) := by
    have hsub : S_small ⊆ Finset.Icc 1 Y := fun p hp => by
      have := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hle : S_small.card ≤ (Finset.Icc 1 Y).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : S_small.card ≤ Y)
  have hm_abs : |m_avg| ≤ Real.pi * (Y : ℝ) := by
    calc
      |m_avg| ≤ ∑ p ∈ S_small, |θ p / (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S_small, Real.pi := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_div, abs_of_pos (a := (p : ℝ)) (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos)]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_lt.le
        exact (div_le_self (abs_nonneg _) hp1).trans (hθ_bd p)
      _ = (S_small.card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y : ℝ) * Real.pi := mul_le_mul_of_nonneg_right hcard_S Real.pi_pos.le
      _ = Real.pi * (Y : ℝ) := by ring
  have hfirst : |(∑ k ∈ Finset.Icc 1 N, A₁ k) - (N : ℝ) * m_avg| ≤ Real.pi * (Y : ℝ) := by
    have hswap : ∑ k ∈ Finset.Icc 1 N, A₁ k =
        ∑ p ∈ S_small, θ p * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) := by
      dsimp only [A₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    have hNm : (N : ℝ) * m_avg = ∑ p ∈ S_small, θ p * ((N : ℝ) / (p : ℝ)) := by
      dsimp only [m_avg]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hNm, ← Finset.sum_sub_distrib]
    calc
      |∑ p ∈ S_small, (θ p * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) -
          θ p * ((N : ℝ) / (p : ℝ)))|
          ≤ ∑ p ∈ S_small, |θ p * (((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) -
              (N : ℝ) / (p : ℝ))| := by
        simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S_small, Real.pi := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pr := (Finset.mem_filter.mp hp).2.1
        have hp_ndvd := (Finset.mem_filter.mp hp).2.2
        have hcop_p : Nat.Coprime p Q := (hp_pr.coprime_iff_not_dvd).mpr hp_ndvd
        rw [abs_mul]
        exact (mul_le_mul (hθ_bd p) (card_dvd_ap hp_pr.pos hcop_p) (abs_nonneg _) Real.pi_pos.le).trans_eq (mul_one _)
      _ ≤ Real.pi * (Y : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hcard_S Real.pi_pos.le).trans_eq (mul_comm _ _)
  have hsecond : ∑ k ∈ Finset.Icc 1 N, A₁ k ^ 2 ≤
      (N : ℝ) * (m_avg ^ 2 + ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ)) + 2 * Real.pi ^ 2 * (Y : ℝ) ^ 2 := by
    have hexp : ∑ k ∈ Finset.Icc 1 N, A₁ k ^ 2 =
        ∑ p ∈ S_small, ∑ r ∈ S_small, θ p * θ r *
          ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1 ∧ r ∣ Q * k + 1)).card : ℕ) : ℝ) := by
      have h1 : ∀ k : ℕ, A₁ k ^ 2 = ∑ p ∈ S_small, ∑ r ∈ S_small,
          if p ∣ Q * k + 1 ∧ r ∣ Q * k + 1 then θ p * θ r else 0 := by
        intro k
        dsimp only [A₁]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by
          by_cases hp : p ∣ Q * k + 1 <;> by_cases hr : r ∣ Q * k + 1 <;> simp [hp, hr]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp]
    have hpair_le : ∀ p ∈ S_small, ∀ r ∈ S_small,
        θ p * θ r * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1 ∧ r ∣ Q * k + 1)).card : ℕ) : ℝ) ≤
          (if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ)) else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ)))) +
            Real.pi ^ 2 := by
      intro p hp r hr
      have hp_pr := (Finset.mem_filter.mp hp).2.1
      have hp_ndvd := (Finset.mem_filter.mp hp).2.2
      have hr_pr := (Finset.mem_filter.mp hr).2.1
      have hr_ndvd := (Finset.mem_filter.mp hr).2.2
      by_cases hpr : p = r
      · subst hpr
        rw [if_pos rfl]
        have hfilt : (Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1 ∧ p ∣ Q * k + 1) =
            (Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1) := by ext k; simp
        rw [hfilt]
        have hcnt := (abs_le.mp (card_dvd_ap (N := N) hp_pr.pos ((hp_pr.coprime_iff_not_dvd).mpr hp_ndvd))).2
        have hθsq : θ p * θ p = (θ p) ^ 2 := (sq _).symm
        have hθsq_le : (θ p) ^ 2 ≤ Real.pi ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg (θ p)) (hθ_bd p) 2
          rwa [sq_abs] at this
        rw [hθsq]
        have h1 : (θ p) ^ 2 * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) ≤
            (θ p) ^ 2 * ((N : ℝ) / (p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        have h2 : (θ p) ^ 2 * ((N : ℝ) / (p : ℝ) + 1) = (N : ℝ) * ((θ p) ^ 2 / (p : ℝ)) + (θ p) ^ 2 := by ring
        linarith
      · rw [if_neg hpr]
        have hcop_pr : Nat.Coprime p r := (Nat.coprime_primes hp_pr hr_pr).mpr hpr
        have hfilt : (Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1 ∧ r ∣ Q * k + 1) =
            (Finset.Icc 1 N).filter (fun k : ℕ => p * r ∣ Q * k + 1) := by
          ext k; simp only [Finset.mem_filter]
          exact and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => hcop_pr.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans (dvd_mul_right p r) h, dvd_trans (dvd_mul_left r p) h⟩⟩
        rw [hfilt]
        have hcop_Qpr : Nat.Coprime (p * r) Q :=
          ((hp_pr.coprime_iff_not_dvd).mpr hp_ndvd).mul_left ((hr_pr.coprime_iff_not_dvd).mpr hr_ndvd)
        have hcnt := card_dvd_ap (N := N) (Nat.mul_pos hp_pr.pos hr_pr.pos) hcop_Qpr
        have hdiff : |θ p * θ r * ((((Finset.Icc 1 N).filter (fun k : ℕ => p * r ∣ Q * k + 1)).card : ℕ) : ℝ) -
            θ p * θ r * ((N : ℝ) / ((p * r : ℕ) : ℝ))| ≤ Real.pi ^ 2 := by
          rw [← mul_sub, abs_mul, abs_mul]
          have h1 : |θ p| * |θ r| ≤ Real.pi ^ 2 := by
            calc |θ p| * |θ r| ≤ Real.pi * Real.pi := mul_le_mul (hθ_bd p) (hθ_bd r) (abs_nonneg _) Real.pi_pos.le
              _ = Real.pi ^ 2 := (sq _).symm
          exact (mul_le_mul h1 hcnt (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hmain_eq : θ p * θ r * ((N : ℝ) / ((p * r : ℕ) : ℝ)) =
            (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ))) := by push_cast; ring
        linarith [(abs_le.mp hdiff).2]
    calc
      ∑ p ∈ S_small, ∑ r ∈ S_small, θ p * θ r *
          ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1 ∧ r ∣ Q * k + 1)).card : ℕ) : ℝ)
          ≤ ∑ p ∈ S_small, ∑ r ∈ S_small,
              ((if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ))
                else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ)))) + Real.pi ^ 2) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => hpair_le p hp r hr
      _ ≤ (N : ℝ) * (m_avg ^ 2 + ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ)) + 2 * Real.pi ^ 2 * (Y : ℝ) ^ 2 := by
        have hsplit : ∑ p ∈ S_small, ∑ r ∈ S_small,
              ((if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ))
                else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ)))) + Real.pi ^ 2) =
            (∑ p ∈ S_small, ∑ r ∈ S_small,
              if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ))
              else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ)))) +
            (S_small.card : ℝ) ^ 2 * Real.pi ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hsplit]
        have hmain_le : ∑ p ∈ S_small, ∑ r ∈ S_small,
              (if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ))
                else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ)))) ≤
            (N : ℝ) * (m_avg ^ 2 + ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ)) := by
          have h1 : ∀ p ∈ S_small, ∀ r ∈ S_small,
              (if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ))
                else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ)))) ≤
              (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ))) +
                if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ)) else 0 := by
            intro p _ r _
            split_ifs with hpr
            · subst hpr
              have : 0 ≤ (N : ℝ) * ((θ p / (p : ℝ)) * (θ p / (p : ℝ))) :=
                mul_nonneg hN_rpos.le (mul_self_nonneg _)
              linarith
            · linarith
          calc
            ∑ p ∈ S_small, ∑ r ∈ S_small,
                (if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ))
                  else (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ))))
                ≤ ∑ p ∈ S_small, ∑ r ∈ S_small,
                    ((N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ))) +
                      if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ)) else 0) :=
              Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun r hr => h1 p hp r hr
            _ = (N : ℝ) * (m_avg ^ 2 + ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ)) := by
              simp_rw [Finset.sum_add_distrib]
              have hdiag : ∑ p ∈ S_small, ∑ r ∈ S_small,
                  (if p = r then (N : ℝ) * ((θ p) ^ 2 / (p : ℝ)) else 0) =
                  (N : ℝ) * ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p hp => ?_
                rw [Finset.sum_ite_eq, if_pos hp]
              have hprod : ∑ p ∈ S_small, ∑ r ∈ S_small, (N : ℝ) * ((θ p / (p : ℝ)) * (θ r / (r : ℝ))) =
                  (N : ℝ) * m_avg ^ 2 := by
                dsimp only [m_avg]
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
              rw [hdiag, hprod]; ring
        have hcard_sq : (S_small.card : ℝ) ^ 2 * Real.pi ^ 2 ≤ 2 * Real.pi ^ 2 * (Y : ℝ) ^ 2 := by
          have hsq : (S_small.card : ℝ) ^ 2 ≤ (Y : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_S 2
          have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg Real.pi)
          have h2 : 0 ≤ Real.pi ^ 2 * (Y : ℝ) ^ 2 := by positivity
          linarith
        linarith
  have hvar : ∑ k ∈ Finset.Icc 1 N, (A₁ k - m_avg) ^ 2 ≤ (ε / 6) ^ 2 * (N : ℝ) := by
    have hexp_var : ∑ k ∈ Finset.Icc 1 N, (A₁ k - m_avg) ^ 2 =
        (∑ k ∈ Finset.Icc 1 N, A₁ k ^ 2) - 2 * m_avg * (∑ k ∈ Finset.Icc 1 N, A₁ k) + (N : ℝ) * m_avg ^ 2 := by
      have h1 : ∀ k : ℕ, (A₁ k - m_avg) ^ 2 = A₁ k ^ 2 - 2 * m_avg * A₁ k + m_avg ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show N + 1 - 1 = N by omega]
    rw [hexp_var]
    have hcross : -(2 * m_avg * ((∑ k ∈ Finset.Icc 1 N, A₁ k) - (N : ℝ) * m_avg)) ≤ 2 * Real.pi ^ 2 * (Y : ℝ) ^ 2 := by
      have h1 : |2 * m_avg * ((∑ k ∈ Finset.Icc 1 N, A₁ k) - (N : ℝ) * m_avg)| ≤ 2 * Real.pi ^ 2 * (Y : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 := mul_le_mul hm_abs hfirst (abs_nonneg _) (by positivity)
        have h3 : 2 * (Real.pi * (Y : ℝ) * (Real.pi * (Y : ℝ))) = 2 * Real.pi ^ 2 * (Y : ℝ) ^ 2 := by ring
        linarith
      linarith [(abs_le.mp h1).1]
    have hvar_mul : (N : ℝ) * ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ) ≤ (N : ℝ) * (ε / 12) ^ 2 :=
      mul_le_mul_of_nonneg_left hvar_lt.le hN_rpos.le
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := fun k => |A₁ k - m_avg|)
  simp_rw [sq_abs] at hcs
  rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at hcs
  have hsq_le : (∑ k ∈ Finset.Icc 1 N, |A₁ k - m_avg|) ^ 2 ≤ ((ε / 6) * (N : ℝ)) ^ 2 := by
    calc
      (∑ k ∈ Finset.Icc 1 N, |A₁ k - m_avg|) ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, (A₁ k - m_avg) ^ 2 := hcs
      _ ≤ (N : ℝ) * ((ε / 6) ^ 2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hvar hN_rpos.le
      _ = ((ε / 6) * (N : ℝ)) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, |A₁ k - m_avg| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrhs_nn : 0 ≤ (ε / 6) * (N : ℝ) := by positivity
  nlinarith

private lemma tk_bound_A2 {θ : ℕ → ℝ} {Q Y N : ℕ} (hN_pos : 0 < N) (hY_pos : 0 < Y)
    (hQN_lt_Y8 : Q * N + 1 < Y ^ 8) {ε : ℝ} (hε : 0 < ε)
    (htail_big : ∑ p ∈ (Finset.Icc (Y + 1) (Q * N + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q),
      (θ p) ^ 2 / (p : ℝ) < (ε / 6) ^ 2 / (7 * ((Q : ℝ) + 2))) :
    ∑ k ∈ Finset.Icc 1 N, |∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), θ p| ≤
      (ε / 6) * (N : ℝ) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let A₂ : ℕ → ℝ := fun k => ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), θ p
  have hsq_k : ∀ k ∈ Finset.Icc 1 N, |A₂ k| ^ 2 ≤
      7 * ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), (θ p) ^ 2 := by
    intro k hk
    set S_k := (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p)
    have hcard7 : S_k.card ≤ 7 := by
      by_contra hgt; push Not at hgt
      have hprod_ge : Y ^ 8 ≤ ∏ p ∈ S_k, p := by
        calc
          Y ^ 8 ≤ Y ^ S_k.card := Nat.pow_le_pow_right hY_pos hgt
          _ = ∏ _p ∈ S_k, Y := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_k, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2.le
      have hprod_le : ∏ p ∈ S_k, p ≤ Q * k + 1 := by
        have hdvd1 : ∏ p ∈ S_k, p ∣ ∏ p ∈ (Q * k + 1).primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
        have hdvd2 : ∏ p ∈ (Q * k + 1).primeFactors, p ∣ Q * k + 1 :=
          Nat.prod_primeFactors_dvd (Q * k + 1)
        exact Nat.le_of_dvd (by omega) (dvd_trans hdvd1 hdvd2)
      have hkN := (Finset.mem_Icc.mp hk).2
      have : Q * k + 1 ≤ Q * N + 1 := by nlinarith
      omega
    have hcs := sq_sum_le_card_mul_sum_sq (s := S_k) (f := fun p => |θ p|)
    simp_rw [sq_abs] at hcs
    have habs : |A₂ k| ≤ ∑ p ∈ S_k, |θ p| := Finset.abs_sum_le_sum_abs _ _
    have h1 : |A₂ k| ^ 2 ≤ (∑ p ∈ S_k, |θ p|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h2 : (S_k.card : ℝ) * ∑ p ∈ S_k, (θ p) ^ 2 ≤ 7 * ∑ p ∈ S_k, (θ p) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard7) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  set S_big : Finset ℕ := (Finset.Icc (Y + 1) (Q * N + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q)
  have hsum_sq : ∑ k ∈ Finset.Icc 1 N, |A₂ k| ^ 2 ≤ (ε / 6) ^ 2 * (N : ℝ) := by
    have hswap : ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), (θ p) ^ 2 ≤
        ∑ p ∈ S_big, (θ p) ^ 2 * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) := by
      have hsub : ∀ k ∈ Finset.Icc 1 N,
          (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p) ⊆
            S_big.filter (fun p : ℕ => p ∣ Q * k + 1) := by
        intro k hk p hp
        have hp1 := (Finset.mem_filter.mp hp).1
        have hpY := (Finset.mem_filter.mp hp).2
        have hp_pr := Nat.prime_of_mem_primeFactors hp1
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp1
        have hkN := (Finset.mem_Icc.mp hk).2
        have hp_le : p ≤ Q * N + 1 := (Nat.le_of_dvd (by omega) hp_dvd).trans (by nlinarith)
        have hp_ndvdQ : ¬ p ∣ Q := fun hQ' => by
          have := Nat.dvd_sub hp_dvd (dvd_mul_of_dvd_left hQ' k)
          rw [Nat.add_sub_cancel_left] at this
          exact hp_pr.ne_one (Nat.dvd_one.mp this)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le⟩, hp_pr, hp_ndvdQ⟩, hp_dvd⟩
      calc
        ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), (θ p) ^ 2
            ≤ ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ S_big.filter (fun p : ℕ => p ∣ Q * k + 1), (θ p) ^ 2 :=
          Finset.sum_le_sum fun k hk => Finset.sum_le_sum_of_subset_of_nonneg (hsub k hk) fun _ _ _ => sq_nonneg _
        _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ S_big, if p ∣ Q * k + 1 then (θ p) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_filter _ _
        _ = ∑ p ∈ S_big, ∑ k ∈ Finset.Icc 1 N, if p ∣ Q * k + 1 then (θ p) ^ 2 else 0 := Finset.sum_comm
        _ = ∑ p ∈ S_big, (θ p) ^ 2 * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcnt_big : ∀ p ∈ S_big,
        ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) ≤
          ((Q : ℝ) + 2) * (N : ℝ) / (p : ℝ) := by
      intro p hp
      have hp_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp_pr := (Finset.mem_filter.mp hp).2.1
      have hp_ndvd := (Finset.mem_filter.mp hp).2.2
      have h1 := (abs_le.mp (card_dvd_ap (N := N) hp_pr.pos ((hp_pr.coprime_iff_not_dvd).mpr hp_ndvd))).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have h1_le : (1 : ℝ) ≤ ((Q : ℝ) + 1) * (N : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos, one_mul]
        have hle : p ≤ (Q + 1) * N := by nlinarith [hp_mem.2, hN_pos]
        exact_mod_cast hle
      have hadd : (N : ℝ) / (p : ℝ) + ((Q : ℝ) + 1) * (N : ℝ) / (p : ℝ) = ((Q : ℝ) + 2) * (N : ℝ) / (p : ℝ) := by ring
      linarith
    calc
      ∑ k ∈ Finset.Icc 1 N, |A₂ k| ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 N, 7 * ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), (θ p) ^ 2 :=
        Finset.sum_le_sum hsq_k
      _ = 7 * ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), (θ p) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 7 * ∑ p ∈ S_big, (θ p) ^ 2 * ((((Finset.Icc 1 N).filter (fun k : ℕ => p ∣ Q * k + 1)).card : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hswap (by norm_num)
      _ ≤ 7 * ∑ p ∈ S_big, (θ p) ^ 2 * (((Q : ℝ) + 2) * (N : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (hcnt_big p hp) (sq_nonneg _)) (by norm_num)
      _ = 7 * ((Q : ℝ) + 2) * (N : ℝ) * ∑ p ∈ S_big, (θ p) ^ 2 / (p : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 7 * ((Q : ℝ) + 2) * (N : ℝ) * ((ε / 6) ^ 2 / (7 * ((Q : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left htail_big.le (by positivity)
      _ = (ε / 6) ^ 2 * (N : ℝ) := by field_simp
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := fun k => |A₂ k|)
  rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at hcs
  have hsq_le : (∑ k ∈ Finset.Icc 1 N, |A₂ k|) ^ 2 ≤ ((ε / 6) * (N : ℝ)) ^ 2 := by
    calc
      (∑ k ∈ Finset.Icc 1 N, |A₂ k|) ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, |A₂ k| ^ 2 := hcs
      _ ≤ (N : ℝ) * ((ε / 6) ^ 2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hsum_sq hN_rpos.le
      _ = ((ε / 6) * (N : ℝ)) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, |A₂ k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrhs_nn : 0 ≤ (ε / 6) * (N : ℝ) := by positivity
  nlinarith

private lemma tk_bound_A3 {θ : ℕ → ℝ} (hθ_bd : ∀ p : ℕ, |θ p| ≤ Real.pi)
    {Q P₀ N : ℕ} (hP₀_ge2 : 2 ≤ P₀) (hN_pos : 0 < N)
    (hp_dvd_Q : ∀ p : ℕ, p.Prime → p ≤ P₀ → p ∣ Q)
    {ε : ℝ} (hε : 0 < ε) (hP₀_pi : Real.pi / (P₀ : ℝ) < ε / 12)
    (hN_a3 : (Real.pi * (4 / Real.log 2 + 1) * ((Q : ℝ) + 1) ^ (3 / 4 : ℝ) / (ε / 12)) ^ (4 : ℕ) ≤ (N : ℝ)) :
    ∑ k ∈ Finset.Icc 1 N,
        |∑ p ∈ (Q * k + 1).primeFactors, (((Q * k + 1).factorization p - 1 : ℕ) : ℝ) * θ p| ≤
      (ε / 6) * (N : ℝ) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set K := Q * N + 1
  set R := Nat.sqrt K
  set L := Nat.log 2 K + 1
  set S_pp : Finset ℕ := (Finset.Icc (P₀ + 1) R).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q)
  let A₃ : ℕ → ℝ := fun k => ∑ p ∈ (Q * k + 1).primeFactors, (((Q * k + 1).factorization p - 1 : ℕ) : ℝ) * θ p
  have hpt_a3 : ∀ k ∈ Finset.Icc 1 N, |A₃ k| ≤ Real.pi * ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L,
      if p ^ j ∣ Q * k + 1 then (1 : ℝ) else 0 := by
    intro k hk
    set n := Q * k + 1
    have hn_pos : 0 < n := by omega
    have hn_le_K : n ≤ K := by have := (Finset.mem_Icc.mp hk).2; dsimp [n, K]; nlinarith
    have h1 : |A₃ k| ≤ Real.pi * ∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) := by
      dsimp only [A₃]
      rw [Finset.mul_sum]
      calc
        |∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) * θ p|
            ≤ ∑ p ∈ n.primeFactors, |((n.factorization p - 1 : ℕ) : ℝ) * θ p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ n.primeFactors, Real.pi * ((n.factorization p - 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm Real.pi]
          exact mul_le_mul_of_nonneg_left (hθ_bd p) (Nat.cast_nonneg _)
    have h2 : ∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) ≤
        ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L, if p ^ j ∣ n then (1 : ℝ) else 0 := by
      have hterm : ∀ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.Icc 2 L, if p ^ j ∣ n then (1 : ℝ) else 0 := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hfac_le_L : n.factorization p ≤ L := by
          have hpow_le : 2 ^ n.factorization p ≤ K := by
            calc
              2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp_pr.two_le _
              _ ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
              _ ≤ K := hn_le_K
          have hlt : n.factorization p < L := by
            by_contra hge; push Not at hge
            have : 2 ^ L ≤ 2 ^ n.factorization p := Nat.pow_le_pow_right (by norm_num) hge
            have : K < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K
            omega
          omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilt_eq : (Finset.Icc 2 L).filter (fun j : ℕ => p ^ j ∣ n) = Finset.Icc 2 (n.factorization p) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc, hp_pr.pow_dvd_iff_le_factorization hn_pos.ne']
          omega
        rw [hfilt_eq, Nat.card_Icc]
        have hpos_fac : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd
          hp_pr hn_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
        exact_mod_cast (by omega : n.factorization p - 1 = n.factorization p + 1 - 2)
      have hsub : n.primeFactors.filter (fun p : ℕ => 2 ≤ n.factorization p) ⊆ S_pp := by
        intro p hp
        have hp1 := (Finset.mem_filter.mp hp).1
        have hge2 := (Finset.mem_filter.mp hp).2
        have hp_pr := Nat.prime_of_mem_primeFactors hp1
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp1
        have hp2_dvd : p ^ 2 ∣ n := (hp_pr.pow_dvd_iff_le_factorization hn_pos.ne').mpr hge2
        have hp_le_R : p ≤ R := by
          rw [Nat.le_sqrt]
          have : p * p ≤ n := by simpa [sq] using Nat.le_of_dvd hn_pos hp2_dvd
          omega
        have hp_ndvdQ : ¬ p ∣ Q := fun hQ' => by
          have := Nat.dvd_sub hp_dvd (dvd_mul_of_dvd_left hQ' k)
          rw [Nat.add_sub_cancel_left] at this
          exact hp_pr.ne_one (Nat.dvd_one.mp this)
        have hgtP₀ : P₀ + 1 ≤ p := by
          by_contra hle; push Not at hle
          exact hp_ndvdQ (hp_dvd_Q p hp_pr (by omega))
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgtP₀, hp_le_R⟩, hp_pr, hp_ndvdQ⟩
      calc
        ∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ)
            = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => 2 ≤ n.factorization p), ((n.factorization p - 1 : ℕ) : ℝ) :=
          (Finset.sum_filter_of_ne fun p _ hne => by
            by_contra hlt; push Not at hlt
            apply hne
            have : n.factorization p - 1 = 0 := by omega
            simp [this]).symm
        _ = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => 2 ≤ n.factorization p),
              ∑ j ∈ Finset.Icc 2 L, if p ^ j ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun p hp => hterm p (Finset.mem_filter.mp hp).1
        _ ≤ ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L, if p ^ j ∣ n then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le)
  have hswap : ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L,
        (if p ^ j ∣ Q * k + 1 then (1 : ℝ) else 0) =
      ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L,
        ((((Finset.Icc 1 N).filter (fun k : ℕ => p ^ j ∣ Q * k + 1)).card : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hinner : ∀ p ∈ S_pp,
      ∑ j ∈ Finset.Icc 2 L,
        ((((Finset.Icc 1 N).filter (fun k : ℕ => p ^ j ∣ Q * k + 1)).card : ℕ) : ℝ) ≤
      (N : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) + (L : ℝ) := by
    intro p hp
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    have hp_ndvd := (Finset.mem_filter.mp hp).2.2
    have hcop_p : Nat.Coprime p Q := (hp_pr.coprime_iff_not_dvd).mpr hp_ndvd
    have h1 : ∑ j ∈ Finset.Icc 2 L,
          ((((Finset.Icc 1 N).filter (fun k : ℕ => p ^ j ∣ Q * k + 1)).card : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc 2 L, ((N : ℝ) / ((p : ℝ) ^ j) + 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hcnt := (abs_le.mp (card_dvd_ap (N := N) (Nat.pow_pos hp_pr.pos) (hcop_p.pow_left j))).2
      push_cast at hcnt; linarith
    have hgeom : ∑ j ∈ Finset.Icc 2 L, (1 : ℝ) / (p : ℝ) ^ j ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hsub_sum : ∀ m : ℕ, ∑ j ∈ Finset.Icc 2 (m + 2), (1 : ℝ) / (p : ℝ) ^ j ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        intro m
        induction m with
        | zero =>
          simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
          rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
        | succ m ih =>
          have htel : (∑ j ∈ Finset.Icc 2 (m + 1 + 2), (1 : ℝ) / (p : ℝ) ^ j) * (1 - 1 / (p : ℝ)) =
              1 / (p : ℝ) ^ 2 - 1 / (p : ℝ) ^ (m + 4) := by
            clear ih
            induction m with
            | zero =>
              have hI : Finset.Icc 2 3 = {2, 3} := by decide
              rw [show 0 + 1 + 2 = 3 by omega, hI, Finset.sum_pair (by norm_num)]
              field_simp; ring
            | succ m ih2 =>
              have hI : Finset.Icc 2 (m + 1 + 1 + 2) = insert (m + 4) (Finset.Icc 2 (m + 1 + 2)) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), add_mul, ih2]
              have : (p : ℝ) ^ (m + 5) = (p : ℝ) ^ (m + 4) * (p : ℝ) := by rw [pow_succ]
              rw [this]; field_simp; ring
          have hle1 : (∑ j ∈ Finset.Icc 2 (m + 1 + 2), (1 : ℝ) / (p : ℝ) ^ j) * (1 - 1 / (p : ℝ)) ≤
              1 / (p : ℝ) ^ 2 := by rw [htel]; linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ (m + 4) by positivity]
          rw [le_div_iff₀ (by nlinarith : 0 < (p : ℝ) * ((p : ℝ) - 1))]
          have h2 := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (p : ℝ) ^ 2)
          have h3 : (p : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) = 1 := by field_simp
          have h4 : (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ)) = (p : ℝ) * ((p : ℝ) - 1) := by field_simp
          have h5 : (∑ j ∈ Finset.Icc 2 (m + 1 + 2), (1 : ℝ) / (p : ℝ) ^ j) * ((p : ℝ) * ((p : ℝ) - 1)) =
              (p : ℝ) ^ 2 * ((∑ j ∈ Finset.Icc 2 (m + 1 + 2), (1 : ℝ) / (p : ℝ) ^ j) * (1 - 1 / (p : ℝ))) := by
            rw [← h4]; ring
          linarith
      have hle_prod : ∑ j ∈ Finset.Icc 2 L, (1 : ℝ) / (p : ℝ) ^ j ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rcases lt_or_ge L 2 with hL2 | hL2
        · have : Finset.Icc 2 L = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this, Finset.sum_empty]
          exact div_nonneg zero_le_one (by nlinarith)
        · rw [show L = (L - 2) + 2 by omega]
          exact hsub_sum (L - 2)
      refine hle_prod.trans_eq ?_
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hcard_I : ((Finset.Icc 2 L).card : ℝ) ≤ (L : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - 2 ≤ L)
    calc
      ∑ j ∈ Finset.Icc 2 L,
          ((((Finset.Icc 1 N).filter (fun k : ℕ => p ^ j ∣ Q * k + 1)).card : ℕ) : ℝ)
          ≤ (N : ℝ) * (∑ j ∈ Finset.Icc 2 L, (1 : ℝ) / (p : ℝ) ^ j) + ((Finset.Icc 2 L).card : ℝ) := by
        refine h1.trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (N : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) + (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left hgeom hN_rpos.le
        linarith
  have htele_sum : ∑ p ∈ S_pp, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 / (P₀ : ℝ) := by
    have hsub : S_pp ⊆ Finset.Icc (P₀ + 1) R := Finset.filter_subset _ _
    have h1 : ∑ p ∈ S_pp, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
        ∑ m ∈ Finset.Icc (P₀ + 1) R, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
        have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 2 ≤ m)
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    have h2 : ∀ M : ℕ, ∑ m ∈ Finset.Icc (P₀ + 1) M, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 / (P₀ : ℝ) := by
      intro M
      rcases lt_or_ge M P₀ with hlt | hge
      · have : Finset.Icc (P₀ + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty]; positivity
      · have htel_eq : ∀ n : ℕ, P₀ ≤ n →
            ∑ m ∈ Finset.Icc (P₀ + 1) n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
              1 / (P₀ : ℝ) - 1 / (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ k ihk =>
            by_cases hk : k < P₀
            · have : k + 1 = P₀ := by omega
              rw [this, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
            · have hI : Finset.Icc (P₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (P₀ + 1) k) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), ihk (by omega)]
              push_cast; ring
        rw [htel_eq M hge]
        have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith
    exact h1.trans (h2 R)
  have hcard_Spp : (S_pp.card : ℝ) ≤ (R : ℝ) := by
    have hle : S_pp.card ≤ (Finset.Icc 1 R).card :=
      Finset.card_le_card fun p hp => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : S_pp.card ≤ R)
  have hRL_bd : Real.pi * ((R : ℝ) * (L : ℝ)) ≤ (ε / 12) * (N : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
    have hK_le : (K : ℝ) ≤ ((Q : ℝ) + 1) * (N : ℝ) := by
      dsimp [K]; push_cast; nlinarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_pos]
    have hR_le : (R : ℝ) ≤ (K : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (R : ℝ) ^ (2 : ℕ) ≤ (K : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le K
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R),
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_le : (L : ℝ) ≤ (4 / Real.log 2 + 1) * (K : ℝ) ^ (1 / 4 : ℝ) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 K) ≤ (K : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by dsimp [K]; omega)
      have hlog_nat : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log K := by
        have := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_pow] at this
      have hlog_K : Real.log K ≤ 4 * (K : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (x := (K : ℝ) ^ (1 / 4 : ℝ)) (by positivity)
        rw [Real.log_rpow hK_pos] at h1
        linarith
      have hlog_bd : (Nat.log 2 K : ℝ) ≤ (4 / Real.log 2) * (K : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (Nat.log 2 K : ℝ) * Real.log 2 ≤ 4 * (K : ℝ) ^ (1 / 4 : ℝ) := hlog_nat.trans hlog_K
        rw [mul_comm (4 / Real.log 2), mul_div_assoc', le_div_iff₀ hlog2]; linarith
      have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by dsimp [K]; exact_mod_cast (by omega : 1 ≤ Q * N + 1)) (by norm_num)
      dsimp only [L]; push_cast; linarith
    have hRL_K : (R : ℝ) * (L : ℝ) ≤ (4 / Real.log 2 + 1) * (K : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        (R : ℝ) * (L : ℝ) ≤ (K : ℝ) ^ (1 / 2 : ℝ) * ((4 / Real.log 2 + 1) * (K : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hR_le hL_le (Nat.cast_nonneg _) (by positivity)
        _ = (4 / Real.log 2 + 1) * ((K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (4 / Real.log 2 + 1) * (K : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hK_pos]; congr 2; norm_num
    have hK34 : (K : ℝ) ^ (3 / 4 : ℝ) ≤ ((Q : ℝ) + 1) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hN_rpos.le]
      exact Real.rpow_le_rpow hK_pos.le hK_le (by norm_num)
    set C_a3 : ℝ := Real.pi * (4 / Real.log 2 + 1) * ((Q : ℝ) + 1) ^ (3 / 4 : ℝ) / (ε / 12)
    have hCa3_nn : 0 ≤ C_a3 := by dsimp [C_a3]; positivity
    have hCa3_le : C_a3 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hN_a3 (by positivity : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hCa3_nn,
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hmul_N : C_a3 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) := by
      calc
        C_a3 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hCa3_le (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_rpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have hfin : Real.pi * ((4 / Real.log 2 + 1) * (((Q : ℝ) + 1) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ))) ≤
        (ε / 12) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hmul_N (by positivity : 0 ≤ ε / 12)
      have hsim : (ε / 12) * (C_a3 * (N : ℝ) ^ (3 / 4 : ℝ)) =
          Real.pi * ((4 / Real.log 2 + 1) * (((Q : ℝ) + 1) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ))) := by
        dsimp [C_a3]; field_simp
      linarith
    calc
      Real.pi * ((R : ℝ) * (L : ℝ))
          ≤ Real.pi * ((4 / Real.log 2 + 1) * (K : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hRL_K Real.pi_pos.le
      _ ≤ Real.pi * ((4 / Real.log 2 + 1) * (((Q : ℝ) + 1) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK34 (by positivity)) Real.pi_pos.le
      _ ≤ (ε / 12) * (N : ℝ) := hfin
  calc
    ∑ k ∈ Finset.Icc 1 N, |A₃ k|
        ≤ ∑ k ∈ Finset.Icc 1 N, Real.pi * ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L,
            if p ^ j ∣ Q * k + 1 then (1 : ℝ) else 0 := Finset.sum_le_sum hpt_a3
    _ = Real.pi * ∑ p ∈ S_pp, ∑ j ∈ Finset.Icc 2 L,
          ((((Finset.Icc 1 N).filter (fun k : ℕ => p ^ j ∣ Q * k + 1)).card : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, hswap]
    _ ≤ Real.pi * ∑ p ∈ S_pp, ((N : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) + (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) Real.pi_pos.le
    _ = Real.pi * ((N : ℝ) * ∑ p ∈ S_pp, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) +
          Real.pi * ((S_pp.card : ℝ) * (L : ℝ)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Real.pi * ((N : ℝ) * (1 / (P₀ : ℝ))) + Real.pi * ((R : ℝ) * (L : ℝ)) := by
      gcongr
    _ ≤ (ε / 12) * (N : ℝ) + (ε / 12) * (N : ℝ) := by
      have h1 : Real.pi * ((N : ℝ) * (1 / (P₀ : ℝ))) = (Real.pi / (P₀ : ℝ)) * (N : ℝ) := by ring
      rw [h1]
      have h2 : (Real.pi / (P₀ : ℝ)) * (N : ℝ) ≤ (ε / 12) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hP₀_pi.le hN_rpos.le
      linarith
    _ = (ε / 6) * (N : ℝ) := by ring

private lemma turan_kubilius_ap {f : ℕ → ℂ} {q' : ℕ} (hq' : 0 < q')
    {χ : DirichletCharacter ℂ q'} {t : ℝ}
    (hf1 : ∀ n, 0 < n → ‖f n‖ = 1)
    (hfmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hconv : Summable (fun p : Nat.Primes =>
      (1 - (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → d ∣ Q → ∀ᶠ N : ℕ in atTop,
      ∃ c : ℂ, ‖c‖ = 1 ∧
        (∑ k ∈ Finset.Icc 1 N, ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * I))‖) ≤ ε * (N : ℝ) := by
  have : NeZero q' := ⟨hq'.ne'⟩
  let θ : ℕ → ℝ := fun p => Complex.arg (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I))
  have hθ_bd : ∀ p : ℕ, |θ p| ≤ Real.pi := fun p => Complex.abs_arg_le_pi _
  -- Step 1: `∑_{p ∤ q'} (θ p)^2 / p < ∞`
  have hθ_sq_le : ∀ p : Nat.Primes, ¬ (p : ℕ) ∣ q' →
      (θ p) ^ 2 / (p : ℝ) ≤ (Real.pi ^ 2 / 2) * ((1 - (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re) / (p : ℝ)) := by
    intro p hndvd
    have hcop_p : Nat.Coprime (p : ℕ) q' := (p.prop.coprime_iff_not_dvd).mpr hndvd
    have hp_unit : IsUnit ((p : ℕ) : ZMod q') := (ZMod.isUnit_iff_coprime (p : ℕ) q').mpr hcop_p
    have hnorm1 : ‖f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
      rw [norm_mul, norm_mul, hf1 p p.prop.pos, dirichletChar_norm_eq_one χ hp_unit, one_mul,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos)]
      simp
    have hre : (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re = Real.cos (θ p) := by
      have harg := Complex.norm_mul_exp_arg_mul_I (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I))
      rw [hnorm1, Complex.ofReal_one, one_mul] at harg
      rw [← harg, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hcos : 1 - Real.cos (θ p) = 2 * Real.sin (|θ p| / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ p / 2)
      rw [show 2 * (θ p / 2) = θ p by ring] at h1
      have h2 := Real.sin_sq_add_cos_sq (θ p / 2)
      have h3 : Real.sin (|θ p| / 2) ^ 2 = Real.sin (θ p / 2) ^ 2 := by
        rcases le_or_gt 0 (θ p) with hge | hlt
        · rw [abs_of_nonneg hge]
        · rw [abs_of_neg hlt, neg_div, Real.sin_neg, neg_sq]
      linarith
    have hsin_ge : |θ p| / Real.pi ≤ Real.sin (|θ p| / 2) := by
      have h1 := Real.mul_le_sin (x := |θ p| / 2) (by positivity) (by linarith [hθ_bd p])
      have h2 : 2 / Real.pi * (|θ p| / 2) = |θ p| / Real.pi := by field_simp
      linarith
    have hsq_ge : (θ p) ^ 2 / Real.pi ^ 2 ≤ Real.sin (|θ p| / 2) ^ 2 := by
      have hnn : 0 ≤ |θ p| / Real.pi := by positivity
      have h1 : (|θ p| / Real.pi) ^ 2 ≤ Real.sin (|θ p| / 2) ^ 2 := by nlinarith
      rw [div_pow, sq_abs] at h1; exact h1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmain : (θ p) ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos (θ p)) := by
      rw [hcos]
      have := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ Real.pi ^ 2)
      have hsim : Real.pi ^ 2 * ((θ p) ^ 2 / Real.pi ^ 2) = (θ p) ^ 2 := by field_simp
      linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmain hp_pos.le
  have hθ_summable : Summable (fun p : Nat.Primes => if (p : ℕ) ∣ q' then (0 : ℝ) else (θ p) ^ 2 / (p : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
      (hconv.mul_left (Real.pi ^ 2 / 2))
    split_ifs with hd
    · have hre_le : (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re ≤ 1 := by
        calc
          (f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)).re ≤ ‖f p * χ p * (p : ℂ) ^ (-(t : ℂ) * I)‖ :=
            Complex.re_le_norm _
          _ ≤ 1 := by
            rw [norm_mul, norm_mul, hf1 p p.prop.pos, one_mul,
              ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos)]
            simp [dirichletChar_norm_le_one χ]
      exact mul_nonneg (by positivity) (div_nonneg (by linarith) (Nat.cast_nonneg _))
    · exact hθ_sq_le p hd
  -- Step 2: Choose `P₀ ≥ 2` so that tail `∑_{p > P₀, p ∤ q'} (θ p)^2 / p < (ε / 12)^2` and `π / P₀ < ε / 12`
  have htail_exists : ∀ η : ℝ, 0 < η → ∃ P : ℕ, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ P < p ∧ ¬ p ∣ q') → ∑ p ∈ S, (θ p) ^ 2 / (p : ℝ) < η := by
    intro η hη
    have hsum := hθ_summable.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
    obtain ⟨T, hT⟩ := hsum (η / 2) (by positivity)
    refine ⟨T.sup (fun p : Nat.Primes => (p : ℕ)) + 1, fun S hS => ?_⟩
    set S' : Finset Nat.Primes := S.attach.image fun p => ⟨p.1, (hS p.1 p.2).1⟩
    have hdisj : Disjoint T S' := by
      rw [Finset.disjoint_left]
      intro p hpT hpS'
      rcases Finset.mem_image.mp hpS' with ⟨⟨r, hr⟩, _, hrp⟩
      have hr_gt : T.sup (fun x : Nat.Primes => (x : ℕ)) + 1 < r := (hS r hr).2.1
      have hp_le : (p : ℕ) ≤ T.sup (fun x : Nat.Primes => (x : ℕ)) :=
        Finset.le_sup (f := fun x : Nat.Primes => (x : ℕ)) hpT
      have : (p : ℕ) = r := congrArg Subtype.val hrp.symm
      omega
    have hT_bd := hT T Finset.Subset.rfl
    have hTU_bd := hT (T ∪ S') Finset.subset_union_left
    rw [Real.dist_eq] at hT_bd hTU_bd
    have hS'_sum : ∑ p ∈ S', (if (p : ℕ) ∣ q' then (0 : ℝ) else (θ p) ^ 2 / (p : ℝ)) < η := by
      have h1 := Finset.sum_union hdisj (f := fun p : Nat.Primes => if (p : ℕ) ∣ q' then (0 : ℝ) else (θ p) ^ 2 / (p : ℝ))
      have h2 := abs_lt.mp hT_bd
      have h3 := abs_lt.mp hTU_bd
      linarith
    have heq : ∑ p ∈ S, (θ p) ^ 2 / (p : ℝ) =
        ∑ p ∈ S', (if (p : ℕ) ∣ q' then (0 : ℝ) else (θ p) ^ 2 / (p : ℝ)) := by
      refine Finset.sum_bij (fun p hp => ⟨p, (hS p hp).1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
      · intro p₁ _ p₂ _ heq; exact congrArg Subtype.val heq
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨r, hr⟩, _, rfl⟩
        exact ⟨r, hr, rfl⟩
      · intro p hp; simp [(hS p hp).2.2]
    rw [heq]; exact hS'_sum
  obtain ⟨P₁, hP₁⟩ := htail_exists ((ε / 12) ^ 2) (by positivity)
  set P₀ : ℕ := max 2 (max P₁ (⌈12 * Real.pi / ε⌉₊ + 1))
  have hP₀_ge2 : 2 ≤ P₀ := le_max_left _ _
  have hP₀_ge1 : P₁ ≤ P₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hP₀_pi : Real.pi / (P₀ : ℝ) < ε / 12 := by
    have h1 : 12 * Real.pi / ε < (P₀ : ℝ) := by
      calc
        12 * Real.pi / ε ≤ (⌈12 * Real.pi / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ < ((⌈12 * Real.pi / ε⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ (P₀ : ℝ) := by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _))
    have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (by omega : 0 < P₀)
    rw [div_lt_iff₀ hP₀_pos]
    have h2 : 12 * Real.pi < (P₀ : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  set d : ℕ := q' * ∏ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime, p
  have hd_pos : 0 < d := by
    refine Nat.mul_pos hq' (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  refine ⟨d, hd_pos, fun Q hQ hdQ => ?_⟩
  have hq'_dvd_Q : q' ∣ Q := dvd_trans (dvd_mul_right q' _) hdQ
  have hp_dvd_Q : ∀ p : ℕ, p.Prime → p ≤ P₀ → p ∣ Q := fun p hp hle =>
    dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩))
      (dvd_mul_left _ q')) hdQ
  -- Tail threshold `P₂` for large primes `p > Y`
  obtain ⟨P₂, hP₂⟩ := htail_exists ((ε / 6) ^ 2 / (7 * ((Q : ℝ) + 2))) (by positivity)
  -- Choose `N₀` so that for `N ≥ N₀`, `Y = ⌊N^(1/6)⌋₊` is large enough for all 3 error terms
  rw [Filter.eventually_atTop]
  set C_a1 : ℝ := 4 * Real.pi ^ 2 / ((ε / 6) ^ 2 - (ε / 12) ^ 2)
  set C_a3 : ℝ := Real.pi * (4 / Real.log 2 + 1) * ((Q : ℝ) + 1) ^ (3 / 4 : ℝ) / (ε / 12)
  set N₀ : ℕ := max (max ((max P₀ P₂ + 2) ^ 6) ((256 * (Q + 2)) ^ 3 + 16))
    (max (⌈C_a1 ^ (3 / 2 : ℝ)⌉₊ + 2) (⌈C_a3 ^ 4⌉₊ + 2))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos : 0 < N := by
    have : (max P₀ P₂ + 2) ^ 6 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have : 2 ^ 6 ≤ (max P₀ P₂ + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set Y : ℕ := ⌊(N : ℝ) ^ (1 / 6 : ℝ)⌋₊
  have hY_ge : max P₀ P₂ + 2 ≤ Y := by
    have h1 : ((max P₀ P₂ + 2 : ℕ) : ℝ) ^ (6 : ℕ) ≤ (N : ℝ) := by
      exact_mod_cast (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
    have h2 : ((max P₀ P₂ + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at h3
      exact h3
    exact Nat.le_floor h2
  have hY_pos : 0 < Y := by omega
  have hY_le_rpow : (Y : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
  have hQN_lt_Y8 : Q * N + 1 < Y ^ 8 := by
    have h1 : (N : ℝ) ^ (1 / 6 : ℝ) / 2 ≤ (Y : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 6 : ℝ))
      have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 2 ≤ Y)
      linarith
    have hpow : (N : ℝ) ^ (4 / 3 : ℝ) / 256 ≤ (Y : ℝ) ^ (8 : ℕ) := by
      have h2 := pow_le_pow_left₀ (by positivity) h1 8
      rw [div_pow, show (2 : ℝ) ^ 8 = 256 by norm_num, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 6 : ℝ)) 8,
        ← Real.rpow_mul hN_rpos.le, show (1 / 6 : ℝ) * ((8 : ℕ) : ℝ) = 4 / 3 by norm_num] at h2
      exact h2
    have hN_big : (256 * (Q + 2)) ^ 3 ≤ N := by
      have := ((le_max_right _ _).trans (le_max_left _ _)).trans hN; omega
    have hQ_le : 256 * ((Q : ℝ) + 2) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h3 : (256 * ((Q : ℝ) + 2)) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN_big
      have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    have hN43 : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
      calc
        (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hN_rpos]; congr 1; norm_num
    have hlt_R : ((Q * N + 1 : ℕ) : ℝ) < ((Y ^ 8 : ℕ) : ℝ) := by
      push_cast
      have hQN1 : (Q : ℝ) * (N : ℝ) + 1 < ((Q : ℝ) + 2) * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
        nlinarith
      have hstep : ((Q : ℝ) + 2) * (N : ℝ) ≤ (N : ℝ) ^ (4 / 3 : ℝ) / 256 := by
        nlinarith [hQ_le, hN43]
      linarith
    exact_mod_cast hlt_R
  -- Define `S_small` and `m_avg`
  set S_small : Finset ℕ := (Finset.Icc (P₀ + 1) Y).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q)
  set m_avg : ℝ := ∑ p ∈ S_small, θ p / (p : ℝ)
  refine ⟨Complex.exp ((m_avg : ℂ) * I), Complex.norm_exp_ofReal_mul_I m_avg, ?_⟩
  let A : ℕ → ℝ := fun n => ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * θ p
  let A₁ : ℕ → ℝ := fun k => ∑ p ∈ S_small, if p ∣ Q * k + 1 then θ p else 0
  let A₂ : ℕ → ℝ := fun k => ∑ p ∈ (Q * k + 1).primeFactors.filter (fun p : ℕ => Y < p), θ p
  let A₃ : ℕ → ℝ := fun k => ∑ p ∈ (Q * k + 1).primeFactors, (((Q * k + 1).factorization p - 1 : ℕ) : ℝ) * θ p
  -- Pointwise decomposition for each `k ∈ Icc 1 N`
  have hpt_decomp : ∀ k ∈ Finset.Icc 1 N,
      ‖f (Q * k + 1) - Complex.exp ((m_avg : ℂ) * I) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * I))‖ ≤
        |A₁ k - m_avg| + |A₂ k| + |A₃ k| := by
    intro k _
    set n := Q * k + 1
    have hn_pos : 0 < n := by omega
    have hcop_Q : Nat.Coprime n Q := by
      dsimp [n]
      rw [Nat.coprime_comm]
      simp [Nat.coprime_mul_left_add_right]
    have hcop_q' : Nat.Coprime n q' := hcop_Q.coprime_dvd_right hq'_dvd_Q
    have hχ1 : χ (n : ZMod q') = 1 := by
      have hz : (n : ZMod q') = 1 := by
        dsimp [n]
        rcases hq'_dvd_Q with ⟨m, rfl⟩
        push_cast; simp
      rw [hz, map_one]
    have hfn_eq : f n = ((n : ℂ) ^ ((t : ℂ) * I)) * Complex.exp ((A n : ℂ) * I) := by
      have h1 := prod_phase_eq (χ := χ) (t := t) hf1 hfmul n hn_pos hcop_q'
      rw [hχ1, mul_one] at h1
      have hinv : ((n : ℂ) ^ ((t : ℂ) * I)) * ((n : ℂ) ^ (-(t : ℂ) * I)) = 1 := by
        rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn_pos.ne')]
        simp
      calc
        f n = ((n : ℂ) ^ ((t : ℂ) * I)) * (f n * (n : ℂ) ^ (-(t : ℂ) * I)) := by
          rw [← mul_assoc, mul_comm ((n : ℂ) ^ ((t : ℂ) * I)) (f n), mul_assoc, hinv, mul_one]
        _ = ((n : ℂ) ^ ((t : ℂ) * I)) * Complex.exp ((A n : ℂ) * I) := by rw [h1]
    have hnorm_diff : ‖f n - Complex.exp ((m_avg : ℂ) * I) * ((n : ℂ) ^ ((t : ℂ) * I))‖ ≤ |A n - m_avg| := by
      rw [hfn_eq]
      have hfact : ((n : ℂ) ^ ((t : ℂ) * I)) * Complex.exp ((A n : ℂ) * I) -
          Complex.exp ((m_avg : ℂ) * I) * ((n : ℂ) ^ ((t : ℂ) * I)) =
          ((n : ℂ) ^ ((t : ℂ) * I)) * (Complex.exp ((A n : ℂ) * I) - Complex.exp ((m_avg : ℂ) * I)) := by ring
      rw [hfact, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn_pos)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
      exact norm_exp_mul_I_sub_exp_mul_I_le (A n) m_avg
    have hA_eq : A n = A₁ k + A₂ k + A₃ k := by
      have hA_split : A n = (∑ p ∈ n.primeFactors, θ p) + A₃ k := by
        dsimp only [A, A₃]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpos_fac : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) hn_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
        have hcast : (n.factorization p : ℝ) = 1 + ((n.factorization p - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n.factorization p = 1 + (n.factorization p - 1))
        rw [hcast, add_mul, one_mul]
      have hA1_eq : A₁ k = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => p ≤ Y), θ p := by
        dsimp only [A₁]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, S_small]
        constructor
        · rintro ⟨⟨⟨_, hpY⟩, hp, _⟩, hdvd⟩
          exact ⟨⟨hp, hdvd, hn_pos.ne'⟩, hpY⟩
        · rintro ⟨⟨hp, hdvd, _⟩, hpY⟩
          have hndvdQ : ¬ p ∣ Q := fun hQ' => by
            have := Nat.dvd_gcd hdvd hQ'
            rw [hcop_Q.gcd_eq_one] at this
            exact hp.ne_one (Nat.dvd_one.mp this)
          have hgtP₀ : P₀ + 1 ≤ p := by
            by_contra hle; push Not at hle
            exact hndvdQ (hp_dvd_Q p hp (by omega))
          exact ⟨⟨⟨hgtP₀, hpY⟩, hp, hndvdQ⟩, hdvd⟩
      have hpf_split : ∑ p ∈ n.primeFactors, θ p =
          (∑ p ∈ n.primeFactors.filter (fun p : ℕ => p ≤ Y), θ p) +
          (∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < p), θ p) := by
        rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ => p ≤ Y) θ]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp [not_le]
      rw [hA_split, hpf_split, ← hA1_eq]
    have hn_cast : (n : ℂ) = (Q : ℂ) * (k : ℂ) + 1 := by dsimp [n]; push_cast; rfl
    rw [← hn_cast]
    calc
      ‖f n - Complex.exp ((m_avg : ℂ) * I) * ((n : ℂ) ^ ((t : ℂ) * I))‖ ≤ |A n - m_avg| := hnorm_diff
      _ = |(A₁ k - m_avg) + A₂ k + A₃ k| := by rw [hA_eq]; ring_nf
      _ ≤ |(A₁ k - m_avg) + A₂ k| + |A₃ k| := abs_add_le _ _
      _ ≤ |A₁ k - m_avg| + |A₂ k| + |A₃ k| := by linarith [abs_add_le (A₁ k - m_avg) (A₂ k)]
  -- Bound 1, 2, 3 via extracted helpers
  have hB1 : ∑ k ∈ Finset.Icc 1 N, |A₁ k - m_avg| ≤ (ε / 6) * (N : ℝ) := by
    have hS_small_var : ∑ p ∈ S_small, (θ p) ^ 2 / (p : ℝ) < (ε / 12) ^ 2 := by
      refine hP₁ S_small fun p hp => ?_
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Icc.mp h1.1
      exact ⟨h1.2.1, by omega, fun hd => h1.2.2 (dvd_trans hd hq'_dvd_Q)⟩
    have hY2_bd : 4 * Real.pi ^ 2 * (Y : ℝ) ^ 2 ≤ ((ε / 6) ^ 2 - (ε / 12) ^ 2) * (N : ℝ) := by
      have hY2 : (Y : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Y) hY_le_rpow 2
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hN_rpos.le,
          show (1 / 6 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num] at h1
        exact h1
      have hdiff_pos : 0 < (ε / 6) ^ 2 - (ε / 12) ^ 2 := by nlinarith
      have hCa1_nn : 0 ≤ C_a1 := by dsimp [C_a1]; positivity
      have hN_ge : C_a1 ^ (3 / 2 : ℝ) ≤ (N : ℝ) := by
        have h1 : C_a1 ^ (3 / 2 : ℝ) ≤ (⌈C_a1 ^ (3 / 2 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ⌈C_a1 ^ (3 / 2 : ℝ)⌉₊ ≤ N := by
          have := ((le_max_left _ _).trans (le_max_right _ _)).trans hN; omega
        exact h1.trans (by exact_mod_cast h2)
      have hCa1_le : C_a1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hN_ge (by positivity : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul hCa1_nn, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hmul_N : C_a1 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
        calc
          C_a1 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hCa1_le (by positivity)
          _ = (N : ℝ) := by
            rw [← Real.rpow_add hN_rpos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      have h4pi : 4 * Real.pi ^ 2 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ ((ε / 6) ^ 2 - (ε / 12) ^ 2) * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hmul_N hdiff_pos.le
        have hsim : ((ε / 6) ^ 2 - (ε / 12) ^ 2) * (C_a1 * (N : ℝ) ^ (1 / 3 : ℝ)) =
            4 * Real.pi ^ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
          dsimp [C_a1]; field_simp
        linarith
      exact (mul_le_mul_of_nonneg_left hY2 (by positivity)).trans h4pi
    exact tk_bound_A1 hθ_bd hN_pos hε hS_small_var hY2_bd
  have hB2 : ∑ k ∈ Finset.Icc 1 N, |A₂ k| ≤ (ε / 6) * (N : ℝ) := by
    have htail_big : ∑ p ∈ (Finset.Icc (Y + 1) (Q * N + 1)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ Q),
        (θ p) ^ 2 / (p : ℝ) < (ε / 6) ^ 2 / (7 * ((Q : ℝ) + 2)) := by
      refine hP₂ _ fun p hp => ?_
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Icc.mp h1.1
      exact ⟨h1.2.1, by omega, fun hd => h1.2.2 (dvd_trans hd hq'_dvd_Q)⟩
    exact tk_bound_A2 hN_pos hY_pos hQN_lt_Y8 hε htail_big
  have hB3 : ∑ k ∈ Finset.Icc 1 N, |A₃ k| ≤ (ε / 6) * (N : ℝ) := by
    have hN_a3 : C_a3 ^ (4 : ℕ) ≤ (N : ℝ) := by
      have h1 : C_a3 ^ (4 : ℕ) ≤ (⌈C_a3 ^ (4 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈C_a3 ^ (4 : ℕ)⌉₊ ≤ N := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hN; omega
      exact h1.trans (by exact_mod_cast h2)
    exact tk_bound_A3 hθ_bd hP₀_ge2 hN_pos hp_dvd_Q hε hP₀_pi hN_a3
  -- Total over `Icc 1 N`
  calc
    ∑ k ∈ Finset.Icc 1 N, ‖f (Q * k + 1) - Complex.exp ((m_avg : ℂ) * I) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * I))‖
        ≤ ∑ k ∈ Finset.Icc 1 N, (|A₁ k - m_avg| + |A₂ k| + |A₃ k|) := Finset.sum_le_sum hpt_decomp
    _ = (∑ k ∈ Finset.Icc 1 N, |A₁ k - m_avg|) + (∑ k ∈ Finset.Icc 1 N, |A₂ k|) +
          (∑ k ∈ Finset.Icc 1 N, |A₃ k|) := by
      simp_rw [Finset.sum_add_distrib]
    _ ≤ (ε / 6) * (N : ℝ) + (ε / 6) * (N : ℝ) + (ε / 6) * (N : ℝ) := by linarith
    _ ≤ ε * (N : ℝ) := by linarith [mul_nonneg hε.le hN_rpos.le]

end Green23H2

theorem OMA.solution : OMA.R_Green23_green_23_R2_H1_R1.H2 := by
  intro f hf1 hfmul hnot
  obtain ⟨q', hq', χ, t, hconv⟩ := Green23H2.pretentious_of_not_aperiodic hf1 hfmul hnot
  refine ⟨fun r : ℕ => (r : ℂ) ^ ((t : ℂ) * Complex.I), ?_, ?_, ?_⟩
  · -- Unit norm `‖g r‖ = 1` for `0 < r`
    intro r hr
    dsimp only
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hr)]
    simp
  · -- Relative-scale continuity
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε / (2 * (|t| + 1)))
    refine ⟨δ, lt_min (by norm_num) (by positivity), fun r s hr hs hclose => ?_⟩
    dsimp only
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hgr : ((r : ℂ) ^ ((t : ℂ) * Complex.I)) = Complex.exp (((t * Real.log r : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hr.ne'), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hr_pos.le]
      congr 1; push_cast; ring
    have hgs : ((s : ℂ) ^ ((t : ℂ) * Complex.I)) = Complex.exp (((t * Real.log s : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hs.ne'), ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hs_pos.le]
      congr 1; push_cast; ring
    rw [hgr, hgs]
    have h1 := Green23H2.norm_exp_mul_I_sub_exp_mul_I_le (t * Real.log r) (t * Real.log s)
    rw [← mul_sub, abs_mul, ← Real.log_div hr_pos.ne' hs_pos.ne'] at h1
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε / (2 * (|t| + 1)) := min_le_right _ _
    have hlog_bd : |Real.log ((r : ℝ) / (s : ℝ))| < 2 * δ := by
      have habs := abs_lt.mp hclose
      have hsr : (s : ℝ) / 2 < (r : ℝ) := by nlinarith
      rw [abs_lt]
      constructor
      · have h2 : Real.log ((s : ℝ) / (r : ℝ)) ≤ (s : ℝ) / (r : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hs_pos hr_pos)
        rw [Real.log_div hs_pos.ne' hr_pos.ne'] at h2
        rw [Real.log_div hr_pos.ne' hs_pos.ne']
        have h3 : (s : ℝ) / (r : ℝ) - 1 < 2 * δ := by
          have hsub : (s : ℝ) / (r : ℝ) - 1 = ((s : ℝ) - (r : ℝ)) / (r : ℝ) := by field_simp
          rw [hsub, div_lt_iff₀ hr_pos]
          nlinarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / (2 * (|t| + 1)))]
        linarith
      · have h2 : Real.log ((r : ℝ) / (s : ℝ)) ≤ (r : ℝ) / (s : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hr_pos hs_pos)
        have h3 : (r : ℝ) / (s : ℝ) - 1 < δ := by
          have hsub : (r : ℝ) / (s : ℝ) - 1 = ((r : ℝ) - (s : ℝ)) / (s : ℝ) := by field_simp
          rw [hsub, div_lt_iff₀ hs_pos]; linarith
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
        linarith
    have h2 : |t| * |Real.log ((r : ℝ) / (s : ℝ))| < 2 * (|t| + 1) * δ := by
      nlinarith [abs_nonneg t, abs_nonneg (Real.log ((r : ℝ) / (s : ℝ)))]
    have h3 : 2 * (|t| + 1) * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hδ_eps (by positivity : 0 ≤ 2 * (|t| + 1))
      have hsim : 2 * (|t| + 1) * (ε / (2 * (|t| + 1))) = ε := by field_simp
      linarith
    linarith
  · -- Concentration along `r * Q * k + 1` vs `g r * (Q * k + 1)`
    intro r hr ε hε
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    obtain ⟨d, hd, htk⟩ := Green23H2.turan_kubilius_ap hq' hf1 hfmul hconv
      (ε := ε / (4 * (r : ℝ))) (by positivity)
    refine ⟨d, hd, fun Q hQ hdQ => ?_⟩
    have htkQ := htk Q hQ hdQ
    rw [Filter.eventually_atTop] at htkQ ⊢
    obtain ⟨N₁, hN₁⟩ := htkQ
    set M₀ : ℕ := max (N₁ + 1) (⌈(8 * (|t| + 1) / ε) ^ 2⌉₊ + 4)
    refine ⟨M₀, fun M hM => ?_⟩
    have hM_pos : 0 < M := by have := (le_max_right (N₁ + 1) _).trans hM; omega
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hrM_ge : N₁ ≤ r * M := by
      have : N₁ + 1 ≤ M := (le_max_left _ _).trans hM
      nlinarith
    obtain ⟨c, hc1, hsum_rM⟩ := hN₁ (r * M) hrM_ge
    -- Part A: bound `k ∈ Icc 1 M` by `Icc 1 (r * M)`
    have hA : ∑ k ∈ Finset.Icc 1 M, ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ ≤
        (ε / 4) * (M : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc 1 M, ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖
            ≤ ∑ k ∈ Finset.Icc 1 (r * M), ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by nlinarith))
            fun _ _ _ => norm_nonneg _
        _ ≤ (ε / (4 * (r : ℝ))) * ((r * M : ℕ) : ℝ) := hsum_rM
        _ = (ε / 4) * (M : ℝ) := by push_cast; field_simp
    -- Part B: bound `r * k` for `k ∈ Icc 1 M` by `Icc 1 (r * M)`
    have hB : ∑ k ∈ Finset.Icc 1 M, ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ ≤
        (ε / 4) * (M : ℝ) := by
      have hmap : ∑ k ∈ Finset.Icc 1 M, ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ ≤
          ∑ j ∈ Finset.Icc 1 (r * M), ‖f (Q * j + 1) - c * ((Q * j + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ := by
        have himg : ∑ k ∈ Finset.Icc 1 M, ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ =
            ∑ j ∈ (Finset.Icc 1 M).image (fun k => r * k),
              ‖f (Q * j + 1) - c * ((Q * j + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hr h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : Q * (r * k) = r * Q * k := by ring
          have h2 : (Q : ℂ) * ((r * k : ℕ) : ℂ) + 1 = (r : ℂ) * (Q : ℂ) * (k : ℂ) + 1 := by push_cast; ring
          rw [h1, h2]
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hkM := (Finset.mem_Icc.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by nlinarith, Nat.mul_le_mul_left r hkM⟩
      calc
        ∑ k ∈ Finset.Icc 1 M, ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖
            ≤ (ε / (4 * (r : ℝ))) * ((r * M : ℕ) : ℝ) := hmap.trans hsum_rM
        _ = (ε / 4) * (M : ℝ) := by push_cast; field_simp
    -- Part C: archimedean phase `‖(r*Q*k + 1)^{it} - r^{it} * (Q*k + 1)^{it}‖ ≤ |t| / k`
    have hC : ∑ k ∈ Finset.Icc 1 M,
        ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
          ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ ≤
        (ε / 4) * (M : ℝ) := by
      have hpt : ∀ k ∈ Finset.Icc 1 M,
          ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
            ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ ≤
          |t| / (k : ℝ) := by
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hmul_cpow : ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) =
            (((r * (Q * k + 1) : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) := by
          rw [Green23H2.nat_mul_cpow r (Q * k + 1)]
          push_cast; rfl
        rw [hmul_cpow]
        set a : ℕ := r * Q * k + 1
        set b : ℕ := r * (Q * k + 1)
        have ha_pos : (0 : ℝ) < (a : ℝ) := by dsimp [a]; positivity
        have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp [b]; positivity
        have ha_eq : ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) =
            Complex.exp (((t * Real.log a : ℝ) : ℂ) * Complex.I) := by
          have hcast : (r * Q * k + 1 : ℂ) = (a : ℂ) := by dsimp [a]; push_cast; rfl
          rw [hcast, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by dsimp [a]; omega)),
            ← Complex.ofReal_natCast, ← Complex.ofReal_log ha_pos.le]
          congr 1; push_cast; ring
        have hb_eq : ((b : ℂ) ^ ((t : ℂ) * Complex.I)) =
            Complex.exp (((t * Real.log b : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos hr (Nat.succ_pos _)).ne'),
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hb_pos.le]
          congr 1; push_cast; ring
        rw [ha_eq, hb_eq]
        have h1 := Green23H2.norm_exp_mul_I_sub_exp_mul_I_le (t * Real.log a) (t * Real.log b)
        rw [← mul_sub, abs_mul] at h1
        have hab : (a : ℝ) ≤ (b : ℝ) := by
          dsimp [a, b]; exact_mod_cast (by nlinarith : r * Q * k + 1 ≤ r * (Q * k + 1))
        have hlog_le : |Real.log a - Real.log b| ≤ 1 / (k : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha_pos hab)),
            ← Real.log_div hb_pos.ne' ha_pos.ne']
          have h2 : Real.log ((b : ℝ) / (a : ℝ)) ≤ (b : ℝ) / (a : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
          have h3 : (b : ℝ) / (a : ℝ) - 1 ≤ 1 / (k : ℝ) := by
            have hsub : (b : ℝ) / (a : ℝ) - 1 = ((b : ℝ) - (a : ℝ)) / (a : ℝ) := by field_simp
            rw [hsub, div_le_div_iff₀ ha_pos hk_pos]
            have hdiff_eq : ((b : ℝ) - (a : ℝ)) * (k : ℝ) = ((r : ℝ) - 1) * (k : ℝ) := by
              dsimp [a, b]; push_cast; ring
            rw [hdiff_eq]
            dsimp [a]; push_cast
            have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have hrk : (r : ℝ) * (k : ℝ) ≤ (r : ℝ) * (Q : ℝ) * (k : ℝ) := by
              have hnn : 0 ≤ (r : ℝ) * (k : ℝ) := mul_nonneg hr_pos.le hk_pos.le
              nlinarith
            nlinarith
          linarith
        calc
          ‖Complex.exp (((t * Real.log a : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((t * Real.log b : ℝ) : ℂ) * Complex.I)‖
              ≤ |t| * |Real.log a - Real.log b| := h1
          _ ≤ |t| * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg t)
          _ = |t| / (k : ℝ) := by ring
      have hharm : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : ∀ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) ^ (1 / 2 : ℝ) := by
          intro k hk
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by calc (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
                  _ = (k : ℝ) := Real.rpow_one _)
        have h2 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp)]
            have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
                2 * ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) - 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
              set a := ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
              set b := (m : ℝ) ^ (1 / 2 : ℝ)
              have ha_pos : 0 < a := by dsimp [a]; positivity
              have hb_nn : 0 ≤ b := by dsimp [b]; positivity
              have hdiff : a ^ 2 - b ^ 2 = 1 := by
                dsimp [a, b]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
                  show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
                push_cast; ring
              have hle : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg m) (by push_cast; linarith) (by norm_num)
              rw [div_le_iff₀ ha_pos]
              nlinarith
            linarith
        exact (Finset.sum_le_sum h1).trans (h2 M)
      have hM_sqrt : 2 * |t| * (M : ℝ) ^ (1 / 2 : ℝ) ≤ (ε / 4) * (M : ℝ) := by
        have h1 : (8 * (|t| + 1) / ε) ^ (2 : ℕ) ≤ (M : ℝ) := by
          have hceil : (8 * (|t| + 1) / ε) ^ (2 : ℕ) ≤ (⌈(8 * (|t| + 1) / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
          have hle : ⌈(8 * (|t| + 1) / ε) ^ 2⌉₊ ≤ M := by
            have := (le_max_right (N₁ + 1) _).trans hM; omega
          exact hceil.trans (by exact_mod_cast hle)
        have h2 : 8 * (|t| + 1) / ε ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
          have h3 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h3
          exact h3
        have h3 : 8 * (|t| + 1) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * ε := (div_le_iff₀ hε).mp h2
        have hsq : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
          rw [← Real.rpow_add hM_rpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos hM_rpos (1 / 2 : ℝ), abs_nonneg t]
      calc
        ∑ k ∈ Finset.Icc 1 M,
            ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
              ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖
            ≤ ∑ k ∈ Finset.Icc 1 M, |t| / (k : ℝ) := Finset.sum_le_sum hpt
        _ = |t| * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ |t| * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hharm (abs_nonneg t)
        _ ≤ (ε / 4) * (M : ℝ) := by linarith
    -- Combine Parts A, B, C by triangle inequality
    have htri : ∀ k ∈ Finset.Icc 1 M,
        ‖f (r * Q * k + 1) - ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * f (Q * k + 1)‖ ≤
          ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
          ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
            ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
          ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ := by
      intro k _
      have hgr1 : ‖((r : ℂ) ^ ((t : ℂ) * Complex.I))‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]; simp
      have hrew : f (r * Q * k + 1) - ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * f (Q * k + 1) =
          (f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))) +
          c * (((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
            ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))) -
          ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * (f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))) := by ring
      rw [hrew]
      calc
        ‖(f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))) +
            c * (((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
              ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))) -
            ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * (f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)))‖
            ≤ ‖(f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))) +
                c * (((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
                  ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)))‖ +
              ‖((r : ℂ) ^ ((t : ℂ) * Complex.I)) * (f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)))‖ :=
          norm_sub_le _ _
        _ ≤ ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
            ‖c * (((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
              ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)))‖ +
            ‖((r : ℂ) ^ ((t : ℂ) * Complex.I)) * (f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)))‖ := by
          linarith [norm_add_le
            (f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)))
            (c * (((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
              ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))))]
        _ = ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
            ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
              ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
            ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ := by
          rw [norm_mul, norm_mul, hc1, hgr1, one_mul, one_mul]
    calc
      ∑ k ∈ Finset.Icc 1 M, ‖f (r * Q * k + 1) - ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * f (Q * k + 1)‖
          ≤ ∑ k ∈ Finset.Icc 1 M,
              (‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
               ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
                 ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖ +
               ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖) :=
        Finset.sum_le_sum htri
      _ = (∑ k ∈ Finset.Icc 1 M, ‖f (r * Q * k + 1) - c * ((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖) +
          (∑ k ∈ Finset.Icc 1 M,
            ‖((r * Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I)) -
              ((r : ℂ) ^ ((t : ℂ) * Complex.I)) * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖) +
          (∑ k ∈ Finset.Icc 1 M, ‖f (Q * k + 1) - c * ((Q * k + 1 : ℂ) ^ ((t : ℂ) * Complex.I))‖) := by
        simp_rw [Finset.sum_add_distrib]
      _ ≤ (ε / 4) * (M : ℝ) + (ε / 4) * (M : ℝ) + (ε / 4) * (M : ℝ) := by linarith
      _ ≤ ε * (M : ℝ) := by linarith [mul_nonneg hε.le hM_rpos.le]
