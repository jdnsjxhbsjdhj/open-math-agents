import FormalConjectures.ErdosProblems.«967»

open Erdos967 Complex Finset

theorem OMA.solution : type_of% @Erdos967.erdos_967.variants.yip := fun t ht => by
  classical
  let sm := summand t; let J := starRingEnd ℂ
  have hsum_eq {n : ℕ} (hn : 1 ≤ n) : sm n = ((1 / (n : ℝ) : ℝ) : ℂ) * exp (((-(t * Real.log n)) : ℝ) * I) := by
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [sm]; unfold summand
    rw [cpow_def_of_ne_zero hn0, ← ofReal_natCast, ← ofReal_log hp.le,
      show (Real.log n : ℂ) * (1 + t * I) = (Real.log n : ℂ) + (t * Real.log n : ℝ) * I by push_cast; ring,
      exp_add, ← ofReal_exp, Real.exp_log hp,
      show exp (((-(t * Real.log n)) : ℝ) * I) = (exp ((t * Real.log n : ℝ) * I))⁻¹ by rw [← exp_neg]; push_cast; ring_nf]
    push_cast; field_simp
  have hnorm {n : ℕ} (hn : 1 ≤ n) : ‖sm n‖ = 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [hsum_eq hn, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have hre (u : ℂ) {n : ℕ} (hn : 1 ≤ n) : (u * J (sm n)).re = ‖u‖ * (1 / (n : ℝ)) * Real.cos (t * Real.log n + u.arg) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I u]
    rw [hsum_eq hn, exp_mul_I, exp_mul_I]
    simp only [J, map_mul, map_add, conj_ofReal, ← ofReal_cos, ← ofReal_sin, conj_I, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
    rw [Real.cos_add, Real.cos_neg, Real.sin_neg]; ring
  let good n r : Prop := 2 ≤ n ∧ ‖sm n‖ ≤ ‖r‖ / 2 ∧ ‖sm n‖ * ‖r‖ / 2 ≤ (r * J (sm n)).re
  let res : ℕ → ℂ := Nat.rec (-1) fun n r => if good n r then r - sm n else r
  let gg n : ℂ := if good n (res n) then sm n else 0
  let ff n : ℝ := if good n (res n) then ‖sm n‖ else 0
  have hstep {n r} (h : good n r) : ‖r - sm n‖ ≤ ‖r‖ - ‖sm n‖ / 4 ∧ ‖r‖ / 2 ≤ ‖r - sm n‖ := by
    obtain ⟨-, h1, h2⟩ := h
    have hsq : ‖r - sm n‖ ^ 2 = ‖r‖ ^ 2 + ‖sm n‖ ^ 2 - 2 * (r * J (sm n)).re := by rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_sub]
    have := norm_nonneg (sm n); have := norm_nonneg r; have := norm_nonneg (r - sm n)
    exact ⟨by by_contra! hc; nlinarith, by linarith [norm_sub_norm_le r (sm n)]⟩
  have hpos : ∀ n, 0 < ‖res n‖ := fun n => by
    induction n with
    | zero => simp [res]
    | succ n ih =>
      dsimp only [res]; split_ifs with h
      · linarith [(hstep h).2]
      · exact ih
  have hdec n : ‖res (n + 1)‖ ≤ ‖res n‖ - ff n / 4 := by dsimp only [res, ff]; split_ifs with h; exact (hstep h).1; simp
  have hff_sum N : ∑ i ∈ range N, ff i ≤ 4 := by
    have aux : ∀ N, ∑ i ∈ range N, ff i ≤ 4 * (‖res 0‖ - ‖res N‖) := fun N => by
      induction N with | zero => simp | succ N ih => rw [sum_range_succ]; linarith [hdec N]
    have h0 : ‖res 0‖ = 1 := by simp [res]
    linarith [aux N, hpos N]
  have hres_eq N : res N = -1 - ∑ i ∈ range N, gg i := by
    induction N with
    | zero => simp [res]
    | succ N ih =>
      have : res (N + 1) = res N - gg N := by dsimp only [res, gg]; split_ifs <;> simp
      rw [this, ih, sum_range_succ]; ring
  have hff : Summable ff := summable_of_sum_range_le (fun n => by dsimp [ff]; split_ifs <;> simp) hff_sum
  have hgg : Summable gg := Summable.of_norm_bounded hff fun n => by dsimp [gg, ff]; split_ifs <;> simp
  have hlim : Filter.Tendsto res Filter.atTop (nhds (-1 - ∑' n, gg n)) :=
    (hgg.hasSum.tendsto_sum_nat.const_sub (-1 : ℂ)).congr' (Filter.Eventually.of_forall fun n => (hres_eq n).symm)
  have hzero : -1 - ∑' n, gg n = 0 := by
    by_contra hr; set r := -1 - ∑' n, gg n; set L := ‖r‖; have hL : 0 < L := norm_pos_iff.2 hr
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hlim (L / 10) (by positivity)
    obtain ⟨N2, hN2⟩ := exists_nat_ge (5 / (2 * L))
    set τ := |t|; set φ := if 0 < t then r.arg else -r.arg; have hτ : 0 < τ := abs_pos.2 ht
    have hcos (n : ℕ) : Real.cos (τ * Real.log n + φ) = Real.cos (t * Real.log n + r.arg) := by
      by_cases h : 0 < t
      · simp only [τ, φ, h, if_true, abs_of_pos h]
      · simp only [τ, φ, h, if_false, abs_of_neg (lt_of_le_of_ne (not_lt.1 h) ht)]; rw [← Real.cos_neg]; ring_nf
    set lam := Real.exp (1 / τ); have hlam1 : 1 < lam := Real.one_lt_exp_iff.2 (by positivity)
    set δ := (lam - 1) / (2 * lam); have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hff δ hδ
    let N := N1 + N2 + 2 + s.sup id + 1; set M0 : ℝ := max (N : ℝ) (2 / (lam - 1)) + 1
    have hM0pos : 0 < M0 := by linarith [le_max_left (N : ℝ) (2 / (lam - 1)), Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨m, hm⟩ := exists_nat_ge ((τ * Real.log M0 + 1 / 2 + φ) / (2 * Real.pi))
    have hpi := Real.pi_pos
    have hm' : τ * Real.log M0 + 1 / 2 + φ ≤ m * (2 * Real.pi) := by rw [div_le_iff₀ (by positivity)] at hm; linarith
    set X := Real.exp ((m * (2 * Real.pi) - 1 / 2 - φ) / τ); have hXpos : 0 < X := Real.exp_pos _
    have hXM : M0 ≤ X := by rw [← Real.exp_log hM0pos]; exact Real.exp_le_exp.2 ((le_div_iff₀ hτ).2 (by linarith))
    have hXN : (N : ℝ) + 1 ≤ X := by linarith [le_max_left (N : ℝ) (2 / (lam - 1))]
    have hX2 : 2 ≤ (lam - 1) * X := by
      have : 2 / (lam - 1) ≤ X := by linarith [le_max_right (N : ℝ) (2 / (lam - 1))]
      rw [div_le_iff₀ (by linarith)] at this; linarith
    let F := Icc ⌈X⌉₊ ⌊lam * X⌋₊
    have hF1 n (hn : n ∈ F) : N ≤ n ∧ 1 ≤ n ∧ 3 / 4 ≤ Real.cos (τ * Real.log n + φ) := by
      rw [mem_Icc] at hn; have h1 : X ≤ n := Nat.ceil_le.1 hn.1; have h2 : (n : ℝ) ≤ lam * X := (Nat.le_floor_iff (by positivity)).1 hn.2
      have hnp : (0 : ℝ) < n := hXpos.trans_le h1
      refine ⟨by exact_mod_cast (by linarith : (N : ℝ) < n).le, by exact_mod_cast hnp, ?_⟩
      have hl1 : Real.log X ≤ Real.log n := Real.log_le_log hXpos h1
      have hl2 : Real.log n ≤ Real.log X + 1 / τ := by have := Real.log_le_log hnp h2; rwa [Real.log_mul (by positivity) hXpos.ne', Real.log_exp, add_comm] at this
      rw [show Real.log X = (m * (2 * Real.pi) - 1 / 2 - φ) / τ from Real.log_exp _] at hl1 hl2
      have k1 := mul_le_mul_of_nonneg_left hl1 hτ.le; have k2 := mul_le_mul_of_nonneg_left hl2 hτ.le
      rw [mul_div_cancel₀ _ hτ.ne'] at k1; rw [mul_add, mul_div_cancel₀ _ hτ.ne', mul_one_div_cancel hτ.ne'] at k2
      rw [← Real.cos_sub_nat_mul_two_pi _ m]; set y := τ * Real.log n + φ - m * (2 * Real.pi)
      have := Real.one_sub_sq_div_two_le_cos (x := y); nlinarith
    have hF2 : δ ≤ ∑ n ∈ F, 1 / (n : ℝ) := by
      have hsum := card_nsmul_le_sum F (fun n => 1 / (n : ℝ)) (1 / (lam * X)) fun n hn => by
        rw [mem_Icc] at hn; exact one_div_le_one_div_of_le (hXpos.trans_le (Nat.ceil_le.1 hn.1)) ((Nat.le_floor_iff (by positivity)).1 hn.2)
      rw [nsmul_eq_mul, Nat.card_Icc] at hsum
      have hc1 := Nat.ceil_lt_add_one hXpos.le; have hc2 := Nat.sub_one_lt_floor (lam * X)
      have hle : ⌈X⌉₊ ≤ ⌊lam * X⌋₊ + 1 := by exact_mod_cast (by nlinarith : (⌈X⌉₊ : ℝ) ≤ (⌊lam * X⌋₊ : ℝ) + 1)
      have hcard : (lam - 1) * X - 1 ≤ ((⌊lam * X⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) := by rw [Nat.cast_sub hle]; push_cast; nlinarith
      have hlamX : 0 < lam * X := by positivity
      exact ((show δ = ((lam - 1) * X / 2) * (1 / (lam * X)) by dsimp [δ]; field_simp).trans_le (mul_le_mul_of_nonneg_right (by linarith) (by positivity))).trans hsum
    have hdisj : Disjoint F s := disjoint_left.2 fun n hnF hns => by have : n ≤ s.sup id := le_sup (f := id) hns; have := (hF1 n hnF).1; omega
    have hgoodF n (hn : n ∈ F) : ff n = 1 / (n : ℝ) := by
      obtain ⟨hnN, hn1, hc⟩ := hF1 n hn; have hd := hN1 n (by omega); rw [dist_eq_norm] at hd
      have hw := hnorm hn1; have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      set q := 1 / (n : ℝ); have hqp : 0 < q := by positivity
      have hinv : q ≤ 2 * L / 5 := by
        rw [div_le_iff₀ hnp]; have : 5 / (2 * L) ≤ n := hN2.trans (by exact_mod_cast (show N2 ≤ n by omega)); rw [div_le_iff₀ (by positivity)] at this; linarith
      have hres1 : ‖res n‖ ≤ L + L / 10 := by linarith [norm_sub_norm_le (res n) r]
      have hres2 : L - L / 10 ≤ ‖res n‖ := by
        have : L - ‖res n‖ ≤ ‖res n - r‖ := by rw [norm_sub_rev (res n) r]; exact norm_sub_norm_le r (res n)
        linarith
      have hre' := hre r hn1; rw [← hcos n] at hre'
      have hcross : |((res n - r) * J (sm n)).re| ≤ ‖res n - r‖ * q := (abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj, hw])
      have hsp : (res n * J (sm n)).re = (r * J (sm n)).re + ((res n - r) * J (sm n)).re := by rw [← add_re]; ring_nf
      have hg : good n (res n) := ⟨by omega, by rw [hw]; linarith, by
        rw [hw, hsp, hre']
        nlinarith [mul_le_mul_of_nonneg_left hres1 hqp.le, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ L * q), mul_le_mul_of_nonneg_right hd.le hqp.le, (abs_le.1 hcross).1]⟩
      simp only [ff, hg, if_true, hw]
    have h1 := hs F hdisj; rw [sum_congr rfl hgoodF, Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)] at h1; linarith
  rw [hzero] at hlim; let p n := good n (res n)
  have hinf : {n | p n}.Infinite := by
    by_contra hfin; rw [Set.not_infinite] at hfin; obtain ⟨B, hB⟩ := hfin.bddAbove
    have hc : ∀ k, res (B + 1 + k) = res (B + 1) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hng : ¬ p (B + 1 + k) := fun hpk => by have := hB hpk; omega
        rw [← add_assoc, show res (B + 1 + k + 1) = res (B + 1 + k) - gg (B + 1 + k) by dsimp only [res, gg]; split_ifs <;> simp, ih]
        dsimp only [gg]; rw [if_neg hng, sub_zero]
    have hlim2 : Filter.Tendsto res Filter.atTop (nhds (res (B + 1))) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨B + 1, fun n hn => let ⟨k, e⟩ := Nat.exists_eq_add_of_le hn; e ▸ (hc k).symm⟩)
    have := tendsto_nhds_unique hlim2 hlim; have := hpos (B + 1); simp_all
  let a := Nat.nth p; have hmem k : p (a k) := Nat.nth_mem_of_infinite hinf k; have hmono : StrictMono a := Nat.nth_strictMono hinf
  refine ⟨a, hmono, by have := (hmem 0).1; omega, ?_, ?_⟩
  · rw [show (fun k => 1 / (a k : ℝ)) = ff ∘ a from funext fun k => by dsimp only [Function.comp, ff]; rw [if_pos (hmem k), hnorm (by have := (hmem k).1; omega)]]
    exact hff.comp_injective hmono.injective
  · have h1 : (∑' k, summand t (a k)) = ∑' k, gg (a k) := tsum_congr fun k => by dsimp only [gg]; rw [if_pos (hmem k)]
    have h2 : (∑' k, gg (a k)) = ∑' n, gg n := hmono.injective.tsum_eq fun x hx => by
      rw [show Set.range a = {n | p n} from Nat.range_nth_of_infinite hinf]
      by_contra hng; exact hx (by dsimp only [gg]; rw [if_neg (show ¬good x (res x) from hng)])
    rw [h1, h2]; linear_combination -hzero
