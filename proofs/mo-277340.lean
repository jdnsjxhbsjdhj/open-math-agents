import OMAStatements.S_mo_277340
import Mathlib

open OMA.S_mo_277340

theorem OMA.solution : type_of% @OMA.S_mo_277340.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Curvature determinant sign = (-1)^{negEigCount}
    intro n lam hnz
    have habs_pos : 0 < ∏ i : Fin n, |lam i| :=
      Finset.prod_pos fun i _ => abs_pos.mpr (hnz i)
    have hfac : (∏ i : Fin n, lam i) = (-1 : ℝ) ^ negEigCount n lam * ∏ i : Fin n, |lam i| := by
      unfold negEigCount
      have hsign : ∀ i : Fin n, lam i = (if lam i < 0 then (-1 : ℝ) else 1) * |lam i| := fun i => by
        by_cases h : lam i < 0
        · rw [if_pos h, abs_of_neg h]; ring
        · rw [if_neg h, abs_of_nonneg (le_of_not_gt h)]; ring
      calc (∏ i : Fin n, lam i)
          = ∏ i : Fin n, ((if lam i < 0 then (-1 : ℝ) else 1) * |lam i|) :=
            Finset.prod_congr rfl fun i _ => hsign i
        _ = (∏ i : Fin n, if lam i < 0 then (-1 : ℝ) else 1) * ∏ i : Fin n, |lam i| :=
            Finset.prod_mul_distrib
        _ = (∏ _i ∈ Finset.univ.filter fun i : Fin n => lam i < 0, (-1 : ℝ)) *
            ∏ i : Fin n, |lam i| := by
            congr 1; exact (Finset.prod_filter _ _).symm
        _ = (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n => lam i < 0).card *
            ∏ i : Fin n, |lam i| := by rw [Finset.prod_const]
    exact ⟨hfac, fun h0 => by rw [hfac, h0, pow_zero, one_mul]; exact habs_pos,
      fun h1 => by rw [hfac, h1, pow_one]; linarith⟩
  · -- (2) Asymptotic Riemann-Roch leading/subleading limits and bigness
    intro n hn a0 a1 C R hR
    dsimp only
    have hrem : Filter.Tendsto (fun k : ℕ => R k / (k : ℝ) ^ (n - 1)) Filter.atTop (nhds 0) := by
      have hbd : ∀ᶠ k : ℕ in Filter.atTop, ‖R k / (k : ℝ) ^ (n - 1)‖ ≤ |C| / (k : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hRk := hR k hk
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hk_pos (n - 1))]
        have hpow : (k : ℝ) ^ (n - 1) = (k : ℝ) ^ (n - 2) * (k : ℝ) := by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        rw [hpow]
        calc |R k| / ((k : ℝ) ^ (n - 2) * (k : ℝ))
            ≤ (C * (k : ℝ) ^ (n - 2)) / ((k : ℝ) ^ (n - 2) * (k : ℝ)) :=
              div_le_div_of_nonneg_right hRk (by positivity)
          _ = C / (k : ℝ) := by field_simp [(pow_pos hk_pos (n - 2)).ne', hk_pos.ne']
          _ ≤ |C| / (k : ℝ) := div_le_div_of_nonneg_right (le_abs_self C) hk_pos.le
      have h0 : Filter.Tendsto (fun k : ℕ => |C| / (k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact squeeze_zero_norm' hbd h0
    have hsub : Filter.Tendsto
        (fun k : ℕ => (k : ℝ) * ((a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) /
          (k : ℝ) ^ n - a0)) Filter.atTop (nhds a1) := by
      have hev : (fun k : ℕ => (k : ℝ) * ((a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) /
          (k : ℝ) ^ n - a0)) =ᶠ[Filter.atTop] (fun k : ℕ => a1 + R k / (k : ℝ) ^ (n - 1)) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow : (k : ℝ) ^ n = (k : ℝ) ^ (n - 1) * (k : ℝ) := by
          rw [← pow_succ, show n - 1 + 1 = n by omega]
        rw [hpow]
        field_simp [(pow_pos hk_pos (n - 1)).ne', hk_pos.ne']
        ring
      exact (by simpa using (tendsto_const_nhds (x := a1)).add hrem :
        Filter.Tendsto (fun k : ℕ => a1 + R k / (k : ℝ) ^ (n - 1))
          Filter.atTop (nhds a1)).congr' hev.symm
    have hlead : Filter.Tendsto
        (fun k : ℕ => (a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) / (k : ℝ) ^ n)
        Filter.atTop (nhds a0) := by
      have hdiv : Filter.Tendsto
          (fun k : ℕ => ((k : ℝ) * ((a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) /
            (k : ℝ) ^ n - a0)) / (k : ℝ)) Filter.atTop (nhds 0) :=
        hsub.div_atTop tendsto_natCast_atTop_atTop
      have hev : (fun k : ℕ => (a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) / (k : ℝ) ^ n)
          =ᶠ[Filter.atTop]
          (fun k : ℕ => a0 + ((k : ℝ) * ((a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) /
            (k : ℝ) ^ n - a0)) / (k : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]; ring
      exact (by simpa using (tendsto_const_nhds (x := a0)).add hdiv :
        Filter.Tendsto _ Filter.atTop (nhds a0)).congr' hev.symm
    refine ⟨hlead, hsub, fun ha0 => ?_⟩
    have hpow_top : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ n) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
      exact le_self_pow₀ (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ)) (by omega)
    have hmul := Filter.Tendsto.pos_mul_atTop ha0 hlead hpow_top
    have hev : (fun k : ℕ => a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) =ᶠ[Filter.atTop]
        (fun k : ℕ => ((a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1) + R k) / (k : ℝ) ^ n) *
          (k : ℝ) ^ n) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
      have hk_ne : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
      exact (div_mul_cancel₀ _ hk_ne).symm
    exact hmul.congr' hev.symm
  · -- (3) Curve (n = 1) Hirzebruch-Riemann-Roch check
    intro g d
    norm_num [Nat.factorial]
    exact ⟨by ring, fun k => by ring⟩
