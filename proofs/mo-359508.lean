import OMAStatements.S_mo_359508

open OMA.S_mo_359508

namespace O271B

variable {K : Type} [NormedField K]

theorem onDisc_of_bound {d : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (f : MvPowerSeries (Fin d) K)
    (c : ℕ) (C : ℝ) (hb : ∀ s, ‖MvPowerSeries.coeff s f‖ ≤ C * ((Finsupp.degree s : ℕ) : ℝ) ^ c) :
    OnDisc K r f := by
  intro ε hε
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one c (r := r)
    (by rw [abs_of_pos hr0]; exact hr1)
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hev := (tendsto_order.1 ht).2 (ε / C') (div_pos hε hC'pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun s hs => ?_⟩
  have h1 := hN _ hs
  have hnn : 0 ≤ ((Finsupp.degree s : ℕ) : ℝ) ^ c * r ^ (Finsupp.degree s) := by positivity
  have hCC : C ≤ C' := by rw [hC']; linarith [le_abs_self C]
  calc ‖MvPowerSeries.coeff s f‖ * r ^ (Finsupp.degree s)
      ≤ C * ((Finsupp.degree s : ℕ) : ℝ) ^ c * r ^ (Finsupp.degree s) := by
        apply mul_le_mul_of_nonneg_right (hb s); positivity
    _ ≤ C' * (((Finsupp.degree s : ℕ) : ℝ) ^ c * r ^ (Finsupp.degree s)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCC hnn
    _ < C' * (ε / C') := by exact mul_lt_mul_of_pos_left h1 hC'pos
    _ = ε := by field_simp

/-- Coefficients of g = sum over k of p^(-k) u_i^(p^k). -/
noncomputable def gco (p : ℕ) {d : ℕ} (i : Fin d) (s : Fin d →₀ ℕ) : K :=
  if s = Finsupp.single i (s i) ∧ p ^ Nat.log p (s i) = s i then
    ((p : K) ^ (Nat.log p (s i)))⁻¹ else 0

theorem gco_bound (p : ℕ) {d : ℕ} (i : Fin d) (c : ℕ) (hc : ‖(p : K)‖⁻¹ ≤ (p : ℝ) ^ c)
    (s : Fin d →₀ ℕ) : ‖(gco p i s : K)‖ ≤ 1 * ((Finsupp.degree s : ℕ) : ℝ) ^ c := by
  unfold gco
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hdeg : Finsupp.degree s = s i := by
      rw [h1, Finsupp.degree_single, Finsupp.single_eq_same]
    rw [hdeg, one_mul, norm_inv, norm_pow, ← inv_pow]
    have hcast : ((s i : ℕ) : ℝ) = (p : ℝ) ^ Nat.log p (s i) := by
      rw [← Nat.cast_pow, h2]
    rw [hcast, ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc _
  · rw [norm_zero]; positivity

end O271B

open O271B in
theorem OMA.solution : type_of% @OMA.S_mo_359508.main := by
  intro K _ p hp hp0 hp1 d
  have hrad : ∀ m : ℕ, 0 < m →
      0 < ‖(p : K)‖ ^ ((1 : ℝ) / m) ∧ ‖(p : K)‖ ^ ((1 : ℝ) / m) < 1 := fun m hm =>
    ⟨Real.rpow_pos_of_pos hp0 _, Real.rpow_lt_one (norm_nonneg _) hp1 (by positivity)⟩
  have hpne : (p : K) ≠ 0 := norm_pos_iff.1 hp0
  refine ⟨fun f ⟨k, hk⟩ m hm => ?_, ⟨fun H => ?_, fun hd => ?_⟩⟩
  · have hpk : 0 < ‖(p : K)‖ ^ k := pow_pos hp0 k
    refine onDisc_of_bound _ (hrad m hm).1 (hrad m hm).2 f 0 (‖(p : K)‖ ^ k)⁻¹ (fun s => ?_)
    have h := hk s
    rw [norm_mul, norm_pow] at h
    rw [pow_zero, mul_one]
    calc ‖MvPowerSeries.coeff s f‖
        = (‖(p : K)‖ ^ k)⁻¹ * (‖(p : K)‖ ^ k * ‖MvPowerSeries.coeff s f‖) := by
          rw [inv_mul_cancel_left₀ hpk.ne']
      _ ≤ (‖(p : K)‖ ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (‖(p : K)‖ ^ k)⁻¹ := mul_one _
  · by_contra hd
    let i : Fin d := ⟨0, by omega⟩
    obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (‖(p : K)‖⁻¹)
      (show (1 : ℝ) < p by exact_mod_cast (show 1 < p by omega))
    let g : MvPowerSeries (Fin d) K := fun s => gco p i s
    have hg : RigidFn K p g := fun m hm =>
      onDisc_of_bound _ (hrad m hm).1 (hrad m hm).2 g c 1 (fun s => by
        rw [MvPowerSeries.coeff_apply]; exact gco_bound p i c hc.le s)
    obtain ⟨k0, hk0⟩ := H g hg
    have h := hk0 (Finsupp.single i (p ^ (k0 + 1)))
    have hval : MvPowerSeries.coeff (Finsupp.single i (p ^ (k0 + 1))) g =
        ((p : K) ^ (k0 + 1))⁻¹ := by
      rw [MvPowerSeries.coeff_apply]
      show gco p i _ = _
      unfold gco
      rw [Finsupp.single_eq_same, Nat.log_pow (by omega), if_pos ⟨rfl, rfl⟩]
    rw [hval, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpne), one_mul,
      norm_inv] at h
    have : 1 < ‖(p : K)‖⁻¹ := (one_lt_inv₀ hp0).2 hp1
    linarith
  · subst hd
    intro f _
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < 1 / (‖MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ) f‖ + 1) by positivity) hp1
    refine ⟨k, fun s => ?_⟩
    have hs : s = 0 := Finsupp.ext fun a => a.elim0
    subst hs
    rw [norm_mul, norm_pow]
    have hpos : 0 < ‖MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ) f‖ + 1 := by positivity
    rw [lt_div_iff₀ hpos] at hk
    nlinarith [norm_nonneg (MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ) f), pow_nonneg (norm_nonneg (p : K)) k]
