import OMAStatements.S_mo_144438

open OMA.S_mo_144438

private theorem eulerCoeff (n : ℕ) :
    PowerSeries.coeff n eulerSeries = (n.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

private theorem eulerDiverges (z : ℂ) (hz : z ≠ 0) :
    ¬ Summable (fun n : ℕ => (n.factorial : ℂ) * z ^ n) := by
  intro hs
  let a (n : ℕ) : ℝ := (n.factorial : ℝ) * ‖z‖ ^ n
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have ha (n : ℕ) : 0 < a n := by
    dsimp [a]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos n) (pow_pos hp _)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖⁻¹)
  have hstep (n : ℕ) (hn : N ≤ n) : a n ≤ a (n + 1) := by
    have hc : (N : ℝ) ≤ (n : ℝ) + 1 := by
      have hc₀ : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hm : 1 ≤ ((n : ℝ) + 1) * ‖z‖ := by
      have hi : ‖z‖⁻¹ < (n : ℝ) + 1 := hN.trans_le hc
      rw [inv_eq_one_div, div_lt_iff₀ hp] at hi
      exact hi.le
    calc
      a n = 1 * a n := (one_mul _).symm
      _ ≤ (((n : ℝ) + 1) * ‖z‖) * a n :=
        mul_le_mul_of_nonneg_right hm (ha n).le
      _ = a (n + 1) := by
        simp only [a, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
  have htail (k : ℕ) : a N ≤ a (N + k) := by
    induction k with
    | zero => simpa
    | succ k ih => exact ih.trans (hstep (N + k) (Nat.le_add_right N k))
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖(n.factorial : ℂ) * z ^ n‖ < a N := by
    simpa using ht.eventually_lt_const (ha N)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hx := hM (N + M) (Nat.le_add_left M N)
  rw [norm_mul, norm_pow, Complex.norm_natCast] at hx
  exact (not_lt_of_ge (htail M)) hx

theorem OMA.solution : type_of% @OMA.S_mo_144438.main := by
  refine ⟨eulerCoeff, eulerDiverges, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, hr, hall⟩
    let z : ℂ := (r / 2 : ℝ)
    have hz : z ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [z] at this
      linarith
    apply eulerDiverges z hz
    apply hall
    rw [show ‖z‖ = |r / 2| by rw [show z = ((r / 2 : ℝ) : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs]]
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [pow_succ, pow_one, mul_assoc, sub_mul, one_mul]
    ext n
    simp only [map_add, map_sub, map_zero]
    rcases n with _ | _ | n
    · simp [PowerSeries.coeff_zero_X_mul, eulerCoeff]
    · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one, eulerCoeff, Nat.factorial_succ]
    · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, formalDeriv, eulerCoeff, Nat.factorial_succ]
      push_cast
      ring
  · intro p z
    apply summable_of_ne_finset_zero (s := p.support)
    intro n hn
    rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
  · rintro ⟨p, hp⟩
    have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    rw [Polynomial.coeff_coe, eulerCoeff,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h.symm
