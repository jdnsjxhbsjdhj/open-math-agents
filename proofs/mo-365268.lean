import OMAStatements.S_mo_365268

open OMA.S_mo_365268 Set

theorem OMA.solution : type_of% @OMA.S_mo_365268.main := by
  intro n hn v m R hv hR _hpos hsc hout
  have hd1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hC1 : ContDiff ℝ 1 (deriv v) := by
    exact (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) v by exact hv)).2.2
  have hd2 : Differentiable ℝ (deriv v) := hC1.differentiable (by norm_num)
  have hcd : Continuous (deriv v) := hC1.continuous
  -- the flux G r = r^(n-1) v'(r)
  set G : ℝ → ℝ := fun r => r ^ (n - 1) * deriv v r with hG
  have hGd : ∀ r, HasDerivAt G (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v r +
      r ^ (n - 1) * deriv (deriv v) r) r := by
    intro r
    have h1 := (hasDerivAt_pow (n - 1) r).mul (hd2 r).hasDerivAt
    exact h1
  have hGneg : ∀ r, 0 < r → deriv G r ≤ 0 := by
    intro r hr
    rw [(hGd r).deriv]
    have h := hsc r hr
    have hpos : 0 < r ^ (n - 1 - 1) := pow_pos hr _
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hpow : r ^ (n - 1) = r * r ^ (n - 1 - 1) := by
      rw [← pow_succ']; congr 1; omega
    have e : ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v r + r ^ (n - 1) * deriv (deriv v) r =
        (r * r ^ (n - 1 - 1)) * (deriv (deriv v) r + ((n : ℝ) - 1) / r * deriv v r) := by
      rw [hcast, hpow]; field_simp; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  have hGanti : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact ((continuous_pow (n - 1)).mul hcd).continuousOn
    · intro x _
      exact (hGd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hGneg x hx
  have hG0 : G 0 = 0 := by
    simp only [hG]
    rw [zero_pow (by omega), zero_mul]
  -- value of the flux in the Schwarzschild region
  set r0 : ℝ := R + 1 with hr0
  have hr0pos : 0 < r0 := by linarith
  have hev : v =ᶠ[nhds r0] fun r => 1 + m / 2 * r ^ ((2 : ℤ) - n) := by
    filter_upwards [Ioi_mem_nhds (show R < r0 by linarith)] with r hr
    exact hout r (le_of_lt hr)
  have hder : deriv v r0 = m / 2 * (((2 : ℤ) - n : ℤ) * r0 ^ ((2 : ℤ) - n - 1)) := by
    rw [hev.deriv_eq]
    have h := ((hasDerivAt_zpow ((2 : ℤ) - n) r0 (Or.inl hr0pos.ne')).const_mul (m / 2)).const_add 1
    exact h.deriv
  have hGr0 : G r0 = m / 2 * (2 - (n : ℝ)) := by
    simp only [hG]
    rw [hder]
    have hz : r0 ^ (n - 1) * r0 ^ ((2 : ℤ) - n - 1) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hr0pos.ne']
      have : (((n - 1 : ℕ) : ℤ) + ((2 : ℤ) - n - 1)) = 0 := by omega
      rw [this, zpow_zero]
    push_cast
    linear_combination (m / 2 * (2 - (n : ℝ))) * hz
  have hGle : G r0 ≤ 0 := by
    have := hGanti (show (0:ℝ) ∈ Ici (0 : ℝ) from Set.mem_Ici.mpr le_rfl) (show r0 ∈ Ici (0 : ℝ) from le_of_lt hr0pos) (le_of_lt hr0pos)
    rw [hG0] at this
    exact this
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ m := by
    rw [hGr0] at hGle
    nlinarith
  refine ⟨hm, fun hm0 r hr => ?_⟩
  by_cases hrR : R ≤ r
  · rw [hout r hrR, hm0]; ring
  push Not at hrR
  -- G vanishes on [0, r0], hence v' vanishes on (0, r0)
  have hGzero : ∀ s ∈ Ioo (0 : ℝ) r0, deriv v s = 0 := by
    intro s hs
    have h1 := hGanti (show (0:ℝ) ∈ Ici (0 : ℝ) from Set.mem_Ici.mpr le_rfl) (show s ∈ Ici (0 : ℝ) from le_of_lt hs.1) (le_of_lt hs.1)
    have h2 := hGanti (show s ∈ Ici (0 : ℝ) from le_of_lt hs.1)
      (show r0 ∈ Ici (0 : ℝ) from le_of_lt hr0pos) (le_of_lt hs.2)
    rw [hG0] at h1
    rw [hGr0, hm0] at h2
    have hGs : G s = 0 := by
      have : (0 : ℝ) / 2 * (2 - (n : ℝ)) = 0 := by ring
      linarith
    simp only [hG] at hGs
    rcases mul_eq_zero.mp hGs with h | h
    · exact absurd h (pow_ne_zero _ hs.1.ne')
    · exact h
  have hvc : ContinuousOn v (Icc 0 r0) := hd1.continuous.continuousOn
  have hvd : DifferentiableOn ℝ v (interior (Icc 0 r0)) :=
    hd1.differentiableOn
  have hmono : MonotoneOn v (Icc 0 r0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r0) hvc hvd
    intro x hx
    rw [interior_Icc] at hx
    rw [hGzero x hx]
  have hanti : AntitoneOn v (Icc 0 r0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r0) hvc hvd
    intro x hx
    rw [interior_Icc] at hx
    rw [hGzero x hx]
  have hrmem : r ∈ Icc (0 : ℝ) r0 := ⟨hr, by linarith⟩
  have hr0mem : r0 ∈ Icc (0 : ℝ) r0 := ⟨le_of_lt hr0pos, le_rfl⟩
  have hv0 : v r0 = 1 := by
    rw [hout r0 (by linarith), hm0]; ring
  have a1 := hmono hrmem hr0mem (by linarith)
  have a2 := hanti hrmem hr0mem (by linarith)
  linarith
