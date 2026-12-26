import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R2

/-!
# Proof of `Mandelbrot.density_of_hyperbolicity_general_exponent.R2.H2`

Verifies the quantitative contraction-mapping trap for iterates of `f(y) = y^n + a`:
when the propagated Lipschitz bound `(z_m, L_m)` satisfies `‖z_m - z‖ + r * L_m < r`,
`f^[m]` maps the closed disk `closedBall z r` into the open disk `ball z r` with Lipschitz
constant `L_m < 1`, yielding an attracting fixed point `x` with `‖deriv (f^[m]) x‖ ≤ L_m < 1`.
-/

-- Step Mandelbrot.density_of_hyperbolicity_general_exponent.R2.H2
-- Credit: @ordinarybob

open Filter Topology

namespace MandelbrotTrap

/-- Elementary Lipschitz bound for complex powers on the closed disk of radius `R`. -/
private lemma norm_pow_sub_pow_le (n : ℕ) {u v : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hdecomp : u ^ (m + 2) - v ^ (m + 2) =
          u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1) := by ring
      rw [hdecomp]
      have h1 : ‖u * (u ^ (m + 1) - v ^ (m + 1)) + (u - v) * v ^ (m + 1)‖ ≤
          ‖u * (u ^ (m + 1) - v ^ (m + 1))‖ + ‖(u - v) * v ^ (m + 1)‖ := norm_add_le _ _
      rw [norm_mul, norm_mul, norm_pow] at h1
      have h2 : ‖u‖ * ‖u ^ (m + 1) - v ^ (m + 1)‖ ≤
          R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖u - v‖) := by
        refine mul_le_mul hu ?_ (norm_nonneg _) hR
        simpa using ih
      have h3 : ‖u - v‖ * ‖v‖ ^ (m + 1) ≤ ‖u - v‖ * R ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) (norm_nonneg _)
      have hcalc : R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖u - v‖) + ‖u - v‖ * R ^ (m + 1) =
          ((m + 2 : ℕ) : ℝ) * R ^ (m + 1) * ‖u - v‖ := by
        push_cast
        ring
      simpa only [Nat.add_sub_cancel] using (h1.trans (add_le_add h2 h3)).trans_eq hcalc

private lemma step_iter_fst (n : ℕ) (a z : ℂ) (r : ℝ) (k : ℕ) :
    ((fun s : ℂ × ℝ ↦ (s.1 ^ n + a, (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2))^[k] (z, 1)).1 =
      (fun y : ℂ ↦ y ^ n + a)^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]

private lemma step_iter_snd_nonneg (n : ℕ) (a z : ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 ≤ ((fun s : ℂ × ℝ ↦ (s.1 ^ n + a, (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2))^[k] (z, 1)).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    dsimp only
    positivity

private lemma step_iter_lip (n : ℕ) (a z : ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∀ x y : ℂ, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r →
      ‖(fun t : ℂ ↦ t ^ n + a)^[k] x - (fun t : ℂ ↦ t ^ n + a)^[k] y‖ ≤
        ((fun s : ℂ × ℝ ↦ (s.1 ^ n + a, (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2))^[k] (z, 1)).2 *
          ‖x - y‖ := by
  let f : ℂ → ℂ := fun t ↦ t ^ n + a
  let step : ℂ × ℝ → ℂ × ℝ := fun s ↦ (s.1 ^ n + a, (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2)
  induction k with
  | zero =>
    intro x y _ _
    simp
  | succ k ih =>
    intro x y hx hy
    change ‖f^[k + 1] x - f^[k + 1] y‖ ≤ (step^[k + 1] (z, 1)).2 * ‖x - y‖
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    set s := step^[k] (z, 1)
    have hL : 0 ≤ s.2 := step_iter_snd_nonneg n a z hr k
    have hs1 : s.1 = f^[k] z := step_iter_fst n a z r k
    have hxz : ‖f^[k] x - s.1‖ ≤ r * s.2 := by
      rw [hs1]
      have h := ih x z hx (by simp [hr.le])
      calc ‖f^[k] x - f^[k] z‖
          ≤ s.2 * ‖x - z‖ := h
        _ ≤ s.2 * r := mul_le_mul_of_nonneg_left hx hL
        _ = r * s.2 := mul_comm _ _
    have hyz : ‖f^[k] y - s.1‖ ≤ r * s.2 := by
      rw [hs1]
      have h := ih y z hy (by simp [hr.le])
      calc ‖f^[k] y - f^[k] z‖
          ≤ s.2 * ‖y - z‖ := h
        _ ≤ s.2 * r := mul_le_mul_of_nonneg_left hy hL
        _ = r * s.2 := mul_comm _ _
    have hfx : ‖f^[k] x‖ ≤ ‖s.1‖ + r * s.2 := by
      have h := norm_le_norm_add_norm_sub' (f^[k] x) s.1
      linarith
    have hfy : ‖f^[k] y‖ ≤ ‖s.1‖ + r * s.2 := by
      have h := norm_le_norm_add_norm_sub' (f^[k] y) s.1
      linarith
    have hR : 0 ≤ ‖s.1‖ + r * s.2 := by positivity
    have hpow : ‖(f^[k] x) ^ n - (f^[k] y) ^ n‖ ≤
        (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * ‖f^[k] x - f^[k] y‖ :=
      norm_pow_sub_pow_le n hR hfx hfy
    have hstep_sub : f (f^[k] x) - f (f^[k] y) = (f^[k] x) ^ n - (f^[k] y) ^ n := by
      simp [f]
    rw [hstep_sub]
    calc ‖(f^[k] x) ^ n - (f^[k] y) ^ n‖
        ≤ (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * ‖f^[k] x - f^[k] y‖ := hpow
      _ ≤ (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * (s.2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (ih x y hx hy) (by positivity)
      _ = (step s).2 * ‖x - y‖ := by dsimp [step]; ring

private lemma differentiable_iter_poly (n : ℕ) (a : ℂ) (k : ℕ) :
    Differentiable ℂ ((fun y : ℂ ↦ y ^ n + a)^[k]) := by
  have hf : Differentiable ℂ (fun y : ℂ ↦ y ^ n + a) :=
    (differentiable_id.pow n).add (differentiable_const a)
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact hf.comp ih

end MandelbrotTrap

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R2.H2 := by
  intro n a z r m hm hr hw
  let f : ℂ → ℂ := fun y ↦ y ^ n + a
  let step : ℂ × ℝ → ℂ × ℝ := fun s ↦ (s.1 ^ n + a, (n : ℝ) * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2)
  set w := step^[m] (z, 1)
  have hw_ineq : ‖w.1 - z‖ + r * w.2 < r := hw
  have hw1 : w.1 = f^[m] z := MandelbrotTrap.step_iter_fst n a z r m
  have hL0 : 0 ≤ w.2 := MandelbrotTrap.step_iter_snd_nonneg n a z hr m
  have hL1 : w.2 < 1 := by
    have : r * w.2 < r * 1 := by linarith [norm_nonneg (w.1 - z)]
    exact lt_of_mul_lt_mul_left this hr.le
  have hlip : ∀ x y : ℂ, ‖x - z‖ ≤ r → ‖y - z‖ ≤ r → ‖f^[m] x - f^[m] y‖ ≤ w.2 * ‖x - y‖ :=
    MandelbrotTrap.step_iter_lip n a z hr m
  have hmaps : ∀ x : ℂ, ‖x - z‖ ≤ r → ‖f^[m] x - z‖ < r := by
    intro x hx
    have htri : ‖f^[m] x - z‖ ≤ ‖f^[m] x - f^[m] z‖ + ‖f^[m] z - z‖ := by
      have := norm_add_le (f^[m] x - f^[m] z) (f^[m] z - z)
      simpa [sub_add_sub_cancel] using this
    have h1 : ‖f^[m] x - f^[m] z‖ ≤ w.2 * r :=
      (hlip x z hx (by simp [hr.le])).trans (mul_le_mul_of_nonneg_left hx hL0)
    rw [← hw1] at htri h1
    linarith
  let g : ℂ → ℂ := f^[m]
  let u : ℕ → ℂ := fun k ↦ g^[k] z
  have hu_ball : ∀ k : ℕ, ‖u k - z‖ ≤ r := by
    intro k
    induction k with
    | zero => simp [u, hr.le]
    | succ k ih =>
      rw [show u (k + 1) = g (u k) from Function.iterate_succ_apply' g k z]
      exact (hmaps (u k) ih).le
  have hu_step : ∀ k : ℕ, dist (u k) (u (k + 1)) ≤ ‖g z - z‖ * w.2 ^ k := by
    intro k
    induction k with
    | zero =>
      simp [u, dist_eq_norm, norm_sub_rev]
    | succ k ih =>
      have h1 : u (k + 1) = g (u k) := Function.iterate_succ_apply' g k z
      have h2 : u (k + 2) = g (u (k + 1)) := Function.iterate_succ_apply' g (k + 1) z
      have hdist : dist (u (k + 1)) (u (k + 2)) = ‖g (u k) - g (u (k + 1))‖ := by
        rw [dist_eq_norm, h2]
        exact congrArg (fun t ↦ ‖t - g (u (k + 1))‖) h1
      rw [hdist]
      calc ‖g (u k) - g (u (k + 1))‖
          ≤ w.2 * ‖u k - u (k + 1)‖ := hlip (u k) (u (k + 1)) (hu_ball k) (hu_ball (k + 1))
        _ = w.2 * dist (u k) (u (k + 1)) := by rw [dist_eq_norm]
        _ ≤ w.2 * (‖g z - z‖ * w.2 ^ k) := mul_le_mul_of_nonneg_left ih hL0
        _ = ‖g z - z‖ * w.2 ^ (k + 1) := by ring
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric w.2 ‖g z - z‖ hL1 hu_step
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx_mem : ‖x - z‖ ≤ r := by
    have hmem : ∀ k : ℕ, u k ∈ Metric.closedBall z r := fun k ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hu_ball k
    have hxball : x ∈ Metric.closedBall z r :=
      Metric.isClosed_closedBall.mem_of_tendsto hx (Eventually.of_forall hmem)
    rwa [Metric.mem_closedBall, dist_eq_norm] at hxball
  have hg_diff : Differentiable ℂ g := MandelbrotTrap.differentiable_iter_poly n a m
  have hg_cont : Continuous g := hg_diff.continuous
  have hgx_lim : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g x)) :=
    (hg_cont.continuousAt).tendsto.comp hx
  have hshift_lim : Tendsto (fun k ↦ g (u k)) atTop (𝓝 x) := by
    have h1 : (fun k ↦ g (u k)) = fun k ↦ u (k + 1) := by
      funext k
      exact (Function.iterate_succ_apply' g k z).symm
    rw [h1]
    exact hx.comp (tendsto_add_atTop_nat 1)
  have hfix : g x = x := tendsto_nhds_unique hgx_lim hshift_lim
  have hx_strict : ‖x - z‖ < r := by
    rw [← hfix]
    exact hmaps x hx_mem
  have hderiv_le : ‖deriv g x‖ ≤ w.2 := by
    let δ : ℝ := r - ‖x - z‖
    have hδ : 0 < δ := sub_pos.mpr hx_strict
    let hseq : ℕ → ℂ := fun k ↦ ((δ / ((k : ℝ) + 2) : ℝ) : ℂ)
    have hh_pos : ∀ k : ℕ, 0 < δ / ((k : ℝ) + 2) := fun k ↦ div_pos hδ (by positivity)
    have hh_ne : ∀ k : ℕ, hseq k ≠ 0 := fun k ↦ by
      simp only [hseq, ne_eq, Complex.ofReal_eq_zero]
      exact (hh_pos k).ne'
    have hh_tend : Tendsto hseq atTop (𝓝 0) := by
      have hreal : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto hseq atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      rwa [Complex.ofReal_zero] at h0
    have hy_tend : Tendsto (fun k ↦ x + hseq k) atTop (𝓝[≠] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · simpa using tendsto_const_nhds.add hh_tend
      · simp [Set.mem_compl_iff, Set.mem_singleton_iff, hh_ne k]
    have hslp : Tendsto (fun y ↦ (y - x)⁻¹ * (g y - g x)) (𝓝[≠] x) (𝓝 (deriv g x)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (hg_diff x).hasDerivAt
      have heq : slope g x = fun y ↦ (y - x)⁻¹ * (g y - g x) := by
        funext y
        rw [slope_def_field, div_eq_inv_mul]
      rwa [heq] at h
    have hlim : Tendsto (fun k ↦ ‖(hseq k)⁻¹ * (g (x + hseq k) - g x)‖) atTop (𝓝 ‖deriv g x‖) := by
      have h1 : Tendsto (fun k ↦ ((x + hseq k) - x)⁻¹ * (g (x + hseq k) - g x))
          atTop (𝓝 (deriv g x)) := hslp.comp hy_tend
      have h2 : (fun k ↦ ((x + hseq k) - x)⁻¹ * (g (x + hseq k) - g x)) =
          fun k ↦ (hseq k)⁻¹ * (g (x + hseq k) - g x) := by
        funext k; simp
      rw [h2] at h1
      exact h1.norm
    have hbd : ∀ k : ℕ, ‖(hseq k)⁻¹ * (g (x + hseq k) - g x)‖ ≤ w.2 := by
      intro k
      have hnorm_h : ‖hseq k‖ = δ / ((k : ℝ) + 2) := by
        simp only [hseq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hh_pos k)]
      have hle_δ : δ / ((k : ℝ) + 2) ≤ δ := by
        refine div_le_self hδ.le ?_
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hy_ball : ‖(x + hseq k) - z‖ ≤ r := by
        calc ‖(x + hseq k) - z‖
            = ‖(x - z) + hseq k‖ := by ring_nf
          _ ≤ ‖x - z‖ + ‖hseq k‖ := norm_add_le _ _
          _ = ‖x - z‖ + δ / ((k : ℝ) + 2) := by rw [hnorm_h]
          _ ≤ ‖x - z‖ + δ := add_le_add le_rfl hle_δ
          _ = r := by dsimp [δ]; ring
      have hgl : ‖g (x + hseq k) - g x‖ ≤ w.2 * ‖hseq k‖ := by
        have h := hlip (x + hseq k) x hy_ball hx_mem
        simpa only [add_sub_cancel_left] using h
      have hpos_h : 0 < ‖hseq k‖ := by rw [hnorm_h]; exact hh_pos k
      rw [norm_mul, norm_inv]
      calc ‖hseq k‖⁻¹ * ‖g (x + hseq k) - g x‖
          ≤ ‖hseq k‖⁻¹ * (w.2 * ‖hseq k‖) := mul_le_mul_of_nonneg_left hgl (by positivity)
        _ = w.2 := by field_simp [hpos_h.ne']
    exact le_of_tendsto hlim (Eventually.of_forall hbd)
  exact ⟨x, hm, hfix, hg_diff x, lt_of_le_of_lt hderiv_le hL1⟩
