import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Interior C^2 regularity of monotone screened-Poisson Allen-Cahn iterates on B(0, R)

We prove `OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1.H2` by adapting `@bigdegenenergy`'s
Ishii-Lions doubling-of-variables interior Lipschitz framework (from
`proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H3.lean`) to the coupled monotone iteration PDE
`-(Delta w_{n+1}) + 2 w_{n+1} = 3 w_n - w_n^3` on a fixed ball `B(0, R)` in `R^9`.

Architecture:
1. Monotone boundedness gives the global pointwise limit `u x = iSup (fun n => w n x)` on
   `B(0, R)` via `tendsto_atTop_ciSup`.
2. Universal Ishii-Lions doubling-of-variables interior Lipschitz estimate (`ishii_lions_lip`):
   if `v` is `C^2` on `B(x0, 2r)` with `|v| <= B` and `|Delta v| <= A`, then
   `|v x0 - v y| <= lipConst r B A * ||x0 - y||` for all `y` in `closedBall x0 r`.
3. Coupled three-stage difference-quotient bootstrap on `B(0, rho + 8r) subseteq B(0, R)`:
   - Stage 1 (for `w_{n+1}`, `n >= 0`): `|Delta w_{n+1}| <= 6` yields uniform Lipschitz bound
     `L1 r` on `B(0, rho + 6r)` and uniform bound `L1 r` on first difference quotients.
   - Stage 2 (for `w_{n+2}`, `n >= 0`): `|Delta D1(w_{n+2})| <= 5 * L1 r` yields uniform Lipschitz
     bound `L2 r` on `B(0, rho + 4r)` and uniform bound `L2 r` on second difference quotients.
   - Stage 3 (for `w_{n+3}`, `n >= 0`): discrete product rule gives
     `|Delta D2(w_{n+3})| <= 5 * L2 r + 6 * (L1 r)^2`, yielding uniform Lipschitz bound `L3 r`
     on `B(0, rho + 2r)` for second difference quotients and second partials.
4. For each interior point `x0 in B(0, R)`, choosing `rho = (||x0|| + R) / 2` and
   `r = (R - rho) / 8`, Cantor diagonal extraction on a countable dense subset of `closedBall 0 rho`
   for the shifted sequence `w_{k+3}` upgrades to uniform `C^2` convergence on `closedBall 0 rho`
   whose 0-th component equals `u` by uniqueness of limits. Passing to the limit via
   `hasFDerivAt_of_tendstoUniformlyOn` yields `ContDiffAt R 2 u x0` and
   `(Delta u) x0 + u x0 - (u x0)^3 = 0`.
-/

namespace OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1_H2

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology

section IshiiLions

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} (hmax : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 0] fun _ => g 0 :=
    (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using heq.deriv.deriv_eq
  linarith

private lemma line_second_deriv {v : ℝ^9 → ℝ} {z : ℝ^9} (hv : ContDiffAt ℝ 2 v z) (e : ℝ^9) :
    HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • e) e)
      (iteratedFDeriv ℝ 2 v z ![e, e]) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ v) z := hv.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ v) z := h1.differentiableAt one_ne_zero
  have hl : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z)
  have hfd : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) z) (z + (0 : ℝ) • e) := by
    simpa using hd.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => fderiv ℝ v (z + s • e))
      (fderiv ℝ (fderiv ℝ v) z e) 0 := hfd.comp_hasDerivAt 0 hl
  have hcomp := hline.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [iteratedFDeriv_two_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, add_zero] using hcomp

private lemma line_second_deriv_neg {v : ℝ^9 → ℝ} {z : ℝ^9} (hv : ContDiffAt ℝ 2 v z) (e : ℝ^9) :
    HasDerivAt (fun t : ℝ => fderiv ℝ v (z + t • (-e)) (-e))
      (iteratedFDeriv ℝ 2 v z ![e, e]) 0 := by
  have h := line_second_deriv hv (-e)
  have heq : iteratedFDeriv ℝ 2 v z ![-e, -e] = iteratedFDeriv ℝ 2 v z ![e, e] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_apply, neg_neg]
  rwa [heq] at h

private lemma norm_sq_line_deriv (z w e : ℝ^9) (he : ‖e‖ = 1) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => ‖z + s • e - w‖ ^ 2)
      (2 * inner ℝ (z - w) e + 2 * t) t) ∧
    HasDerivAt (fun t : ℝ => 2 * inner ℝ (z - w) e + 2 * t) 2 0 := by
  have heq (t : ℝ) : ‖z + t • e - w‖ ^ 2 = ‖z - w‖ ^ 2 + 2 * inner ℝ (z - w) e * t + t ^ 2 := by
    have hsub : z + t • e - w = (z - w) + t • e := by abel
    rw [hsub, norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    ring
  constructor
  · intro t
    simp_rw [heq]
    apply ((((hasDerivAt_id t).const_mul (2 * inner ℝ (z - w) e)).const_add
      (‖z - w‖ ^ 2)).add (hasDerivAt_pow 2 t)).congr_deriv
    simp
  · simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ (z - w) e))

private lemma exists_orthonormalBasis_first (u : ℝ^9) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 9) ℝ (ℝ^9), b 0 = u := by
  let v : Fin 9 → ℝ^9 := fun _ => u
  have hv : Orthonormal ℝ (({(0 : Fin 9)} : Set (Fin 9)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    have hij : (⟨i, hi⟩ : ({(0 : Fin 9)} : Set (Fin 9))) = ⟨j, hj⟩ :=
      Subtype.ext (hi0.trans hj0.symm)
    simp [v, hij, hu]
  have hcard : Module.finrank ℝ (ℝ^9) = Fintype.card (Fin 9) := by simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private noncomputable def lipConst (r B A : ℝ) : ℝ :=
  let M := (2 * B + 1) / r ^ 2
  let L := r * (36 * M + 2 * A + 1)
  L + M * r

private lemma lipConst_nonneg {r B A : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    0 ≤ lipConst r B A := by
  dsimp [lipConst]
  positivity

private lemma ishii_lions_other_dir {v : ℝ^9 → ℝ} {x₀ x y e : ℝ^9} {r L M : ℝ}
    (hvx_cd : ContDiffAt ℝ 2 v x) (hvy_cd : ContDiffAt ℝ 2 v y)
    (hx_lt : ‖x - x₀‖ < r) (hy_lt : ‖y - x₀‖ < r) (he : ‖e‖ = 1)
    (hp_max : IsMaxOn (fun p : ℝ^9 × ℝ^9 =>
      v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
        M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2))
      (Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r) (x, y)) :
    iteratedFDeriv ℝ 2 v x ![e, e] - iteratedFDeriv ℝ 2 v y ![e, e] - 4 * M ≤ 0 := by
  let Φ : ℝ^9 × ℝ^9 → ℝ := fun p =>
    v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
      M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)
  let d : ℝ := ‖x - y‖
  let g : ℝ → ℝ := fun t => Φ (x + t • e, y + t • e)
  have hmax_g : IsLocalMax g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => ‖x + t • e - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ‖y + t • e - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖x + t • e - x₀‖ < r :=
      h1.tendsto.eventually (Iio_mem_nhds (by simpa using hx_lt))
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y + t • e - x₀‖ < r :=
      h2.tendsto.eventually (Iio_mem_nhds (by simpa using hy_lt))
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hmem : (x + t • e, y + t • e) ∈ Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r :=
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht1.le,
       by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht2.le⟩
    have hle := hp_max hmem
    simpa only [g, Φ, Set.mem_ofPred_eq, zero_smul, add_zero] using hle
  have hgeq : g = fun t => v (x + t • e) - v (y + t • e) -
      L * (d - d ^ 2 / (8 * r)) - M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2) := by
    funext t
    have hsub : (x + t • e) - (y + t • e) = x - y := by abel
    dsimp [g, Φ, d]
    rw [hsub]
  have hcont_g : ContinuousAt g 0 := by
    rw [hgeq]
    have hcx : ContinuousAt (fun t : ℝ => v (x + t • e)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => x + t • e) (g := v)
        (by simpa using hvx_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcy : ContinuousAt (fun t : ℝ => v (y + t • e)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => y + t • e) (g := v)
        (by simpa using hvy_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcr : ContinuousAt (fun t : ℝ => L * (d - d ^ 2 / (8 * r)) +
        M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2)) 0 := by fun_prop
    have : (fun t : ℝ => v (x + t • e) - v (y + t • e) - L * (d - d ^ 2 / (8 * r)) -
        M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2)) =
      (fun t => (v (x + t • e) - v (y + t • e)) -
        (L * (d - d ^ 2 / (8 * r)) + M * (‖x + t • e - x₀‖ ^ 2 + ‖y + t • e - x₀‖ ^ 2))) := by
      funext t; ring
    rw [this]
    exact (hcx.sub hcy).sub hcr
  have hdd_le : deriv (deriv g) 0 ≤ 0 := second_deriv_nonpos_of_isLocalMax hmax_g hcont_g
  have hnx := norm_sq_line_deriv x x₀ e he
  have hny := norm_sq_line_deriv y x₀ e he
  have hderiv_ev : (fun t => deriv g t) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ v (x + t • e) e - fderiv ℝ v (y + t • e) e -
        M * ((2 * inner ℝ (x - x₀) e + 2 * t) + (2 * inner ℝ (y - x₀) e + 2 * t))) := by
    have hx_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (x + t • e) := by
      have hnh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v z :=
        (hvx_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => x + t • e) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    have hy_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (y + t • e) := by
      have hnh : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ v z :=
        (hvy_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => y + t • e) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    filter_upwards [hx_d, hy_d] with t hxd hyd
    rw [hgeq]
    have hlx : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add x)
    have hly : HasDerivAt (fun s : ℝ => y + s • e) e t := by
      simpa using (((hasDerivAt_id t).smul_const e).const_add y)
    have hd1 : HasDerivAt (fun s => v (x + s • e)) (fderiv ℝ v (x + t • e) e) t :=
      hxd.hasFDerivAt.comp_hasDerivAt t hlx
    have hd2 : HasDerivAt (fun s => v (y + s • e)) (fderiv ℝ v (y + t • e) e) t :=
      hyd.hasFDerivAt.comp_hasDerivAt t hly
    exact (((hd1.sub hd2).sub_const (L * (d - d ^ 2 / (8 * r)))).sub
      (((hnx.1 t).add (hny.1 t)).const_mul M)).deriv
  have hdd_val : HasDerivAt
      (fun t => fderiv ℝ v (x + t • e) e - fderiv ℝ v (y + t • e) e -
        M * ((2 * inner ℝ (x - x₀) e + 2 * t) + (2 * inner ℝ (y - x₀) e + 2 * t)))
      (iteratedFDeriv ℝ 2 v x ![e, e] - iteratedFDeriv ℝ 2 v y ![e, e] - 4 * M) 0 := by
    have h1 := line_second_deriv hvx_cd e
    have h2 := line_second_deriv hvy_cd e
    have h3 := (hnx.2.add hny.2).const_mul M
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hdd_eq : deriv (deriv g) 0 =
      iteratedFDeriv ℝ 2 v x ![e, e] - iteratedFDeriv ℝ 2 v y ![e, e] - 4 * M := by
    rw [hderiv_ev.deriv_eq, hdd_val.deriv]
  linarith

private lemma ishii_lions_main_dir {v : ℝ^9 → ℝ} {x₀ x y : ℝ^9} {r L M : ℝ}
    (hr : 0 < r) (hvx_cd : ContDiffAt ℝ 2 v x) (hvy_cd : ContDiffAt ℝ 2 v y)
    (hx_lt : ‖x - x₀‖ < r) (hy_lt : ‖y - x₀‖ < r) (hne : x ≠ y)
    (hp_max : IsMaxOn (fun p : ℝ^9 × ℝ^9 =>
      v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
        M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2))
      (Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r) (x, y)) :
    let u₁ : ℝ^9 := ‖x - y‖⁻¹ • (x - y)
    iteratedFDeriv ℝ 2 v x ![u₁, u₁] - iteratedFDeriv ℝ 2 v y ![u₁, u₁] + L / r - 4 * M ≤ 0 := by
  intro u₁
  let Φ : ℝ^9 × ℝ^9 → ℝ := fun p =>
    v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
      M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)
  let d : ℝ := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  let g : ℝ → ℝ := fun t => Φ (x + t • u₁, y - t • u₁)
  have hmax_g : IsLocalMax g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => ‖x + t • u₁ - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ‖y - t • u₁ - x₀‖) 0 :=
      ((continuous_const.sub (continuous_id.smul continuous_const)).sub
        continuous_const).norm.continuousAt
    have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖x + t • u₁ - x₀‖ < r :=
      h1.tendsto.eventually (Iio_mem_nhds (by simpa using hx_lt))
    have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖y - t • u₁ - x₀‖ < r :=
      h2.tendsto.eventually (Iio_mem_nhds (by simpa using hy_lt))
    filter_upwards [hev1, hev2] with t ht1 ht2
    have hmem : (x + t • u₁, y - t • u₁) ∈ Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r :=
      ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht1.le,
       by rw [Metric.mem_closedBall, dist_eq_norm]; exact ht2.le⟩
    have hle := hp_max hmem
    simpa only [g, Φ, Set.mem_ofPred_eq, zero_smul, add_zero, sub_zero] using hle
  let h₀ : ℝ → ℝ := fun t =>
    v (x + t • u₁) - v (y + t • (-u₁)) -
      L * ((d + 2 * t) - (d + 2 * t) ^ 2 / (8 * r)) -
      M * (‖x + t • u₁ - x₀‖ ^ 2 + ‖y + t • (-u₁) - x₀‖ ^ 2)
  have hg_ev : g =ᶠ[𝓝 0] h₀ := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, 0 < d + 2 * t := by
      have hc : ContinuousAt (fun t : ℝ => d + 2 * t) 0 := by fun_prop
      exact hc.tendsto.eventually (Ioi_mem_nhds (by simpa using hd))
    filter_upwards [hsmall] with t ht
    have hnorm : ‖(x + t • u₁) - (y - t • u₁)‖ = d + 2 * t := by
      have hvec : (x + t • u₁) - (y - t • u₁) = (d + 2 * t) • u₁ := by
        have hxy_eq : x - y = d • u₁ := by
          dsimp [u₁, d]
          rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
        calc (x + t • u₁) - (y - t • u₁)
            = (x - y) + (2 * t) • u₁ := by module
          _ = d • u₁ + (2 * t) • u₁ := by rw [hxy_eq]
          _ = (d + 2 * t) • u₁ := by rw [add_smul]
      rw [hvec, norm_smul, hu₁, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have hneg : y - t • u₁ = y + t • (-u₁) := by module
    dsimp [g, Φ, h₀]
    rw [hnorm, hneg]
  have hmax_h₀ : IsLocalMax h₀ 0 := hmax_g.congr hg_ev
  have hcont_h₀ : ContinuousAt h₀ 0 := by
    have hcx : ContinuousAt (fun t : ℝ => v (x + t • u₁)) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => x + t • u₁) (g := v)
        (by simpa using hvx_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcy : ContinuousAt (fun t : ℝ => v (y + t • (-u₁))) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => y + t • (-u₁)) (g := v)
        (by simpa using hvy_cd.continuousAt)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcr : ContinuousAt (fun t : ℝ =>
        L * ((d + 2 * t) - (d + 2 * t) ^ 2 / (8 * r)) +
        M * (‖x + t • u₁ - x₀‖ ^ 2 + ‖y + t • (-u₁) - x₀‖ ^ 2)) 0 := by fun_prop
    have : h₀ = fun t => (v (x + t • u₁) - v (y + t • (-u₁))) -
        (L * ((d + 2 * t) - (d + 2 * t) ^ 2 / (8 * r)) +
          M * (‖x + t • u₁ - x₀‖ ^ 2 + ‖y + t • (-u₁) - x₀‖ ^ 2)) := by
      funext t; dsimp [h₀]; ring
    rw [this]
    exact (hcx.sub hcy).sub hcr
  have hdd_le : deriv (deriv h₀) 0 ≤ 0 := second_deriv_nonpos_of_isLocalMax hmax_h₀ hcont_h₀
  have hnx := norm_sq_line_deriv x x₀ u₁ hu₁
  have hny := norm_sq_line_deriv y x₀ (-u₁) (by rw [norm_neg]; exact hu₁)
  have hderiv_ev : (fun t => deriv h₀ t) =ᶠ[𝓝 0]
      (fun t => fderiv ℝ v (x + t • u₁) u₁ - fderiv ℝ v (y + t • (-u₁)) (-u₁) -
        L * (2 - (d + 2 * t) / (2 * r)) -
        M * ((2 * inner ℝ (x - x₀) u₁ + 2 * t) + (2 * inner ℝ (y - x₀) (-u₁) + 2 * t))) := by
    have hx_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (x + t • u₁) := by
      have hnh : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v z :=
        (hvx_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => x + t • u₁) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    have hy_d : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (y + t • (-u₁)) := by
      have hnh : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ v z :=
        (hvy_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
      have hc : ContinuousAt (fun t : ℝ => y + t • (-u₁)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      exact hc.tendsto.eventually (by simpa using hnh)
    filter_upwards [hx_d, hy_d] with t hxd hyd
    have hlx : HasDerivAt (fun s : ℝ => x + s • u₁) u₁ t := by
      simpa using (((hasDerivAt_id t).smul_const u₁).const_add x)
    have hly : HasDerivAt (fun s : ℝ => y + s • (-u₁)) (-u₁) t := by
      simpa using (((hasDerivAt_id t).smul_const (-u₁)).const_add y)
    have hd1 : HasDerivAt (fun s => v (x + s • u₁)) (fderiv ℝ v (x + t • u₁) u₁) t :=
      hxd.hasFDerivAt.comp_hasDerivAt t hlx
    have hd2 : HasDerivAt (fun s => v (y + s • (-u₁))) (fderiv ℝ v (y + t • (-u₁)) (-u₁)) t :=
      hyd.hasFDerivAt.comp_hasDerivAt t hly
    have hd_lin : HasDerivAt (fun s : ℝ => d + 2 * s) 2 t := by
      simpa using (((hasDerivAt_id t).const_mul 2).const_add d)
    have hd_phi : HasDerivAt (fun s : ℝ => L * ((d + 2 * s) - (d + 2 * s) ^ 2 / (8 * r)))
        (L * (2 - (d + 2 * t) / (2 * r))) t := by
      have hsq : HasDerivAt (fun s : ℝ => (d + 2 * s) ^ 2) (2 * (d + 2 * t) * 2) t := by
        have hmul := hd_lin.mul hd_lin
        have hfun : ((fun s : ℝ => d + 2 * s) * fun s : ℝ => d + 2 * s) =
            (fun s : ℝ => (d + 2 * s) ^ 2) := by
          funext s; change (d + 2 * s) * (d + 2 * s) = (d + 2 * s) ^ 2; ring
        rw [hfun] at hmul
        exact hmul.congr_deriv (by ring)
      have hdiv := hsq.div_const (8 * r)
      have hsub := (hd_lin.sub hdiv).const_mul L
      apply hsub.congr_deriv
      field_simp [hr.ne']
      ring
    exact (((hd1.sub hd2).sub hd_phi).sub (((hnx.1 t).add (hny.1 t)).const_mul M)).deriv
  have hdd_val : HasDerivAt
      (fun t => fderiv ℝ v (x + t • u₁) u₁ - fderiv ℝ v (y + t • (-u₁)) (-u₁) -
        L * (2 - (d + 2 * t) / (2 * r)) -
        M * ((2 * inner ℝ (x - x₀) u₁ + 2 * t) + (2 * inner ℝ (y - x₀) (-u₁) + 2 * t)))
      (iteratedFDeriv ℝ 2 v x ![u₁, u₁] - iteratedFDeriv ℝ 2 v y ![u₁, u₁] + L / r - 4 * M)
      0 := by
    have h1 := line_second_deriv hvx_cd u₁
    have h2 := line_second_deriv_neg hvy_cd u₁
    have hphi2 : HasDerivAt (fun t : ℝ => L * (2 - (d + 2 * t) / (2 * r))) (-L / r) 0 := by
      have hl : HasDerivAt (fun t : ℝ => d + 2 * t) 2 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add d)
      have hsub := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub (hl.div_const (2 * r))).const_mul L
      apply hsub.congr_deriv
      field_simp [hr.ne']
      ring
    have h3 := (hnx.2.add hny.2).const_mul M
    exact (((h1.sub h2).sub hphi2).sub h3).congr_deriv (by ring)
  have hdd_eq : deriv (deriv h₀) 0 =
      iteratedFDeriv ℝ 2 v x ![u₁, u₁] - iteratedFDeriv ℝ 2 v y ![u₁, u₁] + L / r - 4 * M := by
    rw [hderiv_ev.deriv_eq, hdd_val.deriv]
  linarith

private lemma ishii_lions_one_sided {v : ℝ^9 → ℝ} {x₀ : ℝ^9} {r B A : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hv : ContDiffOn ℝ 2 v (Metric.ball x₀ (2 * r)))
    (hbnd : ∀ x ∈ Metric.ball x₀ (2 * r), |v x| ≤ B)
    (hlap : ∀ x ∈ Metric.ball x₀ (2 * r), |(Δ v) x| ≤ A) :
    ∀ y ∈ Metric.closedBall x₀ r, v x₀ - v y ≤ lipConst r B A * ‖x₀ - y‖ := by
  let M : ℝ := (2 * B + 1) / r ^ 2
  let L : ℝ := r * (36 * M + 2 * A + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  let Φ : ℝ^9 × ℝ^9 → ℝ := fun p =>
    v p.1 - v p.2 - L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) -
      M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)
  let K : Set (ℝ^9 × ℝ^9) := Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r
  have hK_sub : ∀ p ∈ K, p.1 ∈ Metric.ball x₀ (2 * r) ∧ p.2 ∈ Metric.ball x₀ (2 * r) := by
    intro p hp
    have h1 : ‖p.1 - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1
    have h2 : ‖p.2 - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith,
           by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  have hK_comp : IsCompact K := (isCompact_closedBall x₀ r).prod (isCompact_closedBall x₀ r)
  have hK_ne : K.Nonempty := ⟨(x₀, x₀), Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self hr.le⟩
  have hv_cont : ContinuousOn v (Metric.closedBall x₀ r) :=
    hv.continuousOn.mono fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
  have hΦ_cont : ContinuousOn Φ K := by
    have h1 : ContinuousOn (fun p : ℝ^9 × ℝ^9 => v p.1) K :=
      hv_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : ℝ^9 × ℝ^9 => v p.2) K :=
      hv_cont.comp continuous_snd.continuousOn (fun p hp => hp.2)
    have h3 : ContinuousOn (fun p : ℝ^9 × ℝ^9 =>
        L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) +
          M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)) K := by
      fun_prop
    have hsub : Φ = fun p => (v p.1 - v p.2) -
        (L * (‖p.1 - p.2‖ - ‖p.1 - p.2‖ ^ 2 / (8 * r)) +
          M * (‖p.1 - x₀‖ ^ 2 + ‖p.2 - x₀‖ ^ 2)) := by
      funext p; dsimp [Φ]; ring
    rw [hsub]
    exact (h1.sub h2).sub h3
  have hΦ_nonpos : ∀ p ∈ K, Φ p ≤ 0 := by
    obtain ⟨p, hpK, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont
    intro q hq
    refine (hp_max hq).trans ?_
    by_contra! hpos
    rcases p with ⟨x, y⟩
    have hx_ball : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hpK.1
    have hy_ball : ‖y - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hpK.2
    have hxy_le : ‖x - y‖ ≤ 2 * r := by
      have htri : x - y = (x - x₀) - (y - x₀) := by abel
      rw [htri]
      linarith [norm_sub_le (x - x₀) (y - x₀)]
    have hphi_nonneg : 0 ≤ ‖x - y‖ - ‖x - y‖ ^ 2 / (8 * r) := by
      have h1 : ‖x - y‖ ^ 2 ≤ 2 * r * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      have h2 : ‖x - y‖ ^ 2 / (8 * r) ≤ ‖x - y‖ / 4 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * r) (by norm_num : (0 : ℝ) < 4)]
        linarith
      linarith [norm_nonneg (x - y)]
    have hvx : |v x| ≤ B := hbnd x (hK_sub (x, y) hpK).1
    have hvy : |v y| ≤ B := hbnd y (hK_sub (x, y) hpK).2
    have hvdiff : v x - v y ≤ 2 * B := by linarith [(abs_le.mp hvx).2, (abs_le.mp hvy).1]
    have hx_lt : ‖x - x₀‖ < r := by
      by_contra! hge
      have hsq : r ^ 2 ≤ ‖x - x₀‖ ^ 2 := by nlinarith
      have hpen : 2 * B + 1 ≤ M * (‖x - x₀‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
        have hMr : M * r ^ 2 = 2 * B + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
        nlinarith [sq_nonneg ‖y - x₀‖]
      dsimp [Φ] at hpos
      nlinarith [mul_nonneg hL.le hphi_nonneg]
    have hy_lt : ‖y - x₀‖ < r := by
      by_contra! hge
      have hsq : r ^ 2 ≤ ‖y - x₀‖ ^ 2 := by nlinarith
      have hpen : 2 * B + 1 ≤ M * (‖x - x₀‖ ^ 2 + ‖y - x₀‖ ^ 2) := by
        have hMr : M * r ^ 2 = 2 * B + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')
        nlinarith [sq_nonneg ‖x - x₀‖]
      dsimp [Φ] at hpos
      nlinarith [mul_nonneg hL.le hphi_nonneg]
    have hne : x ≠ y := by
      intro heq
      subst heq
      dsimp [Φ] at hpos
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, zero_sub] at hpos
      nlinarith [sq_nonneg ‖x - x₀‖]
    let d : ℝ := ‖x - y‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let u₁ : ℝ^9 := d⁻¹ • (x - y)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp [u₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
    obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first u₁ hu₁
    have hvx_cd : ContDiffAt ℝ 2 v x :=
      hv.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub (x, y) hpK).1)
    have hvy_cd : ContDiffAt ℝ 2 v y :=
      hv.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub (x, y) hpK).2)
    have h_other : ∀ i : Fin 9, i ≠ 0 →
        iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M ≤ 0 :=
      fun i _ => ishii_lions_other_dir hvx_cd hvy_cd hx_lt hy_lt (b.orthonormal.norm_eq_one i) hp_max
    have h_zero :
        iteratedFDeriv ℝ 2 v x ![b 0, b 0] - iteratedFDeriv ℝ 2 v y ![b 0, b 0] +
          L / r - 4 * M ≤ 0 := by
      rw [hb0]
      exact ishii_lions_main_dir hr hvx_cd hvy_cd hx_lt hy_lt hne hp_max
    have hsum : (∑ i : Fin 9,
        (iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M)) +
        L / r ≤ 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin 9 => iteratedFDeriv ℝ 2 v x ![b i, b i] -
          iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M)
        (Finset.mem_univ (0 : Fin 9))
      have herase : ∑ i ∈ Finset.univ.erase (0 : Fin 9),
          (iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M) ≤ 0 :=
        Finset.sum_nonpos fun i hi => h_other i (Finset.ne_of_mem_erase hi)
      linarith
    have hLx : (Δ v) x = ∑ i : Fin 9, iteratedFDeriv ℝ 2 v x ![b i, b i] :=
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v b) x
    have hLy : (Δ v) y = ∑ i : Fin 9, iteratedFDeriv ℝ 2 v y ![b i, b i] :=
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v b) y
    have hsum_simp : (∑ i : Fin 9,
        (iteratedFDeriv ℝ 2 v x ![b i, b i] - iteratedFDeriv ℝ 2 v y ![b i, b i] - 4 * M)) =
        (Δ v) x - (Δ v) y - 36 * M := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [hLx, hLy]
      ring
    rw [hsum_simp] at hsum
    have hlapx := hlap x (hK_sub (x, y) hpK).1
    have hlapy := hlap y (hK_sub (x, y) hpK).2
    have hLr : L / r = 36 * M + 2 * A + 1 := mul_div_cancel_left₀ _ hr.ne'
    linarith [(abs_le.mp hlapx).1, (abs_le.mp hlapy).2]
  intro y hy
  have hle := hΦ_nonpos (x₀, y) ⟨Metric.mem_closedBall_self hr.le, hy⟩
  dsimp [Φ] at hle
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hle
  have hy_norm : ‖y - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hsym : ‖y - x₀‖ = ‖x₀ - y‖ := norm_sub_rev y x₀
  have hsq_le : ‖y - x₀‖ ^ 2 ≤ r * ‖x₀ - y‖ := by
    rw [hsym] at hy_norm ⊢
    nlinarith [norm_nonneg (x₀ - y)]
  have hnonneg : 0 ≤ ‖x₀ - y‖ ^ 2 / (8 * r) := by positivity
  change v x₀ - v y ≤ (L + M * r) * ‖x₀ - y‖
  nlinarith [mul_nonneg hL.le hnonneg, mul_le_mul_of_nonneg_left hsq_le hM.le]

private lemma ishii_lions_lip {v : ℝ^9 → ℝ} {x₀ : ℝ^9} {r B A : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hv : ContDiffOn ℝ 2 v (Metric.ball x₀ (2 * r)))
    (hbnd : ∀ x ∈ Metric.ball x₀ (2 * r), |v x| ≤ B)
    (hlap : ∀ x ∈ Metric.ball x₀ (2 * r), |(Δ v) x| ≤ A) :
    ∀ y ∈ Metric.closedBall x₀ r, |v x₀ - v y| ≤ lipConst r B A * ‖x₀ - y‖ := by
  intro y hy
  have h1 := ishii_lions_one_sided hr hB hA hv hbnd hlap y hy
  have hneg_lap : ∀ x ∈ Metric.ball x₀ (2 * r), |(Δ (-v)) x| ≤ A := by
    intro x hx
    have hcd : ContDiffAt ℝ 2 v x := hv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hne : (Δ (-v)) x = -((Δ v) x) := by
      have hsm := laplacian_smul (-1 : ℝ) hcd
      have hfun : (-1 : ℝ) • v = -v := by funext z; simp
      rw [hfun] at hsm
      simpa using hsm
    rw [hne, abs_neg]
    exact hlap x hx
  have h2 := ishii_lions_one_sided hr hB hA hv.neg
    (fun x hx => by simpa using hbnd x hx) hneg_lap y hy
  exact abs_le.mpr ⟨by linarith [show (-v) x₀ - (-v) y = -(v x₀ - v y) by simp; ring], h1⟩

end IshiiLions

section CoupledBootstrap

private noncomputable def L1 (r : ℝ) : ℝ := lipConst r 1 6
private noncomputable def L2 (r : ℝ) : ℝ := lipConst r (L1 r) (5 * L1 r)
private noncomputable def L3 (r : ℝ) : ℝ := lipConst r (L2 r) (5 * L2 r + 6 * (L1 r) ^ 2)

private lemma L1_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ L1 r :=
  lipConst_nonneg hr (by norm_num) (by norm_num)

private lemma L2_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ L2 r :=
  lipConst_nonneg hr (L1_nonneg hr) (by linarith [L1_nonneg hr])

private lemma L3_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ L3 r :=
  lipConst_nonneg hr (L2_nonneg hr) (by nlinarith [L1_nonneg hr, L2_nonneg hr])

private lemma laplacian_shift_eq {v : ℝ^9 → ℝ} (c x : ℝ^9) :
    (Δ (fun y => v (y + c))) x = (Δ v) (x + c) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

private lemma ball_subset_shift {x : ℝ^9} {ρ r : ℝ} (hx : ‖x‖ < ρ) :
    Metric.ball x r ⊆ Metric.ball 0 (ρ + r) := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa using norm_add_le (z - x) x
  linarith

private lemma stage1_lip {w : ℕ → ℝ^9 → ℝ} {R ρ r : ℝ}
    (hr : 0 < r) (hρR : ρ + 8 * r ≤ R)
    (hw_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R))
    (hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1)
    (hw_pde : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
      -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3) :
    ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → ∀ y : ℝ^9, ‖y - x‖ ≤ r →
      |w (n + 1) x - w (n + 1) y| ≤ L1 r * ‖x - y‖ := by
  intro n x hx y hy
  have hsub : Metric.ball x (2 * r) ⊆ Metric.ball 0 R :=
    (ball_subset_shift (r := 2 * r) hx).trans (Metric.ball_subset_ball (by linarith))
  refine ishii_lions_lip hr (by norm_num) (by norm_num) ((hw_reg (n + 1)).mono hsub) ?_ ?_ y ?_
  · intro z hz
    exact hw_bd (n + 1) z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz)
  · intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hsub hz
    have hb1 : |w (n + 1) z| ≤ 1 := hw_bd (n + 1) z hzR
    have hb0 : |w n z| ≤ 1 := hw_bd n z hzR
    have hp := hw_pde n z hzR
    have hΔ : (Δ (w (n + 1))) z = 2 * w (n + 1) z - 3 * w n z + (w n z) ^ 3 := by linarith
    rw [hΔ]
    have hcu : |(w n z) ^ 3| ≤ 1 := by
      rw [abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg (w n z)) hb0 3
    have h1 := abs_add_le (2 * w (n + 1) z - 3 * w n z) ((w n z) ^ 3)
    have h2 := abs_sub (2 * w (n + 1) z) (3 * w n z)
    have h3 : |2 * w (n + 1) z| ≤ 2 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have h4 : |3 * w n z| ≤ 3 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy

private lemma stage1_diffQ {w : ℕ → ℝ^9 → ℝ} {R ρ r : ℝ}
    (hr : 0 < r) (hρR : ρ + 8 * r ≤ R)
    (hw_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R))
    (hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1)
    (hw_pde : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
      -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3)
    (e : ℝ^9) (he : ‖e‖ = 1) (h : ℝ) (hh : 0 < h) (hhr : h ≤ r) :
    let D₁ := fun (v : ℝ^9 → ℝ) (x : ℝ^9) => h⁻¹ * (v (x + h • e) - v x)
    (∀ n : ℕ, ContDiffOn ℝ 2 (D₁ (w (n + 1))) (Metric.ball 0 (ρ + 6 * r))) ∧
    (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |D₁ (w (n + 1)) x| ≤ L1 r) ∧
    (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r →
      (Δ (D₁ (w (n + 2)))) x = 2 * D₁ (w (n + 2)) x +
        ((w (n + 1) (x + h • e)) ^ 2 + w (n + 1) (x + h • e) * w (n + 1) x +
          (w (n + 1) x) ^ 2 - 3) * D₁ (w (n + 1)) x) ∧
    (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |(Δ (D₁ (w (n + 2)))) x| ≤ 5 * L1 r) := by
  intro D₁
  have hS1 := stage1_lip hr hρR hw_reg hw_bd hw_pde
  have hshift_sub : ∀ x ∈ Metric.ball (0 : ℝ^9) (ρ + 6 * r), x + h • e ∈ Metric.ball 0 R := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have h1 := norm_add_le x (h • e)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hh] at h1
    linarith
  have hcd_D1 : ∀ n : ℕ, ContDiffOn ℝ 2 (D₁ (w (n + 1))) (Metric.ball 0 (ρ + 6 * r)) := fun n =>
    contDiffOn_const.mul
      (((hw_reg (n + 1)).comp (contDiffOn_id.add contDiffOn_const) hshift_sub).sub
        ((hw_reg (n + 1)).mono (Metric.ball_subset_ball (by linarith))))
  have hbd_D1 : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |D₁ (w (n + 1)) x| ≤ L1 r := by
    intro n x hx
    have hnorm : ‖(x + h • e) - x‖ = h := by
      rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hlip := hS1 n x hx (x + h • e) (by linarith)
    have hrev : ‖x - (x + h • e)‖ = h := by rw [norm_sub_rev, hnorm]
    rw [hrev] at hlip
    dsimp [D₁]
    rw [abs_mul, abs_inv, abs_of_pos hh, abs_sub_comm]
    calc h⁻¹ * |w (n + 1) x - w (n + 1) (x + h • e)| ≤ h⁻¹ * (L1 r * h) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hh.le)
      _ = L1 r := by field_simp [hh.ne']
  have hlap_D1 : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r →
      (Δ (D₁ (w (n + 2)))) x = 2 * D₁ (w (n + 2)) x +
        ((w (n + 1) (x + h • e)) ^ 2 + w (n + 1) (x + h • e) * w (n + 1) x +
          (w (n + 1) x) ^ 2 - 3) * D₁ (w (n + 1)) x := by
    intro n x hx
    have hx_mem : x ∈ Metric.ball (0 : ℝ^9) (ρ + 6 * r) := by rwa [Metric.mem_ball, dist_zero_right]
    have hcd_shift : ContDiffOn ℝ 2 (fun y => w (n + 2) (y + h • e)) (Metric.ball 0 (ρ + 6 * r)) :=
      (hw_reg (n + 2)).comp (contDiffOn_id.add contDiffOn_const) hshift_sub
    have hcd1 : ContDiffAt ℝ 2 (fun y => w (n + 2) (y + h • e)) x :=
      hcd_shift.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
    have hcd2 : ContDiffAt ℝ 2 (w (n + 2)) x :=
      ((hw_reg (n + 2)).mono (Metric.ball_subset_ball (by linarith))).contDiffAt
        (Metric.isOpen_ball.mem_nhds hx_mem)
    have hsub_cd : ContDiffAt ℝ 2 ((fun y => w (n + 2) (y + h • e)) - w (n + 2)) x := hcd1.sub hcd2
    change (Δ (h⁻¹ • ((fun y => w (n + 2) (y + h • e)) - w (n + 2)))) x = _
    rw [laplacian_smul h⁻¹ hsub_cd, hcd1.laplacian_sub hcd2, laplacian_shift_eq]
    have hp1 := hw_pde (n + 1) (x + h • e)
      (by simpa [Metric.mem_ball, dist_zero_right] using hshift_sub x hx_mem)
    have hp2 := hw_pde (n + 1) x (by linarith)
    change h⁻¹ * ((Δ (w (n + 2))) (x + h • e) - (Δ (w (n + 2))) x) = _
    dsimp [D₁]
    linear_combination -h⁻¹ * (hp1 - hp2)
  have hlap_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 6 * r → |(Δ (D₁ (w (n + 2)))) x| ≤ 5 * L1 r := by
    intro n x hx
    rw [hlap_D1 n x hx]
    have hx_mem : x ∈ Metric.ball (0 : ℝ^9) (ρ + 6 * r) := by rwa [Metric.mem_ball, dist_zero_right]
    have hb1 : |w (n + 1) (x + h • e)| ≤ 1 := hw_bd (n + 1) (x + h • e)
      (by simpa [Metric.mem_ball, dist_zero_right] using hshift_sub x hx_mem)
    have hb2 : |w (n + 1) x| ≤ 1 := hw_bd (n + 1) x (by linarith)
    have hP : |(w (n + 1) (x + h • e)) ^ 2 + w (n + 1) (x + h • e) * w (n + 1) x +
        (w (n + 1) x) ^ 2 - 3| ≤ 3 := by
      have s1 : (w (n + 1) (x + h • e)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have s2 : (w (n + 1) x) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb2 2
      have s3 : |w (n + 1) (x + h • e) * w (n + 1) x| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (w (n + 1) (x + h • e)), abs_nonneg (w (n + 1) x)]
      have hlo : -3 ≤ (w (n + 1) (x + h • e)) ^ 2 + w (n + 1) (x + h • e) * w (n + 1) x +
          (w (n + 1) x) ^ 2 - 3 := by
        nlinarith [sq_nonneg (w (n + 1) (x + h • e) + w (n + 1) x),
          sq_nonneg (w (n + 1) (x + h • e)), sq_nonneg (w (n + 1) x)]
      have hhi : (w (n + 1) (x + h • e)) ^ 2 + w (n + 1) (x + h • e) * w (n + 1) x +
          (w (n + 1) x) ^ 2 - 3 ≤ 0 := by
        linarith [(abs_le.mp s3).2]
      exact abs_le.mpr ⟨hlo, by linarith⟩
    have ht1 : |2 * D₁ (w (n + 2)) x| ≤ 2 * L1 r := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [hbd_D1 (n + 1) x hx]
    have ht2 : |((w (n + 1) (x + h • e)) ^ 2 + w (n + 1) (x + h • e) * w (n + 1) x +
        (w (n + 1) x) ^ 2 - 3) * D₁ (w (n + 1)) x| ≤ 3 * L1 r := by
      rw [abs_mul]
      exact mul_le_mul hP (hbd_D1 n x hx) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨hcd_D1, hbd_D1, hlap_D1, hlap_bd⟩

private lemma stage2_lip {w : ℕ → ℝ^9 → ℝ} {R ρ r : ℝ}
    (hr : 0 < r) (hρR : ρ + 8 * r ≤ R)
    (hw_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R))
    (hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1)
    (hw_pde : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
      -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3)
    (e : ℝ^9) (he : ‖e‖ = 1) (h : ℝ) (hh : 0 < h) (hhr : h ≤ r) :
    let D₁ := fun (v : ℝ^9 → ℝ) (x : ℝ^9) => h⁻¹ * (v (x + h • e) - v x)
    ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 4 * r → ∀ y : ℝ^9, ‖y - x‖ ≤ r →
      |D₁ (w (n + 2)) x - D₁ (w (n + 2)) y| ≤ L2 r * ‖x - y‖ := by
  intro D₁ n x hx y hy
  obtain ⟨hcd_D1, hbd_D1, _, hlap_bd⟩ := stage1_diffQ hr hρR hw_reg hw_bd hw_pde e he h hh hhr
  have hsub : Metric.ball x (2 * r) ⊆ Metric.ball 0 (ρ + 6 * r) :=
    (ball_subset_shift (r := 2 * r) hx).trans (Metric.ball_subset_ball (by linarith))
  exact ishii_lions_lip hr (L1_nonneg hr) (by linarith [L1_nonneg hr])
    ((hcd_D1 (n + 1)).mono hsub)
    (fun z hz => hbd_D1 (n + 1) z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    (fun z hz => hlap_bd n z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)

private lemma stage3_diffQ {w : ℕ → ℝ^9 → ℝ} {R ρ r : ℝ}
    (hr : 0 < r) (hρR : ρ + 8 * r ≤ R)
    (hw_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R))
    (hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1)
    (hw_pde : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
      -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3)
    (e₁ e₂ : ℝ^9) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₁r : h₁ ≤ r) (hh₂ : 0 < h₂) (hh₂r : h₂ ≤ r) :
    let D₁ := fun (v : ℝ^9 → ℝ) (x : ℝ^9) => h₁⁻¹ * (v (x + h₁ • e₁) - v x)
    let D₂ := fun (v : ℝ^9 → ℝ) (x : ℝ^9) => h₂⁻¹ * (D₁ v (x + h₂ • e₂) - D₁ v x)
    (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 4 * r → |D₂ (w (n + 2)) x| ≤ L2 r) ∧
    (∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 2 * r → ∀ y : ℝ^9, ‖y - x‖ ≤ r →
      |D₂ (w (n + 3)) x - D₂ (w (n + 3)) y| ≤ L3 r * ‖x - y‖) := by
  intro D₁ D₂
  have hS1 := stage1_lip hr hρR hw_reg hw_bd hw_pde
  obtain ⟨hcd_D1, hbd_D1, hlap_D1, _⟩ := stage1_diffQ hr hρR hw_reg hw_bd hw_pde e₁ he₁ h₁ hh₁ hh₁r
  have hS2 := stage2_lip hr hρR hw_reg hw_bd hw_pde e₁ he₁ h₁ hh₁ hh₁r
  have hshift2 : ∀ x ∈ Metric.ball (0 : ℝ^9) (ρ + 4 * r),
      x + h₂ • e₂ ∈ Metric.ball 0 (ρ + 6 * r) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have h1 := norm_add_le x (h₂ • e₂)
    rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
    linarith
  have hbd_D2 : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < ρ + 4 * r → |D₂ (w (n + 2)) x| ≤ L2 r := by
    intro n x hx
    have hnorm : ‖(x + h₂ • e₂) - x‖ = h₂ := by
      rw [add_sub_cancel_left, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂]
    have hlip := hS2 n x hx (x + h₂ • e₂) (by linarith)
    have hrev : ‖x - (x + h₂ • e₂)‖ = h₂ := by rw [norm_sub_rev, hnorm]
    rw [hrev] at hlip
    dsimp [D₂]
    rw [abs_mul, abs_inv, abs_of_pos hh₂, abs_sub_comm]
    calc h₂⁻¹ * |D₁ (w (n + 2)) x - D₁ (w (n + 2)) (x + h₂ • e₂)| ≤ h₂⁻¹ * (L2 r * h₂) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hh₂.le)
      _ = L2 r := by field_simp [hh₂.ne']
  refine ⟨hbd_D2, fun n x hx y hy => ?_⟩
  have hcd_D1_shift : ContDiffOn ℝ 2 (fun z => D₁ (w (n + 3)) (z + h₂ • e₂))
      (Metric.ball 0 (ρ + 4 * r)) :=
    (hcd_D1 (n + 2)).comp (contDiffOn_id.add contDiffOn_const) hshift2
  have hcd_D1_sub : ContDiffOn ℝ 2 (D₁ (w (n + 3))) (Metric.ball 0 (ρ + 4 * r)) :=
    (hcd_D1 (n + 2)).mono (Metric.ball_subset_ball (by linarith))
  have hcd_D2 : ContDiffOn ℝ 2 (D₂ (w (n + 3))) (Metric.ball 0 (ρ + 4 * r)) :=
    contDiffOn_const.mul (hcd_D1_shift.sub hcd_D1_sub)
  have hlap_D2 : ∀ z : ℝ^9, ‖z‖ < ρ + 4 * r →
      |(Δ (D₂ (w (n + 3)))) z| ≤ 5 * L2 r + 6 * (L1 r) ^ 2 := by
    intro z hz
    have hz_mem : z ∈ Metric.ball (0 : ℝ^9) (ρ + 4 * r) := by rwa [Metric.mem_ball, dist_zero_right]
    have hcd1 : ContDiffAt ℝ 2 (fun y => D₁ (w (n + 3)) (y + h₂ • e₂)) z :=
      hcd_D1_shift.contDiffAt (Metric.isOpen_ball.mem_nhds hz_mem)
    have hcd2 : ContDiffAt ℝ 2 (D₁ (w (n + 3))) z :=
      hcd_D1_sub.contDiffAt (Metric.isOpen_ball.mem_nhds hz_mem)
    have hsub_cd : ContDiffAt ℝ 2 ((fun y => D₁ (w (n + 3)) (y + h₂ • e₂)) - D₁ (w (n + 3))) z :=
      hcd1.sub hcd2
    have hz2 : ‖z + h₂ • e₂‖ < ρ + 6 * r := by
      simpa [Metric.mem_ball, dist_zero_right] using hshift2 z hz_mem
    have hz1 : ‖z + h₁ • e₁‖ < ρ + 6 * r := by
      have h1 := norm_add_le z (h₁ • e₁)
      rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_of_pos hh₁] at h1
      linarith
    have hz12 : ‖z + h₂ • e₂ + h₁ • e₁‖ < R := by
      have h1 := norm_add_le (z + h₂ • e₂) (h₁ • e₁)
      rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_of_pos hh₁] at h1
      linarith
    let a₁ := w (n + 2) (z + h₂ • e₂ + h₁ • e₁)
    let a₀ := w (n + 2) (z + h₁ • e₁)
    let b₁ := w (n + 2) (z + h₂ • e₂)
    let b₀ := w (n + 2) z
    let P₁ := a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 - 3
    let P₀ := a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2 - 3
    have hΔ : (Δ (D₂ (w (n + 3)))) z =
        2 * D₂ (w (n + 3)) z + (P₁ * D₂ (w (n + 2)) z + h₂⁻¹ * (P₁ - P₀) * D₁ (w (n + 2)) z) := by
      change (Δ (h₂⁻¹ • ((fun y => D₁ (w (n + 3)) (y + h₂ • e₂)) - D₁ (w (n + 3))))) z = _
      rw [laplacian_smul h₂⁻¹ hsub_cd, hcd1.laplacian_sub hcd2, laplacian_shift_eq]
      have h1 := hlap_D1 (n + 1) (z + h₂ • e₂) hz2
      have h2 := hlap_D1 (n + 1) z (by linarith)
      change h₂⁻¹ * ((Δ (D₁ (w (n + 3)))) (z + h₂ • e₂) - (Δ (D₁ (w (n + 3)))) z) = _
      change (Δ (D₁ (w (n + 3)))) (z + h₂ • e₂) =
        2 * D₁ (w (n + 3)) (z + h₂ • e₂) + P₁ * D₁ (w (n + 2)) (z + h₂ • e₂) at h1
      change (Δ (D₁ (w (n + 3)))) z =
        2 * D₁ (w (n + 3)) z + P₀ * D₁ (w (n + 2)) z at h2
      rw [h1, h2]
      dsimp [D₂]
      ring
    have ha₁ : |a₁| ≤ 1 := hw_bd (n + 2) _ hz12
    have ha₀ : |a₀| ≤ 1 := hw_bd (n + 2) _ (by linarith)
    have hb₁ : |b₁| ≤ 1 := hw_bd (n + 2) _ (by linarith)
    have hb₀ : |b₀| ≤ 1 := hw_bd (n + 2) _ (by linarith)
    have hP1 : |P₁| ≤ 3 := by
      have s1 : a₁ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a₁) ha₁ 2
      have s2 : b₁ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b₁) hb₁ 2
      have s3 : |a₁ * b₁| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg b₁]
      exact abs_le.mpr ⟨by dsimp [P₁]; nlinarith [sq_nonneg (a₁ + b₁), sq_nonneg a₁, sq_nonneg b₁],
        by dsimp [P₁]; linarith [(abs_le.mp s3).2]⟩
    have hda : |a₁ - a₀| ≤ L1 r * h₂ := by
      have hdiff : (z + h₂ • e₂ + h₁ • e₁) - (z + h₁ • e₁) = h₂ • e₂ := by abel
      have hnorm : ‖(z + h₂ • e₂ + h₁ • e₁) - (z + h₁ • e₁)‖ = h₂ := by
        rw [hdiff, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂]
      have hrev : ‖(z + h₁ • e₁) - (z + h₂ • e₂ + h₁ • e₁)‖ = h₂ := by rw [norm_sub_rev, hnorm]
      have hlip := hS1 (n + 1) (z + h₁ • e₁) hz1 (z + h₂ • e₂ + h₁ • e₁) (by linarith)
      rw [hrev, abs_sub_comm] at hlip
      exact hlip
    have hdb : |b₁ - b₀| ≤ L1 r * h₂ := by
      have hnorm : ‖(z + h₂ • e₂) - z‖ = h₂ := by
        rw [add_sub_cancel_left, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂]
      have hrev : ‖z - (z + h₂ • e₂)‖ = h₂ := by rw [norm_sub_rev, hnorm]
      have hlip := hS1 (n + 1) z (by linarith) (z + h₂ • e₂) (by linarith)
      rw [hrev, abs_sub_comm] at hlip
      exact hlip
    have hPdiff : |P₁ - P₀| ≤ 6 * L1 r * h₂ := by
      have hfac : P₁ - P₀ =
          (a₁ + a₀) * (a₁ - a₀) + a₁ * (b₁ - b₀) + (a₁ - a₀) * b₀ + (b₁ + b₀) * (b₁ - b₀) := by
        dsimp [P₁, P₀]; ring
      rw [hfac]
      have h1 : |(a₁ + a₀) * (a₁ - a₀)| ≤ 2 * |a₁ - a₀| := by
        rw [abs_mul]
        have : |a₁ + a₀| ≤ 2 := (abs_add_le a₁ a₀).trans (by linarith)
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      have h2 : |a₁ * (b₁ - b₀)| ≤ |b₁ - b₀| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right ha₁ (abs_nonneg (b₁ - b₀))
      have h3 : |(a₁ - a₀) * b₀| ≤ |a₁ - a₀| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left hb₀ (abs_nonneg (a₁ - a₀))
      have h4 : |(b₁ + b₀) * (b₁ - b₀)| ≤ 2 * |b₁ - b₀| := by
        rw [abs_mul]
        have : |b₁ + b₀| ≤ 2 := (abs_add_le b₁ b₀).trans (by linarith)
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      have ht1 := abs_add_le
        ((a₁ + a₀) * (a₁ - a₀) + a₁ * (b₁ - b₀) + (a₁ - a₀) * b₀) ((b₁ + b₀) * (b₁ - b₀))
      have ht2 := abs_add_le
        ((a₁ + a₀) * (a₁ - a₀) + a₁ * (b₁ - b₀)) ((a₁ - a₀) * b₀)
      have ht3 := abs_add_le ((a₁ + a₀) * (a₁ - a₀)) (a₁ * (b₁ - b₀))
      linarith
    have hterm0 : |2 * D₂ (w (n + 3)) z| ≤ 2 * L2 r := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [hbd_D2 (n + 1) z hz]
    have hterm1 : |P₁ * D₂ (w (n + 2)) z| ≤ 3 * L2 r := by
      rw [abs_mul]
      exact mul_le_mul hP1 (hbd_D2 n z hz) (abs_nonneg _) (by norm_num)
    have hterm2 : |h₂⁻¹ * (P₁ - P₀) * D₁ (w (n + 2)) z| ≤ 6 * (L1 r) ^ 2 := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hh₂]
      have hq : h₂⁻¹ * |P₁ - P₀| ≤ 6 * L1 r := by
        calc h₂⁻¹ * |P₁ - P₀| ≤ h₂⁻¹ * (6 * L1 r * h₂) :=
              mul_le_mul_of_nonneg_left hPdiff (inv_nonneg.mpr hh₂.le)
          _ = 6 * L1 r := by field_simp [hh₂.ne']
      have hD1z : |D₁ (w (n + 2)) z| ≤ L1 r := hbd_D1 (n + 1) z (by linarith)
      calc h₂⁻¹ * |P₁ - P₀| * |D₁ (w (n + 2)) z| ≤ (6 * L1 r) * L1 r :=
            mul_le_mul hq hD1z (abs_nonneg _) (by linarith [L1_nonneg hr])
        _ = 6 * (L1 r) ^ 2 := by ring
    rw [hΔ]
    have ha := abs_add_le (2 * D₂ (w (n + 3)) z)
      (P₁ * D₂ (w (n + 2)) z + h₂⁻¹ * (P₁ - P₀) * D₁ (w (n + 2)) z)
    have hb := abs_add_le (P₁ * D₂ (w (n + 2)) z) (h₂⁻¹ * (P₁ - P₀) * D₁ (w (n + 2)) z)
    linarith
  have hsub : Metric.ball x (2 * r) ⊆ Metric.ball 0 (ρ + 4 * r) :=
    (ball_subset_shift (r := 2 * r) hx).trans (Metric.ball_subset_ball (by linarith))
  exact ishii_lions_lip hr (L2_nonneg hr) (by nlinarith [L1_nonneg hr, L2_nonneg hr])
    (hcd_D2.mono hsub)
    (fun z hz => hbd_D2 (n + 1) z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    (fun z hz => hlap_D2 z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)

private lemma stage_bounds {w : ℕ → ℝ^9 → ℝ} {R ρ r : ℝ}
    (hr : 0 < r) (hρR : ρ + 8 * r ≤ R)
    (hw_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R))
    (hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1)
    (hw_pde : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
      -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3)
    (n : ℕ) :
    (∀ x y : ℝ^9, ‖x‖ < ρ + 2 * r → ‖y - x‖ ≤ r → |w (n + 3) x - w (n + 3) y| ≤ L1 r * ‖x - y‖) ∧
    (∀ e : ℝ^9, ‖e‖ = 1 → ∀ x : ℝ^9, ‖x‖ < ρ + 2 * r → |fderiv ℝ (w (n + 3)) x e| ≤ L1 r) ∧
    (∀ e : ℝ^9, ‖e‖ = 1 → ∀ x y : ℝ^9, ‖x‖ < ρ + 2 * r → ‖y - x‖ ≤ r →
      |fderiv ℝ (w (n + 3)) x e - fderiv ℝ (w (n + 3)) y e| ≤ L2 r * ‖x - y‖) ∧
    (∀ e₁ e₂ : ℝ^9, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ∀ x : ℝ^9, ‖x‖ < ρ + 2 * r →
      |fderiv ℝ (fderiv ℝ (w (n + 3))) x e₂ e₁| ≤ L2 r) ∧
    (∀ e₁ e₂ : ℝ^9, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ∀ x y : ℝ^9, ‖x‖ < ρ + 2 * r → ‖y - x‖ ≤ r →
      |fderiv ℝ (fderiv ℝ (w (n + 3))) x e₂ e₁ - fderiv ℝ (fderiv ℝ (w (n + 3))) y e₂ e₁| ≤
        L3 r * ‖x - y‖) := by
  have htend_d1 : ∀ (e : ℝ^9) (x : ℝ^9), ‖x‖ < R →
      Tendsto (fun h : ℝ => h⁻¹ * (w (n + 3) (x + h • e) - w (n + 3) x))
        (𝓝[>] 0) (𝓝 (fderiv ℝ (w (n + 3)) x e)) := by
    intro e x hx
    have hcd : ContDiffAt ℝ 2 (w (n + 3)) x :=
      (hw_reg (n + 3)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hx))
    have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
    have hfd : HasFDerivAt (w (n + 3)) (fderiv ℝ (w (n + 3)) x) (x + (0 : ℝ) • e) := by
      simpa using (hcd.differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => w (n + 3) (x + s • e)) (fderiv ℝ (w (n + 3)) x e) 0 :=
      hfd.comp_hasDerivAt 0 hl
    simpa [smul_eq_mul, zero_smul, add_zero] using hd.tendsto_slope_zero_right
  have htend_d2 : ∀ (e₁ e₂ : ℝ^9) (x : ℝ^9), ‖x‖ < R →
      Tendsto (fun h₂ : ℝ =>
          h₂⁻¹ * (fderiv ℝ (w (n + 3)) (x + h₂ • e₂) e₁ - fderiv ℝ (w (n + 3)) x e₁))
        (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ (w (n + 3))) x e₂ e₁)) := by
    intro e₁ e₂ x hx
    have hcd : ContDiffAt ℝ 2 (w (n + 3)) x :=
      (hw_reg (n + 3)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hx))
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (w (n + 3))) x := hcd.fderiv_right (by norm_num)
    have hl : HasDerivAt (fun s : ℝ => x + s • e₂) e₂ 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add x)
    have hfd1 : HasFDerivAt (fderiv ℝ (w (n + 3))) (fderiv ℝ (fderiv ℝ (w (n + 3))) x)
        (x + (0 : ℝ) • e₂) := by
      simpa using (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => fderiv ℝ (w (n + 3)) (x + s • e₂))
        (fderiv ℝ (fderiv ℝ (w (n + 3))) x e₂) 0 := hfd1.comp_hasDerivAt 0 hl
    have hd0 := hline.clm_apply (hasDerivAt_const (0 : ℝ) e₁)
    have hd : HasDerivAt (fun s : ℝ => fderiv ℝ (w (n + 3)) (x + s • e₂) e₁)
        (fderiv ℝ (fderiv ℝ (w (n + 3))) x e₂ e₁) 0 := by
      simpa only [map_zero, add_zero] using hd0
    simpa [smul_eq_mul, zero_smul, add_zero] using hd.tendsto_slope_zero_right
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ r :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hr))
  refine ⟨fun x y hx hy =>
      stage1_lip hr hρR hw_reg hw_bd hw_pde (n + 2) x (by linarith) y hy, ?_, ?_, ?_, ?_⟩
  · intro e he x hx
    refine le_of_tendsto (htend_d1 e x (by linarith)).abs ?_
    filter_upwards [hsmall] with h ⟨hh, hhr⟩
    exact (stage1_diffQ hr hρR hw_reg hw_bd hw_pde e he h hh hhr).2.1 (n + 2) x (by linarith)
  · intro e he x y hx hy
    have hyR : ‖y‖ < R := by
      have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      linarith
    refine le_of_tendsto ((htend_d1 e x (by linarith)).sub (htend_d1 e y hyR)).abs ?_
    filter_upwards [hsmall] with h ⟨hh, hhr⟩
    exact stage2_lip hr hρR hw_reg hw_bd hw_pde e he h hh hhr (n + 1) x (by linarith) y hy
  · intro e₁ e₂ he₁ he₂ x hx
    refine le_of_tendsto (htend_d2 e₁ e₂ x (by linarith)).abs ?_
    filter_upwards [hsmall] with h₂ ⟨hh₂, hh₂r⟩
    have hx2 : ‖x + h₂ • e₂‖ < R := by
      have h1 := norm_add_le x (h₂ • e₂)
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
      linarith
    have hlim1 : Tendsto (fun h₁ : ℝ =>
        h₂⁻¹ * (h₁⁻¹ * (w (n + 3) (x + h₂ • e₂ + h₁ • e₁) - w (n + 3) (x + h₂ • e₂)) -
                h₁⁻¹ * (w (n + 3) (x + h₁ • e₁) - w (n + 3) x)))
        (𝓝[>] 0) (𝓝 (h₂⁻¹ * (fderiv ℝ (w (n + 3)) (x + h₂ • e₂) e₁ - fderiv ℝ (w (n + 3)) x e₁))) :=
      ((htend_d1 e₁ (x + h₂ • e₂) hx2).sub (htend_d1 e₁ x (by linarith))).const_mul h₂⁻¹
    refine le_of_tendsto hlim1.abs ?_
    filter_upwards [hsmall] with h₁ ⟨hh₁, hh₁r⟩
    exact (stage3_diffQ hr hρR hw_reg hw_bd hw_pde e₁ e₂ he₁ he₂ h₁ h₂ hh₁ hh₁r hh₂ hh₂r).1
      (n + 1) x (by linarith)
  · intro e₁ e₂ he₁ he₂ x y hx hy
    have hy3 : ‖y‖ < ρ + 3 * r := by
      have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      linarith
    have hyR : ‖y‖ < R := by linarith
    refine le_of_tendsto ((htend_d2 e₁ e₂ x (by linarith)).sub (htend_d2 e₁ e₂ y hyR)).abs ?_
    filter_upwards [hsmall] with h₂ ⟨hh₂, hh₂r⟩
    have hx2 : ‖x + h₂ • e₂‖ < R := by
      have h1 := norm_add_le x (h₂ • e₂)
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
      linarith
    have hy2 : ‖y + h₂ • e₂‖ < R := by
      have h1 := norm_add_le y (h₂ • e₂)
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
      linarith
    have hlim1 : Tendsto (fun h₁ : ℝ =>
        h₂⁻¹ * (h₁⁻¹ * (w (n + 3) (x + h₂ • e₂ + h₁ • e₁) - w (n + 3) (x + h₂ • e₂)) -
                h₁⁻¹ * (w (n + 3) (x + h₁ • e₁) - w (n + 3) x)) -
        h₂⁻¹ * (h₁⁻¹ * (w (n + 3) (y + h₂ • e₂ + h₁ • e₁) - w (n + 3) (y + h₂ • e₂)) -
                h₁⁻¹ * (w (n + 3) (y + h₁ • e₁) - w (n + 3) y)))
        (𝓝[>] 0)
        (𝓝 (h₂⁻¹ * (fderiv ℝ (w (n + 3)) (x + h₂ • e₂) e₁ - fderiv ℝ (w (n + 3)) x e₁) -
            h₂⁻¹ * (fderiv ℝ (w (n + 3)) (y + h₂ • e₂) e₁ - fderiv ℝ (w (n + 3)) y e₁))) :=
      (((htend_d1 e₁ (x + h₂ • e₂) hx2).sub (htend_d1 e₁ x (by linarith))).const_mul h₂⁻¹).sub
        (((htend_d1 e₁ (y + h₂ • e₂) hy2).sub (htend_d1 e₁ y hyR)).const_mul h₂⁻¹)
    refine le_of_tendsto hlim1.abs ?_
    filter_upwards [hsmall] with h₁ ⟨hh₁, hh₁r⟩
    exact (stage3_diffQ hr hρR hw_reg hw_bd hw_pde e₁ e₂ he₁ he₂ h₁ h₂ hh₁ hh₁r hh₂ hh₂r).2
      n x hx y hy

end CoupledBootstrap

section DiagonalAndAssembly

private lemma exists_diag_subseq {I : Type*} [Countable I] [Nonempty I]
    (a : ℕ → I → ℝ) (B : ℝ) (hB : ∀ i : I, ∀ k : ℕ, |a k i| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : I, ∃ L : ℝ, Tendsto (fun k => a (φ k) i) atTop (𝓝 L) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  have step : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ m : ℕ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ, Tendsto (fun k => a (ψ (σ k)) (e m)) atTop (𝓝 L) := by
    intro ψ _ m
    have hmem : ∀ k : ℕ, a (ψ k) (e m) ∈ Set.Icc (-B) B := fun k => abs_le.mp (hB (e m) (ψ k))
    obtain ⟨L, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨τ, hτ, L, hlim⟩
  let nextFn : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun m ψ =>
    if h : StrictMono ψ then ψ ∘ Classical.choose (step ψ h m) else ψ
  let seq : ℕ → (ℕ → ℕ) := fun m => Nat.rec id nextFn m
  have hseq_mono : ∀ m : ℕ, StrictMono (seq m) := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih =>
      show StrictMono (nextFn m (seq m))
      dsimp [nextFn]
      rw [dif_pos ih]
      exact ih.comp (Classical.choose_spec (step (seq m) ih m)).1
  have hseq_sub : ∀ m d : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq (m + d) = seq m ∘ τ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      have hm := hseq_mono (m + d)
      let σ := Classical.choose (step (seq (m + d)) hm (m + d))
      have hσ : StrictMono σ := (Classical.choose_spec (step (seq (m + d)) hm (m + d))).1
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      change nextFn (m + d) (seq (m + d)) = seq m ∘ (τ ∘ σ)
      dsimp [nextFn]
      rw [dif_pos hm]
      change seq (m + d) ∘ σ = seq m ∘ (τ ∘ σ)
      rw [heq]
      rfl
  have hseq_conv : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k => a (seq (m + 1) k) (e m)) atTop (𝓝 L) := by
    intro m
    have hm := hseq_mono m
    have hspec := Classical.choose_spec (step (seq m) hm m)
    refine ⟨Classical.choose hspec.2, ?_⟩
    have hfun : seq (m + 1) = seq m ∘ Classical.choose (step (seq m) hm m) := by
      change nextFn m (seq m) = _
      dsimp [nextFn]
      rw [dif_pos hm]
    rw [hfun]
    exact Classical.choose_spec hspec.2
  let φ : ℕ → ℕ := fun k => seq k k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨τ, hτ, heq⟩ := hseq_sub k 1
    have hlt : k < τ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1))
    dsimp [φ]
    rw [heq]
    exact hseq_mono k hlt
  refine ⟨φ, hφ_mono, fun i => ?_⟩
  obtain ⟨m, rfl⟩ := he i
  obtain ⟨L, hL⟩ := hseq_conv m
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hL ε hε
  refine ⟨max K (m + 1), fun k hk => ?_⟩
  have hkm : m + 1 ≤ k := le_trans (le_max_right K (m + 1)) hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨τ, hτ, heq⟩ := hseq_sub (m + 1) d
  have hj : K ≤ τ (m + 1 + d) :=
    le_trans (le_trans (le_max_left K (m + 1)) hk) (hτ.id_le (m + 1 + d))
  have hφeq : φ (m + 1 + d) = seq (m + 1) (τ (m + 1 + d)) := by
    dsimp [φ]
    rw [heq]
    rfl
  rw [hφeq]
  exact hK (τ (m + 1 + d)) hj

private lemma clm_eq_sum_coords (T : ℝ^9 →L[ℝ] ℝ) :
    T = ∑ i : Fin 9, (T (EuclideanSpace.basisFun (Fin 9) ℝ i)) •
      (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i) := by
  ext v
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  have hv : v = ∑ i : Fin 9, v i • b i := by
    ext j
    simp [b, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, mul_comm]
  rfl

private lemma clm_norm_le_sum_coords (T : ℝ^9 →L[ℝ] ℝ) :
    ‖T‖ ≤ ∑ i : Fin 9, |T (EuclideanSpace.basisFun (Fin 9) ℝ i)| := by
  conv_lhs => rw [clm_eq_sum_coords T]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hproj : ‖(PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) i : ℝ^9 →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa [PiLp.proj_apply] using PiLp.norm_apply_le (p := (2 : ENNReal)) v i
  nlinarith [abs_nonneg (T (EuclideanSpace.basisFun (Fin 9) ℝ i))]

private lemma assemble_contDiffOn_and_laplacian {ρ : ℝ}
    (u : ℝ^9 → ℝ) (g : Fin 9 → ℝ^9 → ℝ) (h : Fin 9 → Fin 9 → ℝ^9 → ℝ)
    (hh_cont : ∀ i j : Fin 9, ContinuousOn (h i j) (Metric.ball 0 ρ))
    (hu_fd : ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt u
      (∑ i : Fin 9, (g i x) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) i) : ℝ^9 →L[ℝ] ℝ) x)
    (hg_fd : ∀ i : Fin 9, ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt (g i)
      (∑ j : Fin 9, (h i j x) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) j) : ℝ^9 →L[ℝ] ℝ) x) :
    ContDiffOn ℝ 2 u (Metric.ball 0 ρ) ∧
      ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, (Δ u) x = ∑ i : Fin 9, h i i x := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  let DF : ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin 9, (g i x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i)
  let Dg : Fin 9 → ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun i x =>
    ∑ j : Fin 9, (h i j x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) j)
  have hg_cd1 : ∀ i : Fin 9, ContDiffOn ℝ 1 (g i) (Metric.ball 0 ρ) := by
    intro i
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx => (hg_fd i x hx).differentiableAt.differentiableWithinAt,
      fun h0 => by simp at h0, ?_⟩
    have hDg_cd0 : ContDiffOn ℝ 0 (Dg i) (Metric.ball 0 ρ) :=
      ContDiffOn.sum fun j _ => (contDiffOn_zero.mpr (hh_cont i j)).smul contDiffOn_const
    exact hDg_cd0.congr fun x hx => (hg_fd i x hx).fderiv
  have hDF_cd1 : ContDiffOn ℝ 1 DF (Metric.ball 0 ρ) :=
    ContDiffOn.sum fun i _ => (hg_cd1 i).smul contDiffOn_const
  have hu_cd2 : ContDiffOn ℝ 2 u (Metric.ball 0 ρ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx => (hu_fd x hx).differentiableAt.differentiableWithinAt,
      fun h0 => by simp at h0, hDF_cd1.congr fun x hx => (hu_fd x hx).fderiv⟩
  refine ⟨hu_cd2, fun x hx => ?_⟩
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hfderiv_ev : fderiv ℝ u =ᶠ[𝓝 x] DF := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact (hu_fd y hy).fderiv
  rw [hfderiv_ev.fderiv_eq]
  have hDF_diff : HasFDerivAt DF (fderiv ℝ DF x) x :=
    ((hDF_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hclm := hDF_diff.clm_apply (hasFDerivAt_const (b i) x)
  have heq_gi : (fun y : ℝ^9 => DF y (b i)) = g i := by
    funext y
    simp [DF, b, EuclideanSpace.single]
  rw [heq_gi] at hclm
  have huniq := hclm.unique (hg_fd i x hx)
  have hval := congrArg (fun L : ℝ^9 →L[ℝ] ℝ => L (b i)) huniq
  simpa [ContinuousLinearMap.flip_apply, b, EuclideanSpace.single] using hval

private abbrev Comp := Unit ⊕ Fin 9 ⊕ (Fin 9 × Fin 9)

private lemma exists_unif_subseq_on_closedBall {ρ B_all K_all : ℝ} (hρ_pos : 0 < ρ)
    (hK_pos : 0 ≤ K_all) (F : ℕ → Comp → ℝ^9 → ℝ)
    (hF_unif : ∀ k : ℕ, ∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
      |F k c x| ≤ B_all ∧
      ∀ y ∈ Metric.closedBall (0 : ℝ^9) ρ, |F k c x - F k c y| ≤ K_all * ‖x - y‖) :
    ∃ (φ : ℕ → ℕ) (G : Comp → ℝ^9 → ℝ),
      StrictMono φ ∧
      (∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
        Tendsto (fun k => F (φ k) c x) atTop (𝓝 (G c x))) ∧
      (∀ c : Comp, ContinuousOn (G c) (Metric.ball 0 ρ)) ∧
      (∀ c : Comp, TendstoUniformlyOn (fun k => F (φ k) c) (G c) atTop
        (Metric.closedBall 0 ρ)) := by
  let Kset : Set (ℝ^9) := Metric.closedBall (0 : ℝ^9) ρ
  have : Nonempty Kset := ⟨⟨0, Metric.mem_closedBall_self hρ_pos.le⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq Kset
  have hB_diag : ∀ p : Comp × ℕ, ∀ k : ℕ, |F k p.1 (q p.2).1| ≤ B_all :=
    fun ⟨c, n⟩ k => (hF_unif k c (q n).1 (q n).2).1
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    exists_diag_subseq (fun k (p : Comp × ℕ) => F k p.1 (q p.2).1) B_all hB_diag
  have hconv_all : ∀ c : Comp, ∀ x ∈ Kset, ∃ L : ℝ,
      Tendsto (fun k => F (φ k) c x) atTop (𝓝 L) := by
    intro c x hx
    suffices hC : CauchySeq (fun k => F (φ k) c x) from cauchySeq_tendsto_of_complete hC
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (K_all + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨y, hy_range, hn⟩ :=
      Metric.mem_closure_iff.mp (hq_dense.closure_eq ▸ Set.mem_univ (⟨x, hx⟩ : Kset)) δ hδ
    obtain ⟨n, rfl⟩ := hy_range
    have hxn : ‖x - (q n).1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hn
    obtain ⟨L, hL⟩ := hφ_conv (c, n)
    have hC_n : CauchySeq (fun k => F (φ k) c (q n).1) := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hC_n
    obtain ⟨N₁, hN₁⟩ := hC_n (ε / 2) (half_pos hε)
    refine ⟨N₁, fun j hj l hl => ?_⟩
    have hlj := (hF_unif (φ j) c x hx).2 (q n).1 (q n).2
    have hll := (hF_unif (φ l) c x hx).2 (q n).1 (q n).2
    have hmid := hN₁ j hj l hl
    rw [Real.dist_eq] at hmid ⊢
    have hKδ : K_all * ‖x - (q n).1‖ < ε / 4 := by
      have h1 : K_all * ‖x - (q n).1‖ < (K_all + 1) * δ := by nlinarith [norm_nonneg (x - (q n).1)]
      have h2 : (K_all + 1) * δ = ε / 4 := by
        dsimp [δ]; field_simp [show K_all + 1 ≠ 0 by linarith]
      linarith
    have hll' : |F (φ l) c (q n).1 - F (φ l) c x| ≤ K_all * ‖x - (q n).1‖ := by
      rwa [abs_sub_comm]
    have hsplit : F (φ j) c x - F (φ l) c x =
        ((F (φ j) c x - F (φ j) c (q n).1) + (F (φ j) c (q n).1 - F (φ l) c (q n).1)) +
          (F (φ l) c (q n).1 - F (φ l) c x) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((F (φ j) c x - F (φ j) c (q n).1) + (F (φ j) c (q n).1 - F (φ l) c (q n).1))
      (F (φ l) c (q n).1 - F (φ l) c x)
    have htri2 := abs_add_le
      (F (φ j) c x - F (φ j) c (q n).1)
      (F (φ j) c (q n).1 - F (φ l) c (q n).1)
    linarith
  classical
  let G : Comp → ℝ^9 → ℝ := fun c x =>
    if hx : x ∈ Kset then Classical.choose (hconv_all c x hx) else 0
  have hG_conv : ∀ c : Comp, ∀ x ∈ Kset, Tendsto (fun k => F (φ k) c x) atTop (𝓝 (G c x)) := by
    intro c x hx
    dsimp [G]
    rw [dif_pos hx]
    exact Classical.choose_spec (hconv_all c x hx)
  have hG_lip : ∀ c : Comp, ∀ x ∈ Kset, ∀ y ∈ Kset, |G c x - G c y| ≤ K_all * ‖x - y‖ := by
    intro c x hx y hy
    refine le_of_tendsto ((hG_conv c x hx).sub (hG_conv c y hy)).abs ?_
    exact Eventually.of_forall fun k => (hF_unif (φ k) c x hx).2 y hy
  have hG_cont : ∀ c : Comp, ContinuousOn (G c) (Metric.ball 0 ρ) := by
    intro c
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (K_all + 1), div_pos hε (by linarith), fun y hy hxy => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hxy
    have hlip := hG_lip c y (Metric.ball_subset_closedBall hy) x (Metric.ball_subset_closedBall hx)
    calc |G c y - G c x| ≤ K_all * ‖y - x‖ := hlip
      _ < (K_all + 1) * (ε / (K_all + 1)) := by nlinarith [norm_nonneg (y - x)]
      _ = ε := by field_simp [show K_all + 1 ≠ 0 by linarith]
  have hG_unif : ∀ c : Comp, TendstoUniformlyOn (fun k => F (φ k) c) (G c) atTop Kset := by
    intro c
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (K_all + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hcov : Kset ⊆ ⋃ x ∈ Kset, Metric.ball x δ :=
      fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ)
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : ℝ^9) ρ).elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
    have hfin : ∀ᶠ k in atTop, ∀ z ∈ s, |F (φ k) c z - G c z| < ε / 2 := by
      have h1 : ∀ z ∈ s, ∀ᶠ k in atTop, |F (φ k) c z - G c z| < ε / 2 := fun z hz => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hG_conv c z (hs_sub hz)) (ε / 2) (half_pos hε)
        filter_upwards [eventually_ge_atTop N] with k hk
        simpa [Real.dist_eq] using hN k hk
      have hall := (Filter.eventually_all_finset hs_fin.toFinset).mpr fun z hz =>
        h1 z (hs_fin.mem_toFinset.mp hz)
      filter_upwards [hall] with k hk z hz
      exact hk z (hs_fin.mem_toFinset.mpr hz)
    filter_upwards [hfin] with k hk_fin x hx
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    have hzx : ‖z - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hxz
    have hF_lip := (hF_unif (φ k) c z (hs_sub hzs)).2 x hx
    have hG_l := hG_lip c x hx z (hs_sub hzs)
    have hmid := hk_fin z hzs
    have hKδ : K_all * ‖z - x‖ < ε / 4 := by
      have h1 : K_all * ‖z - x‖ < (K_all + 1) * δ := by nlinarith [norm_nonneg (z - x)]
      have h2 : (K_all + 1) * δ = ε / 4 := by
        dsimp [δ]; field_simp [show K_all + 1 ≠ 0 by linarith]
      linarith
    have hF_lip' : |F (φ k) c x - F (φ k) c z| ≤ K_all * ‖z - x‖ := by rwa [abs_sub_comm]
    have hG_l' : |G c z - G c x| ≤ K_all * ‖z - x‖ := by
      rw [abs_sub_comm, norm_sub_rev z x]
      exact hG_l
    rw [Real.dist_eq, abs_sub_comm]
    have hsplit : F (φ k) c x - G c x =
        ((F (φ k) c x - F (φ k) c z) + (F (φ k) c z - G c z)) + (G c z - G c x) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((F (φ k) c x - F (φ k) c z) + (F (φ k) c z - G c z)) (G c z - G c x)
    have htri2 := abs_add_le (F (φ k) c x - F (φ k) c z) (F (φ k) c z - G c z)
    linarith
  exact ⟨φ, G, hφ_mono, hG_conv, hG_cont, hG_unif⟩

private lemma local_reg_and_pde {R ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < R)
    {w : ℕ → ℝ^9 → ℝ} {u : ℝ^9 → ℝ}
    (hw_reg : ∀ n : ℕ, ContDiffOn ℝ 2 (w n) (Metric.ball 0 R))
    (hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1)
    (hw_pde : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R →
      -(Δ (w (n + 1))) x + 2 * w (n + 1) x = 3 * w n x - (w n x) ^ 3)
    (hu_lim : ∀ x : ℝ^9, ‖x‖ < R → Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    ContDiffOn ℝ 2 u (Metric.ball 0 ρ) ∧
      ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, (Δ u) x + u x - (u x) ^ 3 = 0 := by
  let r : ℝ := (R - ρ) / 8
  have hr : 0 < r := by dsimp [r]; linarith
  have hρR : ρ + 8 * r ≤ R := by dsimp [r]; linarith
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  have hb_norm : ∀ i : Fin 9, ‖b i‖ = 1 := fun i => b.orthonormal.norm_eq_one i
  let F : ℕ → Comp → ℝ^9 → ℝ := fun k c x =>
    match c with
    | Sum.inl () => w (k + 3) x
    | Sum.inr (Sum.inl i) => fderiv ℝ (w (k + 3)) x (b i)
    | Sum.inr (Sum.inr (i, j)) => fderiv ℝ (fderiv ℝ (w (k + 3))) x (b j) (b i)
  let B_all : ℝ := max 1 (max (L1 r) (L2 r))
  let K_all : ℝ := max (max (L1 r) (max (L2 r) (L3 r))) (2 * B_all / r)
  have hB_pos : 0 ≤ B_all := le_trans zero_le_one (le_max_left _ _)
  have hK_pos : 0 ≤ K_all := le_trans (div_nonneg (by linarith) hr.le) (le_max_right _ _)
  have hF_unif : ∀ k : ℕ, ∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) ρ,
      |F k c x| ≤ B_all ∧
      ∀ y ∈ Metric.closedBall (0 : ℝ^9) ρ, |F k c x - F k c y| ≤ K_all * ‖x - y‖ := by
    intro k c x hx
    obtain ⟨hL1, hd1_bd, hd1_lip, hd2_bd, hd2_lip⟩ :=
      stage_bounds hr hρR hw_reg hw_bd hw_pde k
    have hx_lt : ‖x‖ < ρ + 2 * r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have h_bd : ∀ z ∈ Metric.closedBall (0 : ℝ^9) ρ, |F k c z| ≤ B_all := by
      intro z hz
      have hz_lt : ‖z‖ < ρ + 2 * r := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz; linarith
      rcases c with ⟨⟩ | i | ⟨i, j⟩
      · exact (hw_bd (k + 3) z (by linarith)).trans (le_max_left _ _)
      · exact (hd1_bd (b i) (hb_norm i) z hz_lt).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hd2_bd (b i) (b j) (hb_norm i) (hb_norm j) z hz_lt).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨h_bd x hx, fun y hy => ?_⟩
    by_cases hdist : ‖y - x‖ ≤ r
    · rcases c with ⟨⟩ | i | ⟨i, j⟩
      · exact (hL1 x y hx_lt hdist).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _))
      · exact (hd1_lip (b i) (hb_norm i) x y hx_lt hdist).trans
          (mul_le_mul_of_nonneg_right
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) (norm_nonneg _))
      · exact (hd2_lip (b i) (b j) (hb_norm i) (hb_norm j) x y hx_lt hdist).trans
          (mul_le_mul_of_nonneg_right
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
            (norm_nonneg _))
    · push Not at hdist
      have hxy : r < ‖x - y‖ := by rwa [norm_sub_rev]
      have h1 : |F k c x - F k c y| ≤ 2 * B_all :=
        (abs_sub _ _).trans (by linarith [h_bd x hx, h_bd y hy])
      have h2 : 2 * B_all ≤ (2 * B_all / r) * ‖x - y‖ := by
        have hmul : (2 * B_all / r) * r = 2 * B_all := div_mul_cancel₀ _ hr.ne'
        nlinarith [div_nonneg (by linarith : 0 ≤ 2 * B_all) hr.le]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  obtain ⟨φ, G, hφ_mono, hG_conv, hG_cont, hG_unif⟩ :=
    exists_unif_subseq_on_closedBall hρ_pos hK_pos F hF_unif
  let Kset : Set (ℝ^9) := Metric.closedBall (0 : ℝ^9) ρ
  -- Identify the 0-th limit component with u on closedBall 0 ρ
  have hu_eq_G : ∀ x ∈ Kset, G (Sum.inl ()) x = u x := by
    intro x hx
    have hxR : ‖x‖ < R := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have h1 : Tendsto (fun k => w (φ k + 3) x) atTop (𝓝 (G (Sum.inl ()) x)) :=
      hG_conv (Sum.inl ()) x hx
    have h2 : Tendsto (fun k => w (φ k + 3) x) atTop (𝓝 (u x)) :=
      (hu_lim x hxR).comp ((tendsto_add_atTop_nat 3).comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  let g : Fin 9 → ℝ^9 → ℝ := fun i x => G (Sum.inr (Sum.inl i)) x
  let DF : ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin 9, (g i x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i)
  let Dg : Fin 9 → ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun i x =>
    ∑ j : Fin 9, (G (Sum.inr (Sum.inr (i, j))) x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) j)
  have hDF_unif : TendstoUniformlyOn (fun k => fderiv ℝ (w (φ k + 3))) DF atTop
      (Metric.ball 0 ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp : ∀ i : Fin 9, ∀ᶠ k in atTop, ∀ x ∈ Kset,
        |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| < ε / 9 := fun i => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hG_unif (Sum.inr (Sum.inl i)))
        (ε / 9) (by positivity)
      filter_upwards [h] with k hk x hx
      simpa [Real.dist_eq, abs_sub_comm] using hk x hx
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ => hcomp i] with k hk x hx
    have hx_cl : x ∈ Kset := Metric.ball_subset_closedBall hx
    rw [dist_eq_norm, norm_sub_rev]
    have hle := clm_norm_le_sum_coords (fderiv ℝ (w (φ k + 3)) x - DF x)
    have hterm : ∀ i : Fin 9,
        |(fderiv ℝ (w (φ k + 3)) x - DF x) (EuclideanSpace.basisFun (Fin 9) ℝ i)| =
        |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| := by
      intro i
      have hDFi : DF x (b i) = G (Sum.inr (Sum.inl i)) x := by
        simp [DF, g, b, EuclideanSpace.single]
      change |(fderiv ℝ (w (φ k + 3)) x) (b i) - DF x (b i)| = _
      rw [hDFi]
    have hle' : ‖fderiv ℝ (w (φ k + 3)) x - DF x‖ ≤
        ∑ i : Fin 9, |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| :=
      hle.trans_eq (Finset.sum_congr rfl fun i _ => hterm i)
    calc ‖fderiv ℝ (w (φ k + 3)) x - DF x‖
        ≤ ∑ i : Fin 9, |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| := hle'
      _ < ∑ _i : Fin 9, (ε / 9) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i hi => hk i hi x hx_cl
      _ = ε := by simp; ring
  have hDg_unif : ∀ i : Fin 9,
      TendstoUniformlyOn (fun k => fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)))
        (Dg i) atTop (Metric.ball 0 ρ) := by
    intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp : ∀ j : Fin 9, ∀ᶠ k in atTop, ∀ x ∈ Kset,
        |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| < ε / 9 := fun j => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hG_unif (Sum.inr (Sum.inr (i, j))))
        (ε / 9) (by positivity)
      filter_upwards [h] with k hk x hx
      simpa [Real.dist_eq, abs_sub_comm] using hk x hx
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun j _ => hcomp j] with k hk x hx
    have hx_cl : x ∈ Kset := Metric.ball_subset_closedBall hx
    have hcd : ContDiffAt ℝ 2 (w (φ k + 3)) x :=
      (hw_reg (φ k + 3)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρ_lt.le hx))
    have hfd_gi : HasFDerivAt (fun y => fderiv ℝ (w (φ k + 3)) y (b i))
        ((fderiv ℝ (fderiv ℝ (w (φ k + 3))) x).flip (b i)) x := by
      have h1 := ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa using h1.clm_apply (hasFDerivAt_const (b i) x)
    rw [dist_eq_norm, norm_sub_rev]
    have hle := clm_norm_le_sum_coords
      (fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)) x - Dg i x)
    have hterm : ∀ j : Fin 9,
        |(fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)) x - Dg i x)
          (EuclideanSpace.basisFun (Fin 9) ℝ j)| =
        |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| := by
      intro j
      have hDgj : Dg i x (b j) = G (Sum.inr (Sum.inr (i, j))) x := by
        simp [Dg, b, EuclideanSpace.single]
      have hfgj : fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)) x (b j) =
          fderiv ℝ (fderiv ℝ (w (φ k + 3))) x (b j) (b i) := by
        rw [hfd_gi.fderiv]
        rfl
      change |fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)) x (b j) - Dg i x (b j)| = _
      rw [hfgj, hDgj]
    have hle' : ‖fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)) x - Dg i x‖ ≤
        ∑ j : Fin 9, |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| :=
      hle.trans_eq (Finset.sum_congr rfl fun j _ => hterm j)
    calc ‖fderiv ℝ (fun y => fderiv ℝ (w (φ k + 3)) y (b i)) x - Dg i x‖
        ≤ ∑ j : Fin 9, |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| := hle'
      _ < ∑ _j : Fin 9, (ε / 9) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j hj => hk j hj x hx_cl
      _ = ε := by simp; ring
  have hu_fderiv : ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt u (DF x) x := by
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (f := fun k => w (φ k + 3))
      Metric.isOpen_ball hDF_unif ?_ ?_ hx
    · intro k z hz
      have hcd : ContDiffAt ℝ 2 (w (φ k + 3)) z :=
        (hw_reg (φ k + 3)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρ_lt.le hz))
      exact (hcd.differentiableAt (by norm_num)).hasFDerivAt
    · intro z hz
      have hzK : z ∈ Kset := Metric.ball_subset_closedBall hz
      rw [← hu_eq_G z hzK]
      exact hG_conv (Sum.inl ()) z hzK
  have hg_fderiv : ∀ i : Fin 9, ∀ x ∈ Metric.ball (0 : ℝ^9) ρ, HasFDerivAt (g i) (Dg i x) x := by
    intro i x hx
    refine hasFDerivAt_of_tendstoUniformlyOn
      (f := fun k y => fderiv ℝ (w (φ k + 3)) y (b i))
      Metric.isOpen_ball (hDg_unif i) ?_ ?_ hx
    · intro k z hz
      have hcd : ContDiffAt ℝ 2 (w (φ k + 3)) z :=
        (hw_reg (φ k + 3)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρ_lt.le hz))
      have h1 := ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (h1.clm_apply (hasFDerivAt_const (b i) z)).differentiableAt.hasFDerivAt
    · intro z hz
      exact hG_conv (Sum.inr (Sum.inl i)) z (Metric.ball_subset_closedBall hz)
  obtain ⟨hu_cd2, hΔu⟩ := assemble_contDiffOn_and_laplacian u g
    (fun i j x => G (Sum.inr (Sum.inr (i, j))) x)
    (fun i j => hG_cont (Sum.inr (Sum.inr (i, j)))) hu_fderiv hg_fderiv
  refine ⟨hu_cd2, fun x hx => ?_⟩
  have hxK : x ∈ Kset := Metric.ball_subset_closedBall hx
  have hxR : ‖x‖ < R := by
    rw [Metric.mem_ball, dist_zero_right] at hx; linarith
  have hΔw_eq : ∀ k : ℕ,
      -(∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) + 2 * w (φ k + 3) x =
        3 * w (φ k + 2) x - (w (φ k + 2) x) ^ 3 := by
    intro k
    have hΔk : (Δ (w (φ k + 3))) x = ∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x := by
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (w (φ k + 3)) b) x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedFDeriv_two_apply]
      simp [F]
    rw [← hΔk]
    exact hw_pde (φ k + 2) x hxR
  have hlim_lhs : Tendsto (fun k =>
      -(∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) + 2 * w (φ k + 3) x)
      atTop (𝓝 (-(∑ i : Fin 9, G (Sum.inr (Sum.inr (i, i))) x) + 2 * u x)) := by
    have h1 : Tendsto (fun k => ∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x)
        atTop (𝓝 (∑ i : Fin 9, G (Sum.inr (Sum.inr (i, i))) x)) :=
      tendsto_finsetSum _ fun i _ => hG_conv (Sum.inr (Sum.inr (i, i))) x hxK
    have h2 : Tendsto (fun k => w (φ k + 3) x) atTop (𝓝 (u x)) :=
      (hu_lim x hxR).comp ((tendsto_add_atTop_nat 3).comp hφ_mono.tendsto_atTop)
    exact h1.neg.add (h2.const_mul 2)
  have hlim_rhs : Tendsto (fun k => 3 * w (φ k + 2) x - (w (φ k + 2) x) ^ 3)
      atTop (𝓝 (3 * u x - (u x) ^ 3)) := by
    have h2 : Tendsto (fun k => w (φ k + 2) x) atTop (𝓝 (u x)) :=
      (hu_lim x hxR).comp ((tendsto_add_atTop_nat 2).comp hφ_mono.tendsto_atTop)
    exact (h2.const_mul 3).sub (h2.pow 3)
  have hlim_rhs' : Tendsto (fun k =>
      -(∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) + 2 * w (φ k + 3) x)
      atTop (𝓝 (3 * u x - (u x) ^ 3)) :=
    hlim_rhs.congr fun k => (hΔw_eq k).symm
  have heq := tendsto_nhds_unique hlim_lhs hlim_rhs'
  rw [hΔu x hx]
  linarith

end DiagonalAndAssembly

private theorem h2_proof : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1.H2 := by
  intro R hR w hw_reg hw_bd_mono hw_pde
  have hw_bd : ∀ n : ℕ, ∀ x : ℝ^9, ‖x‖ < R → |w n x| ≤ 1 :=
    fun n x hx => (hw_bd_mono n x hx).1
  let u : ℝ^9 → ℝ := fun x => ⨆ n : ℕ, w n x
  have hu_lim : ∀ x : ℝ^9, ‖x‖ < R → Tendsto (fun n => w n x) atTop (𝓝 (u x)) := by
    intro x hx
    have hmono : Monotone (fun n : ℕ => w n x) :=
      monotone_nat_of_le_succ fun n => (hw_bd_mono n x hx).2
    have hbdd : BddAbove (Set.range (fun n : ℕ => w n x)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (abs_le.mp (hw_bd n x hx)).2
    exact tendsto_atTop_ciSup hmono hbdd
  have hloc : ∀ x : ℝ^9, ‖x‖ < R →
      ContDiffAt ℝ 2 u x ∧ (Δ u) x + u x - (u x) ^ 3 = 0 := by
    intro x hx
    let ρ : ℝ := (‖x‖ + R) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg x]
    have hρ_lt : ρ < R := by dsimp [ρ]; linarith
    have hx_ball : x ∈ Metric.ball (0 : ℝ^9) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
    obtain ⟨hu_cd, hu_pde⟩ := local_reg_and_pde hρ_pos hρ_lt hw_reg hw_bd hw_pde hu_lim
    exact ⟨hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx_ball), hu_pde x hx_ball⟩
  refine ⟨u, ?_, fun x hx => ⟨hu_lim x hx, (hloc x hx).2⟩⟩
  intro x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  exact (hloc x hxR).1.contDiffWithinAt

end OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1.H2 :=
  OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H2_R1_H2.h2_proof
