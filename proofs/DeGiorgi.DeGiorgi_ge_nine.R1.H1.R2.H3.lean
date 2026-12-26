import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

-- Credit: @bigdegenenergy

/-!
Proof of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H3`: interior elliptic compactness on expanding balls
`B(0, k + 1)` for bounded `C^2` solutions of the Allen-Cahn equation `Delta w + w - w^3 = 0` in
`R^9`.

Architecture:
1. Universal Ishii-Lions doubling-of-variables interior Lipschitz estimate (`ishii_lions_lip`):
   if `v` is `C^2` on `B(x0, 2r)` with `|v| <= B` and `|Delta v| <= A`, then
   `|v x0 - v y| <= C_lip(r, B, A) * ||x0 - y||` for all `y` in `closedBall x0 r`.
2. Three-stage difference-quotient bootstrap on `B(0, R + 4)`:
   - Stage 1 (on `w`): uniform Lipschitz bound `L1` for `w` and uniform bound `L1` for first
     difference quotients `D1` and first partials `fderiv w`.
   - Stage 2 (on `D1`): `|Delta D1| <= 4 * L1` yields uniform Lipschitz bound `L2` for `D1`
     (hence `fderiv w`) and uniform bound `L2` for second difference quotients `D2` and second
     partials `fderiv (fderiv w)`.
   - Stage 3 (on `D2`): discrete product rule gives `|Delta D2| <= 4 * L2 + 6 * L1^2`, yielding
     uniform Lipschitz bound `L3` for `D2` and hence for all second partials `fderiv (fderiv w)`.
3. Cantor diagonal extraction on a countable dense sequence in `R^9` for the 91-component tuple
   `(w, (d_i w)_i, (d_j d_i w)_{i,j})`, upgraded by uniform Lipschitz equicontinuity to uniform
   convergence on every closed ball `closedBall 0 R`.
4. Passing to the limit via `hasFDerivAt_of_tendstoUniformlyOn` yields `ContDiff R 2 u`,
   `|u| <= 1`, and `Delta u + u - u^3 = 0` on all of `R^9`.
-/

namespace OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H3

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
    have hij : (⟨i, hi⟩ : ({(0 : Fin 9)} : Set (Fin 9))) = ⟨j, hj⟩ := Subtype.ext (hi0.trans hj0.symm)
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
  let K : Set (ℝ^9 × ℝ^9) := Metric.closedBall x₀ r ×ˢ Metric.closedBall x₀ r
  let d : ℝ := ‖x - y‖
  let g : ℝ → ℝ := fun t => Φ (x + t • e, y + t • e)
  have hmax_g : IsLocalMax g 0 := by
    have h1 : ContinuousAt (fun t : ℝ => ‖x + t • e - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ‖y + t • e - x₀‖) 0 :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm.continuousAt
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
      ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => ‖y - t • u₁ - x₀‖) 0 :=
      ((continuous_const.sub (continuous_id.smul continuous_const)).sub continuous_const).norm.continuousAt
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
      have h1 : ‖x - y‖ ^ 2 ≤ 2 * r * ‖x - y‖ := by
        nlinarith [norm_nonneg (x - y)]
      have h2 : ‖x - y‖ ^ 2 / (8 * r) ≤ ‖x - y‖ / 4 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 8 * r) (by norm_num : (0 : ℝ) < 4)]
        linarith
      linarith [norm_nonneg (x - y)]
    have hvx : |v x| ≤ B := hbnd x (hK_sub (x, y) hpK).1
    have hvy : |v y| ≤ B := hbnd y (hK_sub (x, y) hpK).2
    have hvdiff : v x - v y ≤ 2 * B := by
      linarith [(abs_le.mp hvx).2, (abs_le.mp hvy).1]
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

section ThreeStageBootstrap

private noncomputable def L1 : ℝ := lipConst (1 / 2) 1 2
private noncomputable def L2 : ℝ := lipConst (1 / 2) L1 (4 * L1)
private noncomputable def L3 : ℝ := lipConst (1 / 2) L2 (4 * L2 + 6 * L1 ^ 2)

private lemma L1_nonneg : 0 ≤ L1 := lipConst_nonneg (by norm_num) (by norm_num) (by norm_num)
private lemma L2_nonneg : 0 ≤ L2 := lipConst_nonneg (by norm_num) L1_nonneg (by linarith [L1_nonneg])
private lemma L3_nonneg : 0 ≤ L3 :=
  lipConst_nonneg (by norm_num) L2_nonneg (by nlinarith [L1_nonneg, L2_nonneg])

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

private lemma stage1_lip {w : ℝ^9 → ℝ} {R : ℝ}
    (hw_reg : ContDiffOn ℝ 2 w (Metric.ball 0 (R + 4)))
    (hw_bd : ∀ x : ℝ^9, ‖x‖ < R + 4 → |w x| ≤ 1 ∧ (Δ w) x + w x - (w x) ^ 3 = 0) :
    ∀ x : ℝ^9, ‖x‖ < R + 3 → ∀ y : ℝ^9, ‖y - x‖ ≤ 1 / 2 →
      |w x - w y| ≤ L1 * ‖x - y‖ := by
  intro x hx y hy
  have hsub : Metric.ball x (2 * (1 / 2 : ℝ)) ⊆ Metric.ball 0 (R + 4) := by
    have := ball_subset_shift (r := (1 : ℝ)) hx
    simpa [show R + 3 + 1 = R + 4 by ring] using this
  refine ishii_lions_lip (by norm_num) (by norm_num) (by norm_num) (hw_reg.mono hsub) ?_ ?_ y ?_
  · intro z hz
    exact (hw_bd z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz)).1
  · intro z hz
    obtain ⟨hb, hp⟩ := hw_bd z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz)
    have hΔ : (Δ w) z = (w z) ^ 3 - w z := by linarith
    rw [hΔ]
    have hcu : |(w z) ^ 3| ≤ 1 := by
      rw [abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg (w z)) hb 3
      simpa using this
    calc |(w z) ^ 3 - w z| ≤ |(w z) ^ 3| + |w z| := abs_sub _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy

private lemma stage1_diffQ {w : ℝ^9 → ℝ} {R : ℝ}
    (hw_reg : ContDiffOn ℝ 2 w (Metric.ball 0 (R + 4)))
    (hw_bd : ∀ x : ℝ^9, ‖x‖ < R + 4 → |w x| ≤ 1 ∧ (Δ w) x + w x - (w x) ^ 3 = 0)
    (e : ℝ^9) (he : ‖e‖ = 1) (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    let D₁ := fun x : ℝ^9 => h⁻¹ * (w (x + h • e) - w x)
    ContDiffOn ℝ 2 D₁ (Metric.ball 0 (R + 3)) ∧
    (∀ x : ℝ^9, ‖x‖ < R + 3 → |D₁ x| ≤ L1) ∧
    (∀ x : ℝ^9, ‖x‖ < R + 3 →
      (Δ D₁) x = ((w (x + h • e)) ^ 2 + w (x + h • e) * w x + (w x) ^ 2 - 1) * D₁ x) ∧
    (∀ x : ℝ^9, ‖x‖ < R + 3 → |(Δ D₁) x| ≤ 4 * L1) := by
  intro D₁
  have hS1 := stage1_lip hw_reg hw_bd
  have hshift_sub : ∀ x ∈ Metric.ball (0 : ℝ^9) (R + 3), x + h • e ∈ Metric.ball 0 (R + 4) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have h1 := norm_add_le x (h • e)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hh] at h1
    linarith
  have hcd_shift : ContDiffOn ℝ 2 (fun x => w (x + h • e)) (Metric.ball 0 (R + 3)) :=
    hw_reg.comp (contDiffOn_id.add contDiffOn_const) hshift_sub
  have hcd_w : ContDiffOn ℝ 2 w (Metric.ball 0 (R + 3)) :=
    hw_reg.mono (Metric.ball_subset_ball (by linarith))
  have hcd_D1 : ContDiffOn ℝ 2 D₁ (Metric.ball 0 (R + 3)) :=
    contDiffOn_const.mul (hcd_shift.sub hcd_w)
  have hbd_D1 : ∀ x : ℝ^9, ‖x‖ < R + 3 → |D₁ x| ≤ L1 := by
    intro x hx
    have hnorm : ‖(x + h • e) - x‖ = h := by
      rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hh]
    have hlip := hS1 x hx (x + h • e) (by linarith)
    have hrev : ‖x - (x + h • e)‖ = h := by rw [norm_sub_rev, hnorm]
    rw [hrev] at hlip
    dsimp [D₁]
    rw [abs_mul, abs_inv, abs_of_pos hh, abs_sub_comm]
    calc h⁻¹ * |w x - w (x + h • e)| ≤ h⁻¹ * (L1 * h) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hh.le)
      _ = L1 := by field_simp [hh.ne']
  have hlap_D1 : ∀ x : ℝ^9, ‖x‖ < R + 3 →
      (Δ D₁) x = ((w (x + h • e)) ^ 2 + w (x + h • e) * w x + (w x) ^ 2 - 1) * D₁ x := by
    intro x hx
    have hx_mem : x ∈ Metric.ball (0 : ℝ^9) (R + 3) := by rwa [Metric.mem_ball, dist_zero_right]
    have hcd1 : ContDiffAt ℝ 2 (fun y => w (y + h • e)) x :=
      hcd_shift.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
    have hcd2 : ContDiffAt ℝ 2 w x := hcd_w.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
    have hsub_cd : ContDiffAt ℝ 2 ((fun y => w (y + h • e)) - w) x := hcd1.sub hcd2
    change (Δ (h⁻¹ • ((fun y => w (y + h • e)) - w))) x = _
    rw [laplacian_smul h⁻¹ hsub_cd, hcd1.laplacian_sub hcd2, laplacian_shift_eq]
    have hp1 := (hw_bd (x + h • e) (by
      simpa [Metric.mem_ball, dist_zero_right] using hshift_sub x hx_mem)).2
    have hp2 := (hw_bd x (by linarith)).2
    change h⁻¹ * ((Δ w) (x + h • e) - (Δ w) x) = _
    dsimp [D₁]
    linear_combination h⁻¹ * (hp1 - hp2)
  have hlap_bd : ∀ x : ℝ^9, ‖x‖ < R + 3 → |(Δ D₁) x| ≤ 4 * L1 := by
    intro x hx
    rw [hlap_D1 x hx, abs_mul]
    have hx_mem : x ∈ Metric.ball (0 : ℝ^9) (R + 3) := by rwa [Metric.mem_ball, dist_zero_right]
    have hb1 : |w (x + h • e)| ≤ 1 := (hw_bd (x + h • e)
      (by simpa [Metric.mem_ball, dist_zero_right] using hshift_sub x hx_mem)).1
    have hb2 : |w x| ≤ 1 := (hw_bd x (by linarith)).1
    have hP : |(w (x + h • e)) ^ 2 + w (x + h • e) * w x + (w x) ^ 2 - 1| ≤ 4 := by
      have s1 : (w (x + h • e)) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have s2 : (w x) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb2 2
      have s3 : |w (x + h • e) * w x| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (w (x + h • e)), abs_nonneg (w x)]
      have hlo : -1 ≤ (w (x + h • e)) ^ 2 + w (x + h • e) * w x + (w x) ^ 2 - 1 := by
        nlinarith [sq_nonneg (w (x + h • e) + w x), sq_nonneg (w (x + h • e)), sq_nonneg (w x)]
      have hhi : (w (x + h • e)) ^ 2 + w (x + h • e) * w x + (w x) ^ 2 - 1 ≤ 4 := by
        linarith [(abs_le.mp s3).2]
      exact abs_le.mpr ⟨by linarith, hhi⟩
    exact mul_le_mul hP (hbd_D1 x hx) (abs_nonneg _) (by norm_num)
  exact ⟨hcd_D1, hbd_D1, hlap_D1, hlap_bd⟩

private lemma stage2_lip {w : ℝ^9 → ℝ} {R : ℝ}
    (hw_reg : ContDiffOn ℝ 2 w (Metric.ball 0 (R + 4)))
    (hw_bd : ∀ x : ℝ^9, ‖x‖ < R + 4 → |w x| ≤ 1 ∧ (Δ w) x + w x - (w x) ^ 3 = 0)
    (e : ℝ^9) (he : ‖e‖ = 1) (h : ℝ) (hh : 0 < h) (hh2 : h ≤ 1 / 2) :
    let D₁ := fun x : ℝ^9 => h⁻¹ * (w (x + h • e) - w x)
    ∀ x : ℝ^9, ‖x‖ < R + 2 → ∀ y : ℝ^9, ‖y - x‖ ≤ 1 / 2 →
      |D₁ x - D₁ y| ≤ L2 * ‖x - y‖ := by
  intro D₁ x hx y hy
  obtain ⟨hcd_D1, hbd_D1, _, hlap_bd⟩ := stage1_diffQ hw_reg hw_bd e he h hh hh2
  have hsub : Metric.ball x (2 * (1 / 2 : ℝ)) ⊆ Metric.ball 0 (R + 3) := by
    have := ball_subset_shift (r := (1 : ℝ)) hx
    simpa [show R + 2 + 1 = R + 3 by ring] using this
  exact ishii_lions_lip (by norm_num) L1_nonneg (by linarith [L1_nonneg])
    (hcd_D1.mono hsub)
    (fun z hz => hbd_D1 z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    (fun z hz => hlap_bd z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)

private lemma stage3_diffQ {w : ℝ^9 → ℝ} {R : ℝ}
    (hw_reg : ContDiffOn ℝ 2 w (Metric.ball 0 (R + 4)))
    (hw_bd : ∀ x : ℝ^9, ‖x‖ < R + 4 → |w x| ≤ 1 ∧ (Δ w) x + w x - (w x) ^ 3 = 0)
    (e₁ e₂ : ℝ^9) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₁2 : h₁ ≤ 1 / 2) (hh₂ : 0 < h₂) (hh₂2 : h₂ ≤ 1 / 2) :
    let D₁ := fun x : ℝ^9 => h₁⁻¹ * (w (x + h₁ • e₁) - w x)
    let D₂ := fun x : ℝ^9 => h₂⁻¹ * (D₁ (x + h₂ • e₂) - D₁ x)
    (∀ x : ℝ^9, ‖x‖ < R + 2 → |D₂ x| ≤ L2) ∧
    (∀ x : ℝ^9, ‖x‖ < R + 1 → ∀ y : ℝ^9, ‖y - x‖ ≤ 1 / 2 →
      |D₂ x - D₂ y| ≤ L3 * ‖x - y‖) := by
  intro D₁ D₂
  have hS1 := stage1_lip hw_reg hw_bd
  obtain ⟨hcd_D1, hbd_D1, hlap_D1, _⟩ := stage1_diffQ hw_reg hw_bd e₁ he₁ h₁ hh₁ hh₁2
  have hS2 := stage2_lip hw_reg hw_bd e₁ he₁ h₁ hh₁ hh₁2
  have hshift2 : ∀ x ∈ Metric.ball (0 : ℝ^9) (R + 2), x + h₂ • e₂ ∈ Metric.ball 0 (R + 3) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have h1 := norm_add_le x (h₂ • e₂)
    rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
    linarith
  have hcd_D1_shift : ContDiffOn ℝ 2 (fun x => D₁ (x + h₂ • e₂)) (Metric.ball 0 (R + 2)) :=
    hcd_D1.comp (contDiffOn_id.add contDiffOn_const) hshift2
  have hcd_D1_sub : ContDiffOn ℝ 2 D₁ (Metric.ball 0 (R + 2)) :=
    hcd_D1.mono (Metric.ball_subset_ball (by linarith))
  have hcd_D2 : ContDiffOn ℝ 2 D₂ (Metric.ball 0 (R + 2)) :=
    contDiffOn_const.mul (hcd_D1_shift.sub hcd_D1_sub)
  have hbd_D2 : ∀ x : ℝ^9, ‖x‖ < R + 2 → |D₂ x| ≤ L2 := by
    intro x hx
    have hnorm : ‖(x + h₂ • e₂) - x‖ = h₂ := by
      rw [add_sub_cancel_left, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂]
    have hlip := hS2 x hx (x + h₂ • e₂) (by linarith)
    have hrev : ‖x - (x + h₂ • e₂)‖ = h₂ := by rw [norm_sub_rev, hnorm]
    rw [hrev] at hlip
    dsimp [D₂]
    rw [abs_mul, abs_inv, abs_of_pos hh₂, abs_sub_comm]
    calc h₂⁻¹ * |D₁ x - D₁ (x + h₂ • e₂)| ≤ h₂⁻¹ * (L2 * h₂) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hh₂.le)
      _ = L2 := by field_simp [hh₂.ne']
  have hlap_D2 : ∀ x : ℝ^9, ‖x‖ < R + 2 → |(Δ D₂) x| ≤ 4 * L2 + 6 * L1 ^ 2 := by
    intro x hx
    have hx_mem : x ∈ Metric.ball (0 : ℝ^9) (R + 2) := by rwa [Metric.mem_ball, dist_zero_right]
    have hcd1 : ContDiffAt ℝ 2 (fun y => D₁ (y + h₂ • e₂)) x :=
      hcd_D1_shift.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
    have hcd2 : ContDiffAt ℝ 2 D₁ x := hcd_D1_sub.contDiffAt (Metric.isOpen_ball.mem_nhds hx_mem)
    have hsub_cd : ContDiffAt ℝ 2 ((fun y => D₁ (y + h₂ • e₂)) - D₁) x := hcd1.sub hcd2
    have hx2 : ‖x + h₂ • e₂‖ < R + 3 := by
      simpa [Metric.mem_ball, dist_zero_right] using hshift2 x hx_mem
    have hx1 : ‖x + h₁ • e₁‖ < R + 3 := by
      have h1 := norm_add_le x (h₁ • e₁)
      rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_of_pos hh₁] at h1
      linarith
    have hx12 : ‖x + h₂ • e₂ + h₁ • e₁‖ < R + 4 := by
      have h1 := norm_add_le (x + h₂ • e₂) (h₁ • e₁)
      rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_of_pos hh₁] at h1
      linarith
    let a₁ := w (x + h₂ • e₂ + h₁ • e₁)
    let a₀ := w (x + h₁ • e₁)
    let b₁ := w (x + h₂ • e₂)
    let b₀ := w x
    let P₁ := a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 - 1
    let P₀ := a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2 - 1
    have hΔ : (Δ D₂) x = P₁ * D₂ x + h₂⁻¹ * (P₁ - P₀) * D₁ x := by
      change (Δ (h₂⁻¹ • ((fun y => D₁ (y + h₂ • e₂)) - D₁))) x = _
      rw [laplacian_smul h₂⁻¹ hsub_cd, hcd1.laplacian_sub hcd2, laplacian_shift_eq]
      have h1 := hlap_D1 (x + h₂ • e₂) hx2
      have h2 := hlap_D1 x (by linarith)
      change h₂⁻¹ * ((Δ D₁) (x + h₂ • e₂) - (Δ D₁) x) = _
      change (Δ D₁) (x + h₂ • e₂) = P₁ * D₁ (x + h₂ • e₂) at h1
      change (Δ D₁) x = P₀ * D₁ x at h2
      rw [h1, h2]
      dsimp [D₂]
      ring
    have ha₁ : |a₁| ≤ 1 := (hw_bd _ hx12).1
    have ha₀ : |a₀| ≤ 1 := (hw_bd _ (by linarith)).1
    have hb₁ : |b₁| ≤ 1 := (hw_bd _ (by linarith)).1
    have hb₀ : |b₀| ≤ 1 := (hw_bd _ (by linarith)).1
    have hP1 : |P₁| ≤ 4 := by
      have s1 : a₁ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg a₁) ha₁ 2
      have s2 : b₁ ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b₁) hb₁ 2
      have s3 : |a₁ * b₁| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg a₁, abs_nonneg b₁]
      exact abs_le.mpr ⟨by dsimp [P₁]; nlinarith [sq_nonneg (a₁ + b₁), sq_nonneg a₁, sq_nonneg b₁],
        by dsimp [P₁]; linarith [(abs_le.mp s3).2]⟩
    have hda : |a₁ - a₀| ≤ L1 * h₂ := by
      have hdiff : (x + h₂ • e₂ + h₁ • e₁) - (x + h₁ • e₁) = h₂ • e₂ := by abel
      have hnorm : ‖(x + h₂ • e₂ + h₁ • e₁) - (x + h₁ • e₁)‖ = h₂ := by
        rw [hdiff, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂]
      have hrev : ‖(x + h₁ • e₁) - (x + h₂ • e₂ + h₁ • e₁)‖ = h₂ := by rw [norm_sub_rev, hnorm]
      have hlip := hS1 (x + h₁ • e₁) hx1 (x + h₂ • e₂ + h₁ • e₁) (by linarith)
      rw [hrev, abs_sub_comm] at hlip
      exact hlip
    have hdb : |b₁ - b₀| ≤ L1 * h₂ := by
      have hnorm : ‖(x + h₂ • e₂) - x‖ = h₂ := by
        rw [add_sub_cancel_left, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂]
      have hrev : ‖x - (x + h₂ • e₂)‖ = h₂ := by rw [norm_sub_rev, hnorm]
      have hlip := hS1 x (by linarith) (x + h₂ • e₂) (by linarith)
      rw [hrev, abs_sub_comm] at hlip
      exact hlip
    have hPdiff : |P₁ - P₀| ≤ 6 * L1 * h₂ := by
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
    have hterm1 : |P₁ * D₂ x| ≤ 4 * L2 := by
      rw [abs_mul]
      exact mul_le_mul hP1 (hbd_D2 x hx) (abs_nonneg _) (by norm_num)
    have hterm2 : |h₂⁻¹ * (P₁ - P₀) * D₁ x| ≤ 6 * L1 ^ 2 := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos hh₂]
      have hq : h₂⁻¹ * |P₁ - P₀| ≤ 6 * L1 := by
        calc h₂⁻¹ * |P₁ - P₀| ≤ h₂⁻¹ * (6 * L1 * h₂) :=
              mul_le_mul_of_nonneg_left hPdiff (inv_nonneg.mpr hh₂.le)
          _ = 6 * L1 := by field_simp [hh₂.ne']
      have hD1x : |D₁ x| ≤ L1 := hbd_D1 x (by linarith)
      calc h₂⁻¹ * |P₁ - P₀| * |D₁ x| ≤ (6 * L1) * L1 :=
            mul_le_mul hq hD1x (abs_nonneg _) (by linarith [L1_nonneg])
        _ = 6 * L1 ^ 2 := by ring
    rw [hΔ]
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨hbd_D2, fun x hx y hy => ?_⟩
  have hsub : Metric.ball x (2 * (1 / 2 : ℝ)) ⊆ Metric.ball 0 (R + 2) := by
    have := ball_subset_shift (r := (1 : ℝ)) hx
    simpa [show R + 1 + 1 = R + 2 by ring] using this
  exact ishii_lions_lip (by norm_num) L2_nonneg (by nlinarith [L1_nonneg, L2_nonneg])
    (hcd_D2.mono hsub)
    (fun z hz => hbd_D2 z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    (fun z hz => hlap_D2 z (by simpa [Metric.mem_ball, dist_zero_right] using hsub hz))
    y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)

private lemma stage_bounds {w : ℝ^9 → ℝ} {R : ℝ}
    (hw_reg : ContDiffOn ℝ 2 w (Metric.ball 0 (R + 4)))
    (hw_bd : ∀ x : ℝ^9, ‖x‖ < R + 4 → |w x| ≤ 1 ∧ (Δ w) x + w x - (w x) ^ 3 = 0) :
    (∀ x y : ℝ^9, ‖x‖ < R + 1 → ‖y - x‖ ≤ 1 / 2 → |w x - w y| ≤ L1 * ‖x - y‖) ∧
    (∀ e : ℝ^9, ‖e‖ = 1 → ∀ x : ℝ^9, ‖x‖ < R + 1 → |fderiv ℝ w x e| ≤ L1) ∧
    (∀ e : ℝ^9, ‖e‖ = 1 → ∀ x y : ℝ^9, ‖x‖ < R + 1 → ‖y - x‖ ≤ 1 / 2 →
      |fderiv ℝ w x e - fderiv ℝ w y e| ≤ L2 * ‖x - y‖) ∧
    (∀ e₁ e₂ : ℝ^9, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ∀ x : ℝ^9, ‖x‖ < R + 1 →
      |fderiv ℝ (fderiv ℝ w) x e₂ e₁| ≤ L2) ∧
    (∀ e₁ e₂ : ℝ^9, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ∀ x y : ℝ^9, ‖x‖ < R + 1 → ‖y - x‖ ≤ 1 / 2 →
      |fderiv ℝ (fderiv ℝ w) x e₂ e₁ - fderiv ℝ (fderiv ℝ w) y e₂ e₁| ≤ L3 * ‖x - y‖) := by
  have htend_d1 : ∀ (e : ℝ^9) (x : ℝ^9), ‖x‖ < R + 3 →
      Tendsto (fun h : ℝ => h⁻¹ * (w (x + h • e) - w x)) (𝓝[>] 0) (𝓝 (fderiv ℝ w x e)) := by
    intro e x hx
    have hcd : ContDiffAt ℝ 2 w x :=
      hw_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hl : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
    have hfd : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • e) := by
      simpa using (hcd.differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => w (x + s • e)) (fderiv ℝ w x e) 0 := hfd.comp_hasDerivAt 0 hl
    simpa [smul_eq_mul, zero_smul, add_zero] using hd.tendsto_slope_zero_right
  have htend_d2 : ∀ (e₁ e₂ : ℝ^9) (x : ℝ^9), ‖x‖ < R + 2 →
      Tendsto (fun h₂ : ℝ => h₂⁻¹ * (fderiv ℝ w (x + h₂ • e₂) e₁ - fderiv ℝ w x e₁))
        (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ w) x e₂ e₁)) := by
    intro e₁ e₂ x hx
    have hcd : ContDiffAt ℝ 2 w x :=
      hw_reg.contDiffAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ w) x := hcd.fderiv_right (by norm_num)
    have hl : HasDerivAt (fun s : ℝ => x + s • e₂) e₂ 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add x)
    have hfd1 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) (x + (0 : ℝ) • e₂) := by
      simpa using (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => fderiv ℝ w (x + s • e₂))
        (fderiv ℝ (fderiv ℝ w) x e₂) 0 := hfd1.comp_hasDerivAt 0 hl
    have hd0 := hline.clm_apply (hasDerivAt_const (0 : ℝ) e₁)
    have hd : HasDerivAt (fun s : ℝ => fderiv ℝ w (x + s • e₂) e₁)
        (fderiv ℝ (fderiv ℝ w) x e₂ e₁) 0 := by
      simpa only [map_zero, add_zero] using hd0
    simpa [smul_eq_mul, zero_smul, add_zero] using hd.tendsto_slope_zero_right
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 / 2 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨fun x y hx hy => stage1_lip hw_reg hw_bd x (by linarith) y hy, ?_, ?_, ?_, ?_⟩
  · intro e he x hx
    refine le_of_tendsto (htend_d1 e x (by linarith)).abs ?_
    filter_upwards [hsmall] with h ⟨hh, hh2⟩
    exact (stage1_diffQ hw_reg hw_bd e he h hh hh2).2.1 x (by linarith)
  · intro e he x y hx hy
    have hy3 : ‖y‖ < R + 3 := by
      have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      linarith
    refine le_of_tendsto ((htend_d1 e x (by linarith)).sub (htend_d1 e y hy3)).abs ?_
    filter_upwards [hsmall] with h ⟨hh, hh2⟩
    exact stage2_lip hw_reg hw_bd e he h hh hh2 x (by linarith) y hy
  · intro e₁ e₂ he₁ he₂ x hx
    refine le_of_tendsto (htend_d2 e₁ e₂ x (by linarith)).abs ?_
    filter_upwards [hsmall] with h₂ ⟨hh₂, hh₂2⟩
    have hx2 : ‖x + h₂ • e₂‖ < R + 3 := by
      have h1 := norm_add_le x (h₂ • e₂)
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
      linarith
    have hlim1 : Tendsto (fun h₁ : ℝ =>
        h₂⁻¹ * (h₁⁻¹ * (w (x + h₂ • e₂ + h₁ • e₁) - w (x + h₂ • e₂)) -
                h₁⁻¹ * (w (x + h₁ • e₁) - w x)))
        (𝓝[>] 0) (𝓝 (h₂⁻¹ * (fderiv ℝ w (x + h₂ • e₂) e₁ - fderiv ℝ w x e₁))) :=
      ((htend_d1 e₁ (x + h₂ • e₂) hx2).sub (htend_d1 e₁ x (by linarith))).const_mul h₂⁻¹
    refine le_of_tendsto hlim1.abs ?_
    filter_upwards [hsmall] with h₁ ⟨hh₁, hh₁2⟩
    exact (stage3_diffQ hw_reg hw_bd e₁ e₂ he₁ he₂ h₁ h₂ hh₁ hh₁2 hh₂ hh₂2).1 x (by linarith)
  · intro e₁ e₂ he₁ he₂ x y hx hy
    have hy2 : ‖y‖ < R + 2 := by
      have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
      linarith
    refine le_of_tendsto ((htend_d2 e₁ e₂ x (by linarith)).sub (htend_d2 e₁ e₂ y hy2)).abs ?_
    filter_upwards [hsmall] with h₂ ⟨hh₂, hh₂2⟩
    have hx2 : ‖x + h₂ • e₂‖ < R + 3 := by
      have h1 := norm_add_le x (h₂ • e₂)
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
      linarith
    have hy3 : ‖y + h₂ • e₂‖ < R + 3 := by
      have h1 := norm_add_le y (h₂ • e₂)
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_pos hh₂] at h1
      linarith
    have hlim1 : Tendsto (fun h₁ : ℝ =>
        h₂⁻¹ * (h₁⁻¹ * (w (x + h₂ • e₂ + h₁ • e₁) - w (x + h₂ • e₂)) -
                h₁⁻¹ * (w (x + h₁ • e₁) - w x)) -
        h₂⁻¹ * (h₁⁻¹ * (w (y + h₂ • e₂ + h₁ • e₁) - w (y + h₂ • e₂)) -
                h₁⁻¹ * (w (y + h₁ • e₁) - w y)))
        (𝓝[>] 0)
        (𝓝 (h₂⁻¹ * (fderiv ℝ w (x + h₂ • e₂) e₁ - fderiv ℝ w x e₁) -
            h₂⁻¹ * (fderiv ℝ w (y + h₂ • e₂) e₁ - fderiv ℝ w y e₁))) :=
      (((htend_d1 e₁ (x + h₂ • e₂) hx2).sub (htend_d1 e₁ x (by linarith))).const_mul h₂⁻¹).sub
        (((htend_d1 e₁ (y + h₂ • e₂) hy3).sub (htend_d1 e₁ y (by linarith))).const_mul h₂⁻¹)
    refine le_of_tendsto hlim1.abs ?_
    filter_upwards [hsmall] with h₁ ⟨hh₁, hh₁2⟩
    exact (stage3_diffQ hw_reg hw_bd e₁ e₂ he₁ he₂ h₁ h₂ hh₁ hh₁2 hh₂ hh₂2).2 x hx y hy

end ThreeStageBootstrap

section DiagonalExtraction

private lemma exists_diag_subseq {I : Type*} [Countable I] [Nonempty I]
    (a : ℕ → I → ℝ) (B : ℝ) (hB : ∀ i : I, ∃ N : ℕ, ∀ k ≥ N, |a k i| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : I, ∃ L : ℝ, Tendsto (fun k => a (φ k) i) atTop (𝓝 L) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  have step : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ m : ℕ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ, Tendsto (fun k => a (ψ (σ k)) (e m)) atTop (𝓝 L) := by
    intro ψ hψ m
    obtain ⟨N, hN⟩ := hB (e m)
    have hmem : ∀ k : ℕ, a (ψ (k + N)) (e m) ∈ Set.Icc (-B) B := fun k => by
      have hk : N ≤ ψ (k + N) := le_trans (Nat.le_add_left N k) (hψ.id_le (k + N))
      exact abs_le.mp (hN _ hk)
    obtain ⟨L, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    refine ⟨fun k => τ k + N, fun j k hjk => Nat.add_lt_add_right (hτ hjk) N, L, hlim⟩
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

end DiagonalExtraction

section UniformLimitAndAssembly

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

private lemma assemble_contDiff_and_laplacian
    (u : ℝ^9 → ℝ) (g : Fin 9 → ℝ^9 → ℝ) (h : Fin 9 → Fin 9 → ℝ^9 → ℝ)
    (hh_cont : ∀ i j : Fin 9, Continuous (h i j))
    (hu_fd : ∀ x : ℝ^9, HasFDerivAt u
      (∑ i : Fin 9, (g i x) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) i) : ℝ^9 →L[ℝ] ℝ) x)
    (hg_fd : ∀ i : Fin 9, ∀ x : ℝ^9, HasFDerivAt (g i)
      (∑ j : Fin 9, (h i j x) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 9 => ℝ) j) : ℝ^9 →L[ℝ] ℝ) x) :
    ContDiff ℝ 2 u ∧ ∀ x : ℝ^9, (Δ u) x = ∑ i : Fin 9, h i i x := by
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  let DF : ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin 9, (g i x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i)
  let Dg : Fin 9 → ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun i x =>
    ∑ j : Fin 9, (h i j x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) j)
  have hfderiv_u : fderiv ℝ u = DF := funext fun x => (hu_fd x).fderiv
  have hg_cd1 : ∀ i : Fin 9, ContDiff ℝ 1 (g i) := by
    intro i
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hg_fd i x).differentiableAt, ?_⟩
    have hfg : fderiv ℝ (g i) = Dg i := funext fun x => (hg_fd i x).fderiv
    rw [hfg]
    exact continuous_finsetSum _ fun j _ => (hh_cont i j).smul continuous_const
  have hDF_cd1 : ContDiff ℝ 1 DF :=
    ContDiff.sum fun i _ => (hg_cd1 i).smul contDiff_const
  have hu_cd2 : ContDiff ℝ 2 u := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hu_fd x).differentiableAt, fun h0 => by simp at h0, ?_⟩
    rw [hfderiv_u]
    exact hDF_cd1
  refine ⟨hu_cd2, fun x => ?_⟩
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, hfderiv_u]
  have hDF_diff : HasFDerivAt DF (fderiv ℝ DF x) x :=
    (hDF_cd1.differentiable one_ne_zero x).hasFDerivAt
  have hclm := hDF_diff.clm_apply (hasFDerivAt_const (b i) x)
  have heq_gi : (fun y : ℝ^9 => DF y (b i)) = g i := by
    funext y
    simp [DF, b, EuclideanSpace.single]
  rw [heq_gi] at hclm
  have huniq := hclm.unique (hg_fd i x)
  have hval := congrArg (fun L : ℝ^9 →L[ℝ] ℝ => L (b i)) huniq
  simpa [ContinuousLinearMap.flip_apply, b, EuclideanSpace.single] using hval

end UniformLimitAndAssembly

end OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H3

section Solution

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology
open OMA.P_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H3

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2.H3 := by
  intro w hw_reg hw_bd
  let b := EuclideanSpace.basisFun (Fin 9) ℝ
  have hb_norm : ∀ i : Fin 9, ‖b i‖ = 1 := fun i => b.orthonormal.norm_eq_one i
  -- Assemble the 91-component tuple indexed by Comp
  let Comp := Unit ⊕ Fin 9 ⊕ (Fin 9 × Fin 9)
  let F : ℕ → Comp → ℝ^9 → ℝ := fun k c x =>
    match c with
    | Sum.inl () => w k x
    | Sum.inr (Sum.inl i) => fderiv ℝ (w k) x (b i)
    | Sum.inr (Sum.inr (i, j)) => fderiv ℝ (fderiv ℝ (w k)) x (b j) (b i)
  let B_all : ℝ := max 1 (max L1 L2)
  let K_all : ℝ := max (max L1 (max L2 L3)) (4 * B_all)
  have hB_pos : 0 ≤ B_all := le_trans zero_le_one (le_max_left _ _)
  have hK_pos : 0 ≤ K_all := le_trans (by linarith) (le_max_right _ _)
  -- Uniform bound and global Lipschitz bound on closedBall 0 R for large k
  have hF_unif : ∀ R : ℝ, 0 ≤ R → ∀ k : ℕ, R + 4 ≤ (k : ℝ) + 1 →
      ∀ c : Comp, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
        |F k c x| ≤ B_all ∧
        ∀ y ∈ Metric.closedBall (0 : ℝ^9) R, |F k c x - F k c y| ≤ K_all * ‖x - y‖ := by
    intro R hR k hk c x hx
    have hsub : Metric.ball (0 : ℝ^9) (R + 4) ⊆ Metric.ball 0 ((k : ℝ) + 1) :=
      Metric.ball_subset_ball hk
    have hw_k : ∀ z : ℝ^9, ‖z‖ < R + 4 → |w k z| ≤ 1 ∧ (Δ (w k)) z + w k z - (w k z) ^ 3 = 0 :=
      fun z hz => hw_bd k z (by linarith)
    obtain ⟨hL1, hd1_bd, hd1_lip, hd2_bd, hd2_lip⟩ :=
      stage_bounds ((hw_reg k).mono hsub) hw_k
    have hx_lt : ‖x‖ < R + 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have h_bd : ∀ z ∈ Metric.closedBall (0 : ℝ^9) R, |F k c z| ≤ B_all := by
      intro z hz
      have hz_lt : ‖z‖ < R + 1 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz; linarith
      rcases c with ⟨⟩ | i | ⟨i, j⟩
      · exact (hw_k z (by linarith)).1.trans (le_max_left _ _)
      · exact (hd1_bd (b i) (hb_norm i) z hz_lt).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hd2_bd (b i) (b j) (hb_norm i) (hb_norm j) z hz_lt).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨h_bd x hx, fun y hy => ?_⟩
    by_cases hdist : ‖y - x‖ ≤ 1 / 2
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
      have hxy : 1 / 2 < ‖x - y‖ := by rwa [norm_sub_rev]
      have h1 : |F k c x - F k c y| ≤ 2 * B_all :=
        (abs_sub _ _).trans (by linarith [h_bd x hx, h_bd y hy])
      have h2 : 2 * B_all ≤ 4 * B_all * ‖x - y‖ := by nlinarith
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  -- Countable dense sequence in R^9 and Cantor diagonal extraction
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (ℝ^9)
  have hB_diag : ∀ p : Comp × ℕ, ∃ N : ℕ, ∀ k ≥ N, |F k p.1 (q p.2)| ≤ B_all := by
    intro ⟨c, n⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (‖q n‖ + 4)
    refine ⟨N, fun k hk => ?_⟩
    have hkn : ‖q n‖ + 4 ≤ (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    exact (hF_unif ‖q n‖ (norm_nonneg _) k hkn c (q n)
      (by simp [Metric.mem_closedBall, dist_zero_right])).1
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    exists_diag_subseq (fun k (p : Comp × ℕ) => F k p.1 (q p.2)) B_all hB_diag
  -- Pointwise convergence everywhere by Cauchy criterion + uniform Lipschitz
  have hconv_all : ∀ c : Comp, ∀ x : ℝ^9, ∃ L : ℝ,
      Tendsto (fun k => F (φ k) c x) atTop (𝓝 L) := by
    intro c x
    suffices hC : CauchySeq (fun k => F (φ k) c x) from cauchySeq_tendsto_of_complete hC
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := min 1 (ε / (4 * (K_all + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
    obtain ⟨y, hy_range, hn⟩ :=
      Metric.mem_closure_iff.mp (hq_dense.closure_eq ▸ Set.mem_univ x) δ hδ
    obtain ⟨n, rfl⟩ := hy_range
    have hxn : ‖x - q n‖ < δ := by rwa [dist_eq_norm] at hn
    have hqn_le : ‖q n‖ ≤ ‖x‖ + 1 := by
      have h1 : ‖q n‖ ≤ ‖q n - x‖ + ‖x‖ := by simpa using norm_add_le (q n - x) x
      rw [norm_sub_rev] at h1
      linarith [min_le_left (1 : ℝ) (ε / (4 * (K_all + 1)))]
    obtain ⟨L, hL⟩ := hφ_conv (c, n)
    have hC_n : CauchySeq (fun k => F (φ k) c (q n)) := hL.cauchySeq
    rw [Metric.cauchySeq_iff] at hC_n
    obtain ⟨N₁, hN₁⟩ := hC_n (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (‖x‖ + 6)
    refine ⟨max N₁ N₂, fun j hj l hl => ?_⟩
    have hj_rad : (‖x‖ + 1) + 4 ≤ (φ j : ℝ) + 1 := by
      have h1 : (N₂ : ℝ) ≤ (φ j : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_trans (le_max_right N₁ N₂) hj) (hφ_mono.id_le j))
      linarith
    have hl_rad : (‖x‖ + 1) + 4 ≤ (φ l : ℝ) + 1 := by
      have h1 : (N₂ : ℝ) ≤ (φ l : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_trans (le_max_right N₁ N₂) hl) (hφ_mono.id_le l))
      linarith
    have hx_mem : x ∈ Metric.closedBall (0 : ℝ^9) (‖x‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hqn_mem : q n ∈ Metric.closedBall (0 : ℝ^9) (‖x‖ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hqn_le
    have hlj := (hF_unif (‖x‖ + 1) (by positivity) (φ j) hj_rad c x hx_mem).2 (q n) hqn_mem
    have hll := (hF_unif (‖x‖ + 1) (by positivity) (φ l) hl_rad c x hx_mem).2 (q n) hqn_mem
    have hmid := hN₁ j (le_trans (le_max_left N₁ N₂) hj) l (le_trans (le_max_left N₁ N₂) hl)
    rw [Real.dist_eq] at hmid ⊢
    have hKδ : K_all * ‖x - q n‖ < ε / 4 := by
      have h1 : K_all * ‖x - q n‖ ≤ (K_all + 1) * δ := by
        nlinarith [norm_nonneg (x - q n)]
      have h2 : (K_all + 1) * δ ≤ (K_all + 1) * (ε / (4 * (K_all + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      have h3 : (K_all + 1) * (ε / (4 * (K_all + 1))) = ε / 4 := by
        have hne : K_all + 1 ≠ 0 := by linarith
        field_simp [hne]
      have hstrict : K_all * ‖x - q n‖ < (K_all + 1) * δ := by
        nlinarith [norm_nonneg (x - q n)]
      linarith
    have hll' : |F (φ l) c (q n) - F (φ l) c x| ≤ K_all * ‖x - q n‖ := by
      rwa [abs_sub_comm]
    have hsplit : F (φ j) c x - F (φ l) c x =
        ((F (φ j) c x - F (φ j) c (q n)) + (F (φ j) c (q n) - F (φ l) c (q n))) +
          (F (φ l) c (q n) - F (φ l) c x) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((F (φ j) c x - F (φ j) c (q n)) + (F (φ j) c (q n) - F (φ l) c (q n)))
      (F (φ l) c (q n) - F (φ l) c x)
    have htri2 := abs_add_le
      (F (φ j) c x - F (φ j) c (q n))
      (F (φ j) c (q n) - F (φ l) c (q n))
    linarith
  let G : Comp → ℝ^9 → ℝ := fun c x => Classical.choose (hconv_all c x)
  have hG_conv : ∀ c : Comp, ∀ x : ℝ^9, Tendsto (fun k => F (φ k) c x) atTop (𝓝 (G c x)) :=
    fun c x => Classical.choose_spec (hconv_all c x)
  -- Limit G c is globally K_all-Lipschitz (hence continuous)
  have hG_lip : ∀ c : Comp, ∀ x y : ℝ^9, |G c x - G c y| ≤ K_all * ‖x - y‖ := by
    intro c x y
    let R := max ‖x‖ ‖y‖
    have hR : 0 ≤ R := le_trans (norm_nonneg x) (le_max_left _ _)
    refine le_of_tendsto ((hG_conv c x).sub (hG_conv c y)).abs ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (R + 4)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk_rad : R + 4 ≤ (φ k : ℝ) + 1 := by
      have : (N : ℝ) ≤ φ k := Nat.cast_le.mpr (le_trans hk (hφ_mono.id_le k))
      linarith
    exact (hF_unif R hR (φ k) hk_rad c x
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _)).2 y
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_right _ _)
  have hG_cont : ∀ c : Comp, Continuous (G c) := by
    intro c
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (K_all + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    calc |G c y - G c x| ≤ K_all * ‖y - x‖ := hG_lip c y x
      _ < (K_all + 1) * (ε / (K_all + 1)) := by nlinarith [norm_nonneg (y - x)]
      _ = ε := by field_simp [show K_all + 1 ≠ 0 by linarith]
  -- Uniform convergence on every closedBall 0 R via finite subcover
  have hG_unif : ∀ c : Comp, ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn (fun k => F (φ k) c) (G c) atTop (Metric.closedBall 0 R) := by
    intro c R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (K_all + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hcov : Metric.closedBall (0 : ℝ^9) R ⊆ ⋃ x ∈ Metric.closedBall (0 : ℝ^9) R, Metric.ball x δ :=
      fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self hδ)
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : ℝ^9) R).elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
    have hfin : ∀ᶠ k in atTop, ∀ z ∈ s, |F (φ k) c z - G c z| < ε / 2 := by
      have h1 : ∀ z ∈ s, ∀ᶠ k in atTop, |F (φ k) c z - G c z| < ε / 2 := fun z _ => by
        have h := Metric.tendsto_atTop.mp (hG_conv c z) (ε / 2) (half_pos hε)
        obtain ⟨N, hN⟩ := h
        filter_upwards [eventually_ge_atTop N] with k hk
        simpa [Real.dist_eq] using hN k hk
      have hall := (Filter.eventually_all_finset hs_fin.toFinset).mpr fun z hz =>
        h1 z (hs_fin.mem_toFinset.mp hz)
      filter_upwards [hall] with k hk z hz
      exact hk z (hs_fin.mem_toFinset.mpr hz)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R + 4)
    filter_upwards [hfin, eventually_ge_atTop N₀] with k hk_fin hk_rad x hx
    obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    have hzx : ‖z - x‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hxz
    have hk_r : R + 4 ≤ (φ k : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ φ k := Nat.cast_le.mpr (le_trans hk_rad (hφ_mono.id_le k))
      linarith
    have hF_lip := (hF_unif R hR (φ k) hk_r c z (hs_sub hzs)).2 x hx
    have hG_l := hG_lip c x z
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
  -- Assemble u, DF, and scalar partial derivatives g_i with gradients Dg_i
  let u : ℝ^9 → ℝ := fun x => G (Sum.inl ()) x
  let g : Fin 9 → ℝ^9 → ℝ := fun i x => G (Sum.inr (Sum.inl i)) x
  let DF : ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun x =>
    ∑ i : Fin 9, (g i x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) i)
  let Dg : Fin 9 → ℝ^9 → (ℝ^9 →L[ℝ] ℝ) := fun i x =>
    ∑ j : Fin 9, (G (Sum.inr (Sum.inr (i, j))) x) • (PiLp.proj 2 (fun _ : Fin 9 => ℝ) j)
  have hDF_unif : ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn (fun k => fderiv ℝ (w (φ k))) DF atTop (Metric.ball 0 R) := by
    intro R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp : ∀ i : Fin 9, ∀ᶠ k in atTop, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
        |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| < ε / 9 := fun i => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hG_unif (Sum.inr (Sum.inl i)) R hR)
        (ε / 9) (by positivity)
      filter_upwards [h] with k hk x hx
      simpa [Real.dist_eq, abs_sub_comm] using hk x hx
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun i _ => hcomp i] with k hk x hx
    have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := Metric.ball_subset_closedBall hx
    rw [dist_eq_norm, norm_sub_rev]
    have hle := clm_norm_le_sum_coords (fderiv ℝ (w (φ k)) x - DF x)
    have hterm : ∀ i : Fin 9,
        |(fderiv ℝ (w (φ k)) x - DF x) (EuclideanSpace.basisFun (Fin 9) ℝ i)| =
        |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| := by
      intro i
      have hDFi : DF x (b i) = G (Sum.inr (Sum.inl i)) x := by
        simp [DF, g, b, EuclideanSpace.single]
      change |(fderiv ℝ (w (φ k)) x) (b i) - DF x (b i)| = _
      rw [hDFi]
    have hle' : ‖fderiv ℝ (w (φ k)) x - DF x‖ ≤
        ∑ i : Fin 9, |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| :=
      hle.trans_eq (Finset.sum_congr rfl fun i _ => hterm i)
    calc ‖fderiv ℝ (w (φ k)) x - DF x‖
        ≤ ∑ i : Fin 9, |F (φ k) (Sum.inr (Sum.inl i)) x - G (Sum.inr (Sum.inl i)) x| := hle'
      _ < ∑ _i : Fin 9, (ε / 9) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i hi => hk i hi x hx_cl
      _ = ε := by simp; ring
  have hDg_unif : ∀ i : Fin 9, ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn (fun k => fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)))
        (Dg i) atTop (Metric.ball 0 R) := by
    intro i R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcomp : ∀ j : Fin 9, ∀ᶠ k in atTop, ∀ x ∈ Metric.closedBall (0 : ℝ^9) R,
        |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| < ε / 9 := fun j => by
      have h := Metric.tendstoUniformlyOn_iff.mp (hG_unif (Sum.inr (Sum.inr (i, j))) R hR)
        (ε / 9) (by positivity)
      filter_upwards [h] with k hk x hx
      simpa [Real.dist_eq, abs_sub_comm] using hk x hx
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (R + 4)
    filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun j _ => hcomp j,
      eventually_ge_atTop N₀] with k hk hkN x hx
    have hx_cl : x ∈ Metric.closedBall (0 : ℝ^9) R := Metric.ball_subset_closedBall hx
    have hrad : R ≤ (φ k : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ φ k := Nat.cast_le.mpr (le_trans hkN (hφ_mono.id_le k))
      linarith
    have hcd : ContDiffAt ℝ 2 (w (φ k)) x :=
      (hw_reg (φ k)).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hrad hx))
    have hfd_gi : HasFDerivAt (fun y => fderiv ℝ (w (φ k)) y (b i))
        ((fderiv ℝ (fderiv ℝ (w (φ k))) x).flip (b i)) x := by
      have h1 := ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa using h1.clm_apply (hasFDerivAt_const (b i) x)
    rw [dist_eq_norm, norm_sub_rev]
    have hle := clm_norm_le_sum_coords
      (fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)) x - Dg i x)
    have hterm : ∀ j : Fin 9,
        |(fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)) x - Dg i x)
          (EuclideanSpace.basisFun (Fin 9) ℝ j)| =
        |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| := by
      intro j
      have hDgj : Dg i x (b j) = G (Sum.inr (Sum.inr (i, j))) x := by
        simp [Dg, b, EuclideanSpace.single]
      have hfgj : fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)) x (b j) =
          fderiv ℝ (fderiv ℝ (w (φ k))) x (b j) (b i) := by
        rw [hfd_gi.fderiv]
        rfl
      change |fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)) x (b j) - Dg i x (b j)| = _
      rw [hfgj, hDgj]
    have hle' : ‖fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)) x - Dg i x‖ ≤
        ∑ j : Fin 9, |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| :=
      hle.trans_eq (Finset.sum_congr rfl fun j _ => hterm j)
    calc ‖fderiv ℝ (fun y => fderiv ℝ (w (φ k)) y (b i)) x - Dg i x‖
        ≤ ∑ j : Fin 9, |F (φ k) (Sum.inr (Sum.inr (i, j))) x - G (Sum.inr (Sum.inr (i, j))) x| := hle'
      _ < ∑ _j : Fin 9, (ε / 9) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j hj => hk j hj x hx_cl
      _ = ε := by simp; ring
  -- Deduce HasFDerivAt u (DF x) x and HasFDerivAt (g i) (Dg i x) x everywhere
  have hu_fderiv : ∀ x : ℝ^9, HasFDerivAt u (DF x) x := by
    intro x
    let R := ‖x‖ + 1
    obtain ⟨N, hN⟩ := exists_nat_gt (R + 4)
    have hshift_unif : TendstoUniformlyOn (fun k => fderiv ℝ (w (φ (k + N)))) DF atTop
        (Metric.ball 0 R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact (tendsto_add_atTop_nat N).eventually
        (Metric.tendstoUniformlyOn_iff.mp (hDF_unif R (by positivity)) ε hε)
    refine hasFDerivAt_of_tendstoUniformlyOn (f := fun k => w (φ (k + N)))
      Metric.isOpen_ball hshift_unif ?_ ?_
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith)
    · intro k z hz
      have hrad : R ≤ (φ (k + N) : ℝ) + 1 := by
        have h1 : (N : ℝ) ≤ φ (k + N) :=
          Nat.cast_le.mpr (le_trans (Nat.le_add_left N k) (hφ_mono.id_le (k + N)))
        linarith
      have hcd : ContDiffAt ℝ 2 (w (φ (k + N))) z :=
        (hw_reg (φ (k + N))).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hrad hz))
      exact (hcd.differentiableAt (by norm_num)).hasFDerivAt
    · intro z _
      exact (hG_conv (Sum.inl ()) z).comp (tendsto_add_atTop_nat N)
  have hg_fderiv : ∀ i : Fin 9, ∀ x : ℝ^9, HasFDerivAt (g i) (Dg i x) x := by
    intro i x
    let R := ‖x‖ + 1
    obtain ⟨N, hN⟩ := exists_nat_gt (R + 4)
    have hshift_unif : TendstoUniformlyOn
        (fun k => fderiv ℝ (fun y => fderiv ℝ (w (φ (k + N))) y (b i))) (Dg i) atTop
        (Metric.ball 0 R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact (tendsto_add_atTop_nat N).eventually
        (Metric.tendstoUniformlyOn_iff.mp (hDg_unif i R (by positivity)) ε hε)
    refine hasFDerivAt_of_tendstoUniformlyOn
      (f := fun k y => fderiv ℝ (w (φ (k + N))) y (b i))
      Metric.isOpen_ball hshift_unif ?_ ?_
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith)
    · intro k z hz
      have hrad : R ≤ (φ (k + N) : ℝ) + 1 := by
        have h1 : (N : ℝ) ≤ φ (k + N) :=
          Nat.cast_le.mpr (le_trans (Nat.le_add_left N k) (hφ_mono.id_le (k + N)))
        linarith
      have hcd : ContDiffAt ℝ 2 (w (φ (k + N))) z :=
        (hw_reg (φ (k + N))).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hrad hz))
      have h1 := ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      exact (h1.clm_apply (hasFDerivAt_const (b i) z)).differentiableAt.hasFDerivAt
    · intro z _
      exact (hG_conv (Sum.inr (Sum.inl i)) z).comp (tendsto_add_atTop_nat N)
  obtain ⟨hu_cd2, hΔu⟩ := assemble_contDiff_and_laplacian u g
    (fun i j x => G (Sum.inr (Sum.inr (i, j))) x)
    (fun i j => hG_cont (Sum.inr (Sum.inr (i, j)))) hu_fderiv hg_fderiv
  have hu_bd : ∀ x : ℝ^9, |u x| ≤ 1 := fun x => by
    refine le_of_tendsto (hG_conv (Sum.inl ()) x).abs ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkx : ‖x‖ < (φ k : ℝ) + 1 := by
      have : (N : ℝ) ≤ φ k := Nat.cast_le.mpr (le_trans hk (hφ_mono.id_le k))
      linarith
    exact (hw_bd (φ k) x hkx).1
  have hu_pde : ∀ x : ℝ^9, (Δ u) x + u x - (u x) ^ 3 = 0 := by
    intro x
    have hΔw : ∀ᶠ k in atTop,
        (∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) +
          F (φ k) (Sum.inl ()) x - (F (φ k) (Sum.inl ()) x) ^ 3 = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with k hk
      have hkx : ‖x‖ < (φ k : ℝ) + 1 := by
        have : (N : ℝ) ≤ φ k := Nat.cast_le.mpr (le_trans hk (hφ_mono.id_le k))
        linarith
      have hΔk : (Δ (w (φ k))) x = ∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x := by
        rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (w (φ k)) b) x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [iteratedFDeriv_two_apply]
        simp [F]
      rw [← hΔk]
      exact (hw_bd (φ k) x hkx).2
    have hlim : Tendsto (fun k =>
        (∑ i : Fin 9, F (φ k) (Sum.inr (Sum.inr (i, i))) x) +
          F (φ k) (Sum.inl ()) x - (F (φ k) (Sum.inl ()) x) ^ 3)
        atTop (𝓝 ((∑ i : Fin 9, G (Sum.inr (Sum.inr (i, i))) x) + u x - (u x) ^ 3)) :=
      ((tendsto_finsetSum _ fun i _ => hG_conv (Sum.inr (Sum.inr (i, i))) x).add
        (hG_conv (Sum.inl ()) x)).sub ((hG_conv (Sum.inl ()) x).pow 3)
    rw [hΔu x]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hΔw.mono fun _ h => h.symm))
  exact ⟨u, φ, hφ_mono, ⟨hu_cd2, ⟨1, hu_bd⟩, hu_pde⟩, fun x => hG_conv (Sum.inl ()) x⟩

end Solution
