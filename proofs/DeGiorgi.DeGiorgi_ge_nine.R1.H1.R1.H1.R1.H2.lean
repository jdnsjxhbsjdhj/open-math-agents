import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1
import Mathlib

/-!
# Strict comparison principle for the minimal surface operator (`DeGiorgi...R1.H2`)

If `u, v` are continuous on `closure Ω` and `C^2` on bounded open `Ω ⊆ ℝ^8`, with
`u ≤ v` on `frontier Ω` and `M(v) < M(u)` on `Ω`, then `u ≤ v` on `closure Ω`.

At an interior maximum `x ∈ Ω` of `f = u - v`, we have `∇u(x) = ∇v(x) =: p`, and for every
direction `d ∈ ℝ^8` the second directional derivative satisfies `D^2 f(x)(d, d) ≤ 0`.
Applying this to the basis vectors `e_i` and the bivector combinations `p_k e_l - p_l e_k`
yields
`M(u)(x) - M(v)(x) = ∑_i D^2 f(x)(e_i, e_i) + (1/2) ∑_{k,l} D^2 f(x)(p_k e_l - p_l e_k, p_k e_l - p_l e_k) ≤ 0`,
contradicting `M(v)(x) < M(u)(x)`.
-/

open scoped Laplacian

namespace OMA.P_DeGiorgi_H2

noncomputable section

abbrev E8 := EuclideanSpace ℝ (Fin 8)

private def e (i : Fin 8) : E8 := EuclideanSpace.single i 1

private lemma second_lineDeriv_eq_fderiv2 {g : E8 → ℝ} {x : E8}
    (hg : ContDiffAt ℝ 2 g x) (a b : E8) :
    lineDeriv ℝ (fun z => lineDeriv ℝ g z a) x b = (fderiv ℝ (fderiv ℝ g) x b) a := by
  have hev : (fun z => lineDeriv ℝ g z a) =ᶠ[nhds x] (fun z => fderiv ℝ g z a) := by
    filter_upwards [hg.eventually (by norm_num)] with z hz
    exact (hz.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have h_eq : lineDeriv ℝ (fun z => lineDeriv ℝ g z a) x b =
      lineDeriv ℝ (fun z => fderiv ℝ g z a) x b := by
    unfold lineDeriv
    have hcomp : (fun t : ℝ => lineDeriv ℝ g (x + t • b) a) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ g (x + t • b) a) := by
      have hcont : ContinuousAt (fun t : ℝ => x + t • b) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : x + (0 : ℝ) • b = x := by simp
      rw [← h0] at hev
      exact hcont.eventually hev
    exact hcomp.deriv_eq
  rw [h_eq]
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x := hf1.differentiableAt one_ne_zero
  have hclm := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hld := hclm.differentiableAt.lineDeriv_eq_fderiv (v := b)
  rw [hld, hclm.fderiv]
  simp

private lemma laplacian_eq_sum_fderiv2 (g : E8 → ℝ) (x : E8) :
    Δ g x = ∑ i : Fin 8, (fderiv ℝ (fderiv ℝ g) x (e i)) (e i) := by
  have hL := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 8) ℝ)
  rw [congrFun hL x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  rfl

private lemma fderiv2_sub {u v : E8 → ℝ} {x : E8}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (a b : E8) :
    (fderiv ℝ (fderiv ℝ (fun z => u z - v z)) x b) a =
      (fderiv ℝ (fderiv ℝ u) x b) a - (fderiv ℝ (fderiv ℝ v) x b) a := by
  have hev : fderiv ℝ (fun z => u z - v z) =ᶠ[nhds x] (fderiv ℝ u - fderiv ℝ v) := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with z hzu hzv
    exact fderiv_sub (hzu.differentiableAt (by norm_num)) (hzv.differentiableAt (by norm_num))
  have hfd : fderiv ℝ (fderiv ℝ (fun z => u z - v z)) x =
      fderiv ℝ (fderiv ℝ u - fderiv ℝ v) x := hev.fderiv_eq
  rw [hfd]
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hv1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_sub hu1 hv1]
  simp

private lemma fderiv_eq_zero_of_isLocalMax {f : E8 → ℝ} {x : E8}
    (hf : DifferentiableAt ℝ f x) (hmax : IsLocalMax f x) (d : E8) :
    fderiv ℝ f x d = 0 := by
  let φ : ℝ → ℝ := fun t => f (x + t • d)
  have hcont : ContinuousAt (fun t : ℝ => x + t • d) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have htend : Filter.Tendsto (fun t : ℝ => x + t • d) (nhds (0 : ℝ)) (nhds x) := by
    simpa using hcont.tendsto
  have hmaxφ : IsLocalMax φ 0 := by
    change ∀ᶠ t in nhds (0 : ℝ), f (x + t • d) ≤ f (x + (0 : ℝ) • d)
    rw [zero_smul, add_zero]
    exact htend.eventually hmax
  have hline : HasDerivAt φ (fderiv ℝ f x d) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • d) := by
      simpa using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 h1
  rw [← hline.deriv]
  exact hmaxφ.deriv_eq_zero

private lemma second_fderiv_nonpos_of_isLocalMax {Ω : Set E8} {f : E8 → ℝ} {x : E8}
    (hopen : IsOpen Ω) (hx : x ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hmax : ∀ y ∈ Ω, f y ≤ f x) (d : E8) :
    (fderiv ℝ (fderiv ℝ f) x d) d ≤ 0 := by
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hopen.mem_nhds hx)
  have hmax_loc : IsLocalMax f x :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) hmax
  have hcont_line : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hU_open : IsOpen {t : ℝ | x + t • d ∈ Ω} := hopen.preimage hcont_line
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | x + t • d ∈ Ω} := by simpa using hx
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  let φ : ℝ → ℝ := fun t => f (x + t • d)
  let ψ : ℝ → ℝ := fun t => fderiv ℝ f (x + t • d) d
  have hφ_deriv : ∀ t, |t| < δ → HasDerivAt φ (ψ t) t := by
    intro t ht
    have hmem : x + t • d ∈ Ω := hδ_sub (by simpa [Real.dist_eq] using ht)
    have hft : DifferentiableAt ℝ f (x + t • d) :=
      (hf.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add x
    exact hft.hasFDerivAt.comp_hasDerivAt t h1
  have hψ0 : ψ 0 = 0 := by
    simpa [ψ] using fderiv_eq_zero_of_isLocalMax (hfx.differentiableAt (by norm_num)) hmax_loc d
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hclm := hf1.hasFDerivAt.clm_apply (hasFDerivAt_const d x)
  have h1 : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hcomp := (show HasFDerivAt (fun z => fderiv ℝ f z d)
    ((fderiv ℝ (fderiv ℝ f) x).flip d) (x + (0 : ℝ) • d) by
      simpa using hclm).comp_hasDerivAt 0 h1
  by_contra hpos
  push Not at hpos
  have htend := hcomp.tendsto_slope_zero_right
  have htend' : Filter.Tendsto (fun t : ℝ => t⁻¹ * (ψ t - ψ 0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((fderiv ℝ (fderiv ℝ f) x d) d)) := by
    simpa [ψ, Function.comp_def, zero_add, smul_eq_mul] using htend
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < t⁻¹ * (ψ t - ψ 0) :=
    htend'.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
  let r : ℝ := min (δ / 2) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hδ₁_pos)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hr_lt_δ₁ : r < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 r) := by
    intro t ht
    have habs : |t| < δ := by
      rw [abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hr_lt_δ
    exact (hφ_deriv t habs).continuousAt.continuousWithinAt
  have hφ_diff : ∀ t ∈ Set.Ioo 0 r, HasDerivAt φ (ψ t) t := by
    intro t ht
    have habs : |t| < δ := by
      rw [abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 hr_lt_δ
    exact hφ_deriv t habs
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ ψ hr_pos hφ_cont hφ_diff
  have hr_mem : x + r • d ∈ Ω :=
    hδ_sub (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_δ)
  have hφ_le : φ r ≤ φ 0 := by
    simpa [φ] using hmax (x + r • d) hr_mem
  have hψc_le : ψ c ≤ 0 := by
    rw [hc_eq, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hφ_le) hr_pos.le
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact lt_trans hc_mem.2 hr_lt_δ₁
  have hslope_pos : (0 : ℝ) < c⁻¹ * (ψ c - ψ 0) := hδ₁ hc_dist hc_mem.1
  rw [hψ0, sub_zero] at hslope_pos
  have hψc_pos : 0 < ψ c := by
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc_mem.1
    nlinarith
  linarith

private lemma sos_bilinear_identity (L : E8 →L[ℝ] (E8 →L[ℝ] ℝ)) (p : Fin 8 → ℝ) :
    (∑ i : Fin 8, L (e i) (e i)) +
      (1 / 2 : ℝ) * ∑ k : Fin 8, ∑ l : Fin 8,
        L (p k • e l - p l • e k) (p k • e l - p l • e k) =
    (1 + ∑ k : Fin 8, (p k) ^ 2) * (∑ i : Fin 8, L (e i) (e i)) -
      ∑ i : Fin 8, ∑ j : Fin 8, p i * p j * L (e j) (e i) := by
  have hexpand : ∀ k l : Fin 8,
      L (p k • e l - p l • e k) (p k • e l - p l • e k) =
        (p k) ^ 2 * L (e l) (e l) - p k * p l * L (e l) (e k) -
        p l * p k * L (e k) (e l) + (p l) ^ 2 * L (e k) (e k) := by
    intro k l
    simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hexpand]
  have hsplit : (∑ k : Fin 8, ∑ l : Fin 8,
      ((p k) ^ 2 * L (e l) (e l) - p k * p l * L (e l) (e k) -
        p l * p k * L (e k) (e l) + (p l) ^ 2 * L (e k) (e k))) =
      (∑ k : Fin 8, ∑ l : Fin 8, (p k) ^ 2 * L (e l) (e l)) -
      (∑ k : Fin 8, ∑ l : Fin 8, p k * p l * L (e l) (e k)) -
      (∑ k : Fin 8, ∑ l : Fin 8, p l * p k * L (e k) (e l)) +
      (∑ k : Fin 8, ∑ l : Fin 8, (p l) ^ 2 * L (e k) (e k)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit]
  have h1 : (∑ k : Fin 8, ∑ l : Fin 8, (p k) ^ 2 * L (e l) (e l)) =
      (∑ k : Fin 8, (p k) ^ 2) * (∑ l : Fin 8, L (e l) (e l)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h4 : (∑ k : Fin 8, ∑ l : Fin 8, (p l) ^ 2 * L (e k) (e k)) =
      (∑ k : Fin 8, (p k) ^ 2) * (∑ l : Fin 8, L (e l) (e l)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h3 : (∑ k : Fin 8, ∑ l : Fin 8, p l * p k * L (e k) (e l)) =
      ∑ k : Fin 8, ∑ l : Fin 8, p k * p l * L (e l) (e k) := by
    rw [Finset.sum_comm]
  rw [h1, h4, h3]
  ring

end

end OMA.P_DeGiorgi_H2

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1.H2 := by
  intro Ω u v hopen hbdd hu_cont hv_cont hu_cd hv_cd hstrict hbdry w₀ hw₀
  by_contra hlt
  push Not at hlt
  let f : OMA.P_DeGiorgi_H2.E8 → ℝ := fun z => u z - v z
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  obtain ⟨x, hx_cl, hmax⟩ := hcomp.exists_isMaxOn ⟨w₀, hw₀⟩ (hu_cont.sub hv_cont)
  have hfx_pos : 0 < f x := lt_of_lt_of_le (sub_pos.mpr hlt) (hmax hw₀)
  have hx_not_fr : x ∉ frontier Ω := by
    intro hfr
    have hle := hbdry x hfr
    have : f x ≤ 0 := sub_nonpos.mpr hle
    linarith
  have hx_mem : x ∈ Ω := by
    by_contra hnot
    exact hx_not_fr ⟨hx_cl, by rwa [hopen.interior_eq]⟩
  have hux : ContDiffAt ℝ 2 u x := hu_cd.contDiffAt (hopen.mem_nhds hx_mem)
  have hvx : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (hopen.mem_nhds hx_mem)
  have hfx : ContDiffAt ℝ 2 f x := hux.sub hvx
  have hmax_Ω : ∀ y ∈ Ω, f y ≤ f x := fun y hy => hmax (subset_closure hy)
  have hmax_loc : IsLocalMax f x := Filter.eventually_of_mem (hopen.mem_nhds hx_mem) hmax_Ω
  let p : Fin 8 → ℝ := fun i => lineDeriv ℝ u x (OMA.P_DeGiorgi_H2.e i)
  have hp_eq : ∀ i : Fin 8, lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e i) = p i := by
    intro i
    have hdu := (hux.differentiableAt (by norm_num)).lineDeriv_eq_fderiv (v := OMA.P_DeGiorgi_H2.e i)
    have hdv := (hvx.differentiableAt (by norm_num)).lineDeriv_eq_fderiv (v := OMA.P_DeGiorgi_H2.e i)
    have hdf := OMA.P_DeGiorgi_H2.fderiv_eq_zero_of_isLocalMax
      (hfx.differentiableAt (by norm_num)) hmax_loc (OMA.P_DeGiorgi_H2.e i)
    have hsub : fderiv ℝ f x = fderiv ℝ u x - fderiv ℝ v x :=
      fderiv_sub (hux.differentiableAt (by norm_num)) (hvx.differentiableAt (by norm_num))
    rw [hsub] at hdf
    simp only [FunLike.coe_sub, Pi.sub_apply] at hdf
    dsimp only [p]
    linarith
  have hL_nonpos : ∀ d : OMA.P_DeGiorgi_H2.E8, (fderiv ℝ (fderiv ℝ f) x d) d ≤ 0 :=
    OMA.P_DeGiorgi_H2.second_fderiv_nonpos_of_isLocalMax hopen hx_mem (hu_cd.sub hv_cd) hmax_Ω
  have hsos_nonpos :
      (1 + ∑ k : Fin 8, (p k) ^ 2) *
        (∑ i : Fin 8, (fderiv ℝ (fderiv ℝ f) x (OMA.P_DeGiorgi_H2.e i)) (OMA.P_DeGiorgi_H2.e i)) -
      ∑ i : Fin 8, ∑ j : Fin 8,
        p i * p j * (fderiv ℝ (fderiv ℝ f) x (OMA.P_DeGiorgi_H2.e j)) (OMA.P_DeGiorgi_H2.e i) ≤ 0 := by
    rw [← OMA.P_DeGiorgi_H2.sos_bilinear_identity (fderiv ℝ (fderiv ℝ f) x) p]
    have h1 : (∑ i : Fin 8, (fderiv ℝ (fderiv ℝ f) x (OMA.P_DeGiorgi_H2.e i))
        (OMA.P_DeGiorgi_H2.e i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hL_nonpos (OMA.P_DeGiorgi_H2.e i)
    have h2 : (∑ k : Fin 8, ∑ l : Fin 8,
        (fderiv ℝ (fderiv ℝ f) x (p k • OMA.P_DeGiorgi_H2.e l - p l • OMA.P_DeGiorgi_H2.e k))
          (p k • OMA.P_DeGiorgi_H2.e l - p l • OMA.P_DeGiorgi_H2.e k)) ≤ 0 :=
      Finset.sum_nonpos fun k _ => Finset.sum_nonpos fun l _ =>
        hL_nonpos (p k • OMA.P_DeGiorgi_H2.e l - p l • OMA.P_DeGiorgi_H2.e k)
    linarith
  have hlap_sub :
      (∑ i : Fin 8, (fderiv ℝ (fderiv ℝ f) x (OMA.P_DeGiorgi_H2.e i)) (OMA.P_DeGiorgi_H2.e i)) =
        Δ u x - Δ v x := by
    rw [OMA.P_DeGiorgi_H2.laplacian_eq_sum_fderiv2 u x,
      OMA.P_DeGiorgi_H2.laplacian_eq_sum_fderiv2 v x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ =>
      OMA.P_DeGiorgi_H2.fderiv2_sub hux hvx (OMA.P_DeGiorgi_H2.e i) (OMA.P_DeGiorgi_H2.e i)
  have hhess_sub :
      (∑ i : Fin 8, ∑ j : Fin 8,
        p i * p j * (fderiv ℝ (fderiv ℝ f) x (OMA.P_DeGiorgi_H2.e j)) (OMA.P_DeGiorgi_H2.e i)) =
      (∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ u x (OMA.P_DeGiorgi_H2.e i) * lineDeriv ℝ u x (OMA.P_DeGiorgi_H2.e j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ u z (OMA.P_DeGiorgi_H2.e i)) x (OMA.P_DeGiorgi_H2.e j)) -
      (∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e i) * lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ v z (OMA.P_DeGiorgi_H2.e i)) x (OMA.P_DeGiorgi_H2.e j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [OMA.P_DeGiorgi_H2.fderiv2_sub hux hvx,
      OMA.P_DeGiorgi_H2.second_lineDeriv_eq_fderiv2 hux,
      OMA.P_DeGiorgi_H2.second_lineDeriv_eq_fderiv2 hvx, hp_eq i, hp_eq j]
    dsimp only [p]
    ring
  rw [hlap_sub, hhess_sub] at hsos_nonpos
  have hstrict_x := hstrict x hx_mem
  have hgrad_eq : (∑ i : Fin 8, (lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e i)) ^ 2) =
      ∑ i : Fin 8, (p i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by rw [hp_eq i]
  change (1 + ∑ i : Fin 8, (lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e i)) ^ 2) * Δ v x -
      ∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e i) * lineDeriv ℝ v x (OMA.P_DeGiorgi_H2.e j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ v z (OMA.P_DeGiorgi_H2.e i)) x (OMA.P_DeGiorgi_H2.e j) <
      (1 + ∑ i : Fin 8, (p i) ^ 2) * Δ u x -
      ∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ u x (OMA.P_DeGiorgi_H2.e i) * lineDeriv ℝ u x (OMA.P_DeGiorgi_H2.e j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ u z (OMA.P_DeGiorgi_H2.e i)) x (OMA.P_DeGiorgi_H2.e j) at hstrict_x
  rw [hgrad_eq] at hstrict_x
  linarith
