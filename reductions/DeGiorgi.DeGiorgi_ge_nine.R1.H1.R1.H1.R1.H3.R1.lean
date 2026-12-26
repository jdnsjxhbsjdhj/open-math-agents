import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.H1.R1.H3` (Jenkins-Serrin classical Dirichlet
family for the minimal surface equation on balls `B(0, R)` in `R^8` with radial-skew boundary data
`lam * (|x|^2 - |y|^2)`, vanishing at `lam = 0`, and continuous in `lam` at `e_0`) via the method
of continuity and classical comparison-principle geometry.

In `main` and the private lemmas below, we prove unconditionally in Lean 4:
1. Classical weak comparison principle for `C^2` solutions of the minimal surface equation on
   arbitrary bounded open subsets of `R^8` (`weak_comparison_mse`), via exact linearization of
   `M(u) - M(v)`, the exponential barrier `eps * exp(alpha * w 0)` on the compact superlevel set
   `{z in closure Omega | m / 2 <= u z - v z}`, and the spectral-free positive-definite identity
   `quadratic_mse_identity`.
2. Uniqueness of classical minimal surface Dirichlet solutions on `B(0, R)` and `R^2`-Lipschitz
   stability in the boundary amplitude `lam`.
3. Explicit quadratic global barriers `vPlus` and `vMinus` on `B(0, R)` with `M(vPlus) <= 0 <= M(vMinus)`
   and explicit `(4 * t + 2) * R`-Lipschitz constant, yielding via the Rado-Haar translation method
   the uniform global Lipschitz a priori estimate `|u w1 - u w2| <= (4 * t + 2) * R * ||w1 - w2||`
   for every classical minimal surface solution with boundary data `t * (|x|^2 - |y|^2)`.
4. Coordinate-free invariance of the minimal surface operator under linear isometries (`O(8)`),
   negation, translations, and constant shifts, yielding automatic `O(4) x O(4)` radial invariance
   (via Householder reflections on each 4D block) and block-swap anti-symmetry `f s r = -f r s`.
5. Connectedness assembly (`isPreconnected_Ici`) for the method of continuity on `[0, infty)` from
   the trivial base solution at `t = 0`, reducing `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.H1.R1.H3` to
   the two classical elliptic PDE pillars:
   - `H1`: Continuity-method openness (local perturbation / Implicit Function Theorem around a
     globally Lipschitz classical solution on `B(0, R)`).
   - `H2`: Continuity-method closedness (interior `C^3` compactness/regularity for a uniformly
     Lipschitz, uniformly convergent sequence of classical minimal surface solutions on `B(0, R)`).
-/

open scoped Laplacian

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1_H3_R1

/-- Continuity-method openness for the minimal surface Dirichlet problem on a ball `B(0, R)` in
`R^8`: given a globally Lipschitz classical `C^3` solution `u0` with boundary data
`t0 * (|x|^2 - |y|^2)` (`t0 >= 0`), there exists `delta > 0` such that classical `C^3` solutions
exist for all boundary amplitudes `t >= 0` with `|t - t0| < delta`. -/
def H1 : Prop :=
  let e : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun i => EuclideanSpace.single i 1
  let quadBC : EuclideanSpace ℝ (Fin 8) → ℝ := fun w =>
    (∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2) - (∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2)
  ∀ (R t₀ : ℝ), 2 ≤ R → 0 ≤ t₀ →
    ∀ u₀ : EuclideanSpace ℝ (Fin 8) → ℝ,
      ContinuousOn u₀ (Metric.closedBall 0 R) →
      ContDiffOn ℝ 3 u₀ (Metric.ball 0 R) →
      (∀ w ∈ Metric.ball 0 R,
        (1 + ∑ i : Fin 8, (lineDeriv ℝ u₀ w (e i)) ^ 2) * (Δ u₀ w) -
          ∑ i : Fin 8, ∑ j : Fin 8,
            lineDeriv ℝ u₀ w (e i) * lineDeriv ℝ u₀ w (e j) *
            lineDeriv ℝ (fun z => lineDeriv ℝ u₀ z (e i)) w (e j) = 0) →
      (∀ w ∈ Metric.sphere 0 R, u₀ w = t₀ * quadBC w) →
      (∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
        |u₀ w₁ - u₀ w₂| ≤ (4 * t₀ + 2) * R * ‖w₁ - w₂‖) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
          ∃ u : EuclideanSpace ℝ (Fin 8) → ℝ,
            ContinuousOn u (Metric.closedBall 0 R) ∧
            ContDiffOn ℝ 3 u (Metric.ball 0 R) ∧
            (∀ w ∈ Metric.ball 0 R,
              (1 + ∑ i : Fin 8, (lineDeriv ℝ u w (e i)) ^ 2) * (Δ u w) -
                ∑ i : Fin 8, ∑ j : Fin 8,
                  lineDeriv ℝ u w (e i) * lineDeriv ℝ u w (e j) *
                  lineDeriv ℝ (fun z => lineDeriv ℝ u z (e i)) w (e j) = 0) ∧
            (∀ w ∈ Metric.sphere 0 R, u w = t * quadBC w)

/-- Interior `C^3` compactness and regularity for uniformly Lipschitz, uniformly convergent
sequences of classical minimal surface solutions on a ball `B(0, R)` in `R^8` (De Giorgi-Nash-Moser
and Schauder interior estimates). -/
def H2 : Prop :=
  let e : Fin 8 → EuclideanSpace ℝ (Fin 8) := fun i => EuclideanSpace.single i 1
  ∀ (R L : ℝ), 2 ≤ R → 0 ≤ L →
    ∀ (u : ℕ → EuclideanSpace ℝ (Fin 8) → ℝ) (u_lim : EuclideanSpace ℝ (Fin 8) → ℝ),
      (∀ k : ℕ, ContinuousOn (u k) (Metric.closedBall 0 R)) →
      (∀ k : ℕ, ContDiffOn ℝ 3 (u k) (Metric.ball 0 R)) →
      (∀ k : ℕ, ∀ w ∈ Metric.ball 0 R,
        (1 + ∑ i : Fin 8, (lineDeriv ℝ (u k) w (e i)) ^ 2) * (Δ (u k) w) -
          ∑ i : Fin 8, ∑ j : Fin 8,
            lineDeriv ℝ (u k) w (e i) * lineDeriv ℝ (u k) w (e j) *
            lineDeriv ℝ (fun z => lineDeriv ℝ (u k) z (e i)) w (e j) = 0) →
      (∀ k : ℕ, ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
        |u k w₁ - u k w₂| ≤ L * ‖w₁ - w₂‖) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Metric.closedBall 0 R,
        |u k w - u_lim w| < ε) →
      ContDiffOn ℝ 3 u_lim (Metric.ball 0 R) ∧
      (∀ w ∈ Metric.ball 0 R,
        (1 + ∑ i : Fin 8, (lineDeriv ℝ u_lim w (e i)) ^ 2) * (Δ u_lim w) -
          ∑ i : Fin 8, ∑ j : Fin 8,
            lineDeriv ℝ u_lim w (e i) * lineDeriv ℝ u_lim w (e j) *
            lineDeriv ℝ (fun z => lineDeriv ℝ u_lim z (e i)) w (e j) = 0)

section

private noncomputable def e8 (i : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  EuclideanSpace.single i 1

private def block1 (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ∑ i : Fin 4, (w ⟨i.val, by omega⟩) ^ 2

private def block2 (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  ∑ i : Fin 4, (w ⟨i.val + 4, by omega⟩) ^ 2

private def quadBC (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  block1 w - block2 w

private noncomputable def mseOp (u : EuclideanSpace ℝ (Fin 8) → ℝ)
    (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  (1 + ∑ i : Fin 8, (lineDeriv ℝ u w (e8 i)) ^ 2) * (Δ u w) -
    ∑ i : Fin 8, ∑ j : Fin 8,
      lineDeriv ℝ u w (e8 i) * lineDeriv ℝ u w (e8 j) *
      lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) w (e8 j)

private lemma sum_sq_eq_blocks (w : EuclideanSpace ℝ (Fin 8)) :
    (∑ i : Fin 8, (w i) ^ 2) = block1 w + block2 w := by
  simp [block1, block2, Fin.sum_univ_eight, Fin.sum_univ_four]
  ring

private lemma norm_sq_eq_blocks (w : EuclideanSpace ℝ (Fin 8)) :
    ‖w‖ ^ 2 = block1 w + block2 w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact sum_sq_eq_blocks w

private lemma abs_quadBC_le_norm_sq (w : EuclideanSpace ℝ (Fin 8)) :
    |quadBC w| ≤ ‖w‖ ^ 2 := by
  have hb1 : 0 ≤ block1 w := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb2 : 0 ≤ block2 w := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [norm_sq_eq_blocks, quadBC, abs_le]
  constructor <;> linarith

/- Calculus helpers and weak comparison principle -/

private lemma second_deriv_nonpos_of_isLocalMax
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (hmax : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hg1 : ContDiffAt ℝ 1 (deriv g) 0 := hg.derivWithin (by norm_num)
  have hdd : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg1.differentiableAt one_ne_zero).hasDerivAt
  have hgt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ • (deriv g t - deriv g 0) := by
    have h1 := hdd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
    simpa [zero_add] using h1
  have hderiv_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv g t := by
    filter_upwards [hgt, self_mem_nhdsWithin] with t ht htpos
    rw [hd0, sub_zero, smul_eq_mul] at ht
    have ht_inv_pos : 0 < t⁻¹ := inv_pos.mpr htpos
    nlinarith
  have hdiff_ev : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ g t := by
    filter_upwards [hg.eventually (by norm_num)] with t ht
    exact ht.differentiableAt (by norm_num)
  have hcont_ev : ∀ᶠ t in nhds (0 : ℝ), ContinuousAt g t := by
    filter_upwards [hdiff_ev] with t ht
    exact ht.continuousAt
  have hcomb : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < deriv g t ∧ g t ≤ g 0 ∧ DifferentiableAt ℝ g t ∧ ContinuousAt g t := by
    filter_upwards [hderiv_pos,
      hmax.filter_mono nhdsWithin_le_nhds,
      hdiff_ev.filter_mono nhdsWithin_le_nhds,
      hcont_ev.filter_mono nhdsWithin_le_nhds] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδ_pos, hδ⟩ := hcomb
  have hcont_Icc : ContinuousOn g (Set.Icc 0 (δ / 2)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hg.continuousAt.continuousWithinAt
    · have ht_ball : dist t 0 < δ := by
        simp only [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        linarith [ht.2]
      exact (hδ ht_ball ht_pos).2.2.2.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ g (Set.Ioo 0 (δ / 2)) := by
    intro t ht
    have ht_ball : dist t 0 < δ := by
      simp only [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    exact (hδ ht_ball ht.1).2.2.1.differentiableWithinAt
  have hhalf_pos : (0 : ℝ) < δ / 2 := half_pos hδ_pos
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hhalf_pos hcont_Icc hdiff_Ioo
  have hc_ball : dist c 0 < δ := by
    simp only [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    linarith [hc_mem.2]
  have hc_pos : 0 < deriv g c := (hδ hc_ball hc_mem.1).1
  have hhalf_ball : dist (δ / 2) 0 < δ := by
    simp only [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hhalf_le : g (δ / 2) ≤ g 0 := (hδ hhalf_ball hhalf_pos).2.1
  rw [hc_eq] at hc_pos
  have hnum_nonpos : g (δ / 2) - g 0 ≤ 0 := sub_nonpos.mpr hhalf_le
  have hdiv_nonpos : (g (δ / 2) - g 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_nonpos (by linarith)
  linarith

private lemma second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt
    {g : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)}
    (hg : ContDiffAt ℝ 2 g w) (u v : EuclideanSpace ℝ (Fin 8)) :
    lineDeriv ℝ (fun z => lineDeriv ℝ g z u) w v = iteratedFDeriv ℝ 2 g w ![v, u] := by
  have hev : (fun z => lineDeriv ℝ g z u) =ᶠ[nhds w] (fun z => fderiv ℝ g z u) := by
    filter_upwards [hg.eventually (by norm_num)] with z hz
    exact (hz.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have h_eq : lineDeriv ℝ (fun z => lineDeriv ℝ g z u) w v =
      lineDeriv ℝ (fun z => fderiv ℝ g z u) w v := by
    unfold lineDeriv
    have hcomp : (fun t : ℝ => lineDeriv ℝ g (w + t • v) u) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ g (w + t • v) u) := by
      have hcont : ContinuousAt (fun t : ℝ => w + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w + (0 : ℝ) • v = w := by simp
      rw [← h0] at hev
      exact hcont.eventually hev
    exact hcomp.deriv_eq
  rw [h_eq]
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) w := hg.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) w := hf1.differentiableAt one_ne_zero
  have hclm := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
  have hld := hclm.differentiableAt.lineDeriv_eq_fderiv (v := v)
  rw [hld, hclm.fderiv, iteratedFDeriv_two_apply]
  simp

private lemma laplacian_eq_sum_fderiv_two
    {g : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)} :
    Δ g w = ∑ i : Fin 8, fderiv ℝ (fderiv ℝ g) w (e8 i) (e8 i) := by
  have hL := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 8) ℝ)
  rw [congrFun hL w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  simp [e8]

private lemma iteratedFDeriv_two_nonpos_of_isLocalMax
    {h : EuclideanSpace ℝ (Fin 8) → ℝ} {w₀ : EuclideanSpace ℝ (Fin 8)}
    (hh : ContDiffAt ℝ 2 h w₀) (hmax : IsLocalMax h w₀) (d : EuclideanSpace ℝ (Fin 8)) :
    iteratedFDeriv ℝ 2 h w₀ ![d, d] ≤ 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 8) := fun t => w₀ + t • d
  let g : ℝ → ℝ := h ∘ γ
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiffAt ℝ 2 g 0 := by
    have h0 : γ 0 = w₀ := by simp [γ]
    have hh0 : ContDiffAt ℝ 2 h (γ 0) := by simpa [h0] using hh
    exact hh0.comp (0 : ℝ) hγ_cd.contDiffAt
  have hg_max : IsLocalMax g 0 := by
    have h0 : γ 0 = w₀ := by simp [γ]
    have hcont : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
    rw [← h0] at hmax
    exact hmax.comp_tendsto hcont
  have h2_le : deriv (deriv g) 0 ≤ 0 := second_deriv_nonpos_of_isLocalMax hg_cd hg_max
  have hderiv_ev : deriv g =ᶠ[nhds (0 : ℝ)] fun t => fderiv ℝ h (γ t) d := by
    have h0 : γ 0 = w₀ := by simp [γ]
    have hev_h : ∀ᶠ z in nhds w₀, DifferentiableAt ℝ h z := by
      filter_upwards [hh.eventually (by norm_num)] with z hz
      exact hz.differentiableAt (by norm_num)
    rw [← h0] at hev_h
    filter_upwards [hγ_cd.continuous.continuousAt.eventually hev_h] with t ht
    have hγt : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add w₀
    exact (ht.hasFDerivAt.comp_hasDerivAt t hγt).deriv
  have hdd_eq : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 h w₀ ![d, d] := by
    rw [hderiv_ev.deriv_eq]
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ h) w₀ := hh.fderiv_right (by norm_num)
    have hγ0 : HasDerivAt γ d 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add w₀
    have h0 : γ 0 = w₀ := by simp [γ]
    have hfd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) w₀) (γ 0) := by
      simpa [h0] using (hf1.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt 0 hγ0
    have happ := hcomp.clm_apply (hasDerivAt_const (0 : ℝ) d)
    have hder := happ.deriv
    simp only [Function.comp_def, h0] at hder
    rw [hder, iteratedFDeriv_two_apply]
    simp
  linarith

private lemma quadratic_mse_identity
    (B : EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)
    (p : Fin 8 → ℝ) :
    2 * ((1 + ∑ i : Fin 8, (p i) ^ 2) *
          (∑ i : Fin 8, B (e8 i) (e8 i)) -
        ∑ i : Fin 8, ∑ j : Fin 8,
          p i * p j * B (e8 j) (e8 i)) =
      2 * (∑ i : Fin 8, B (e8 i) (e8 i)) +
      ∑ i : Fin 8, ∑ j : Fin 8,
        B (p j • e8 i - p i • e8 j) (p j • e8 i - p i • e8 j) := by
  let H : Fin 8 → Fin 8 → ℝ := fun i j => B (e8 i) (e8 j)
  have hexp : ∀ i j : Fin 8,
      B (p j • e8 i - p i • e8 j) (p j • e8 i - p i • e8 j) =
      (p j) ^ 2 * H i i - p j * p i * H i j - p i * p j * H j i + (p i) ^ 2 * H j j := by
    intro i j
    simp only [map_sub, map_smul, ContinuousLinearMap.coe_sub', Pi.sub_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, H]
    ring
  simp_rw [hexp]
  have hsum_split :
      (∑ i : Fin 8, ∑ j : Fin 8,
        ((p j) ^ 2 * H i i - p j * p i * H i j - p i * p j * H j i + (p i) ^ 2 * H j j)) =
      (∑ i : Fin 8, ∑ j : Fin 8, (p j) ^ 2 * H i i) -
      (∑ i : Fin 8, ∑ j : Fin 8, p j * p i * H i j) -
      (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * H j i) +
      (∑ i : Fin 8, ∑ j : Fin 8, (p i) ^ 2 * H j j) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_split]
  have h1 : (∑ i : Fin 8, ∑ j : Fin 8, (p j) ^ 2 * H i i) =
      (∑ j : Fin 8, (p j) ^ 2) * (∑ i : Fin 8, H i i) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  have h4 : (∑ i : Fin 8, ∑ j : Fin 8, (p i) ^ 2 * H j j) =
      (∑ i : Fin 8, (p i) ^ 2) * (∑ j : Fin 8, H j j) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, p j * p i * H i j) =
      (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * H j i) := Finset.sum_comm
  rw [h1, h4, h2]
  change 2 * ((1 + ∑ i : Fin 8, p i ^ 2) * (∑ i : Fin 8, H i i) -
      ∑ i : Fin 8, ∑ j : Fin 8, p i * p j * H j i) =
    2 * (∑ i : Fin 8, H i i) +
      ((∑ j : Fin 8, p j ^ 2) * (∑ i : Fin 8, H i i) -
       (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * H j i) -
       (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * H j i) +
       (∑ i : Fin 8, p i ^ 2) * (∑ j : Fin 8, H j j))
  ring

private lemma mse_diff_linear_identity
    (p q : Fin 8 → ℝ) (Hu Hv : Fin 8 → Fin 8 → ℝ) :
    ((1 + ∑ i : Fin 8, (p i) ^ 2) * (∑ i : Fin 8, Hu i i) -
      ∑ i : Fin 8, ∑ j : Fin 8, p i * p j * Hu j i) -
    ((1 + ∑ i : Fin 8, (q i) ^ 2) * (∑ i : Fin 8, Hv i i) -
      ∑ i : Fin 8, ∑ j : Fin 8, q i * q j * Hv j i) =
    ((1 + ∑ i : Fin 8, (p i) ^ 2) * (∑ i : Fin 8, (Hu i i - Hv i i)) -
      ∑ i : Fin 8, ∑ j : Fin 8, p i * p j * (Hu j i - Hv j i)) +
    ∑ k : Fin 8,
      ((p k + q k) * (∑ i : Fin 8, Hv i i) -
        (∑ i : Fin 8, p i * Hv k i) -
        (∑ j : Fin 8, q j * Hv j k)) * (p k - q k) := by
  have hlap_diff :
      (1 + ∑ i : Fin 8, (p i) ^ 2) * (∑ i : Fin 8, Hu i i) -
      (1 + ∑ i : Fin 8, (q i) ^ 2) * (∑ i : Fin 8, Hv i i) =
      (1 + ∑ i : Fin 8, (p i) ^ 2) * (∑ i : Fin 8, (Hu i i - Hv i i)) +
      ∑ k : Fin 8, (p k + q k) * (∑ i : Fin 8, Hv i i) * (p k - q k) := by
    have hsq : (∑ i : Fin 8, (p i) ^ 2) - (∑ i : Fin 8, (q i) ^ 2) =
        ∑ k : Fin 8, (p k + q k) * (p k - q k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hsum_sub : (∑ i : Fin 8, (Hu i i - Hv i i)) =
        (∑ i : Fin 8, Hu i i) - (∑ i : Fin 8, Hv i i) := by
      rw [Finset.sum_sub_distrib]
    have hmul : (∑ k : Fin 8, (p k + q k) * (∑ i : Fin 8, Hv i i) * (p k - q k)) =
        (∑ k : Fin 8, (p k + q k) * (p k - q k)) * (∑ i : Fin 8, Hv i i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum_sub, hmul, ← hsq]
    ring
  have hhess_diff :
      (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * Hu j i) -
      (∑ i : Fin 8, ∑ j : Fin 8, q i * q j * Hv j i) =
      (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * (Hu j i - Hv j i)) +
      (∑ k : Fin 8, (∑ i : Fin 8, p i * Hv k i) * (p k - q k)) +
      (∑ k : Fin 8, (∑ j : Fin 8, q j * Hv j k) * (p k - q k)) := by
    have h1 : (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * (Hu j i - Hv j i)) =
        (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * Hu j i) -
        (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * Hv j i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h2 : (∑ k : Fin 8, (∑ i : Fin 8, p i * Hv k i) * (p k - q k)) =
        ∑ i : Fin 8, ∑ k : Fin 8, p i * (p k - q k) * Hv k i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h3 : (∑ k : Fin 8, (∑ j : Fin 8, q j * Hv j k) * (p k - q k)) =
        ∑ k : Fin 8, ∑ j : Fin 8, (p k - q k) * q j * Hv j k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, h2, h3]
    have h23 :
        (∑ i : Fin 8, ∑ j : Fin 8, p i * (p j - q j) * Hv j i) +
        (∑ i : Fin 8, ∑ j : Fin 8, (p i - q i) * q j * Hv j i) =
        (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * Hv j i) -
        (∑ i : Fin 8, ∑ j : Fin 8, q i * q j * Hv j i) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have hfirst_split :
      (∑ k : Fin 8,
        ((p k + q k) * (∑ i : Fin 8, Hv i i) -
          (∑ i : Fin 8, p i * Hv k i) -
          (∑ j : Fin 8, q j * Hv j k)) * (p k - q k)) =
      (∑ k : Fin 8, (p k + q k) * (∑ i : Fin 8, Hv i i) * (p k - q k)) -
      (∑ k : Fin 8, (∑ i : Fin 8, p i * Hv k i) * (p k - q k)) -
      (∑ k : Fin 8, (∑ j : Fin 8, q j * Hv j k) * (p k - q k)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hfirst_split]
  linarith

private lemma hasDerivAt_exp_coord0 (α : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    HasDerivAt (fun t : ℝ => Real.exp (α * (w + t • e8 i) 0))
      ((if i = 0 then α else 0) * Real.exp (α * w 0)) 0 := by
  have hfun : (fun t : ℝ => Real.exp (α * (w + t • e8 i) 0)) =
      fun t : ℝ => Real.exp (α * w 0 + t * (if i = 0 then α else 0)) := by
    ext t
    congr 1
    simp only [e8, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; simp; ring
    · have hne : (0 : Fin 8) ≠ i := Ne.symm hi
      simp [hi, hne]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => α * w 0 + t * (if i = 0 then α else 0))
      (if i = 0 then α else 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (if i = 0 then α else 0)).const_add (α * w 0)
    rwa [one_mul] at h
  have hexp := hlin.exp
  have hval : Real.exp (α * w 0 + (0 : ℝ) * (if i = 0 then α else 0)) * (if i = 0 then α else 0) =
      (if i = 0 then α else 0) * Real.exp (α * w 0) := by
    simp [mul_comm]
  rwa [hval] at hexp

private lemma lineDeriv_exp_coord0 (α : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    lineDeriv ℝ (fun z : EuclideanSpace ℝ (Fin 8) => Real.exp (α * z 0)) w (e8 i) =
      (if i = 0 then α else 0) * Real.exp (α * w 0) :=
  (hasDerivAt_exp_coord0 α w i).deriv

private lemma second_lineDeriv_exp_coord0 (α : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    lineDeriv ℝ
      (fun z => lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 8) => Real.exp (α * y 0)) z (e8 i))
      w (e8 j) =
      (if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w 0) := by
  have hfun :
      (fun z : EuclideanSpace ℝ (Fin 8) =>
        lineDeriv ℝ (fun y : EuclideanSpace ℝ (Fin 8) => Real.exp (α * y 0)) z (e8 i)) =
      fun z => (if i = 0 then α else 0) * Real.exp (α * z 0) := by
    ext z
    exact lineDeriv_exp_coord0 α z i
  rw [hfun]
  unfold lineDeriv
  have hder := (hasDerivAt_exp_coord0 α w j).const_mul (if i = 0 then α else 0)
  have hval : (if i = 0 then α else 0) * ((if j = 0 then α else 0) * Real.exp (α * w 0)) =
      (if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w 0) := by ring
  rw [hval] at hder
  exact hder.deriv

private lemma contDiff_exp_coord0 (α : ℝ) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 8) => Real.exp (α * z 0)) := by
  have hproj : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 8) => z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 8) : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp (contDiff_const.mul hproj)

private lemma weak_comparison_mse
    {Ω : Set (EuclideanSpace ℝ (Fin 8))} {u v : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    (hmse : ∀ w ∈ Ω, mseOp v w ≤ mseOp u w)
    (hfront : ∀ w ∈ frontier Ω, u w ≤ v w) :
    ∀ w ∈ closure Ω, u w ≤ v w := by
  intro w hw_cl
  by_contra hlt
  push Not at hlt
  let h : EuclideanSpace ℝ (Fin 8) → ℝ := u - v
  have hcl_compact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  have hh_cont : ContinuousOn h (closure Ω) := hu_cont.sub hv_cont
  obtain ⟨w_max, hw_max_cl, hw_max_isMax⟩ :=
    hcl_compact.exists_isMaxOn ⟨w, hw_cl⟩ hh_cont
  have hm_pos : 0 < h w_max := by
    have hge : h w ≤ h w_max := hw_max_isMax hw_cl
    have hhw : 0 < h w := sub_pos.mpr hlt
    linarith
  let m : ℝ := h w_max
  let S : Set (EuclideanSpace ℝ (Fin 8)) := closure Ω ∩ h ⁻¹' Set.Ici (m / 2)
  have hS_closed : IsClosed S :=
    hh_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hS_compact : IsCompact S :=
    hcl_compact.of_isClosed_subset hS_closed Set.inter_subset_left
  have hw_max_S : w_max ∈ S := ⟨hw_max_cl, by show m / 2 ≤ m; linarith⟩
  have hS_sub_Ω : S ⊆ Ω := by
    intro z hz
    have hcl_eq : closure Ω = Ω ∪ frontier Ω := by
      rw [closure_eq_interior_union_frontier, hΩ_open.interior_eq]
    have hz_cl : z ∈ Ω ∪ frontier Ω := hcl_eq ▸ hz.1
    refine hz_cl.resolve_right fun hzf => ?_
    have hle : h z ≤ 0 := sub_nonpos.mpr (hfront z hzf)
    have hge : m / 2 ≤ h z := hz.2
    linarith
  let b₀ : EuclideanSpace ℝ (Fin 8) → ℝ := fun z =>
    (fderiv ℝ u z (e8 0) + fderiv ℝ v z (e8 0)) *
      (∑ i : Fin 8, iteratedFDeriv ℝ 2 v z ![e8 i, e8 i]) -
    (∑ i : Fin 8, fderiv ℝ u z (e8 i) * iteratedFDeriv ℝ 2 v z ![e8 0, e8 i]) -
    (∑ j : Fin 8, fderiv ℝ v z (e8 j) * iteratedFDeriv ℝ 2 v z ![e8 j, e8 0])
  have hb₀_cont : ContinuousOn b₀ S := by
    intro z hz
    have hzΩ : z ∈ Ω := hS_sub_Ω hz
    have hu_at : ContDiffAt ℝ 2 u z := hu_cd.contDiffAt (hΩ_open.mem_nhds hzΩ)
    have hv_at : ContDiffAt ℝ 2 v z := hv_cd.contDiffAt (hΩ_open.mem_nhds hzΩ)
    have hfu_cont : ContinuousAt (fderiv ℝ u) z :=
      (hu_at.fderiv_right (m := 1) (by norm_num)).continuousAt
    have hfv_cont : ContinuousAt (fderiv ℝ v) z :=
      (hv_at.fderiv_right (m := 1) (by norm_num)).continuousAt
    have h2v_cont : ContinuousAt (iteratedFDeriv ℝ 2 v) z :=
      hv_at.continuousAt_iteratedFDeriv (le_refl 2)
    have hfu_i : ∀ i : Fin 8, ContinuousAt (fun y => fderiv ℝ u y (e8 i)) z := fun i =>
      hfu_cont.clm_apply continuousAt_const
    have hfv_i : ∀ i : Fin 8, ContinuousAt (fun y => fderiv ℝ v y (e8 i)) z := fun i =>
      hfv_cont.clm_apply continuousAt_const
    have h2v_ij : ∀ a b : Fin 8,
        ContinuousAt (fun y => iteratedFDeriv ℝ 2 v y ![e8 a, e8 b]) z := fun a b =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 8)) ℝ
        ![e8 a, e8 b]).continuous.continuousAt.comp h2v_cont
    have hb_at : ContinuousAt b₀ z := by
      refine ((((hfu_i 0).add (hfv_i 0)).mul
        (tendsto_finsetSum Finset.univ fun i _ => h2v_ij i i)).sub
        (tendsto_finsetSum Finset.univ fun i _ => (hfu_i i).mul (h2v_ij 0 i))).sub
        (tendsto_finsetSum Finset.univ fun j _ => (hfv_i j).mul (h2v_ij j 0))
    exact hb_at.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hS_compact.exists_bound_of_continuousOn hb₀_cont
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hb₀_bound : ∀ z ∈ S, |b₀ z| ≤ B := fun z hz => by
    have h1 := hB₀ z hz
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left B₀ 0)
  have hcoord0_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 8) => z 0) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 8) :
      EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ).continuous.continuousOn
  obtain ⟨C, hC⟩ := hS_compact.exists_bound_of_continuousOn hcoord0_cont
  have hcoord0_le : ∀ z ∈ S, z 0 ≤ C := fun z hz => by
    have h1 := hC z hz
    rw [Real.norm_eq_abs] at h1
    exact le_trans (le_abs_self _) h1
  let α : ℝ := B + 1
  have hα_pos : 0 < α := by linarith
  let ε : ℝ := (m / 8) / Real.exp (α * C)
  have hε_pos : 0 < ε := div_pos (by linarith) (Real.exp_pos _)
  let φ : EuclideanSpace ℝ (Fin 8) → ℝ := fun z => Real.exp (α * z 0)
  let g : EuclideanSpace ℝ (Fin 8) → ℝ := fun z => h z + ε * φ z
  have hg_cont : ContinuousOn g S :=
    (hh_cont.mono Set.inter_subset_left).add
      (continuousOn_const.mul (contDiff_exp_coord0 α).continuous.continuousOn)
  obtain ⟨w₀, hw₀_S, hw₀_max⟩ := hS_compact.exists_isMaxOn ⟨w_max, hw_max_S⟩ hg_cont
  have hw₀_Ω : w₀ ∈ Ω := hS_sub_Ω hw₀_S
  have hεφ_le : ε * φ w₀ ≤ m / 8 := by
    have hexp_le : Real.exp (α * w₀ 0) ≤ Real.exp (α * C) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcoord0_le w₀ hw₀_S) (le_of_lt hα_pos))
    have hden_pos : 0 < Real.exp (α * C) := Real.exp_pos _
    dsimp only [ε, φ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    nlinarith
  have hw₀_gt : m / 2 < h w₀ := by
    have hge : g w_max ≤ g w₀ := hw₀_max hw_max_S
    have hφ_pos : 0 < ε * φ w_max := mul_pos hε_pos (Real.exp_pos _)
    dsimp only [g] at hge
    change m + ε * φ w_max ≤ h w₀ + ε * φ w₀ at hge
    linarith
  have hu_at : ContDiffAt ℝ 2 u w₀ := hu_cd.contDiffAt (hΩ_open.mem_nhds hw₀_Ω)
  have hv_at : ContDiffAt ℝ 2 v w₀ := hv_cd.contDiffAt (hΩ_open.mem_nhds hw₀_Ω)
  have hh_at : ContDiffAt ℝ 2 h w₀ := hu_at.sub hv_at
  have hφ_at : ContDiffAt ℝ 2 φ w₀ := (contDiff_exp_coord0 α).contDiffAt
  have hg_at : ContDiffAt ℝ 2 g w₀ := hh_at.add (contDiffAt_const.mul hφ_at)
  have hmax_loc : IsLocalMax g w₀ := by
    have hev_h : ∀ᶠ z in nhds w₀, m / 2 < h z :=
      hh_at.continuousAt.eventually (Ioi_mem_nhds hw₀_gt)
    filter_upwards [hΩ_open.mem_nhds hw₀_Ω, hev_h] with z hzΩ hzh
    exact hw₀_max ⟨subset_closure hzΩ, le_of_lt hzh⟩
  -- At the local maximum w₀, the gradient of g vanishes
  have hgrad_g : ∀ k : Fin 8, lineDeriv ℝ g w₀ (e8 k) = 0 := by
    intro k
    let γ : ℝ → EuclideanSpace ℝ (Fin 8) := fun t => w₀ + t • e8 k
    have hgγ_max : IsLocalMax (g ∘ γ) 0 := by
      have h0 : γ 0 = w₀ := by simp [γ]
      have hcont : ContinuousAt γ 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      rw [← h0] at hmax_loc
      exact hmax_loc.comp_tendsto hcont
    exact hgγ_max.deriv_eq_zero
  let p : Fin 8 → ℝ := fun i => lineDeriv ℝ u w₀ (e8 i)
  let q : Fin 8 → ℝ := fun i => lineDeriv ℝ v w₀ (e8 i)
  have hdiff_grad : ∀ k : Fin 8,
      p k - q k = - (ε * ((if k = 0 then α else 0) * Real.exp (α * w₀ 0))) := by
    intro k
    have hdu : DifferentiableAt ℝ u w₀ := hu_at.differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ v w₀ := hv_at.differentiableAt (by norm_num)
    have hdh : DifferentiableAt ℝ h w₀ := hdu.sub hdv
    have hdφ : DifferentiableAt ℝ φ w₀ := hφ_at.differentiableAt (by norm_num)
    have hdg_fd : HasFDerivAt g (fderiv ℝ u w₀ - fderiv ℝ v w₀ + ε • fderiv ℝ φ w₀) w₀ :=
      (hdu.hasFDerivAt.sub hdv.hasFDerivAt).add (hdφ.hasFDerivAt.const_mul ε)
    have hgk : lineDeriv ℝ g w₀ (e8 k) = 0 := hgrad_g k
    rw [hdg_fd.differentiableAt.lineDeriv_eq_fderiv, hdg_fd.fderiv] at hgk
    have hpu : p k = fderiv ℝ u w₀ (e8 k) := hdu.lineDeriv_eq_fderiv
    have hqv : q k = fderiv ℝ v w₀ (e8 k) := hdv.lineDeriv_eq_fderiv
    have hφk : (if k = 0 then α else 0) * Real.exp (α * w₀ 0) = fderiv ℝ φ w₀ (e8 k) := by
      rw [← hdφ.lineDeriv_eq_fderiv]
      exact (lineDeriv_exp_coord0 α w₀ k).symm
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at hgk
    rw [hpu, hqv, hφk]
    linarith
  -- Second-order nonpositivity of g at w₀ via quadratic_mse_identity
  have hB_nonpos :
      (1 + ∑ i : Fin 8, (p i) ^ 2) *
        (∑ i : Fin 8, fderiv ℝ (fderiv ℝ g) w₀ (e8 i) (e8 i)) -
      ∑ i : Fin 8, ∑ j : Fin 8,
        p i * p j * fderiv ℝ (fderiv ℝ g) w₀ (e8 j) (e8 i) ≤ 0 := by
    have hid := quadratic_mse_identity (fderiv ℝ (fderiv ℝ g) w₀) p
    have hdiag : (∑ i : Fin 8, fderiv ℝ (fderiv ℝ g) w₀ (e8 i) (e8 i)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      have hle := iteratedFDeriv_two_nonpos_of_isLocalMax hg_at hmax_loc (e8 i)
      rw [iteratedFDeriv_two_apply] at hle
      simpa using hle
    have hoff : (∑ i : Fin 8, ∑ j : Fin 8,
        fderiv ℝ (fderiv ℝ g) w₀ (p j • e8 i - p i • e8 j) (p j • e8 i - p i • e8 j)) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      have hle := iteratedFDeriv_two_nonpos_of_isLocalMax hg_at hmax_loc
        (p j • e8 i - p i • e8 j)
      rw [iteratedFDeriv_two_apply] at hle
      simpa using hle
    linarith
  -- Express second derivatives of g = (u - v) + ε * φ
  have hf2_g : ∀ i j : Fin 8,
      fderiv ℝ (fderiv ℝ g) w₀ (e8 j) (e8 i) =
      (fderiv ℝ (fderiv ℝ u) w₀ (e8 j) (e8 i) - fderiv ℝ (fderiv ℝ v) w₀ (e8 j) (e8 i)) +
      ε * ((if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w₀ 0)) := by
    intro i j
    have hf1_ev : fderiv ℝ g =ᶠ[nhds w₀] (fderiv ℝ u - fderiv ℝ v) + ε • fderiv ℝ φ := by
      filter_upwards [hu_at.eventually (by norm_num), hv_at.eventually (by norm_num),
        hφ_at.eventually (by norm_num)] with z hzu hzv hzφ
      have hdu := hzu.differentiableAt (by norm_num)
      have hdv := hzv.differentiableAt (by norm_num)
      have hdφ := hzφ.differentiableAt (by norm_num)
      exact ((hdu.hasFDerivAt.sub hdv.hasFDerivAt).add (hdφ.hasFDerivAt.const_mul ε)).fderiv
    have hdu1 : DifferentiableAt ℝ (fderiv ℝ u) w₀ :=
      (hu_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hdv1 : DifferentiableAt ℝ (fderiv ℝ v) w₀ :=
      (hv_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hdφ1 : DifferentiableAt ℝ (fderiv ℝ φ) w₀ :=
      (hφ_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfd2 : fderiv ℝ (fderiv ℝ g) w₀ =
        (fderiv ℝ (fderiv ℝ u) w₀ - fderiv ℝ (fderiv ℝ v) w₀) +
        ε • fderiv ℝ (fderiv ℝ φ) w₀ := by
      rw [hf1_ev.fderiv_eq, fderiv_add (hdu1.sub hdv1) (hdφ1.const_smul ε),
          fderiv_sub hdu1 hdv1, fderiv_const_smul hdφ1]
    have hφ2 : fderiv ℝ (fderiv ℝ φ) w₀ (e8 j) (e8 i) =
        (if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w₀ 0) := by
      have hsec := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hφ_at (e8 i) (e8 j)
      rw [iteratedFDeriv_two_apply] at hsec
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
      rw [← hsec]
      exact second_lineDeriv_exp_coord0 α w₀ i j
    rw [hfd2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hφ2]
  -- Evaluate the ε * φ second-order contribution
  let Hu : Fin 8 → Fin 8 → ℝ := fun a b => fderiv ℝ (fderiv ℝ u) w₀ (e8 a) (e8 b)
  let Hv : Fin 8 → Fin 8 → ℝ := fun a b => fderiv ℝ (fderiv ℝ v) w₀ (e8 a) (e8 b)
  have hmse_u : mseOp u w₀ =
      (1 + ∑ i : Fin 8, (p i) ^ 2) * (∑ i : Fin 8, Hu i i) -
      ∑ i : Fin 8, ∑ j : Fin 8, p i * p j * Hu j i := by
    unfold mseOp
    rw [laplacian_eq_sum_fderiv_two]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsec := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hu_at (e8 i) (e8 j)
    rw [iteratedFDeriv_two_apply] at hsec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
    rw [hsec]
  have hmse_v : mseOp v w₀ =
      (1 + ∑ i : Fin 8, (q i) ^ 2) * (∑ i : Fin 8, Hv i i) -
      ∑ i : Fin 8, ∑ j : Fin 8, q i * q j * Hv j i := by
    unfold mseOp
    rw [laplacian_eq_sum_fderiv_two]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsec := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hv_at (e8 i) (e8 j)
    rw [iteratedFDeriv_two_apply] at hsec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
    rw [hsec]
  have hb₀_eq : b₀ w₀ =
      (p 0 + q 0) * (∑ i : Fin 8, Hv i i) -
      (∑ i : Fin 8, p i * Hv 0 i) -
      (∑ j : Fin 8, q j * Hv j 0) := by
    dsimp only [b₀, p, q, Hv]
    have hdu := hu_at.differentiableAt (by norm_num)
    have hdv := hv_at.differentiableAt (by norm_num)
    simp_rw [hdu.lineDeriv_eq_fderiv, hdv.lineDeriv_eq_fderiv, iteratedFDeriv_two_apply]
    simp
  have hfirst_sum :
      (∑ k : Fin 8,
        ((p k + q k) * (∑ i : Fin 8, Hv i i) -
          (∑ i : Fin 8, p i * Hv k i) -
          (∑ j : Fin 8, q j * Hv j k)) * (p k - q k)) =
      b₀ w₀ * (-(ε * α * Real.exp (α * w₀ 0))) := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · rw [← hb₀_eq, hdiff_grad 0]
      simp only [↓reduceIte]
      ring
    · intro k _ hk
      rw [hdiff_grad k, if_neg hk]
      ring
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hφ_diag :
      (∑ i : Fin 8, (if i = 0 then α else 0) * (if i = 0 then α else 0) * Real.exp (α * w₀ 0)) =
      α ^ 2 * Real.exp (α * w₀ 0) := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp [sq]
    · intro i _ hi; simp [hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hφ_hess :
      (∑ i : Fin 8, ∑ j : Fin 8,
        p i * p j * ((if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w₀ 0))) =
      (p 0) ^ 2 * (α ^ 2 * Real.exp (α * w₀ 0)) := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · rw [Finset.sum_eq_single (0 : Fin 8)]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hsplit_g :
      (1 + ∑ i : Fin 8, (p i) ^ 2) *
        (∑ i : Fin 8, fderiv ℝ (fderiv ℝ g) w₀ (e8 i) (e8 i)) -
      ∑ i : Fin 8, ∑ j : Fin 8,
        p i * p j * fderiv ℝ (fderiv ℝ g) w₀ (e8 j) (e8 i) =
      ((1 + ∑ i : Fin 8, (p i) ^ 2) * (∑ i : Fin 8, (Hu i i - Hv i i)) -
        ∑ i : Fin 8, ∑ j : Fin 8, p i * p j * (Hu j i - Hv j i)) +
      ε * ((1 + ∑ i : Fin 8, (p i) ^ 2) - (p 0) ^ 2) * (α ^ 2 * Real.exp (α * w₀ 0)) := by
    simp_rw [hf2_g]
    have hdiag_split :
        (∑ i : Fin 8, ((Hu i i - Hv i i) +
          ε * ((if i = 0 then α else 0) * (if i = 0 then α else 0) * Real.exp (α * w₀ 0)))) =
        (∑ i : Fin 8, (Hu i i - Hv i i)) + ε * (α ^ 2 * Real.exp (α * w₀ 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hφ_diag]
    have hhess_split :
        (∑ i : Fin 8, ∑ j : Fin 8, p i * p j *
          ((Hu j i - Hv j i) +
            ε * ((if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w₀ 0)))) =
        (∑ i : Fin 8, ∑ j : Fin 8, p i * p j * (Hu j i - Hv j i)) +
        ε * ((p 0) ^ 2 * (α ^ 2 * Real.exp (α * w₀ 0))) := by
      have hinner : ∀ i j : Fin 8,
          p i * p j * ((Hu j i - Hv j i) +
            ε * ((if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w₀ 0))) =
          p i * p j * (Hu j i - Hv j i) +
          ε * (p i * p j *
            ((if i = 0 then α else 0) * (if j = 0 then α else 0) * Real.exp (α * w₀ 0))) := by
        intro i j; ring
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, hφ_hess]
    rw [hdiag_split, hhess_split]
    ring
  have hlin := mse_diff_linear_identity p q Hu Hv
  rw [← hmse_u, ← hmse_v, hfirst_sum] at hlin
  have hmse_ge : 0 ≤ mseOp u w₀ - mseOp v w₀ := sub_nonneg.mpr (hmse w₀ hw₀_Ω)
  have hA00_ge : 1 ≤ (1 + ∑ i : Fin 8, (p i) ^ 2) - (p 0) ^ 2 := by
    have hmem : (p 0) ^ 2 ≤ ∑ i : Fin 8, (p i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ (0 : Fin 8))
    linarith
  have hb₀_ge : -B ≤ b₀ w₀ := neg_le_of_abs_le (hb₀_bound w₀ hw₀_S)
  have hfactor_pos : 0 < ε * α * Real.exp (α * w₀ 0) :=
    mul_pos (mul_pos hε_pos hα_pos) (Real.exp_pos _)
  have hterm_ge : ε * α ^ 2 * Real.exp (α * w₀ 0) ≤
      ε * ((1 + ∑ i : Fin 8, (p i) ^ 2) - (p 0) ^ 2) * (α ^ 2 * Real.exp (α * w₀ 0)) := by
    have hnn : 0 ≤ ε * (α ^ 2 * Real.exp (α * w₀ 0)) :=
      mul_nonneg (le_of_lt hε_pos) (mul_nonneg (sq_nonneg α) (le_of_lt (Real.exp_pos _)))
    nlinarith
  have hfinal_pos : 0 < ε * α ^ 2 * Real.exp (α * w₀ 0) + b₀ w₀ * (ε * α * Real.exp (α * w₀ 0)) := by
    have hrew : ε * α ^ 2 * Real.exp (α * w₀ 0) + b₀ w₀ * (ε * α * Real.exp (α * w₀ 0)) =
        (ε * α * Real.exp (α * w₀ 0)) * (α + b₀ w₀) := by ring
    rw [hrew]
    exact mul_pos hfactor_pos (by linarith)
  linarith

/- Invariance properties of the minimal surface operator -/

private lemma mseOp_congr_nhds {u v : EuclideanSpace ℝ (Fin 8) → ℝ}
    {w : EuclideanSpace ℝ (Fin 8)} (huv : u =ᶠ[nhds w] v) :
    mseOp u w = mseOp v w := by
  have hld_ev : ∀ i : Fin 8,
      (fun z => lineDeriv ℝ u z (e8 i)) =ᶠ[nhds w] (fun z => lineDeriv ℝ v z (e8 i)) := by
    intro i
    filter_upwards [huv.eventually_nhds] with z hz
    unfold lineDeriv
    have hcomp : (fun t : ℝ => u (z + t • e8 i)) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => v (z + t • e8 i)) := by
      have hcont : ContinuousAt (fun t : ℝ => z + t • e8 i) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : z + (0 : ℝ) • e8 i = z := by simp
      rw [← h0] at hz
      exact hcont.eventually hz
    exact hcomp.deriv_eq
  have hld : ∀ i : Fin 8, lineDeriv ℝ u w (e8 i) = lineDeriv ℝ v w (e8 i) := fun i =>
    (hld_ev i).self_of_nhds
  have hld2 : ∀ i j : Fin 8,
      lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) w (e8 j) =
      lineDeriv ℝ (fun z => lineDeriv ℝ v z (e8 i)) w (e8 j) := by
    intro i j
    unfold lineDeriv
    have hcomp : (fun t : ℝ => lineDeriv ℝ u (w + t • e8 j) (e8 i)) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => lineDeriv ℝ v (w + t • e8 j) (e8 i)) := by
      have hcont : ContinuousAt (fun t : ℝ => w + t • e8 j) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : w + (0 : ℝ) • e8 j = w := by simp
      have hev := hld_ev i
      rw [← h0] at hev
      exact hcont.eventually hev
    exact hcomp.deriv_eq
  have hlap : Δ u w = Δ v w := (InnerProductSpace.laplacian_congr_nhds huv).self_of_nhds
  unfold mseOp
  rw [hlap]
  simp_rw [hld, hld2]

private lemma mseOp_add_const {u : EuclideanSpace ℝ (Fin 8) → ℝ}
    {w : EuclideanSpace ℝ (Fin 8)} (hu : ContDiffAt ℝ 2 u w) (c : ℝ) :
    mseOp (fun z => u z + c) w = mseOp u w := by
  have hld_ev : ∀ i : Fin 8,
      (fun z => lineDeriv ℝ (fun y => u y + c) z (e8 i)) =
      (fun z => lineDeriv ℝ u z (e8 i)) := by
    intro i
    ext z
    unfold lineDeriv
    exact deriv_add_const c
  have hld_pt : ∀ (z : EuclideanSpace ℝ (Fin 8)) (i : Fin 8),
      lineDeriv ℝ (fun y => u y + c) z (e8 i) = lineDeriv ℝ u z (e8 i) := fun z i =>
    congrFun (hld_ev i) z
  have hlap : Δ (fun z => u z + c) w = Δ u w := by
    have h := hu.laplacian_add (contDiffAt_const (c := c))
    change Δ (fun z => u z + c) w = Δ u w + Δ (fun _ : EuclideanSpace ℝ (Fin 8) => c) w at h
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero] at h
    exact h
  unfold mseOp
  rw [hlap]
  simp_rw [hld_ev, hld_pt]

private lemma mseOp_neg {u : EuclideanSpace ℝ (Fin 8) → ℝ}
    {w : EuclideanSpace ℝ (Fin 8)} :
    mseOp (fun z => -u z) w = -mseOp u w := by
  have hld : ∀ i : Fin 8,
      (fun z => lineDeriv ℝ (fun y => -u y) z (e8 i)) =
      (fun z => -(lineDeriv ℝ u z (e8 i))) := by
    intro i
    ext z
    unfold lineDeriv
    exact deriv.neg
  have hld_pt : ∀ (z : EuclideanSpace ℝ (Fin 8)) (i : Fin 8),
      lineDeriv ℝ (fun y => -u y) z (e8 i) = -(lineDeriv ℝ u z (e8 i)) := fun z i =>
    congrFun (hld i) z
  have hld2 : ∀ i j : Fin 8,
      lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => -u y) z (e8 i)) w (e8 j) =
      -lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) w (e8 j) := by
    intro i j
    rw [hld i]
    unfold lineDeriv
    exact deriv.neg
  have hlap : Δ (fun z => -u z) w = -(Δ u w) :=
    congrFun (InnerProductSpace.laplacian_neg (f := u)) w
  unfold mseOp
  rw [hlap]
  simp_rw [hld2, hld_pt]
  have hsq : ∀ i : Fin 8, (-lineDeriv ℝ u w (e8 i)) ^ 2 = (lineDeriv ℝ u w (e8 i)) ^ 2 := fun i =>
    neg_sq _
  simp_rw [hsq]
  have hsum :
      (∑ i : Fin 8, ∑ j : Fin 8,
        (-lineDeriv ℝ u w (e8 i)) * (-lineDeriv ℝ u w (e8 j)) *
          (-lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) w (e8 j))) =
      -(∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ u w (e8 i) * lineDeriv ℝ u w (e8 j) *
          lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) w (e8 j)) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  ring

private lemma mseOp_comp_add {u : EuclideanSpace ℝ (Fin 8) → ℝ}
    {w h : EuclideanSpace ℝ (Fin 8)} (hu : ContDiffAt ℝ 2 u (w + h)) :
    mseOp (fun z => u (z + h)) w = mseOp u (w + h) := by
  have hld : ∀ i : Fin 8, ∀ z : EuclideanSpace ℝ (Fin 8),
      lineDeriv ℝ (fun y => u (y + h)) z (e8 i) = lineDeriv ℝ u (z + h) (e8 i) := by
    intro i z
    unfold lineDeriv
    have hfun : (fun t : ℝ => u (z + t • e8 i + h)) =
        fun t : ℝ => u ((z + h) + t • e8 i) := by
      ext t; congr 1; abel
    rw [hfun]
  have hld2 : ∀ i j : Fin 8,
      lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => u (y + h)) z (e8 i)) w (e8 j) =
      lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) (w + h) (e8 j) := by
    intro i j
    have hfun : (fun z => lineDeriv ℝ (fun y => u (y + h)) z (e8 i)) =
        fun z => lineDeriv ℝ u (z + h) (e8 i) := funext fun z => hld i z
    rw [hfun]
    change deriv (fun t : ℝ => lineDeriv ℝ u (w + t • e8 j + h) (e8 i)) 0 =
      deriv (fun t : ℝ => lineDeriv ℝ u ((w + h) + t • e8 j) (e8 i)) 0
    congr 1
    ext t
    congr 1
    abel
  have hcomp_cd : ContDiffAt ℝ 2 (fun z => u (z + h)) w :=
    hu.comp w (contDiffAt_id.add contDiffAt_const)
  have hlap : Δ (fun z => u (z + h)) w = Δ u (w + h) := by
    rw [laplacian_eq_sum_fderiv_two, laplacian_eq_sum_fderiv_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hcomp_cd (e8 i) (e8 i)
    have h2 := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hu (e8 i) (e8 i)
    rw [iteratedFDeriv_two_apply] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    rw [← h1, ← h2, hld2 i i]
  unfold mseOp
  rw [hlap]
  simp_rw [hld2, hld]

private lemma mseOp_comp_linearIsometryEquiv
    (Q : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8))
    {u : EuclideanSpace ℝ (Fin 8) → ℝ} {w : EuclideanSpace ℝ (Fin 8)}
    (hu : ContDiffAt ℝ 2 u (Q w)) :
    mseOp (fun z => u (Q z)) w = mseOp u (Q w) := by
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  let bQ := b.map Q
  have hb_eq : ∀ i : Fin 8, b i = e8 i := fun i => EuclideanSpace.basisFun_apply (Fin 8) ℝ i
  have hbQ_eq : ∀ i : Fin 8, bQ i = Q (e8 i) := fun i => by
    simp [bQ, hb_eq]
  have hcomp_cd : ContDiffAt ℝ 2 (fun z => u (Q z)) w :=
    hu.comp w Q.toContinuousLinearEquiv.contDiff.contDiffAt
  have hfd_comp : ∀ z, ContDiffAt ℝ 2 u (Q z) →
      ∀ v : EuclideanSpace ℝ (Fin 8),
        lineDeriv ℝ (fun y => u (Q y)) z v = fderiv ℝ u (Q z) (Q v) := by
    intro z hz v
    have hd_u : DifferentiableAt ℝ u (Q z) := hz.differentiableAt (by norm_num)
    have hd_Q : HasFDerivAt (fun y => Q y) (Q.toContinuousLinearEquiv : _ →L[ℝ] _) z :=
      Q.toContinuousLinearEquiv.hasFDerivAt
    have hd_comp := hd_u.hasFDerivAt.comp z hd_Q
    change lineDeriv ℝ (u ∘ Q) z v = _
    rw [hd_comp.differentiableAt.lineDeriv_eq_fderiv, hd_comp.fderiv]
    rfl
  have hfd2_comp : ∀ i j : Fin 8,
      lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => u (Q y)) z (e8 i)) w (e8 j) =
      fderiv ℝ (fderiv ℝ u) (Q w) (Q (e8 j)) (Q (e8 i)) := by
    intro i j
    have hev : (fun z => lineDeriv ℝ (fun y => u (Q y)) z (e8 i)) =ᶠ[nhds w]
        fun z => fderiv ℝ u (Q z) (Q (e8 i)) := by
      have hcontQ : ContinuousAt (fun z => Q z) w := Q.continuous.continuousAt
      filter_upwards [hcontQ.eventually (hu.eventually (by norm_num))] with z hz
      exact hfd_comp z hz (e8 i)
    have h_eq : lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => u (Q y)) z (e8 i)) w (e8 j) =
        lineDeriv ℝ (fun z => fderiv ℝ u (Q z) (Q (e8 i))) w (e8 j) := by
      unfold lineDeriv
      have hcomp : (fun t : ℝ => lineDeriv ℝ (fun y => u (Q y)) (w + t • e8 j) (e8 i)) =ᶠ[nhds 0]
          fun t : ℝ => fderiv ℝ u (Q (w + t • e8 j)) (Q (e8 i)) := by
        have hcont : ContinuousAt (fun t : ℝ => w + t • e8 j) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have h0 : w + (0 : ℝ) • e8 j = w := by simp
        rw [← h0] at hev
        exact hcont.eventually hev
      exact hcomp.deriv_eq
    rw [h_eq]
    have hdu1 : DifferentiableAt ℝ (fderiv ℝ u) (Q w) :=
      (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hd_Q : HasFDerivAt (fun y => Q y) (Q.toContinuousLinearEquiv : _ →L[ℝ] _) w :=
      Q.toContinuousLinearEquiv.hasFDerivAt
    have hcomp1 := hdu1.hasFDerivAt.comp w hd_Q
    have happ := hcomp1.clm_apply (hasFDerivAt_const (Q (e8 i)) w)
    change lineDeriv ℝ (fun y => (fderiv ℝ u ∘ Q) y (Q (e8 i))) w (e8 j) = _
    rw [happ.differentiableAt.lineDeriv_eq_fderiv, happ.fderiv]
    simp
  -- Gradient norm squared invariance via Parseval
  let L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ := fderiv ℝ u (Q w)
  let g : EuclideanSpace ℝ (Fin 8) := (InnerProductSpace.toDual ℝ _).symm L
  have hL_eq : ∀ v, L v = inner ℝ g v := fun v => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := L) (x := v)
    exact h.symm
  have hgrad_sq :
      (∑ i : Fin 8, (lineDeriv ℝ (fun z => u (Q z)) w (e8 i)) ^ 2) =
      (∑ i : Fin 8, (lineDeriv ℝ u (Q w) (e8 i)) ^ 2) := by
    have h1 : (∑ i : Fin 8, (lineDeriv ℝ (fun z => u (Q z)) w (e8 i)) ^ 2) =
        ∑ i : Fin 8, (inner ℝ (bQ i) g) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfd_comp w hu (e8 i)]
      change (L (Q (e8 i))) ^ 2 = (inner ℝ (bQ i) g) ^ 2
      rw [hL_eq, real_inner_comm, hbQ_eq]
    have h2 : (∑ i : Fin 8, (lineDeriv ℝ u (Q w) (e8 i)) ^ 2) =
        ∑ i : Fin 8, (inner ℝ (b i) g) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hu.differentiableAt (by norm_num)).lineDeriv_eq_fderiv]
      change (L (e8 i)) ^ 2 = (inner ℝ (b i) g) ^ 2
      rw [hL_eq, real_inner_comm, hb_eq]
    rw [h1, h2, bQ.sum_sq_inner_right g, b.sum_sq_inner_right g]
  -- Laplacian invariance via orthonormal basis bQ
  have hlap : Δ (fun z => u (Q z)) w = Δ u (Q w) := by
    rw [laplacian_eq_sum_fderiv_two]
    have hL_bQ := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u bQ
    rw [congrFun hL_bQ (Q w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsec := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hcomp_cd (e8 i) (e8 i)
    rw [iteratedFDeriv_two_apply] at hsec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
    rw [← hsec, hfd2_comp i i, iteratedFDeriv_two_apply]
    simp [hbQ_eq]
  -- Hessian quadratic form invariance via basis expansion of g
  have hhess :
      (∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ (fun z => u (Q z)) w (e8 i) *
        lineDeriv ℝ (fun z => u (Q z)) w (e8 j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => u (Q y)) z (e8 i)) w (e8 j)) =
      (∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ u (Q w) (e8 i) *
        lineDeriv ℝ u (Q w) (e8 j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) (Q w) (e8 j)) := by
    let B := fderiv ℝ (fderiv ℝ u) (Q w)
    have h1 :
        (∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ (fun z => u (Q z)) w (e8 i) *
          lineDeriv ℝ (fun z => u (Q z)) w (e8 j) *
          lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => u (Q y)) z (e8 i)) w (e8 j)) =
        B g g := by
      have hrew : ∀ i j : Fin 8,
          lineDeriv ℝ (fun z => u (Q z)) w (e8 i) *
          lineDeriv ℝ (fun z => u (Q z)) w (e8 j) *
          lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => u (Q y)) z (e8 i)) w (e8 j) =
          B (inner ℝ (bQ j) g • bQ j) (inner ℝ (bQ i) g • bQ i) := by
        intro i j
        rw [hfd_comp w hu (e8 i), hfd_comp w hu (e8 j), hfd2_comp i j]
        change L (Q (e8 i)) * L (Q (e8 j)) * B (Q (e8 j)) (Q (e8 i)) =
          B (inner ℝ (bQ j) g • bQ j) (inner ℝ (bQ i) g • bQ i)
        rw [hL_eq, hL_eq, real_inner_comm (Q (e8 i)) g, real_inner_comm (Q (e8 j)) g,
            ← hbQ_eq i, ← hbQ_eq j]
        simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hrew]
      have hsum_j : ∀ i : Fin 8,
          (∑ j : Fin 8, B (inner ℝ (bQ j) g • bQ j) (inner ℝ (bQ i) g • bQ i)) =
          B g (inner ℝ (bQ i) g • bQ i) := by
        intro i
        rw [← ContinuousLinearMap.sum_apply, ← map_sum, bQ.sum_repr' g]
      simp_rw [hsum_j, ← map_sum, bQ.sum_repr' g]
    have h2 :
        (∑ i : Fin 8, ∑ j : Fin 8,
          lineDeriv ℝ u (Q w) (e8 i) *
          lineDeriv ℝ u (Q w) (e8 j) *
          lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) (Q w) (e8 j)) =
        B g g := by
      have hrew : ∀ i j : Fin 8,
          lineDeriv ℝ u (Q w) (e8 i) *
          lineDeriv ℝ u (Q w) (e8 j) *
          lineDeriv ℝ (fun z => lineDeriv ℝ u z (e8 i)) (Q w) (e8 j) =
          B (inner ℝ (b j) g • b j) (inner ℝ (b i) g • b i) := by
        intro i j
        have hdu := hu.differentiableAt (by norm_num)
        have hsec := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hu (e8 i) (e8 j)
        rw [iteratedFDeriv_two_apply] at hsec
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
        rw [hdu.lineDeriv_eq_fderiv, hdu.lineDeriv_eq_fderiv, hsec]
        change L (e8 i) * L (e8 j) * B (e8 j) (e8 i) =
          B (inner ℝ (b j) g • b j) (inner ℝ (b i) g • b i)
        rw [hL_eq, hL_eq, real_inner_comm (e8 i) g, real_inner_comm (e8 j) g,
            ← hb_eq i, ← hb_eq j]
        simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hrew]
      have hsum_j : ∀ i : Fin 8,
          (∑ j : Fin 8, B (inner ℝ (b j) g • b j) (inner ℝ (b i) g • b i)) =
          B g (inner ℝ (b i) g • b i) := by
        intro i
        rw [← ContinuousLinearMap.sum_apply, ← map_sum, b.sum_repr' g]
      simp_rw [hsum_j, ← map_sum, b.sum_repr' g]
    rw [h1, h2]
  unfold mseOp
  rw [hgrad_sq, hlap, hhess]

/- Explicit O(4) x O(4) reflections and block swap -/

private noncomputable def first4 (w : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i : Fin 4 => w ⟨i.val, by omega⟩)

private noncomputable def last4 (w : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i : Fin 4 => w ⟨i.val + 4, by omega⟩)

private noncomputable def combine4 (x y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun i : Fin 8 =>
    if h : i.val < 4 then x ⟨i.val, h⟩ else y ⟨i.val - 4, by omega⟩)

private lemma norm_sq_first4 (w : EuclideanSpace ℝ (Fin 8)) :
    ‖first4 w‖ ^ 2 = block1 w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [first4, block1]

private lemma norm_sq_last4 (w : EuclideanSpace ℝ (Fin 8)) :
    ‖last4 w‖ ^ 2 = block2 w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [last4, block2]

private lemma block1_combine4 (x y : EuclideanSpace ℝ (Fin 4)) :
    block1 (combine4 x y) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [block1, combine4]

private lemma block2_combine4 (x y : EuclideanSpace ℝ (Fin 4)) :
    block2 (combine4 x y) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnot : ¬ (i.val + 4 < 4) := by omega
  have hsub : (⟨i.val + 4 - 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
  simp [combine4, hnot, hsub]

private lemma norm_combine4_sq (x y : EuclideanSpace ℝ (Fin 4)) :
    ‖combine4 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_eq_blocks, block1_combine4, block2_combine4]

private noncomputable def blockIsom
    (R₁ R₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun w := combine4 (R₁ (first4 w)) (R₂ (last4 w))
  invFun w := combine4 (R₁.symm (first4 w)) (R₂.symm (last4 w))
  left_inv w := by
    have h1 : first4 (combine4 (R₁ (first4 w)) (R₂ (last4 w))) = R₁ (first4 w) := by
      ext j; simp [first4, combine4]
    have h2 : last4 (combine4 (R₁ (first4 w)) (R₂ (last4 w))) = R₂ (last4 w) := by
      ext j
      have hnot : ¬ (j.val + 4 < 4) := by omega
      have hsub : (⟨j.val + 4 - 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
      simp [last4, combine4, hnot, hsub]
    dsimp only
    rw [h1, h2, R₁.symm_apply_apply, R₂.symm_apply_apply]
    ext i
    by_cases h : i.val < 4
    · simp [combine4, h, first4]
    · have hidx : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      simp [combine4, h, last4, hidx]
  right_inv w := by
    have h1 : first4 (combine4 (R₁.symm (first4 w)) (R₂.symm (last4 w))) = R₁.symm (first4 w) := by
      ext j; simp [first4, combine4]
    have h2 : last4 (combine4 (R₁.symm (first4 w)) (R₂.symm (last4 w))) = R₂.symm (last4 w) := by
      ext j
      have hnot : ¬ (j.val + 4 < 4) := by omega
      have hsub : (⟨j.val + 4 - 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
      simp [last4, combine4, hnot, hsub]
    dsimp only
    rw [h1, h2, R₁.apply_symm_apply, R₂.apply_symm_apply]
    ext i
    by_cases h : i.val < 4
    · simp [combine4, h, first4]
    · have hidx : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      simp [combine4, h, last4, hidx]
  map_add' w₁ w₂ := by
    have hf : first4 (w₁ + w₂) = first4 w₁ + first4 w₂ := by ext i; rfl
    have hl : last4 (w₁ + w₂) = last4 w₁ + last4 w₂ := by ext i; rfl
    rw [hf, hl, map_add, map_add]
    ext i
    by_cases h : i.val < 4 <;> simp [combine4, h]
  map_smul' c w := by
    have hf : first4 (c • w) = c • first4 w := by ext i; rfl
    have hl : last4 (c • w) = c • last4 w := by ext i; rfl
    rw [hf, hl, map_smul, map_smul]
    ext i
    by_cases h : i.val < 4 <;> simp [combine4, h]
  norm_map' w := by
    change ‖combine4 (R₁ (first4 w)) (R₂ (last4 w))‖ = ‖w‖
    have hsq : ‖combine4 (R₁ (first4 w)) (R₂ (last4 w))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_combine4_sq, R₁.norm_map, R₂.norm_map, norm_sq_first4, norm_sq_last4,
          norm_sq_eq_blocks]
    nlinarith [norm_nonneg (combine4 (R₁ (first4 w)) (R₂ (last4 w))), norm_nonneg w]

private lemma quadBC_blockIsom
    (R₁ R₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (w : EuclideanSpace ℝ (Fin 8)) :
    quadBC (blockIsom R₁ R₂ w) = quadBC w := by
  change block1 (combine4 (R₁ (first4 w)) (R₂ (last4 w))) -
      block2 (combine4 (R₁ (first4 w)) (R₂ (last4 w))) = block1 w - block2 w
  rw [block1_combine4, block2_combine4, R₁.norm_map, R₂.norm_map, norm_sq_first4, norm_sq_last4]

private noncomputable def blockSwap :
    EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun w := combine4 (last4 w) (first4 w)
  invFun w := combine4 (last4 w) (first4 w)
  left_inv w := by
    have h1 : first4 (combine4 (last4 w) (first4 w)) = last4 w := by
      ext j; simp [first4, combine4]
    have h2 : last4 (combine4 (last4 w) (first4 w)) = first4 w := by
      ext j
      have hnot : ¬ (j.val + 4 < 4) := by omega
      have hsub : (⟨j.val + 4 - 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
      simp [last4, combine4, hnot, hsub]
    dsimp only
    rw [h1, h2]
    ext i
    by_cases h : i.val < 4
    · simp [combine4, h, first4]
    · have hidx : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      simp [combine4, h, last4, hidx]
  right_inv w := by
    have h1 : first4 (combine4 (last4 w) (first4 w)) = last4 w := by
      ext j; simp [first4, combine4]
    have h2 : last4 (combine4 (last4 w) (first4 w)) = first4 w := by
      ext j
      have hnot : ¬ (j.val + 4 < 4) := by omega
      have hsub : (⟨j.val + 4 - 4, by omega⟩ : Fin 4) = j := Fin.ext (by dsimp; omega)
      simp [last4, combine4, hnot, hsub]
    dsimp only
    rw [h1, h2]
    ext i
    by_cases h : i.val < 4
    · simp [combine4, h, first4]
    · have hidx : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
      simp [combine4, h, last4, hidx]
  map_add' w₁ w₂ := by
    have hf : first4 (w₁ + w₂) = first4 w₁ + first4 w₂ := by ext i; rfl
    have hl : last4 (w₁ + w₂) = last4 w₁ + last4 w₂ := by ext i; rfl
    rw [hf, hl]
    ext i
    by_cases h : i.val < 4 <;> simp [combine4, h]
  map_smul' c w := by
    have hf : first4 (c • w) = c • first4 w := by ext i; rfl
    have hl : last4 (c • w) = c • last4 w := by ext i; rfl
    rw [hf, hl]
    ext i
    by_cases h : i.val < 4 <;> simp [combine4, h]
  norm_map' w := by
    change ‖combine4 (last4 w) (first4 w)‖ = ‖w‖
    have hsq : ‖combine4 (last4 w) (first4 w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_combine4_sq, norm_sq_first4, norm_sq_last4, norm_sq_eq_blocks]
      ring
    nlinarith [norm_nonneg (combine4 (last4 w) (first4 w)), norm_nonneg w]

private lemma quadBC_blockSwap (w : EuclideanSpace ℝ (Fin 8)) :
    quadBC (blockSwap w) = -quadBC w := by
  change block1 (combine4 (last4 w) (first4 w)) -
      block2 (combine4 (last4 w) (first4 w)) = -(block1 w - block2 w)
  rw [block1_combine4, block2_combine4, norm_sq_first4, norm_sq_last4]
  ring

private lemma radial_point_blocks {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    block1 (Real.sqrt r • e8 0 + Real.sqrt s • e8 4) = r ∧
    block2 (Real.sqrt r • e8 0 + Real.sqrt s • e8 4) = s := by
  constructor
  · simp [block1, e8, Fin.sum_univ_four, Real.sq_sqrt hr]
  · simp [block2, e8, Fin.sum_univ_four, Real.sq_sqrt hs]

private lemma blockSwap_radial_point (r s : ℝ) :
    blockSwap (Real.sqrt r • e8 0 + Real.sqrt s • e8 4) =
      Real.sqrt s • e8 0 + Real.sqrt r • e8 4 := by
  ext i
  fin_cases i <;> simp [blockSwap, combine4, first4, last4, e8]

/- Explicit quadratic barriers and Rado-Haar global Lipschitz bound -/

private def quadForm (c a b : ℝ) (w : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  c + a * block1 w + b * block2 w

private lemma contDiff_quadForm (c a b : ℝ) : ContDiff ℝ 2 (quadForm c a b) := by
  have hb1 : ContDiff ℝ 2 block1 := by
    refine ContDiff.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val, by omega⟩ : Fin 8) :
      EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff.pow 2
  have hb2 : ContDiff ℝ 2 block2 := by
    refine ContDiff.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 4, by omega⟩ : Fin 8) :
      EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)).contDiff.pow 2
  exact (contDiff_const.add (contDiff_const.mul hb1)).add (contDiff_const.mul hb2)

private lemma hasDerivAt_quadForm_line (c a b : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    HasDerivAt (fun t : ℝ => quadForm c a b (w + t • e8 i))
      (2 * (if i.val < 4 then a else b) * w i) 0 := by
  have hterm : ∀ k : Fin 8,
      HasDerivAt (fun t : ℝ => ((w + t • e8 i) k) ^ 2)
        (2 * w k * (if k = i then (1 : ℝ) else 0)) 0 := by
    intro k
    have hcoord : (fun t : ℝ => (w + t • e8 i) k) =
        fun t : ℝ => w k + t * (if k = i then (1 : ℝ) else 0) := by
      ext t
      simp [e8, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    have hlin : HasDerivAt (fun t : ℝ => (w + t • e8 i) k)
        (if k = i then (1 : ℝ) else 0) 0 := by
      rw [hcoord]
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (if k = i then (1 : ℝ) else 0)).const_add (w k)
      rwa [one_mul] at h
    have hsq := hlin.pow 2
    have hder : (2 : ℕ) * ((w + (0 : ℝ) • e8 i) k) ^ (2 - 1) *
        (if k = i then (1 : ℝ) else 0) = 2 * w k * (if k = i then (1 : ℝ) else 0) := by
      simp
    rwa [hder] at hsq
  have hb1 : HasDerivAt (fun t : ℝ => block1 (w + t • e8 i))
      (if i.val < 4 then 2 * w i else 0) 0 := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4)))
      (fun j _ => hterm ⟨j.val, by omega⟩)
    have hval : (∑ j : Fin 4, 2 * w ⟨j.val, by omega⟩ *
        (if (⟨j.val, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) =
        if i.val < 4 then 2 * w i else 0 := by
      split_ifs with hi
      · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin 4)]
        · simp
        · intro j _ hj
          have hne : (⟨j.val, by omega⟩ : Fin 8) ≠ i := by
            intro heq
            exact hj (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (⟨j.val, by omega⟩ : Fin 8) ≠ i := by
          intro heq
          have hv : j.val = i.val := congrArg Fin.val heq
          omega
        simp [hne]
    rwa [hval] at hs
  have hb2 : HasDerivAt (fun t : ℝ => block2 (w + t • e8 i))
      (if i.val < 4 then 0 else 2 * w i) 0 := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4)))
      (fun j _ => hterm ⟨j.val + 4, by omega⟩)
    have hval : (∑ j : Fin 4, 2 * w ⟨j.val + 4, by omega⟩ *
        (if (⟨j.val + 4, by omega⟩ : Fin 8) = i then (1 : ℝ) else 0)) =
        if i.val < 4 then 0 else 2 * w i := by
      split_ifs with hi
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (⟨j.val + 4, by omega⟩ : Fin 8) ≠ i := by
          intro heq
          have hv : j.val + 4 = i.val := congrArg Fin.val heq
          omega
        simp [hne]
      · rw [Finset.sum_eq_single (⟨i.val - 4, by omega⟩ : Fin 4)]
        · have heq : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
          simp [heq]
        · intro j _ hj
          have hne : (⟨j.val + 4, by omega⟩ : Fin 8) ≠ i := by
            intro heq
            have hv : j.val + 4 = i.val := congrArg Fin.val heq
            exact hj (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rwa [hval] at hs
  have htot := ((hb1.const_mul a).const_add c).add (hb2.const_mul b)
  have hval : a * (if i.val < 4 then 2 * w i else 0) +
      b * (if i.val < 4 then 0 else 2 * w i) =
      2 * (if i.val < 4 then a else b) * w i := by
    split_ifs <;> ring
  rwa [hval] at htot

private lemma lineDeriv_quadForm (c a b : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    lineDeriv ℝ (quadForm c a b) w (e8 i) = 2 * (if i.val < 4 then a else b) * w i :=
  (hasDerivAt_quadForm_line c a b w i).deriv

private lemma second_lineDeriv_quadForm (c a b : ℝ) (w : EuclideanSpace ℝ (Fin 8)) (i j : Fin 8) :
    lineDeriv ℝ (fun z => lineDeriv ℝ (quadForm c a b) z (e8 i)) w (e8 j) =
      if i = j then 2 * (if i.val < 4 then a else b) else 0 := by
  have hfun : (fun z => lineDeriv ℝ (quadForm c a b) z (e8 i)) =
      fun z => 2 * (if i.val < 4 then a else b) * z i := by
    ext z; exact lineDeriv_quadForm c a b z i
  rw [hfun]
  unfold lineDeriv
  have hcoord : (fun t : ℝ => 2 * (if i.val < 4 then a else b) * (w + t • e8 j) i) =
      fun t : ℝ => 2 * (if i.val < 4 then a else b) * w i +
        t * (if i = j then 2 * (if i.val < 4 then a else b) else 0) := by
    ext t
    simp only [e8, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hcoord]
  have hd : HasDerivAt
      (fun t : ℝ => 2 * (if i.val < 4 then a else b) * w i +
        t * (if i = j then 2 * (if i.val < 4 then a else b) else 0))
      (if i = j then 2 * (if i.val < 4 then a else b) else 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const
      (if i = j then 2 * (if i.val < 4 then a else b) else 0)).const_add
      (2 * (if i.val < 4 then a else b) * w i)
    rwa [one_mul] at h
  exact hd.deriv

private lemma mseOp_quadForm (c a b : ℝ) (w : EuclideanSpace ℝ (Fin 8)) :
    mseOp (quadForm c a b) w =
      8 * (a + b) + 8 * block1 w * a ^ 2 * (3 * a + 4 * b) +
      8 * block2 w * b ^ 2 * (4 * a + 3 * b) := by
  have hcd : ContDiffAt ℝ 2 (quadForm c a b) w := (contDiff_quadForm c a b).contDiffAt
  have hlap : Δ (quadForm c a b) w = 8 * (a + b) := by
    rw [laplacian_eq_sum_fderiv_two]
    have hterm : ∀ i : Fin 8,
        fderiv ℝ (fderiv ℝ (quadForm c a b)) w (e8 i) (e8 i) =
        2 * (if i.val < 4 then a else b) := by
      intro i
      have hsec := second_lineDeriv_eq_iteratedFDeriv_of_contDiffAt hcd (e8 i) (e8 i)
      rw [iteratedFDeriv_two_apply] at hsec
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsec
      rw [← hsec, second_lineDeriv_quadForm]
      simp
    simp_rw [hterm]
    simp [Fin.sum_univ_eight]
    ring
  have hgrad : (∑ i : Fin 8, (lineDeriv ℝ (quadForm c a b) w (e8 i)) ^ 2) =
      4 * a ^ 2 * block1 w + 4 * b ^ 2 * block2 w := by
    simp_rw [lineDeriv_quadForm]
    simp [block1, block2, Fin.sum_univ_eight, Fin.sum_univ_four]
    ring
  have hhess :
      (∑ i : Fin 8, ∑ j : Fin 8,
        lineDeriv ℝ (quadForm c a b) w (e8 i) *
        lineDeriv ℝ (quadForm c a b) w (e8 j) *
        lineDeriv ℝ (fun z => lineDeriv ℝ (quadForm c a b) z (e8 i)) w (e8 j)) =
      8 * a ^ 3 * block1 w + 8 * b ^ 3 * block2 w := by
    simp_rw [second_lineDeriv_quadForm, lineDeriv_quadForm]
    have hinner : ∀ i : Fin 8,
        (∑ j : Fin 8,
          (2 * (if i.val < 4 then a else b) * w i) *
          (2 * (if j.val < 4 then a else b) * w j) *
          (if i = j then 2 * (if i.val < 4 then a else b) else 0)) =
        8 * (if i.val < 4 then a else b) ^ 3 * (w i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]; split_ifs <;> ring
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        simp [hij]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp_rw [hinner]
    simp [block1, block2, Fin.sum_univ_eight, Fin.sum_univ_four]
    ring
  unfold mseOp
  rw [hlap, hgrad, hhess]
  ring

private lemma quadForm_lipschitz_on_closedBall {c a b R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 8)}
    (hw₁ : w₁ ∈ Metric.closedBall 0 R) (hw₂ : w₂ ∈ Metric.closedBall 0 R) :
    |quadForm c a b w₁ - quadForm c a b w₂| ≤ 2 * M * R * ‖w₁ - w₂‖ := by
  have hw₁_n : ‖w₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₁
  have hw₂_n : ‖w₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₂
  let d : Fin 8 → ℝ := fun i => if i.val < 4 then a else b
  have hdiff : quadForm c a b w₁ - quadForm c a b w₂ =
      ∑ i : Fin 8, (w₁ i - w₂ i) * (d i * (w₁ i + w₂ i)) := by
    dsimp only [quadForm, block1, block2, d]
    simp [Fin.sum_univ_eight, Fin.sum_univ_four]
    ring
  rw [hdiff]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
    (fun i => w₁ i - w₂ i) (fun i => d i * (w₁ i + w₂ i))
  have hnorm_sub : (∑ i : Fin 8, (w₁ i - w₂ i) ^ 2) = ‖w₁ - w₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_add : (∑ i : Fin 8, (d i * (w₁ i + w₂ i)) ^ 2) ≤ (2 * M * R) ^ 2 := by
    have h1 : (∑ i : Fin 8, (d i * (w₁ i + w₂ i)) ^ 2) ≤
        M ^ 2 * ∑ i : Fin 8, (w₁ i + w₂ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hd_le : (d i) ^ 2 ≤ M ^ 2 := by
        dsimp only [d]
        split_ifs
        · exact sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact ha)
        · exact sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hb)
      have hmul : (d i * (w₁ i + w₂ i)) ^ 2 = (d i) ^ 2 * (w₁ i + w₂ i) ^ 2 := mul_pow _ _ 2
      rw [hmul]
      exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
    have h2 : (∑ i : Fin 8, (w₁ i + w₂ i) ^ 2) = ‖w₁ + w₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    have h3 : ‖w₁ + w₂‖ ≤ 2 * R := by
      calc ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le w₁ w₂
        _ ≤ R + R := add_le_add hw₁_n hw₂_n
        _ = 2 * R := by ring
    have h4 : ‖w₁ + w₂‖ ^ 2 ≤ (2 * R) ^ 2 := by
      nlinarith [norm_nonneg (w₁ + w₂)]
    nlinarith [sq_nonneg M]
  have hsq_le :
      (∑ i : Fin 8, (w₁ i - w₂ i) * (d i * (w₁ i + w₂ i))) ^ 2 ≤
      (2 * M * R * ‖w₁ - w₂‖) ^ 2 := by
    have hmul : ‖w₁ - w₂‖ ^ 2 * (2 * M * R) ^ 2 = (2 * M * R * ‖w₁ - w₂‖) ^ 2 := by ring
    rw [hnorm_sub] at hcs
    calc (∑ i : Fin 8, (w₁ i - w₂ i) * (d i * (w₁ i + w₂ i))) ^ 2
        ≤ ‖w₁ - w₂‖ ^ 2 * (∑ i : Fin 8, (d i * (w₁ i + w₂ i)) ^ 2) := hcs
      _ ≤ ‖w₁ - w₂‖ ^ 2 * (2 * M * R) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_add (sq_nonneg _)
      _ = (2 * M * R * ‖w₁ - w₂‖) ^ 2 := hmul
  have hrhs_nn : 0 ≤ 2 * M * R * ‖w₁ - w₂‖ := by positivity
  rw [← abs_of_nonneg hrhs_nn]
  exact sq_le_sq.mp hsq_le

private lemma global_lipschitz_of_sol
    {R t : ℝ} (hR : 2 ≤ R) (ht : 0 ≤ t) {u : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 R))
    (hu_pde : ∀ w ∈ Metric.ball 0 R, mseOp u w = 0)
    (hu_bc : ∀ w ∈ Metric.sphere 0 R, u w = t * quadBC w) :
    ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
      |u w₁ - u w₂| ≤ (4 * t + 2) * R * ‖w₁ - w₂‖ := by
  have hR_pos : 0 < R := by linarith
  let vPlus := quadForm ((t + 1) * R ^ 2) (-1) (-(2 * t + 1))
  let vMinus := quadForm (-(t + 1) * R ^ 2) (2 * t + 1) 1
  have hvPlus_bc : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R,
      vPlus w = t * quadBC w := by
    intro w hw
    have hnorm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hbl : block1 w + block2 w = R ^ 2 := by rw [← norm_sq_eq_blocks, hnorm]
    dsimp only [vPlus, quadForm, quadBC]
    rw [← hbl]
    ring
  have hvMinus_bc : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R,
      vMinus w = t * quadBC w := by
    intro w hw
    have hnorm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have hbl : block1 w + block2 w = R ^ 2 := by rw [← norm_sq_eq_blocks, hnorm]
    dsimp only [vMinus, quadForm, quadBC]
    rw [← hbl]
    ring
  have hvPlus_mse : ∀ w : EuclideanSpace ℝ (Fin 8), mseOp vPlus w ≤ 0 := by
    intro w
    dsimp only [vPlus]
    rw [mseOp_quadForm]
    have hb1 : 0 ≤ block1 w := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hb2 : 0 ≤ block2 w := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : 8 * block1 w * (-1) ^ 2 * (3 * -1 + 4 * -(2 * t + 1)) ≤ 0 := by nlinarith
    have h2 : 8 * block2 w * (-(2 * t + 1)) ^ 2 * (4 * -1 + 3 * -(2 * t + 1)) ≤ 0 := by
      have hs : 0 ≤ 8 * block2 w * (-(2 * t + 1)) ^ 2 := by positivity
      nlinarith
    linarith
  have hvMinus_mse : ∀ w : EuclideanSpace ℝ (Fin 8), 0 ≤ mseOp vMinus w := by
    intro w
    dsimp only [vMinus]
    rw [mseOp_quadForm]
    have hb1 : 0 ≤ block1 w := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hb2 : 0 ≤ block2 w := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : 0 ≤ 8 * block1 w * (2 * t + 1) ^ 2 * (3 * (2 * t + 1) + 4 * 1) := by positivity
    have h2 : 0 ≤ 8 * block2 w * 1 ^ 2 * (4 * (2 * t + 1) + 3 * 1) := by positivity
    linarith
  have hcl_ball : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R) = Metric.closedBall 0 R :=
    closure_ball 0 (ne_of_gt hR_pos)
  have hfr_ball : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R) = Metric.sphere 0 R :=
    frontier_ball 0 (ne_of_gt hR_pos)
  have hu_le_vPlus : ∀ w ∈ Metric.closedBall 0 R, u w ≤ vPlus w := by
    have h := weak_comparison_mse (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R)
      (u := u) (v := vPlus)
      Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl_ball])
      ((contDiff_quadForm _ _ _).continuous.continuousOn)
      hu_cd ((contDiff_quadForm _ _ _).contDiffOn)
      (fun w hw => by rw [hu_pde w hw]; exact hvPlus_mse w)
      (fun w hw => by rw [hfr_ball] at hw; rw [hu_bc w hw, hvPlus_bc w hw])
    simpa [hcl_ball] using h
  have hvMinus_le_u : ∀ w ∈ Metric.closedBall 0 R, vMinus w ≤ u w := by
    have h := weak_comparison_mse (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R)
      (u := vMinus) (v := u)
      Metric.isOpen_ball Metric.isBounded_ball
      ((contDiff_quadForm _ _ _).continuous.continuousOn)
      (by rwa [hcl_ball])
      ((contDiff_quadForm _ _ _).contDiffOn) hu_cd
      (fun w hw => by rw [hu_pde w hw]; exact hvMinus_mse w)
      (fun w hw => by rw [hfr_ball] at hw; rw [hu_bc w hw, hvMinus_bc w hw])
    simpa [hcl_ball] using h
  let L : ℝ := (4 * t + 2) * R
  have hL_eq : L = 2 * (2 * t + 1) * R := by dsimp only [L]; ring
  have hvPlus_lip : ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
      |vPlus w₁ - vPlus w₂| ≤ L * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    rw [hL_eq]
    exact quadForm_lipschitz_on_closedBall (le_of_lt hR_pos) (by linarith)
      (by rw [abs_neg, abs_one]; linarith)
      (by rw [abs_neg, abs_of_nonneg (by linarith)]) hw₁ hw₂
  have hvMinus_lip : ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
      |vMinus w₁ - vMinus w₂| ≤ L * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    rw [hL_eq]
    exact quadForm_lipschitz_on_closedBall (le_of_lt hR_pos) (by linarith)
      (by rw [abs_of_nonneg (by linarith)])
      (by rw [abs_one]; linarith) hw₁ hw₂
  -- Rado-Haar translation bound on the open ball
  have hball_le : ∀ w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R,
      ∀ w₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R,
      u w₁ - u w₂ ≤ L * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    let h : EuclideanSpace ℝ (Fin 8) := w₂ - w₁
    let Ω : Set (EuclideanSpace ℝ (Fin 8)) := Metric.ball 0 R ∩ Metric.ball (-h) R
    have hΩ_open : IsOpen Ω := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball.subset Set.inter_subset_left
    have hΩ_cl_sub : closure Ω ⊆ Metric.closedBall 0 R ∩ Metric.closedBall (-h) R :=
      (closure_inter_subset_inter_closure _ _).trans
        (Set.inter_subset_inter Metric.closure_ball_subset_closedBall
          Metric.closure_ball_subset_closedBall)
    have hshift_cl : ∀ z ∈ closure Ω, z + h ∈ Metric.closedBall 0 R := by
      intro z hz
      have hz2 : z ∈ Metric.closedBall (-h) R := (hΩ_cl_sub hz).2
      simp only [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_zero] at hz2 ⊢
      exact hz2
    have hshift_open : ∀ z ∈ Ω, z + h ∈ Metric.ball 0 R := by
      intro z hz
      have hz2 : z ∈ Metric.ball (-h) R := hz.2
      simp only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] at hz2 ⊢
      exact hz2
    let v : EuclideanSpace ℝ (Fin 8) → ℝ := fun z => u (z + h) + L * ‖h‖
    have hv_cont : ContinuousOn v (closure Ω) :=
      (hu_cont.comp (continuous_id.add continuous_const).continuousOn hshift_cl).add
        continuousOn_const
    have hv_cd : ContDiffOn ℝ 2 v Ω :=
      (hu_cd.comp (contDiff_id.add contDiff_const).contDiffOn hshift_open).add contDiffOn_const
    have hv_mse : ∀ z ∈ Ω, mseOp v z = 0 := by
      intro z hz
      have hzh : z + h ∈ Metric.ball 0 R := hshift_open z hz
      have hu_at : ContDiffAt ℝ 2 u (z + h) := hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hzh)
      have hcomp_at : ContDiffAt ℝ 2 (fun y => u (y + h)) z :=
        hu_at.comp z (contDiffAt_id.add contDiffAt_const)
      dsimp only [v]
      rw [mseOp_add_const hcomp_at (L * ‖h‖), mseOp_comp_add hu_at, hu_pde (z + h) hzh]
    have hfr_le : ∀ z ∈ frontier Ω, u z ≤ v z := by
      intro z hzf
      have hz_cl : z ∈ closure Ω := hzf.1
      have hz_not : z ∉ Ω := by
        have hnot_int : z ∉ interior Ω := hzf.2
        rwa [hΩ_open.interior_eq] at hnot_int
      have hz1 : z ∈ Metric.closedBall 0 R := (hΩ_cl_sub hz_cl).1
      have hzh_cl : z + h ∈ Metric.closedBall 0 R := hshift_cl z hz_cl
      have hnorm_diff : ‖z - (z + h)‖ = ‖h‖ := by
        have : z - (z + h) = -h := by abel
        rw [this, norm_neg]
      by_cases hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R
      · have hzh_not_ball : z + h ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R := by
          intro hmem
          apply hz_not
          refine ⟨hz_ball, ?_⟩
          simp only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_zero] at hmem ⊢
          exact hmem
        have hzh_sph : z + h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R := by
          simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
            dist_zero_right] at hzh_cl hzh_not_ball ⊢
          linarith
        have hu1 : u z ≤ vPlus z := hu_le_vPlus z hz1
        have hu2 : u (z + h) = vPlus (z + h) := by
          rw [hu_bc (z + h) hzh_sph, hvPlus_bc (z + h) hzh_sph]
        have hlip := hvPlus_lip z hz1 (z + h) hzh_cl
        rw [hnorm_diff] at hlip
        have hle := le_trans (le_abs_self _) hlip
        dsimp only [v]
        linarith
      · have hz_sph : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R := by
          simp only [Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere,
            dist_zero_right] at hz1 hz_ball ⊢
          linarith
        have hu1 : u z = vMinus z := by
          rw [hu_bc z hz_sph, hvMinus_bc z hz_sph]
        have hu2 : vMinus (z + h) ≤ u (z + h) := hvMinus_le_u (z + h) hzh_cl
        have hlip := hvMinus_lip z hz1 (z + h) hzh_cl
        rw [hnorm_diff] at hlip
        have hle := le_trans (le_abs_self _) hlip
        dsimp only [v]
        linarith
    have hcomp := weak_comparison_mse hΩ_open hΩ_bdd
      (hu_cont.mono (hΩ_cl_sub.trans Set.inter_subset_left)) hv_cont
      (hu_cd.mono Set.inter_subset_left) hv_cd
      (fun z hz => by rw [hu_pde z hz.1, hv_mse z hz])
      hfr_le
    have hw₁_Ω : w₁ ∈ Ω := by
      refine ⟨hw₁, ?_⟩
      simp only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      have : w₁ + h = w₂ := by dsimp only [h]; abel
      rw [this]
      simpa [Metric.mem_ball, dist_zero_right] using hw₂
    have hres := hcomp w₁ (subset_closure hw₁_Ω)
    dsimp only [v] at hres
    have hw1h : w₁ + h = w₂ := by dsimp only [h]; abel
    rw [hw1h] at hres
    have hnh : ‖h‖ = ‖w₁ - w₂‖ := by dsimp only [h]; rw [norm_sub_rev]
    rw [hnh] at hres
    linarith
  -- Extend from open ball to closed ball by radial shrinking
  have hcl_le : ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
      u w₁ - u w₂ ≤ L * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hc_pos : ∀ n : ℕ, 0 < c n := fun n => by
      dsimp only [c]
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hden
      linarith
    have hc_lt : ∀ n : ℕ, c n < 1 := fun n => by
      dsimp only [c]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hc_tendsto : Filter.Tendsto c Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h := h1.comp (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa [c] using h1
    have hmem_ball : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) R,
        ∀ n : ℕ, c n • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R := by
      intro w hw n
      simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hc_pos n)] at hw ⊢
      calc c n * ‖w‖ ≤ c n * R := mul_le_mul_of_nonneg_left hw (le_of_lt (hc_pos n))
        _ < 1 * R := mul_lt_mul_of_pos_right (hc_lt n) hR_pos
        _ = R := one_mul R
    have ht1 : Filter.Tendsto (fun n : ℕ => c n • w₁) Filter.atTop
        (nhdsWithin w₁ (Metric.closedBall 0 R)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [one_smul] using hc_tendsto.smul_const w₁)
        (Filter.Eventually.of_forall fun n => Metric.ball_subset_closedBall (hmem_ball w₁ hw₁ n))
    have ht2 : Filter.Tendsto (fun n : ℕ => c n • w₂) Filter.atTop
        (nhdsWithin w₂ (Metric.closedBall 0 R)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [one_smul] using hc_tendsto.smul_const w₂)
        (Filter.Eventually.of_forall fun n => Metric.ball_subset_closedBall (hmem_ball w₂ hw₂ n))
    have hlim_lhs : Filter.Tendsto (fun n : ℕ => u (c n • w₁) - u (c n • w₂))
        Filter.atTop (nhds (u w₁ - u w₂)) :=
      ((hu_cont w₁ hw₁).tendsto.comp ht1).sub ((hu_cont w₂ hw₂).tendsto.comp ht2)
    have hlim_rhs : Filter.Tendsto (fun n : ℕ => L * ‖c n • w₁ - c n • w₂‖)
        Filter.atTop (nhds (L * ‖w₁ - w₂‖)) := by
      have hsub : Filter.Tendsto (fun n : ℕ => c n • w₁ - c n • w₂) Filter.atTop (nhds (w₁ - w₂)) := by
        simpa [one_smul] using (hc_tendsto.smul_const w₁).sub (hc_tendsto.smul_const w₂)
      exact tendsto_const_nhds.mul hsub.norm
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.Eventually.of_forall fun n => hball_le _ (hmem_ball w₁ hw₁ n) _ (hmem_ball w₂ hw₂ n))
  intro w₁ hw₁ w₂ hw₂
  rw [abs_le]
  constructor
  · have h := hcl_le w₂ hw₂ w₁ hw₁
    rw [norm_sub_rev] at h
    linarith
  · exact hcl_le w₁ hw₁ w₂ hw₂

/- Uniqueness, stability, and symmetry for classical Dirichlet solutions on B(0, R) -/

private lemma sol_unique_on_ball {R : ℝ} (hR : 0 < R)
    {u v : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 R))
    (hv_cont : ContinuousOn v (Metric.closedBall 0 R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 R))
    (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hu_pde : ∀ w ∈ Metric.ball 0 R, mseOp u w = 0)
    (hv_pde : ∀ w ∈ Metric.ball 0 R, mseOp v w = 0)
    (hbc : ∀ w ∈ Metric.sphere 0 R, u w = v w) :
    ∀ w ∈ Metric.closedBall 0 R, u w = v w := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R) = Metric.closedBall 0 R :=
    closure_ball 0 (ne_of_gt hR)
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R) = Metric.sphere 0 R :=
    frontier_ball 0 (ne_of_gt hR)
  have h1 := weak_comparison_mse (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R)
    Metric.isOpen_ball Metric.isBounded_ball
    (by rwa [hcl]) (by rwa [hcl]) hu_cd hv_cd
    (fun w hw => by rw [hu_pde w hw, hv_pde w hw])
    (fun w hw => by rw [hfr] at hw; exact le_of_eq (hbc w hw))
  have h2 := weak_comparison_mse (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R)
    Metric.isOpen_ball Metric.isBounded_ball
    (by rwa [hcl]) (by rwa [hcl]) hv_cd hu_cd
    (fun w hw => by rw [hu_pde w hw, hv_pde w hw])
    (fun w hw => by rw [hfr] at hw; exact le_of_eq (hbc w hw).symm)
  intro w hw
  rw [← hcl] at hw
  exact le_antisymm (h1 w hw) (h2 w hw)

private lemma sol_amp_lipschitz {R t₁ t₂ : ℝ} (hR : 0 < R)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Metric.closedBall 0 R))
    (hu₂_cont : ContinuousOn u₂ (Metric.closedBall 0 R))
    (hu₁_cd : ContDiffOn ℝ 2 u₁ (Metric.ball 0 R))
    (hu₂_cd : ContDiffOn ℝ 2 u₂ (Metric.ball 0 R))
    (hu₁_pde : ∀ w ∈ Metric.ball 0 R, mseOp u₁ w = 0)
    (hu₂_pde : ∀ w ∈ Metric.ball 0 R, mseOp u₂ w = 0)
    (hu₁_bc : ∀ w ∈ Metric.sphere 0 R, u₁ w = t₁ * quadBC w)
    (hu₂_bc : ∀ w ∈ Metric.sphere 0 R, u₂ w = t₂ * quadBC w) :
    ∀ w ∈ Metric.closedBall 0 R, |u₁ w - u₂ w| ≤ |t₁ - t₂| * R ^ 2 := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R) = Metric.closedBall 0 R :=
    closure_ball 0 (ne_of_gt hR)
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R) = Metric.sphere 0 R :=
    frontier_ball 0 (ne_of_gt hR)
  let M : ℝ := |t₁ - t₂| * R ^ 2
  have hbc_diff : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R,
      |u₁ w - u₂ w| ≤ M := by
    intro w hw
    have hnorm : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [hu₁_bc w hw, hu₂_bc w hw, ← sub_mul, abs_mul]
    have hq : |quadBC w| ≤ R ^ 2 := by rw [← hnorm]; exact abs_quadBC_le_norm_sq w
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  have h1 : ∀ w ∈ Metric.closedBall 0 R, u₁ w ≤ u₂ w + M := by
    have h := weak_comparison_mse (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R)
      (u := u₁) (v := fun z => u₂ z + M)
      Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl])
      (by rw [hcl]; exact hu₂_cont.add continuousOn_const)
      hu₁_cd (hu₂_cd.add contDiffOn_const)
      (fun w hw => by
        have hcd := hu₂_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw)
        rw [mseOp_add_const hcd M, hu₁_pde w hw, hu₂_pde w hw])
      (fun w hw => by
        rw [hfr] at hw
        have hb := (abs_le.mp (hbc_diff w hw)).2
        linarith)
    simpa [hcl] using h
  have h2 : ∀ w ∈ Metric.closedBall 0 R, u₂ w ≤ u₁ w + M := by
    have h := weak_comparison_mse (Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R)
      (u := u₂) (v := fun z => u₁ z + M)
      Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl])
      (by rw [hcl]; exact hu₁_cont.add continuousOn_const)
      hu₂_cd (hu₁_cd.add contDiffOn_const)
      (fun w hw => by
        have hcd := hu₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw)
        rw [mseOp_add_const hcd M, hu₁_pde w hw, hu₂_pde w hw])
      (fun w hw => by
        rw [hfr] at hw
        have hb := (abs_le.mp (hbc_diff w hw)).1
        linarith)
    simpa [hcl] using h
  intro w hw
  rw [abs_le]
  constructor <;> linarith [h1 w hw, h2 w hw]

private lemma sol_radial_skew_on_closedBall {R t : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin 8) → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 R))
    (hu_cd : ContDiffOn ℝ 2 u (Metric.ball 0 R))
    (hu_pde : ∀ w ∈ Metric.ball 0 R, mseOp u w = 0)
    (hu_bc : ∀ w ∈ Metric.sphere 0 R, u w = t * quadBC w) :
    (∀ w ∈ Metric.closedBall 0 R,
      u w = u (Real.sqrt (block1 w) • e8 0 + Real.sqrt (block2 w) • e8 4)) ∧
    (∀ w ∈ Metric.closedBall 0 R, u (blockSwap w) = -u w) := by
  have hQ_ball : ∀ (Q : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)),
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 8)) R, Q w ∈ Metric.ball 0 R := by
    intro Q w hw
    simpa [Metric.mem_ball, dist_zero_right, Q.norm_map] using hw
  have hQ_cl : ∀ (Q : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)),
      ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) R, Q w ∈ Metric.closedBall 0 R := by
    intro Q w hw
    simpa [Metric.mem_closedBall, dist_zero_right, Q.norm_map] using hw
  have hQ_sph : ∀ (Q : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8)),
      ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) R, Q w ∈ Metric.sphere 0 R := by
    intro Q w hw
    simpa [Metric.mem_sphere, dist_zero_right, Q.norm_map] using hw
  constructor
  · intro w hw
    let x := first4 w
    let y := last4 w
    let r := block1 w
    let s := block2 w
    have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
    let x' : EuclideanSpace ℝ (Fin 4) := Real.sqrt r • EuclideanSpace.single 0 1
    let y' : EuclideanSpace ℝ (Fin 4) := Real.sqrt s • EuclideanSpace.single 0 1
    have hx_norm : ‖x'‖ = ‖x‖ := by
      have h1 : ‖x'‖ ^ 2 = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r),
            EuclideanSpace.norm_single, norm_one, mul_one, Real.sq_sqrt hr]
      have h2 : ‖x‖ ^ 2 = r := norm_sq_first4 w
      nlinarith [norm_nonneg x', norm_nonneg x]
    have hy_norm : ‖y'‖ = ‖y‖ := by
      have h1 : ‖y'‖ ^ 2 = s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s),
            EuclideanSpace.norm_single, norm_one, mul_one, Real.sq_sqrt hs]
      have h2 : ‖y‖ ^ 2 = s := norm_sq_last4 w
      nlinarith [norm_nonneg y', norm_nonneg y]
    let R₁ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      Submodule.reflection (ℝ ∙ (x' - x))ᗮ
    let R₂ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      Submodule.reflection (ℝ ∙ (y' - y))ᗮ
    let Q := blockIsom R₁ R₂
    have hQ_eq : ∀ z ∈ Metric.closedBall 0 R, u (Q z) = u z :=
      sol_unique_on_ball hR
        (hu_cont.comp Q.continuous.continuousOn (hQ_cl Q)) hu_cont
        (hu_cd.comp Q.toContinuousLinearEquiv.contDiff.contDiffOn (hQ_ball Q)) hu_cd
        (fun z hz => by
          rw [mseOp_comp_linearIsometryEquiv Q
                (hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hQ_ball Q z hz))),
              hu_pde (Q z) (hQ_ball Q z hz)])
        hu_pde
        (fun z hz => by
          rw [hu_bc (Q z) (hQ_sph Q z hz), hu_bc z hz, quadBC_blockIsom])
    let w' : EuclideanSpace ℝ (Fin 8) := Real.sqrt r • e8 0 + Real.sqrt s • e8 4
    have hw'_first : first4 w' = x' := by
      ext i; fin_cases i <;> simp [first4, w', x', e8]
    have hw'_last : last4 w' = y' := by
      ext i; fin_cases i <;> simp [last4, w', y', e8]
    have hQw' : Q w' = w := by
      have hR1 : R₁ x' = x := Submodule.reflection_sub hx_norm
      have hR2 : R₂ y' = y := Submodule.reflection_sub hy_norm
      change combine4 (R₁ (first4 w')) (R₂ (last4 w')) = w
      rw [hw'_first, hw'_last, hR1, hR2]
      ext i
      by_cases h : i.val < 4
      · simp [combine4, h, x, first4]
      · have hidx : (⟨i.val - 4 + 4, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
        simp [combine4, h, y, last4, hidx]
    have hw'_cl : w' ∈ Metric.closedBall 0 R := by
      have hnorm : ‖w'‖ = ‖w‖ := by rw [← Q.norm_map w', hQw']
      simpa [Metric.mem_closedBall, dist_zero_right, hnorm] using hw
    have hres := hQ_eq w' hw'_cl
    rw [hQw'] at hres
    exact hres
  · intro w hw
    have hneg_eq : ∀ z ∈ Metric.closedBall 0 R, -(u (blockSwap z)) = u z :=
      sol_unique_on_ball hR
        ((hu_cont.comp blockSwap.continuous.continuousOn (hQ_cl blockSwap)).neg) hu_cont
        ((hu_cd.comp blockSwap.toContinuousLinearEquiv.contDiff.contDiffOn (hQ_ball blockSwap)).neg)
        hu_cd
        (fun z hz => by
          rw [mseOp_neg,
              mseOp_comp_linearIsometryEquiv blockSwap
                (hu_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hQ_ball blockSwap z hz))),
              hu_pde (blockSwap z) (hQ_ball blockSwap z hz), neg_zero])
        hu_pde
        (fun z hz => by
          rw [hu_bc (blockSwap z) (hQ_sph blockSwap z hz), hu_bc z hz, quadBC_blockSwap]
          ring)
    have h := hneg_eq w hw
    linarith

private lemma mseOp_zero (w : EuclideanSpace ℝ (Fin 8)) :
    mseOp (fun _ => (0 : ℝ)) w = 0 := by
  have hld : ∀ i : Fin 8,
      (fun z => lineDeriv ℝ (fun _ : EuclideanSpace ℝ (Fin 8) => (0 : ℝ)) z (e8 i)) =
      fun _ => (0 : ℝ) := by
    intro i; ext z; unfold lineDeriv; simp
  have hld_pt : ∀ (z : EuclideanSpace ℝ (Fin 8)) (i : Fin 8),
      lineDeriv ℝ (fun _ : EuclideanSpace ℝ (Fin 8) => (0 : ℝ)) z (e8 i) = 0 := fun z i =>
    congrFun (hld i) z
  have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin 8) => (0 : ℝ)) w = 0 := by
    rw [InnerProductSpace.laplacian_const]; rfl
  unfold mseOp
  rw [hlap]
  simp_rw [hld, hld_pt]
  simp

end

theorem main : H1 → H2 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1.H3 := by
  classical
  intro h_open h_closed R hR
  have hR_pos : 0 < R := by linarith
  let Solves : ℝ → (EuclideanSpace ℝ (Fin 8) → ℝ) → Prop := fun t u =>
    ContinuousOn u (Metric.closedBall 0 R) ∧
    ContDiffOn ℝ 3 u (Metric.ball 0 R) ∧
    (∀ w ∈ Metric.ball 0 R, mseOp u w = 0) ∧
    (∀ w ∈ Metric.sphere 0 R, u w = t * quadBC w)
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ u, Solves t u}
  -- 1. Base case: 0 ∈ T via the zero function
  have h0_mem : (0 : ℝ) ∈ T := by
    refine ⟨le_refl 0, fun _ => 0, continuousOn_const, contDiffOn_const, ?_, ?_⟩
    · intro w _; exact mseOp_zero w
    · intro w _; simp
  -- 2. Relative openness of T in [0, infty) via H1 + Rado-Haar global Lipschitz bound
  have hT_open_nbhd : ∀ t₀ ∈ T, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ → t ∈ T := by
    intro t₀ ⟨ht₀_nn, u₀, hu₀_cont, hu₀_cd, hu₀_pde, hu₀_bc⟩
    have hu₀_lip : ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
        |u₀ w₁ - u₀ w₂| ≤ (4 * t₀ + 2) * R * ‖w₁ - w₂‖ :=
      global_lipschitz_of_sol hR ht₀_nn hu₀_cont (hu₀_cd.of_le (by norm_num)) hu₀_pde hu₀_bc
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      h_open R t₀ hR ht₀_nn u₀ hu₀_cont hu₀_cd hu₀_pde hu₀_bc hu₀_lip
    refine ⟨δ, hδ_pos, fun t ht_nn hdist => ?_⟩
    exact ⟨ht_nn, hδ t ht_nn hdist⟩
  -- 3. Closedness of T in ℝ via H2 + R^2-Lipschitz uniform convergence
  have hT_closed : IsClosed T := by
    rw [← isSeqClosed_iff_isClosed]
    intro t_seq t ht_mem ht_lim
    have ht_nn : 0 ≤ t := ge_of_tendsto' ht_lim fun k => (ht_mem k).1
    choose u_seq hu_sol using fun k => (ht_mem k).2
    -- Uniform upper bound on t_seq
    have hb_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, t_seq k ≤ B := by
      have hconv := ht_lim.isBoundedUnder_le
      obtain ⟨B₀, hB₀⟩ := Metric.isBounded_range_of_tendsto t_seq ht_lim |>.subset_closedBall 0
      refine ⟨max B₀ 0, le_max_right _ _, fun k => ?_⟩
      have hk := hB₀ (Set.mem_range_self k)
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hk
      exact le_trans (le_abs_self _) (le_trans hk (le_max_left _ _))
    obtain ⟨B, hB_nn, hB_le⟩ := hb_bdd
    let L : ℝ := (4 * B + 2) * R
    have hL_nn : 0 ≤ L := by positivity
    have hu_lip : ∀ k : ℕ, ∀ w₁ ∈ Metric.closedBall 0 R, ∀ w₂ ∈ Metric.closedBall 0 R,
        |u_seq k w₁ - u_seq k w₂| ≤ L * ‖w₁ - w₂‖ := by
      intro k w₁ hw₁ w₂ hw₂
      have h1 := global_lipschitz_of_sol hR (ht_mem k).1
        (hu_sol k).1 ((hu_sol k).2.1.of_le (by norm_num)) (hu_sol k).2.2.1 (hu_sol k).2.2.2
        w₁ hw₁ w₂ hw₂
      have h2 : (4 * t_seq k + 2) * R ≤ L := by
        dsimp only [L]
        have := hB_le k
        nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hu_diff : ∀ k m : ℕ, ∀ w ∈ Metric.closedBall 0 R,
        |u_seq k w - u_seq m w| ≤ |t_seq k - t_seq m| * R ^ 2 := fun k m =>
      sol_amp_lipschitz hR_pos
        (hu_sol k).1 (hu_sol m).1
        ((hu_sol k).2.1.of_le (by norm_num)) ((hu_sol m).2.1.of_le (by norm_num))
        (hu_sol k).2.2.1 (hu_sol m).2.2.1 (hu_sol k).2.2.2 (hu_sol m).2.2.2
    -- Pointwise Cauchy and uniform convergence on closedBall 0 R
    have hcauchy_pt : ∀ w ∈ Metric.closedBall 0 R,
        ∃ y : ℝ, Filter.Tendsto (fun k => u_seq k w) Filter.atTop (nhds y) := by
      intro w hw
      refine cauchySeq_tendsto_of_complete ?_
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have ht_cauchy := ht_lim.cauchySeq
      rw [Metric.cauchySeq_iff] at ht_cauchy
      obtain ⟨N, hN⟩ := ht_cauchy (ε / R ^ 2) (div_pos hε (sq_pos_of_pos hR_pos))
      refine ⟨N, fun k hk m hm => ?_⟩
      have h1 := hu_diff k m w hw
      have h2 := hN k hk m hm
      rw [Real.dist_eq] at h2 ⊢
      have h3 : |t_seq k - t_seq m| * R ^ 2 < ε := (lt_div_iff₀ (sq_pos_of_pos hR_pos)).mp h2
      linarith
    let u_lim : EuclideanSpace ℝ (Fin 8) → ℝ := fun w =>
      if hw : w ∈ Metric.closedBall 0 R then Classical.choose (hcauchy_pt w hw) else 0
    have hu_lim_pt : ∀ w ∈ Metric.closedBall 0 R,
        Filter.Tendsto (fun k => u_seq k w) Filter.atTop (nhds (u_lim w)) := by
      intro w hw
      dsimp only [u_lim]
      rw [dif_pos hw]
      exact Classical.choose_spec (hcauchy_pt w hw)
    have hu_unif_bound : ∀ k : ℕ, ∀ w ∈ Metric.closedBall 0 R,
        |u_seq k w - u_lim w| ≤ |t_seq k - t| * R ^ 2 := by
      intro k w hw
      have hlhs : Filter.Tendsto (fun m => |u_seq k w - u_seq m w|) Filter.atTop
          (nhds |u_seq k w - u_lim w|) :=
        (tendsto_const_nhds.sub (hu_lim_pt w hw)).abs
      have hrhs : Filter.Tendsto (fun m => |t_seq k - t_seq m| * R ^ 2) Filter.atTop
          (nhds (|t_seq k - t| * R ^ 2)) :=
        ((tendsto_const_nhds.sub ht_lim).abs).mul tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hlhs hrhs
        (Filter.Eventually.of_forall fun m => hu_diff k m w hw)
    have hu_unif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Metric.closedBall 0 R,
        |u_seq k w - u_lim w| < ε := by
      intro ε hε
      rw [Metric.tendsto_atTop] at ht_lim
      obtain ⟨N, hN⟩ := ht_lim (ε / R ^ 2) (div_pos hε (sq_pos_of_pos hR_pos))
      refine ⟨N, fun k hk w hw => ?_⟩
      have h1 := hu_unif_bound k w hw
      have h2 := hN k hk
      rw [Real.dist_eq] at h2
      have h3 : |t_seq k - t| * R ^ 2 < ε := (lt_div_iff₀ (sq_pos_of_pos hR_pos)).mp h2
      linarith
    have hu_lim_cont : ContinuousOn u_lim (Metric.closedBall 0 R) := by
      have htunif : TendstoUniformlyOn u_seq u_lim Filter.atTop (Metric.closedBall 0 R) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hu_unif ε hε
        refine Filter.eventually_atTop.mpr ⟨N, fun k hk w hw => ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact hN k hk w hw
      exact htunif.continuousOn (Filter.Eventually.of_forall fun k => (hu_sol k).1).frequently
    have hu_lim_bc : ∀ w ∈ Metric.sphere 0 R, u_lim w = t * quadBC w := by
      intro w hw
      have hw_cl : w ∈ Metric.closedBall 0 R := Metric.sphere_subset_closedBall hw
      have h1 := hu_lim_pt w hw_cl
      have h2 : Filter.Tendsto (fun k => u_seq k w) Filter.atTop (nhds (t * quadBC w)) := by
        have hseq : (fun k => u_seq k w) = fun k => t_seq k * quadBC w := by
          ext k; exact (hu_sol k).2.2.2 w hw
        rw [hseq]
        exact ht_lim.mul tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    obtain ⟨hu_lim_cd, hu_lim_pde⟩ :=
      h_closed R L hR hL_nn u_seq u_lim
        (fun k => (hu_sol k).1)
        (fun k => (hu_sol k).2.1)
        (fun k => (hu_sol k).2.2.1)
        hu_lip
        hu_unif
    exact ⟨ht_nn, u_lim, hu_lim_cont, hu_lim_cd, hu_lim_pde, hu_lim_bc⟩
  -- 4. Connectedness of [0, infty): every t >= 0 belongs to T
  have hIci_sub_T : Set.Ici (0 : ℝ) ⊆ T := by
    let U : Set ℝ := ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ T), Metric.ball t₀ (Classical.choose (hT_open_nbhd t₀ ht₀))
    have hU_open : IsOpen U := isOpen_iUnion fun t₀ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hTc_open : IsOpen Tᶜ := hT_closed.isOpen_compl
    have hIci_sub : Set.Ici (0 : ℝ) ⊆ U ∪ Tᶜ := by
      intro t _
      by_cases ht : t ∈ T
      · left
        refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, ?_⟩⟩
        exact Metric.mem_ball_self (Classical.choose_spec (hT_open_nbhd t ht)).1
      · right; exact ht
    have hIci_U_nonempty : (Set.Ici (0 : ℝ) ∩ U).Nonempty := by
      refine ⟨0, Set.self_mem_Ici, Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨h0_mem, ?_⟩⟩⟩
      exact Metric.mem_ball_self (Classical.choose_spec (hT_open_nbhd 0 h0_mem)).1
    have hdisj : Set.Ici (0 : ℝ) ∩ (U ∩ Tᶜ) = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht_nn htU ht_notT
      obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.mp htU
      obtain ⟨ht₀_T, ht_ball⟩ := Set.mem_iUnion.mp ht₀
      have hspec := (Classical.choose_spec (hT_open_nbhd t₀ ht₀_T)).2
      rw [Metric.mem_ball, Real.dist_eq] at ht_ball
      exact ht_notT (hspec t ht_nn ht_ball)
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t, ht_nn, ht_notT⟩ := hnot
    have hIci_Tc_nonempty : (Set.Ici (0 : ℝ) ∩ Tᶜ).Nonempty := ⟨t, ht_nn, ht_notT⟩
    have hconn := isPreconnected_Ici (a := (0 : ℝ)) U Tᶜ hU_open hTc_open hIci_sub
      hIci_U_nonempty hIci_Tc_nonempty
    rw [hdisj] at hconn
    exact hconn.ne_empty rfl
  -- 5. Assemble the family F with global radial-skew extension and R^2-Lipschitz continuity
  let uFam : (lam : ℝ) → 0 ≤ lam → EuclideanSpace ℝ (Fin 8) → ℝ := fun lam hlam =>
    Classical.choose (hIci_sub_T hlam).2
  have huFam_sol : ∀ (lam : ℝ) (hlam : 0 ≤ lam), Solves lam (uFam lam hlam) := fun lam hlam =>
    Classical.choose_spec (hIci_sub_T hlam).2
  let F : ℝ → EuclideanSpace ℝ (Fin 8) → ℝ := fun lam w =>
    if hlam : 0 ≤ lam then
      if w ∈ Metric.closedBall 0 R then uFam lam hlam w else 0
    else 0
  refine ⟨F, ?_, ?_, ?_⟩
  · intro lam hlam
    have hsol := huFam_sol lam hlam
    have hF_cl : ∀ w ∈ Metric.closedBall 0 R, F lam w = uFam lam hlam w := by
      intro w hw
      dsimp only [F]
      rw [dif_pos hlam, if_pos hw]
    have hF_nhds : ∀ w ∈ Metric.ball 0 R, F lam =ᶠ[nhds w] uFam lam hlam := by
      intro w hw
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact hF_cl z (Metric.ball_subset_closedBall hz)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hsol.1.congr hF_cl
    · exact hsol.2.1.congr fun w hw => hF_cl w (Metric.ball_subset_closedBall hw)
    · -- O(4) x O(4) radial representation and block-swap anti-symmetry
      have hsym := sol_radial_skew_on_closedBall hR_pos hsol.1 (hsol.2.1.of_le (by norm_num))
        hsol.2.2.1 hsol.2.2.2
      let f : ℝ → ℝ → ℝ := fun r s =>
        if 0 ≤ r ∧ 0 ≤ s then
          F lam (Real.sqrt r • e8 0 + Real.sqrt s • e8 4)
        else 0
      refine ⟨f, ?_, ?_⟩
      · intro w
        have hr : 0 ≤ block1 w := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hs : 0 ≤ block2 w := Finset.sum_nonneg fun i _ => sq_nonneg _
        change F lam w = f (block1 w) (block2 w)
        dsimp only [f]
        rw [if_pos ⟨hr, hs⟩]
        let w' := Real.sqrt (block1 w) • e8 0 + Real.sqrt (block2 w) • e8 4
        have hbl := radial_point_blocks hr hs
        have hnorm_eq : ‖w'‖ = ‖w‖ := by
          have h1 : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
            rw [norm_sq_eq_blocks, hbl.1, hbl.2, ← norm_sq_eq_blocks]
          nlinarith [norm_nonneg w', norm_nonneg w]
        have hw'_iff : w' ∈ Metric.closedBall 0 R ↔ w ∈ Metric.closedBall 0 R := by
          simp [Metric.mem_closedBall, dist_zero_right, hnorm_eq]
        by_cases hw : w ∈ Metric.closedBall 0 R
        · rw [hF_cl w hw, hF_cl w' (hw'_iff.mpr hw)]
          exact hsym.1 w hw
        · change F lam w = F lam w'
          dsimp only [F]
          simp only [dif_pos hlam, if_neg hw, if_neg (mt hw'_iff.mp hw)]
      · intro r s
        by_cases h : 0 ≤ r ∧ 0 ≤ s
        · dsimp only [f]
          rw [if_pos ⟨h.2, h.1⟩, if_pos h]
          let w1 := Real.sqrt r • e8 0 + Real.sqrt s • e8 4
          let w2 := Real.sqrt s • e8 0 + Real.sqrt r • e8 4
          have hw2_eq : w2 = blockSwap w1 := (blockSwap_radial_point r s).symm
          have hnorm_eq : ‖w2‖ = ‖w1‖ := by rw [hw2_eq, blockSwap.norm_map]
          have hw2_iff : w2 ∈ Metric.closedBall 0 R ↔ w1 ∈ Metric.closedBall 0 R := by
            simp [Metric.mem_closedBall, dist_zero_right, hnorm_eq]
          by_cases hw1 : w1 ∈ Metric.closedBall 0 R
          · rw [hF_cl w2 (hw2_iff.mpr hw1), hF_cl w1 hw1, hw2_eq]
            exact hsym.2 w1 hw1
          · change F lam w2 = -F lam w1
            dsimp only [F]
            simp only [dif_pos hlam, if_neg (mt hw2_iff.mp hw1), if_neg hw1, neg_zero]
        · dsimp only [f]
          have h' : ¬ (0 ≤ s ∧ 0 ≤ r) := fun ⟨hs, hr⟩ => h ⟨hr, hs⟩
          rw [if_neg h', if_neg h, neg_zero]
    · intro w hw
      change mseOp (F lam) w = 0
      rw [mseOp_congr_nhds (hF_nhds w hw)]
      exact hsol.2.2.1 w hw
    · intro w hw
      rw [hF_cl w (Metric.sphere_subset_closedBall hw)]
      exact hsol.2.2.2 w hw
  · -- F 0 (e8 0) = 0
    have he0_cl : EuclideanSpace.single (0 : Fin 8) (1 : ℝ) ∈ Metric.closedBall 0 R := by
      simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_single, norm_one]
      linarith
    have hsol0 := huFam_sol 0 (le_refl 0)
    have hu0_eq : ∀ w ∈ Metric.closedBall 0 R, uFam 0 (le_refl 0) w = 0 :=
      sol_unique_on_ball hR_pos hsol0.1 continuousOn_const
        (hsol0.2.1.of_le (by norm_num)) contDiffOn_const
        hsol0.2.2.1 (fun w _ => mseOp_zero w)
        (fun w hw => by rw [hsol0.2.2.2 w hw]; simp)
    dsimp only [F]
    rw [dif_pos (le_refl 0), if_pos he0_cl]
    exact hu0_eq _ he0_cl
  · -- ContinuousOn (fun lam => F lam (e8 0)) (Set.Icc 0 (R^2)) via R^2-Lipschitz bound
    have he0_cl : EuclideanSpace.single (0 : Fin 8) (1 : ℝ) ∈ Metric.closedBall 0 R := by
      simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_single, norm_one]
      linarith
    rw [Metric.continuousOn_iff]
    intro lam₁ hlam₁ ε hε
    refine ⟨ε / R ^ 2, div_pos hε (sq_pos_of_pos hR_pos), fun lam₂ hlam₂ hdist => ?_⟩
    have hF1 : F lam₁ (EuclideanSpace.single 0 1) = uFam lam₁ hlam₁.1 (EuclideanSpace.single 0 1) := by
      dsimp only [F]; rw [dif_pos hlam₁.1, if_pos he0_cl]
    have hF2 : F lam₂ (EuclideanSpace.single 0 1) = uFam lam₂ hlam₂.1 (EuclideanSpace.single 0 1) := by
      dsimp only [F]; rw [dif_pos hlam₂.1, if_pos he0_cl]
    rw [Real.dist_eq, hF1, hF2]
    have hsol1 := huFam_sol lam₁ hlam₁.1
    have hsol2 := huFam_sol lam₂ hlam₂.1
    have hlip := sol_amp_lipschitz hR_pos hsol2.1 hsol1.1
      (hsol2.2.1.of_le (by norm_num)) (hsol1.2.1.of_le (by norm_num))
      hsol2.2.2.1 hsol1.2.2.1 hsol2.2.2.2 hsol1.2.2.2 _ he0_cl
    rw [Real.dist_eq] at hdist
    have hlt : |lam₂ - lam₁| * R ^ 2 < ε := (lt_div_iff₀ (sq_pos_of_pos hR_pos)).mp hdist
    linarith

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R1_H1_R1_H3_R1
