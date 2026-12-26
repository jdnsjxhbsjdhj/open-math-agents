import OMAReductions.R_mo_373281_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373281_R1_H3_R1_H1

open scoped ContDiff Manifold NNReal ENNReal Topology
open OMA.S_mo_373281
open OMA.R_mo_373281_R1 (realManifold)

private abbrev E := ComplexCoordinates 3

private noncomputable def e0 : E := Pi.single (0 : Fin 3) (1 : ℂ)

private noncomputable def coord0 : E →L[ℂ] ℂ := ContinuousLinearMap.proj (0 : Fin 3)

private noncomputable def proj0 : E →L[ℂ] E :=
  coord0.smulRight e0

private noncomputable def projRest : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - proj0

private lemma proj0_apply (v : E) : proj0 v = Pi.single (0 : Fin 3) (v 0) := by
  ext i
  fin_cases i <;> simp [proj0, coord0, e0]

private lemma projRest_apply (v : E) : projRest v = Function.update v 0 0 := by
  ext i
  fin_cases i <;> simp [projRest, proj0_apply]

private lemma proj0_add_projRest (v : E) : proj0 v + projRest v = v := by
  simp [projRest]

private lemma norm_proj0_le (v : E) : ‖proj0 v‖ ≤ ‖v‖ := by
  rw [proj0_apply, Pi.norm_single]
  exact norm_le_pi_norm v 0

private lemma norm_projRest_le (v : E) : ‖projRest v‖ ≤ ‖v‖ := by
  rw [projRest_apply, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  by_cases hi : i = 0
  · subst hi
    simp [norm_nonneg]
  · simp [Function.update, hi, norm_le_pi_norm]

private lemma opNorm_proj0_le : ‖proj0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using norm_proj0_le v)

private lemma opNorm_projRest_le : ‖projRest‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simpa using norm_projRest_le v)

private lemma multilinear_map_add_finset {n : ℕ}
    (m : MultilinearMap ℂ (fun _ : Fin n => E) ℂ) (u : E) :
    ∀ (T : Finset (Fin n)) (w : Fin n → E),
      m (fun i => if i ∈ T then u + w i else w i) =
        ∑ S ∈ T.powerset, m (fun i => if i ∈ S then u else w i) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w
    simp
  | @insert a T ha ih =>
    intro w
    have hupd : (fun i => if i ∈ insert a T then u + w i else w i) =
        Function.update (fun i => if i ∈ T then u + w i else w i) a (u + w a) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [hupd, m.map_update_add]
    have h1 : Function.update (fun i => if i ∈ T then u + w i else w i) a u =
        (fun i => if i ∈ T then u + Function.update w a u i else Function.update w a u i) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [hi]
    have h2 : Function.update (fun i => if i ∈ T then u + w i else w i) a (w a) =
        (fun i => if i ∈ T then u + w i else w i) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [hi]
    rw [h1, h2, ih (Function.update w a u), ih w, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image, add_comm]
      · congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        congr 1
        ext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1' : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
        have h2' : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun X => X.erase a) heq
        simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
    · rw [Finset.disjoint_left]
      intro S hS hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨S', _, rfl⟩ := hmem
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a S'))

private lemma multilinear_map_smul_subset {n : ℕ}
    (m : MultilinearMap ℂ (fun _ : Fin n => E) ℂ) (c : ℂ) (u : E) :
    ∀ (S : Finset (Fin n)) (w : Fin n → E),
      m (fun i => if i ∈ S then c • u else w i) =
        c ^ S.card * m (fun i => if i ∈ S then u else w i) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro w
    simp
  | @insert a S ha ih =>
    intro w
    have h1 : (fun i => if i ∈ insert a S then c • u else w i) =
        Function.update (fun i => if i ∈ S then c • u else w i) a (c • u) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    have h2 : Function.update (fun i => if i ∈ S then c • u else w i) a u =
        (fun i => if i ∈ S then c • u else Function.update w a u i) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [hi]
    have h3 : (fun i => if i ∈ S then u else Function.update w a u i) =
        (fun i => if i ∈ insert a S then u else w i) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [h1, m.map_update_smul, h2, ih (Function.update w a u), h3,
      Finset.card_insert_of_notMem ha, pow_succ', smul_eq_mul, mul_assoc]

private noncomputable def prepCoord0 {n : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => E) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun w => coord0 (w 0) * L (fun i => w i.succ)
      map_update_add' := fun w k x y => by
        refine Fin.cases ?_ ?_ k
        · simp [Function.update, add_mul]
        · intro i
          have h1 : (fun j : Fin n => Function.update w i.succ (x + y) j.succ) =
              Function.update (fun j : Fin n => w j.succ) i (x + y) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have h2 : (fun j : Fin n => Function.update w i.succ x j.succ) =
              Function.update (fun j : Fin n => w j.succ) i x := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have h3 : (fun j : Fin n => Function.update w i.succ y j.succ) =
              Function.update (fun j : Fin n => w j.succ) i y := by
            ext j; by_cases hj : j = i <;> simp [hj]
          simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, h1, h2, h3,
            L.map_update_add, mul_add]
      map_update_smul' := fun w k c x => by
        refine Fin.cases ?_ ?_ k
        · simp [Function.update, smul_eq_mul, mul_assoc]
        · intro i
          have h1 : (fun j : Fin n => Function.update w i.succ (c • x) j.succ) =
              Function.update (fun j : Fin n => w j.succ) i (c • x) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have h2 : (fun j : Fin n => Function.update w i.succ x j.succ) =
              Function.update (fun j : Fin n => w j.succ) i x := by
            ext j; by_cases hj : j = i <;> simp [hj]
          simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, h1, h2,
            L.map_update_smul, smul_eq_mul]
          ring }
    ‖L‖
    (fun w => by
      have h0 : ‖coord0 (w 0)‖ ≤ ‖w 0‖ := norm_le_pi_norm (w 0) 0
      have hL : ‖L (fun i => w i.succ)‖ ≤ ‖L‖ * ∏ i : Fin n, ‖w i.succ‖ := L.le_opNorm _
      calc ‖coord0 (w 0) * L (fun i => w i.succ)‖
          = ‖coord0 (w 0)‖ * ‖L (fun i => w i.succ)‖ := norm_mul _ _
        _ ≤ ‖w 0‖ * (‖L‖ * ∏ i : Fin n, ‖w i.succ‖) := by
            gcongr
        _ = ‖L‖ * ∏ k : Fin (n + 1), ‖w k‖ := by
            rw [Fin.prod_univ_succ]; ring)

private noncomputable def integrateTerm {n : ℕ}
    (pn : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) (S : Finset (Fin n)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) => E) ℂ :=
  ((S.card + 1 : ℂ)⁻¹) •
    prepCoord0 (pn.compContinuousLinearMap (fun i => if i ∈ S then proj0 else projRest))

private lemma norm_integrateTerm_le {n : ℕ}
    (pn : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) (S : Finset (Fin n)) :
    ‖integrateTerm pn S‖ ≤ ‖pn‖ := by
  have hcomp : ‖pn.compContinuousLinearMap (fun i => if i ∈ S then proj0 else projRest)‖ ≤ ‖pn‖ := by
    have h1 := pn.norm_compContinuousLinearMap_le (fun i => if i ∈ S then proj0 else projRest)
    have hprod : (∏ i : Fin n, ‖if i ∈ S then proj0 else projRest‖) ≤ 1 := by
      refine Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => ?_)
      split_ifs
      · exact opNorm_proj0_le
      · exact opNorm_projRest_le
    calc ‖pn.compContinuousLinearMap (fun i => if i ∈ S then proj0 else projRest)‖
        ≤ ‖pn‖ * ∏ i : Fin n, ‖if i ∈ S then proj0 else projRest‖ := h1
      _ ≤ ‖pn‖ * 1 := by gcongr
      _ = ‖pn‖ := mul_one _
  have hprep : ‖prepCoord0 (pn.compContinuousLinearMap (fun i => if i ∈ S then proj0 else projRest))‖ ≤ ‖pn‖ :=
    (MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans hcomp
  have hinv : ‖((S.card + 1 : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv]
    have hpos : (1 : ℝ) ≤ ((S.card + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos S.card
    have hcast : ((S.card + 1 : ℂ)) = (((S.card + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hpos
  calc ‖integrateTerm pn S‖
      = ‖((S.card + 1 : ℂ)⁻¹)‖ *
          ‖prepCoord0 (pn.compContinuousLinearMap (fun i => if i ∈ S then proj0 else projRest))‖ :=
        norm_smul _ _
    _ ≤ 1 * ‖pn‖ := by gcongr
    _ = ‖pn‖ := one_mul _

private noncomputable def integrateSeries (p : FormalMultilinearSeries ℂ E ℂ) :
    FormalMultilinearSeries ℂ E ℂ
  | 0 => 0
  | n + 1 => ∑ S : Finset (Fin n), integrateTerm (p n) S

private lemma norm_integrateSeries_succ_le (p : FormalMultilinearSeries ℂ E ℂ) (n : ℕ) :
    ‖integrateSeries p (n + 1)‖ ≤ (2 : ℝ) ^ n * ‖p n‖ := by
  calc ‖integrateSeries p (n + 1)‖
      ≤ ∑ S : Finset (Fin n), ‖integrateTerm (p n) S‖ := norm_sum_le _ _
    _ ≤ ∑ _S : Finset (Fin n), ‖p n‖ := Finset.sum_le_sum fun S _ => norm_integrateTerm_le (p n) S
    _ = (2 : ℝ) ^ n * ‖p n‖ := by
        simp [Finset.sum_const, Fintype.card_finset, Fintype.card_fin]

private lemma exists_local_antideriv_coord0 {f : E → ℂ} {z₀ : E} (hf : AnalyticAt ℂ f z₀) :
    ∃ (r : ℝ) (g : E → ℂ), 0 < r ∧ AnalyticOnNhd ℂ g (Metric.ball z₀ r) ∧
      ∀ z ∈ Metric.ball z₀ r, fderiv ℂ g z e0 = f z := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r₀, hr₀pos, hr₀lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₀_pos_val : (0 : ℝ≥0) < r₀ := by exact_mod_cast hr₀pos
  obtain ⟨C, hCpos, hC⟩ := p.nnnorm_mul_pow_le_of_lt_radius (hr₀lt.trans_le hp.r_le)
  let q := integrateSeries p
  let r_half : ℝ≥0 := r₀ / 2
  have hr_half_pos : (0 : ℝ) < (r_half : ℝ) := by
    have : (0 : ℝ) < (r₀ : ℝ) := hr₀_pos_val
    dsimp [r_half]
    positivity
  have hq_bound : ∀ m : ℕ, ‖q m‖ * (r_half : ℝ) ^ m ≤ (r_half : ℝ) * (C : ℝ) := by
    intro m
    cases m with
    | zero =>
      simp only [q, integrateSeries, norm_zero, pow_zero, mul_one]
      positivity
    | succ n =>
      have hpn : ‖p n‖ * (r₀ : ℝ) ^ n ≤ (C : ℝ) := by exact_mod_cast hC n
      have h1 : ‖q (n + 1)‖ ≤ (2 : ℝ) ^ n * ‖p n‖ := norm_integrateSeries_succ_le p n
      have hpow : (2 : ℝ) ^ n * ((r_half : ℝ) ^ (n + 1)) = (r_half : ℝ) * (r₀ : ℝ) ^ n := by
        have h2 : (r_half : ℝ) = (r₀ : ℝ) / 2 := by simp [r_half]
        rw [pow_succ', h2, ← mul_assoc, mul_comm ((2 : ℝ) ^ n), mul_assoc, ← mul_pow]
        ring_nf
      calc ‖q (n + 1)‖ * (r_half : ℝ) ^ (n + 1)
          ≤ ((2 : ℝ) ^ n * ‖p n‖) * (r_half : ℝ) ^ (n + 1) := by gcongr
        _ = ‖p n‖ * ((2 : ℝ) ^ n * (r_half : ℝ) ^ (n + 1)) := by ring
        _ = (r_half : ℝ) * (‖p n‖ * (r₀ : ℝ) ^ n) := by rw [hpow]; ring
        _ ≤ (r_half : ℝ) * (C : ℝ) := by gcongr
  have hq_rad : (r_half : ℝ≥0∞) ≤ q.radius :=
    q.le_radius_of_bound ((r_half : ℝ) * (C : ℝ)) hq_bound
  have hq_rad_pos : 0 < q.radius := lt_of_lt_of_le (by exact_mod_cast hr_half_pos) hq_rad
  let g : E → ℂ := fun z => q.sum (z - z₀)
  have hg_fps : HasFPowerSeriesOnBall g q z₀ (r_half : ℝ≥0∞) := by
    have h0 := q.hasFPowerSeriesOnBall hq_rad_pos
    refine ⟨hq_rad, by exact_mod_cast hr_half_pos, fun {y} hy => ?_⟩
    have hy' : y ∈ Metric.eball (0 : E) q.radius := Metric.eball_subset_eball hq_rad hy
    simpa [g, add_sub_cancel_left] using h0.hasSum hy'
  refine ⟨(r_half : ℝ), g, hr_half_pos, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ Metric.eball z₀ (r_half : ℝ≥0∞) := by
      rw [Metric.eball_coe]
      exact hz
    exact hg_fps.analyticAt_of_mem hz'
  · intro z hz
    have hz_norm : ‖z - z₀‖ < (r_half : ℝ) := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    let γ : ℂ → E := fun ζ => Function.update z 0 ζ
    have hγ_eq : ∀ ζ, γ ζ = z + (ζ - z 0) • e0 := by
      intro ζ
      ext i
      fin_cases i <;> simp [γ, e0]
    have hγ_deriv : HasDerivAt γ e0 (z 0) := by
      have hγ_fun : γ = fun ζ : ℂ => z + (ζ - z 0) • e0 := funext hγ_eq
      have h1 : HasDerivAt (fun ζ : ℂ => z + (ζ - z 0) • e0) ((1 : ℂ) • e0) (z 0) :=
        ((hasDerivAt_id (z 0)).sub_const (z 0)).smul_const e0 |>.const_add z
      rw [hγ_fun]
      simpa [one_smul] using h1
    have hg_an : AnalyticAt ℂ g z := by
      have hz' : z ∈ Metric.eball z₀ (r_half : ℝ≥0∞) := by
        rw [Metric.eball_coe]
        exact hz
      exact hg_fps.analyticAt_of_mem hz'
    have hcomp_deriv : HasDerivAt (g ∘ γ) (fderiv ℂ g z e0) (z 0) := by
      have hgf : HasFDerivAt g (fderiv ℂ g z) (γ (z 0)) := by
        simpa [γ] using hg_an.differentiableAt.hasFDerivAt
      exact hgf.comp_hasDerivAt (z 0) hγ_deriv
    -- Compute the derivative of g ∘ γ directly by term-by-term differentiation on a small disk
    let δ : ℝ := ((r_half : ℝ) - ‖z - z₀‖) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let ρ : ℝ := ((r_half : ℝ) + ‖z - z₀‖) / 2
    have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; linarith [norm_nonneg (z - z₀)]
    have hρ_lt : ρ < (r_half : ℝ) := by dsimp [ρ]; linarith
    have hρ_lt_r0 : ρ < (r₀ : ℝ) := by
      have : (r_half : ℝ) = (r₀ : ℝ) / 2 := by simp [r_half]
      have : (0 : ℝ) < (r₀ : ℝ) := hr₀_pos_val
      linarith
    have hγ_norm : ∀ ζ ∈ Metric.ball (z 0) δ, ‖γ ζ - z₀‖ < ρ := by
      intro ζ hζ
      have hζ' : ‖ζ - z 0‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hζ
      have hsub : γ ζ - z₀ = (z - z₀) + (ζ - z 0) • e0 := by
        rw [hγ_eq]; abel
      calc ‖γ ζ - z₀‖
          ≤ ‖z - z₀‖ + ‖(ζ - z 0) • e0‖ := by rw [hsub]; exact norm_add_le _ _
        _ = ‖z - z₀‖ + ‖ζ - z 0‖ := by simp [e0, norm_smul, Pi.norm_single]
        _ < ‖z - z₀‖ + δ := by linarith
        _ = ρ := by dsimp [δ, ρ]; ring
    have hterm_deriv : ∀ (n : ℕ) (ζ : ℂ),
        HasDerivAt (fun w : ℂ => q (n + 1) (fun _ => γ w - z₀))
          (p n (fun _ => γ ζ - z₀)) ζ := by
      intro n ζ
      let vRest : E := projRest (z - z₀)
      have hvRest : ∀ w : ℂ, projRest (γ w - z₀) = vRest := by
        intro w
        ext i
        fin_cases i <;> simp [vRest, projRest_apply, γ]
      have hv0 : ∀ w : ℂ, proj0 (γ w - z₀) = (w - z₀ 0) • e0 := by
        intro w
        ext i
        fin_cases i <;> simp [proj0_apply, γ, e0]
      have hcoord : ∀ w : ℂ, coord0 (γ w - z₀) = w - z₀ 0 := by
        intro w
        simp [coord0, γ]
      have hS_eq : ∀ (S : Finset (Fin n)) (w : ℂ),
          integrateTerm (p n) S (fun _ => γ w - z₀) =
            ((S.card + 1 : ℂ)⁻¹ * (w - z₀ 0) ^ (S.card + 1)) *
              (p n) (fun i => if i ∈ S then e0 else vRest) := by
        intro S w
        have hstep : integrateTerm (p n) S (fun _ => γ w - z₀) =
            ((S.card + 1 : ℂ)⁻¹) *
              (coord0 (γ w - z₀) * (p n) (fun i => (if i ∈ S then proj0 else projRest) (γ w - z₀))) := rfl
        rw [hstep, hcoord w]
        have harg : (fun i : Fin n => (if i ∈ S then proj0 else projRest) (γ w - z₀)) =
            (fun i : Fin n => if i ∈ S then (w - z₀ 0) • e0 else vRest) := by
          ext i
          by_cases hi : i ∈ S <;> simp [hi, hv0, hvRest]
        rw [harg]
        have hsmul := multilinear_map_smul_subset (p n).toMultilinearMap (w - z₀ 0) e0 S
          (fun _ => vRest)
        change ((S.card + 1 : ℂ)⁻¹) *
            ((w - z₀ 0) * (p n).toMultilinearMap (fun i => if i ∈ S then (w - z₀ 0) • e0 else vRest)) =
            ((S.card + 1 : ℂ)⁻¹ * (w - z₀ 0) ^ (S.card + 1)) *
              (p n).toMultilinearMap (fun i => if i ∈ S then e0 else vRest)
        rw [hsmul, pow_succ']
        ring
      have hS_deriv : ∀ S : Finset (Fin n),
          HasDerivAt (fun w : ℂ => integrateTerm (p n) S (fun _ => γ w - z₀))
            ((p n) (fun i => if i ∈ S then proj0 (γ ζ - z₀) else projRest (γ ζ - z₀))) ζ := by
        intro S
        have hpow : HasDerivAt (fun w : ℂ => (w - z₀ 0) ^ (S.card + 1))
            (((S.card + 1 : ℕ) : ℂ) * (ζ - z₀ 0) ^ S.card) ζ := by
          have h := (hasDerivAt_pow (S.card + 1) (ζ - z₀ 0)).comp ζ
            ((hasDerivAt_id ζ).sub_const (z₀ 0))
          rw [mul_one] at h
          exact h
        have hmul1 : HasDerivAt
            (fun w : ℂ => ((S.card + 1 : ℂ)⁻¹ * (w - z₀ 0) ^ (S.card + 1)) *
              (p n) (fun i => if i ∈ S then e0 else vRest))
            (((S.card + 1 : ℂ)⁻¹ * (((S.card + 1 : ℕ) : ℂ) * (ζ - z₀ 0) ^ S.card)) *
              (p n) (fun i => if i ∈ S then e0 else vRest)) ζ :=
          (hpow.const_mul ((S.card + 1 : ℂ)⁻¹)).mul_const _
        have hfun_eq : (fun w : ℂ => integrateTerm (p n) S (fun _ => γ w - z₀)) =
            (fun w : ℂ => ((S.card + 1 : ℂ)⁻¹ * (w - z₀ 0) ^ (S.card + 1)) *
              (p n) (fun i => if i ∈ S then e0 else vRest)) := funext (hS_eq S)
        rw [hfun_eq]
        have hval : ((S.card + 1 : ℂ)⁻¹ * (((S.card + 1 : ℕ) : ℂ) * (ζ - z₀ 0) ^ S.card)) *
              (p n) (fun i => if i ∈ S then e0 else vRest) =
            (p n) (fun i => if i ∈ S then proj0 (γ ζ - z₀) else projRest (γ ζ - z₀)) := by
          have hne : (S.card + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero S.card
          have hcancel : (S.card + 1 : ℂ)⁻¹ * ((S.card + 1 : ℕ) : ℂ) = 1 := by
            push_cast
            exact inv_mul_cancel₀ hne
          rw [← mul_assoc, hcancel, one_mul]
          have harg : (fun i : Fin n => if i ∈ S then proj0 (γ ζ - z₀) else projRest (γ ζ - z₀)) =
              (fun i : Fin n => if i ∈ S then (ζ - z₀ 0) • e0 else vRest) := by
            ext i; by_cases hi : i ∈ S <;> simp [hi, hv0, hvRest]
          rw [harg]
          exact (multilinear_map_smul_subset (p n).toMultilinearMap (ζ - z₀ 0) e0 S
            (fun _ => vRest)).symm
        rwa [hval] at hmul1
      have hsum_deriv := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset (Fin n))))
        (fun S _ => hS_deriv S)
      have hsum_val : (∑ S : Finset (Fin n),
          (p n) (fun i => if i ∈ S then proj0 (γ ζ - z₀) else projRest (γ ζ - z₀))) =
          p n (fun _ => γ ζ - z₀) := by
        have hsplit := multilinear_map_add_finset (p n).toMultilinearMap
          (proj0 (γ ζ - z₀)) Finset.univ (fun _ => projRest (γ ζ - z₀))
        have harg : (fun i : Fin n => if i ∈ (Finset.univ : Finset (Fin n))
              then proj0 (γ ζ - z₀) + projRest (γ ζ - z₀) else projRest (γ ζ - z₀)) =
            (fun _ => γ ζ - z₀) := by
          ext i
          simp only [Finset.mem_univ, ↓reduceIte, proj0_add_projRest]
        rw [harg, Finset.powerset_univ] at hsplit
        exact hsplit.symm
      have hq_eq : (fun w : ℂ => q (n + 1) (fun _ => γ w - z₀)) =
          (fun w : ℂ => ∑ S : Finset (Fin n), integrateTerm (p n) S (fun _ => γ w - z₀)) :=
        funext fun w => by simp [q, integrateSeries]
      rw [hq_eq, ← hsum_val]
      exact hsum_deriv
    have hr0_pos_real : (0 : ℝ) < (r₀ : ℝ) := hr₀_pos_val
    have hu_summable : Summable (fun n : ℕ => (C : ℝ) * (ρ / (r₀ : ℝ)) ^ n) := by
      refine Summable.mul_left (C : ℝ) ?_
      refine summable_geometric_of_lt_one (div_nonneg hρ_nonneg (le_of_lt hr0_pos_real)) ?_
      exact (div_lt_one hr0_pos_real).mpr hρ_lt_r0
    have hbound : ∀ (n : ℕ) (ζ : ℂ), ζ ∈ Metric.ball (z 0) δ →
        ‖p n (fun _ => γ ζ - z₀)‖ ≤ (C : ℝ) * (ρ / (r₀ : ℝ)) ^ n := by
      intro n ζ hζ
      have hnorm : ‖γ ζ - z₀‖ ≤ ρ := le_of_lt (hγ_norm ζ hζ)
      have hpn : ‖p n‖ * (r₀ : ℝ) ^ n ≤ (C : ℝ) := by exact_mod_cast hC n
      have h1 : ‖p n (fun _ => γ ζ - z₀)‖ ≤ ‖p n‖ * ‖γ ζ - z₀‖ ^ n := by
        simpa using (p n).le_opNorm (fun _ => γ ζ - z₀)
      have h2 : ‖p n‖ * ‖γ ζ - z₀‖ ^ n ≤ ‖p n‖ * ρ ^ n := by gcongr
      have h3 : ‖p n‖ * ρ ^ n = (‖p n‖ * (r₀ : ℝ) ^ n) * (ρ / (r₀ : ℝ)) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hr0_pos_real)]
      calc ‖p n (fun _ => γ ζ - z₀)‖
          ≤ ‖p n‖ * ρ ^ n := h1.trans h2
        _ = (‖p n‖ * (r₀ : ℝ) ^ n) * (ρ / (r₀ : ℝ)) ^ n := h3
        _ ≤ (C : ℝ) * (ρ / (r₀ : ℝ)) ^ n := by gcongr
    have hsum0 : Summable (fun n : ℕ => q (n + 1) (fun _ => γ (z 0) - z₀)) := by
      have hz' : z - z₀ ∈ Metric.eball (0 : E) (r_half : ℝ≥0∞) := by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
        exact_mod_cast hz_norm
      have hs := (hg_fps.hasSum hz').summable
      simpa [γ] using (summable_nat_add_iff 1).mpr hs
    have htsum_deriv : HasDerivAt
        (fun ζ : ℂ => ∑' n : ℕ, q (n + 1) (fun _ => γ ζ - z₀))
        (∑' n : ℕ, p n (fun _ => γ (z 0) - z₀)) (z 0) :=
      hasDerivAt_tsum_of_isPreconnected hu_summable Metric.isOpen_ball
        (convex_ball (z 0) δ).isPreconnected
        (fun n ζ _ => hterm_deriv n ζ) hbound
        (Metric.mem_ball_self hδ_pos) hsum0 (Metric.mem_ball_self hδ_pos)
    have hfun_eq : (g ∘ γ) =ᶠ[𝓝 (z 0)] (fun ζ : ℂ => ∑' n : ℕ, q (n + 1) (fun _ => γ ζ - z₀)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with ζ hζ
      have hζ_norm : ‖γ ζ - z₀‖ < (r_half : ℝ) := (hγ_norm ζ hζ).trans hρ_lt
      have hs : Summable (fun m : ℕ => q m (fun _ => γ ζ - z₀)) := by
        have hmem : γ ζ - z₀ ∈ Metric.eball (0 : E) (r_half : ℝ≥0∞) := by
          rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
          exact_mod_cast hζ_norm
        exact (hg_fps.hasSum hmem).summable
      change q.sum (γ ζ - z₀) = ∑' n : ℕ, q (n + 1) (fun _ => γ ζ - z₀)
      rw [FormalMultilinearSeries.sum, hs.tsum_eq_zero_add]
      simp [q, integrateSeries]
    have hgγ_deriv : HasDerivAt (g ∘ γ) (∑' n : ℕ, p n (fun _ => z - z₀)) (z 0) := by
      have h := htsum_deriv.congr_of_eventuallyEq hfun_eq
      simpa [γ] using h
    have hp_sum : (∑' n : ℕ, p n (fun _ => z - z₀)) = f z := by
      have hmem : z - z₀ ∈ Metric.eball (0 : E) R := by
        have hlt : (‖z - z₀‖₊ : ℝ≥0∞) < R := by
          have h1 : (‖z - z₀‖₊ : ℝ≥0∞) < (r_half : ℝ≥0∞) := by
            exact_mod_cast hz_norm
          have h2 : (r_half : ℝ≥0∞) ≤ (r₀ : ℝ≥0∞) := by
            exact_mod_cast (half_le_self (le_of_lt hr₀_pos_val))
          exact (lt_of_lt_of_le h1 h2).trans hr₀lt
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
        exact hlt
      simpa [add_sub_cancel] using (hp.hasSum hmem).tsum_eq
    rw [← hp_sum]
    exact hcomp_deriv.unique hgγ_deriv

private lemma det_update0_deriv {g : E → ℂ} {z : E} (hg : DifferentiableAt ℂ g z) :
    (fderiv ℂ (fun w : E => g w • e0 + projRest w) z).toLinearMap.det =
      fderiv ℂ g z e0 := by
  have h1 : HasFDerivAt (fun w : E => g w • e0 + projRest w)
      ((fderiv ℂ g z).smulRight e0 + projRest) z :=
    (hg.hasFDerivAt.smul_const e0).add projRest.hasFDerivAt
  rw [h1.fderiv]
  let b : Module.Basis (Fin 3) ℂ E := Pi.basisFun ℂ (Fin 3)
  rw [← LinearMap.det_toMatrix b]
  rw [Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (((fderiv ℂ g z).smulRight e0 + projRest).toLinearMap) i j =
        (if i = 0 then fderiv ℂ g z (b j) else if i = j then 1 else 0) := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [b, e0, projRest_apply]
  have hb0 : b 0 = e0 := by ext i; fin_cases i <;> simp [b, e0]
  simp only [hentry]
  rw [hb0]
  simp

private lemma exists_local_rectifier {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfne : ∀ z ∈ U, f z ≠ 0) {z₀ : E} (hz₀ : z₀ ∈ U) :
    ∃ ψ : OpenPartialHomeomorph E E,
      z₀ ∈ ψ.source ∧
      ψ.source ⊆ U ∧
      ContDiffOn ℂ ω ψ ψ.source ∧
      ContDiffOn ℂ ω ψ.symm ψ.target ∧
      (∀ z ∈ ψ.source, (fderiv ℂ ψ z).toLinearMap.det = f z) := by
  obtain ⟨r₁, g, hr₁pos, hg_an, hg_deriv⟩ := exists_local_antideriv_coord0 (hf z₀ hz₀)
  obtain ⟨r₂, hr₂pos, hr₂sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r := min r₁ r₂
  have hrpos : 0 < r := lt_min hr₁pos hr₂pos
  have hball_sub_U : Metric.ball z₀ r ⊆ U :=
    (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hr₂sub
  have hball_sub_r1 : Metric.ball z₀ r ⊆ Metric.ball z₀ r₁ :=
    Metric.ball_subset_ball (min_le_left r₁ r₂)
  let Φ : E → E := fun z => g z • e0 + projRest z
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball z₀ r) := fun z hz =>
    ((hg_an z (hball_sub_r1 hz)).smul analyticAt_const).add (projRest.analyticAt z)
  have hΦ_cd : ContDiffOn ℂ ω Φ (Metric.ball z₀ r) :=
    (hΦ_an.analyticOn).contDiffOn Metric.isOpen_ball.uniqueDiffOn
  have hΦ_det : ∀ z ∈ Metric.ball z₀ r, (fderiv ℂ Φ z).toLinearMap.det = f z := by
    intro z hz
    have hgz : DifferentiableAt ℂ g z := (hg_an z (hball_sub_r1 hz)).differentiableAt
    rw [det_update0_deriv hgz, hg_deriv z (hball_sub_r1 hz)]
  have hdet0 : (fderiv ℂ Φ z₀).toLinearMap.det ≠ 0 := by
    rw [hΦ_det z₀ (Metric.mem_ball_self hrpos)]
    exact hfne z₀ hz₀
  let L₀ : E ≃L[ℂ] E :=
    ((fderiv ℂ Φ z₀).toLinearMap.equivOfDetNeZero hdet0).toContinuousLinearEquiv
  have hL₀_coe : (L₀ : E →L[ℂ] E) = fderiv ℂ Φ z₀ := by
    ext v
    rfl
  have hΦ_cd0 : ContDiffAt ℂ ω Φ z₀ :=
    hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrpos))
  have hΦ_fd0 : HasFDerivAt Φ (L₀ : E →L[ℂ] E) z₀ := by
    rw [hL₀_coe]
    exact (hΦ_an z₀ (Metric.mem_ball_self hrpos)).differentiableAt.hasFDerivAt
  let ψ₀ : OpenPartialHomeomorph E E := hΦ_cd0.toOpenPartialHomeomorph Φ hΦ_fd0 (by simp)
  have hz₀_src : z₀ ∈ ψ₀.source := hΦ_cd0.mem_toOpenPartialHomeomorph_source hΦ_fd0 (by simp)
  have hsymm_cd0 : ContDiffAt ℂ ω ψ₀.symm (Φ z₀) := hΦ_cd0.to_localInverse hΦ_fd0 (by simp)
  have hsymm_ev : ∀ᶠ w in 𝓝 (Φ z₀), ContDiffAt ℂ ω ψ₀.symm w :=
    hsymm_cd0.eventually (by decide)
  obtain ⟨V, hVsub, hVopen, hVz₀⟩ := mem_nhds_iff.mp hsymm_ev
  let W : Set E := ψ₀.source ∩ Metric.ball z₀ r ∩ ψ₀ ⁻¹' V
  have hWopen : IsOpen W := by
    have h1 : IsOpen (ψ₀.source ∩ ψ₀ ⁻¹' V) := ψ₀.continuousOn.isOpen_inter_preimage ψ₀.open_source hVopen
    have hW_eq : W = (ψ₀.source ∩ ψ₀ ⁻¹' V) ∩ Metric.ball z₀ r := by ext z; simp [W]; tauto
    rw [hW_eq]
    exact h1.inter Metric.isOpen_ball
  have hz₀W : z₀ ∈ W := ⟨⟨hz₀_src, Metric.mem_ball_self hrpos⟩, hVz₀⟩
  let ψ : OpenPartialHomeomorph E E := ψ₀.restrOpen W hWopen
  refine ⟨ψ, ⟨hz₀_src, hz₀W⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hball_sub_U hz.2.1.2
  · have hsub : ψ.source ⊆ Metric.ball z₀ r := fun z hz => hz.2.1.2
    exact hΦ_cd.mono hsub
  · intro w hw
    have hw_mem : ψ.symm w ∈ ψ.source := ψ.map_target hw
    have hwV : w ∈ V := by
      have h1 : ψ₀ (ψ₀.symm w) = w := ψ.right_inv hw
      have h2 : ψ₀ (ψ₀.symm w) ∈ V := hw_mem.2.2
      rwa [h1] at h2
    have hcd : ContDiffAt ℂ ω ψ₀.symm w := hVsub hwV
    exact hcd.contDiffWithinAt
  · intro z hz
    have hball : z ∈ Metric.ball z₀ r := hz.2.1.2
    exact hΦ_det z hball

private structure RectCarrier (α : Type) where
  val : α

end OMA.P_mo_373281_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1.H1 := by
  open scoped ContDiff Manifold Topology in
  open OMA.S_mo_373281 in
  open OMA.R_mo_373281_R1 (realManifold) in
  open OMA.P_mo_373281_R1_H3_R1_H1 in
  intro X ⟨coeff, hhol, hne, hcocycle⟩
  have hrect : ∀ x : X.carrier,
      ∃ ψ : OpenPartialHomeomorph (ComplexCoordinates 3) (ComplexCoordinates 3),
        chartAt (ComplexCoordinates 3) x x ∈ ψ.source ∧
        ψ.source ⊆ (chartAt (ComplexCoordinates 3) x).target ∧
        ContDiffOn ℂ ω ψ ψ.source ∧
        ContDiffOn ℂ ω ψ.symm ψ.target ∧
        (∀ z ∈ ψ.source, (fderiv ℂ ψ z).toLinearMap.det =
          coeff ⟨chartAt (ComplexCoordinates 3) x, chart_mem_atlas _ x⟩ z) := by
    intro x
    let e : ComplexChart X := ⟨chartAt (ComplexCoordinates 3) x, chart_mem_atlas _ x⟩
    exact exists_local_rectifier e.val.open_target (hhol e) (hne e)
      (e.val.map_source (mem_chart_source _ x))
  let ψ : X.carrier → OpenPartialHomeomorph (ComplexCoordinates 3) (ComplexCoordinates 3) :=
    fun x => (hrect x).choose
  have hψ_mem : ∀ x, chartAt (ComplexCoordinates 3) x x ∈ (ψ x).source :=
    fun x => (hrect x).choose_spec.1
  have hψ_sub : ∀ x, (ψ x).source ⊆ (chartAt (ComplexCoordinates 3) x).target :=
    fun x => (hrect x).choose_spec.2.1
  have hψ_cd : ∀ x, ContDiffOn ℂ ω (ψ x) (ψ x).source :=
    fun x => (hrect x).choose_spec.2.2.1
  have hψ_cd_symm : ∀ x, ContDiffOn ℂ ω (ψ x).symm (ψ x).target :=
    fun x => (hrect x).choose_spec.2.2.2.1
  have hψ_det : ∀ x z, z ∈ (ψ x).source →
      (fderiv ℂ (ψ x) z).toLinearMap.det =
        coeff ⟨chartAt (ComplexCoordinates 3) x, chart_mem_atlas _ x⟩ z :=
    fun x => (hrect x).choose_spec.2.2.2.2
  let eqv : RectCarrier X.carrier ≃ X.carrier :=
    { toFun := RectCarrier.val
      invFun := RectCarrier.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let t' : TopologicalSpace (RectCarrier X.carrier) :=
    TopologicalSpace.induced eqv X.topology
  let : TopologicalSpace (RectCarrier X.carrier) := t'
  let φ : RectCarrier X.carrier ≃ₜ X.carrier := eqv.toHomeomorphOfIsInducing ⟨rfl⟩
  let chartNew : X.carrier → OpenPartialHomeomorph (RectCarrier X.carrier) (ComplexCoordinates 3) :=
    fun x => φ.toOpenPartialHomeomorph.trans ((chartAt (ComplexCoordinates 3) x).trans (ψ x))
  let ch' : ChartedSpace (ComplexCoordinates 3) (RectCarrier X.carrier) :=
    { atlas := Set.range chartNew
      chartAt := fun x => chartNew (φ x)
      mem_chart_source := fun x => by
        simp only [chartNew, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
          Homeomorph.toOpenPartialHomeomorph_apply, Set.mem_inter_iff, Set.mem_univ, true_and,
          Set.mem_preimage]
        exact ⟨mem_chart_source _ (φ x), hψ_mem (φ x)⟩
      chart_mem_atlas := fun x => ⟨φ x, rfl⟩ }
  let : ChartedSpace (ComplexCoordinates 3) (RectCarrier X.carrier) := ch'
  have htrans_cd : ∀ x y : X.carrier,
      ContDiffOn ℂ ω ((chartNew x).symm.trans (chartNew y))
        ((chartNew x).symm.trans (chartNew y)).source := by
    intro x y
    have hc := X.analytic.compatible
      (chart_mem_atlas (ComplexCoordinates 3) x)
      (chart_mem_atlas (ComplexCoordinates 3) y)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
    dsimp only at hc
    have hT_cd : ContDiffOn ℂ ω
        ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y))
        ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
    have hfun : ((chartNew x).symm.trans (chartNew y) :
          ComplexCoordinates 3 → ComplexCoordinates 3) =
        (ψ y) ∘ ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)) ∘
          (ψ x).symm := by
      funext w
      simp [chartNew]
    rw [hfun]
    refine (hψ_cd y).comp (hT_cd.comp ((hψ_cd_symm x).mono ?_) ?_) ?_
    · intro w hw
      simp [chartNew] at hw
      exact hw.1.1
    · intro w hw
      simp [chartNew] at hw
      exact ⟨hψ_sub x ((ψ x).map_target hw.1.1), hw.2.1⟩
    · intro w hw
      simp [chartNew] at hw
      exact hw.2.2
  have hGrp' : HasGroupoid (RectCarrier X.carrier)
      (contDiffGroupoid ω 𝓘(ℂ, ComplexCoordinates 3)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
    obtain ⟨x, rfl⟩ := he₁
    obtain ⟨y, rfl⟩ := he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    dsimp only
    refine ⟨?_, ?_⟩
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using
        htrans_cd x y
    · have hfun : (((chartNew x).symm.trans (chartNew y)).symm :
            ComplexCoordinates 3 → ComplexCoordinates 3) =
          ((chartNew y).symm.trans (chartNew x)) := by
        funext w; simp
      have htgt : ((chartNew x).symm.trans (chartNew y)).target =
          ((chartNew y).symm.trans (chartNew x)).source := by
        ext w; simp
      rw [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
        Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id, hfun, htgt]
      exact htrans_cd y x
  have hAna' : IsManifold 𝓘(ℂ, ComplexCoordinates 3) ω (RectCarrier X.carrier) := ⟨⟩
  have hComp' : CompactSpace (RectCarrier X.carrier) := φ.symm.compactSpace
  have hT2' : T2Space (RectCarrier X.carrier) := φ.isEmbedding.t2Space
  have hSC' : SecondCountableTopology (RectCarrier X.carrier) :=
    φ.isEmbedding.secondCountableTopology
  let X' : ClosedComplexManifold.{0} 3 :=
    { carrier := RectCarrier X.carrier
      topology := t'
      charted := ch'
      analytic := hAna'
      compact := hComp'
      hausdorff := hT2'
      secondCountable := hSC' }
  refine ⟨X', ?_, ?_⟩
  · intro e₁ e₂ w hw hw'
    obtain ⟨x, hx⟩ := e₁.2
    obtain ⟨y, hy⟩ := e₂.2
    have he1 : e₁.val = chartNew x := hx.symm
    have he2 : e₂.val = chartNew y := hy.symm
    dsimp only
    let T : ComplexCoordinates 3 → ComplexCoordinates 3 := fun u =>
      (chartAt (ComplexCoordinates 3) y) ((chartAt (ComplexCoordinates 3) x).symm u)
    have hfun : (fun u => e₂.val (e₁.val.symm u)) = (ψ y) ∘ T ∘ (ψ x).symm := by
      funext u
      simp [he1, he2, chartNew, T]
    rw [hfun]
    have hw_tgt : w ∈ (ψ x).target := by
      rw [he1] at hw
      simp [chartNew] at hw
      exact hw.1
    let z := (ψ x).symm w
    have hz_src : z ∈ (ψ x).source := (ψ x).map_target hw_tgt
    have hz_ex : z ∈ (chartAt (ComplexCoordinates 3) x).target := hψ_sub x hz_src
    have hz_ey : (chartAt (ComplexCoordinates 3) x).symm z ∈
        (chartAt (ComplexCoordinates 3) y).source := by
      rw [he1, he2] at hw'
      simp [chartNew] at hw'
      exact hw'.1
    have hTz_src : T z ∈ (ψ y).source := by
      rw [he1, he2] at hw'
      simp [chartNew] at hw'
      exact hw'.2
    have hψx_symm_diff : DifferentiableAt ℂ (ψ x).symm w :=
      ((hψ_cd_symm x).contDiffAt ((ψ x).open_target.mem_nhds hw_tgt)).differentiableAt (by simp)
    have hψx_diff : DifferentiableAt ℂ (ψ x) z :=
      ((hψ_cd x).contDiffAt ((ψ x).open_source.mem_nhds hz_src)).differentiableAt (by simp)
    have hT_diff : DifferentiableAt ℂ T z := by
      have hc := X.analytic.compatible
        (chart_mem_atlas (ComplexCoordinates 3) x)
        (chart_mem_atlas (ComplexCoordinates 3) y)
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
      dsimp only at hc
      have hcd : ContDiffOn ℂ ω
          ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y))
          ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
        simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
      have hmem : z ∈ ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).source :=
        ⟨hz_ex, hz_ey⟩
      exact (hcd.contDiffAt
        (((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) y)).open_source.mem_nhds
          hmem)).differentiableAt (by simp)
    have hψy_diff : DifferentiableAt ℂ (ψ y) (T z) :=
      ((hψ_cd y).contDiffAt ((ψ y).open_source.mem_nhds hTz_src)).differentiableAt (by simp)
    have hcomp1 : HasFDerivAt (T ∘ (ψ x).symm) ((fderiv ℂ T z).comp (fderiv ℂ (ψ x).symm w)) w :=
      hT_diff.hasFDerivAt.comp w hψx_symm_diff.hasFDerivAt
    have hcomp2 : HasFDerivAt ((ψ y) ∘ T ∘ (ψ x).symm)
        ((fderiv ℂ (ψ y) (T z)).comp ((fderiv ℂ T z).comp (fderiv ℂ (ψ x).symm w))) w :=
      hψy_diff.hasFDerivAt.comp w hcomp1
    rw [hcomp2.fderiv]
    have hdet_mul :
        (((fderiv ℂ (ψ y) (T z)).comp ((fderiv ℂ T z).comp (fderiv ℂ (ψ x).symm w))).toLinearMap).det =
          (fderiv ℂ (ψ y) (T z)).toLinearMap.det *
            (fderiv ℂ T z).toLinearMap.det *
            (fderiv ℂ (ψ x).symm w).toLinearMap.det := by
      change LinearMap.det
        ((fderiv ℂ (ψ y) (T z)).toLinearMap.comp
          ((fderiv ℂ T z).toLinearMap.comp (fderiv ℂ (ψ x).symm w).toLinearMap)) = _
      rw [LinearMap.det_comp, LinearMap.det_comp, mul_assoc]
    rw [hdet_mul]
    have hinv_id : ((ψ x) ∘ (ψ x).symm) =ᶠ[𝓝 w] id := by
      filter_upwards [(ψ x).open_target.mem_nhds hw_tgt] with u hu
      exact (ψ x).right_inv hu
    have hinv_deriv : (fderiv ℂ (ψ x) z).comp (fderiv ℂ (ψ x).symm w) = ContinuousLinearMap.id ℂ _ := by
      have h1 : HasFDerivAt ((ψ x) ∘ (ψ x).symm)
          ((fderiv ℂ (ψ x) z).comp (fderiv ℂ (ψ x).symm w)) w :=
        hψx_diff.hasFDerivAt.comp w hψx_symm_diff.hasFDerivAt
      have h2 : HasFDerivAt ((ψ x) ∘ (ψ x).symm) (ContinuousLinearMap.id ℂ _) w :=
        (hasFDerivAt_id w).congr_of_eventuallyEq hinv_id
      exact h1.unique h2
    have hinv_det : (fderiv ℂ (ψ x) z).toLinearMap.det * (fderiv ℂ (ψ x).symm w).toLinearMap.det = 1 := by
      have := congrArg (fun L : ComplexCoordinates 3 →L[ℂ] ComplexCoordinates 3 => L.toLinearMap.det) hinv_deriv
      simpa [LinearMap.det_comp] using this
    rw [hψ_det y (T z) hTz_src]
    have hcoc := hcocycle ⟨chartAt (ComplexCoordinates 3) x, chart_mem_atlas _ x⟩
      ⟨chartAt (ComplexCoordinates 3) y, chart_mem_atlas _ y⟩ z hz_ex hz_ey
    dsimp only at hcoc
    rw [hcoc, ← hψ_det x z hz_src]
    exact hinv_det
  · have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ X.carrier := realManifold X
    have : IsManifold 𝓘(ℝ, ComplexCoordinates 3) ∞ X'.carrier := realManifold X'
    have hchart' : ∀ y : X'.carrier,
        chartAt (ComplexCoordinates 3) y = chartNew (φ y) := fun _ => rfl
    refine ⟨{
      toEquiv := φ.symm.toEquiv
      contMDiff_toFun := by
        rw [contMDiff_iff]
        refine ⟨φ.symm.continuous, fun x y => ?_⟩
        have hc := X.analytic.compatible
          (chart_mem_atlas (ComplexCoordinates 3) x)
          (chart_mem_atlas (ComplexCoordinates 3) (φ y))
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
        dsimp only at hc
        have hT_cd : ContDiffOn ℂ ω
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y)))
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))).source := by
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
        have hfun : (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y ∘
            φ.symm ∘ (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm) =
            (ψ (φ y)) ∘
              ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))) := by
          funext z
          simp [extChartAt, hchart', chartNew]
        have hset : ((extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm ⁻¹'
              (φ.symm ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y).source)) =
            ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))).source ∩
              ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))) ⁻¹'
                (ψ (φ y)).source := by
          ext z
          simp [extChartAt, hchart', chartNew, and_assoc]
        change ContDiffOn ℝ ∞
          (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y ∘
            φ.symm ∘ (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm)
          ((extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm ⁻¹'
              (φ.symm ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y).source))
        rw [hfun, hset]
        have hcdC : ContDiffOn ℂ ω
            ((ψ (φ y)) ∘
              ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))))
            (((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))).source ∩
              ((chartAt (ComplexCoordinates 3) x).symm.trans (chartAt (ComplexCoordinates 3) (φ y))) ⁻¹'
                (ψ (φ y)).source) :=
          (hψ_cd (φ y)).comp (hT_cd.mono Set.inter_subset_left) Set.inter_subset_right
        exact (hcdC.restrict_scalars ℝ).of_le le_top
      contMDiff_invFun := by
        rw [contMDiff_iff]
        refine ⟨φ.continuous, fun x y => ?_⟩
        have hc := X.analytic.compatible
          (chart_mem_atlas (ComplexCoordinates 3) (φ x))
          (chart_mem_atlas (ComplexCoordinates 3) y)
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
        dsimp only at hc
        have hT_cd : ContDiffOn ℂ ω
            ((chartAt (ComplexCoordinates 3) (φ x)).symm.trans (chartAt (ComplexCoordinates 3) y))
            ((chartAt (ComplexCoordinates 3) (φ x)).symm.trans (chartAt (ComplexCoordinates 3) y)).source := by
          simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id] using hc.1
        have hfun : (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y ∘
            φ ∘ (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm) =
            ((chartAt (ComplexCoordinates 3) (φ x)).symm.trans (chartAt (ComplexCoordinates 3) y)) ∘
              (ψ (φ x)).symm := by
          funext w
          simp [extChartAt, hchart', chartNew]
        have hset : ((extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm ⁻¹'
              (φ ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y).source)) =
            (chartNew (φ x)).target ∩
              (chartNew (φ x)).symm ⁻¹' (φ ⁻¹' (chartAt (ComplexCoordinates 3) y).source) := by
          ext w
          simp [extChartAt, hchart', chartNew]
        change ContDiffOn ℝ ∞
          (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y ∘
            φ ∘ (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm)
          ((extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).target ∩
            (extChartAt 𝓘(ℝ, ComplexCoordinates 3) x).symm ⁻¹'
              (φ ⁻¹' (extChartAt 𝓘(ℝ, ComplexCoordinates 3) y).source))
        rw [hfun, hset]
        have hcdC : ContDiffOn ℂ ω
            (((chartAt (ComplexCoordinates 3) (φ x)).symm.trans (chartAt (ComplexCoordinates 3) y)) ∘
              (ψ (φ x)).symm)
            ((chartNew (φ x)).target ∩
              (chartNew (φ x)).symm ⁻¹' (φ ⁻¹' (chartAt (ComplexCoordinates 3) y).source)) :=
          hT_cd.comp ((hψ_cd_symm (φ x)).mono (fun w hw => by
              simp [chartNew] at hw
              exact hw.1.1))
            (fun w hw => by
              simp [chartNew] at hw
              exact ⟨hψ_sub (φ x) ((ψ (φ x)).map_target hw.1.1), hw.2⟩)
        exact (hcdC.restrict_scalars ℝ).of_le le_top }⟩
