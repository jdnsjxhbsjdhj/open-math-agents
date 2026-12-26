import OMAReductions.R_mo_283568_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

private abbrev Mat3 := E3 →L[ℝ] E3

private noncomputable def toE2 (u v : ℝ) : E2 :=
  u • basisVec2 0 + v • basisVec2 1

private lemma toE2_apply_zero (u v : ℝ) : toE2 u v 0 = u := by
  simp [toE2, basisVec2]

private lemma toE2_apply_one (u v : ℝ) : toE2 u v 1 = v := by
  simp [toE2, basisVec2]

private lemma toE2_eta (y : E2) : toE2 (y 0) (y 1) = y := by
  ext i
  fin_cases i
  · exact toE2_apply_zero (y 0) (y 1)
  · exact toE2_apply_one (y 0) (y 1)

private lemma continuous_toE2 : Continuous (fun p : ℝ × ℝ => toE2 p.1 p.2) := by
  unfold toE2
  fun_prop

private lemma hasDerivAt_toE2_fst (u v : ℝ) :
    HasDerivAt (fun s => toE2 s v) (basisVec2 0) u := by
  have h1 : HasDerivAt (fun s : ℝ => s • basisVec2 0) ((1 : ℝ) • basisVec2 0) u :=
    (hasDerivAt_id u).smul_const (basisVec2 0)
  simpa [toE2] using h1.add_const (v • basisVec2 1)

private lemma hasDerivAt_toE2_snd (u v : ℝ) :
    HasDerivAt (fun t => toE2 u t) (basisVec2 1) v := by
  have h1 : HasDerivAt (fun t : ℝ => t • basisVec2 1) ((1 : ℝ) • basisVec2 1) v :=
    (hasDerivAt_id v).smul_const (basisVec2 1)
  simpa [toE2] using h1.const_add (u • basisVec2 0)

private lemma abs_coord_le_norm_E2 (h : E2) (i : Fin 2) : |h i| ≤ ‖h‖ := by
  have h1 := PiLp.norm_apply_le h i
  simpa [Real.norm_eq_abs] using h1

private lemma norm_toE2_le (u v : ℝ) : ‖toE2 u v‖ ≤ |u| + |v| := by
  unfold toE2
  calc ‖u • basisVec2 0 + v • basisVec2 1‖
      ≤ ‖u • basisVec2 0‖ + ‖v • basisVec2 1‖ := norm_add_le _ _
    _ = |u| * ‖basisVec2 0‖ + |v| * ‖basisVec2 1‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ = |u| + |v| := by simp [basisVec2]

private lemma hasFDerivAt_of_continuous_partials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f D0 D1 : E2 → F} (y : E2)
    (hD0_cont : ContinuousAt D0 y)
    (h0 : ∀ u v : ℝ, HasDerivAt (fun s => f (toE2 s v)) (D0 (toE2 u v)) u)
    (h1 : HasDerivAt (fun t => f (toE2 (y 0) t)) (D1 y) (y 1)) :
    HasFDerivAt f
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (D0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (D1 y))) y := by
  let L : E2 →L[ℝ] F :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (D0 y) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (D1 y)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hD0_ball : ∀ᶠ z in 𝓝 y, ‖D0 z - D0 y‖ ≤ c / 2 := by
    have hlt := Metric.tendsto_nhds.mp hD0_cont.tendsto (c / 2) (by linarith)
    filter_upwards [hlt] with z hz
    rw [dist_eq_norm] at hz
    exact hz.le
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hD0_ball
  have h1_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp h1)
  rw [Asymptotics.isLittleO_iff] at h1_o
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (h1_o (by linarith : 0 < c / 2))
  refine Metric.eventually_nhds_iff.mpr ⟨min (δ₁ / 2) δ₂, lt_min (by linarith) hδ₂, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < δ₁ / 2 := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
  have hL : L h = h 0 • D0 y + h 1 • D1 y := rfl
  have hyh : y + h = toE2 (y 0 + h 0) (y 1 + h 1) := by
    ext i
    fin_cases i
    · simp [toE2_apply_zero]
    · simp [toE2_apply_one]
  have hy_f : f y = f (toE2 (y 0) (y 1)) := by rw [toE2_eta]
  have hsplit : f (y + h) - f y - L h =
      ((f (toE2 (y 0 + h 0) (y 1 + h 1)) - (y 0 + h 0) • D0 y) -
       (f (toE2 (y 0) (y 1 + h 1)) - (y 0) • D0 y)) +
      (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y) := by
    rw [hyh, hy_f, hL, add_smul]
    abel
  let g : ℝ → F := fun s => f (toE2 s (y 1 + h 1)) - s • D0 y
  have hg_diff : ∀ s ∈ Set.uIcc (y 0) (y 0 + h 0),
      HasDerivAt g (D0 (toE2 s (y 1 + h 1)) - D0 y) s := by
    intro s _
    have hs1 := h0 s (y 1 + h 1)
    have hs2 : HasDerivAt (fun r : ℝ => r • D0 y) (D0 y) s := by
      simpa using (hasDerivAt_id s).smul_const (D0 y)
    exact hs1.fun_sub hs2
  have hg_bound : ∀ s ∈ Set.uIcc (y 0) (y 0 + h 0),
      ‖D0 (toE2 s (y 1 + h 1)) - D0 y‖ ≤ c / 2 := by
    intro s hs
    apply hball₁
    rw [dist_eq_norm]
    have hdiff : toE2 s (y 1 + h 1) - y = toE2 (s - y 0) (h 1) := by
      ext i
      fin_cases i
      · simp [toE2_apply_zero]
      · simp [toE2_apply_one]
    rw [hdiff]
    have hs_dist : |s - y 0| ≤ |h 0| := by
      rcases le_total (y 0) (y 0 + h 0) with hle | hle
      · rw [Set.uIcc_of_le hle] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
        linarith [hs.2]
      · rw [Set.uIcc_of_ge hle] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
        linarith [hs.1]
    calc ‖toE2 (s - y 0) (h 1)‖ ≤ |s - y 0| + |h 1| := norm_toE2_le _ _
      _ ≤ |h 0| + |h 1| := by linarith
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (abs_coord_le_norm_E2 h 0) (abs_coord_le_norm_E2 h 1)
      _ < δ₁ := by linarith
  have hpart1 : ‖g (y 0 + h 0) - g (y 0)‖ ≤ (c / 2) * |h 0| := by
    have hconv : Convex ℝ (Set.uIcc (y 0) (y 0 + h 0)) := convex_uIcc _ _
    have h1' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s => D0 (toE2 s (y 1 + h 1)) - D0 y)
      (fun s hs => (hg_diff s hs).hasDerivWithinAt) hg_bound hconv
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using h1'
  have hpart2 : ‖f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y‖ ≤
      (c / 2) * |h 1| := by
    have hdist : dist (h 1) 0 < δ₂ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_coord_le_norm_E2 h 1).trans_lt hh2
    have := hball₂ hdist
    simpa [Real.norm_eq_abs] using this
  rw [hsplit]
  calc ‖(g (y 0 + h 0) - g (y 0)) +
          (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y)‖
      ≤ ‖g (y 0 + h 0) - g (y 0)‖ +
          ‖f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y‖ := norm_add_le _ _
    _ ≤ (c / 2) * |h 0| + (c / 2) * |h 1| := add_le_add hpart1 hpart2
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr
        · exact abs_coord_le_norm_E2 h 0
        · exact abs_coord_le_norm_E2 h 1
    _ = c * ‖h‖ := by ring

private noncomputable def mat3FrobSq (A : Mat3) : ℝ :=
  ∑ j : Fin 3, ‖A (basisVec3 j)‖ ^ 2

private lemma mat3FrobSq_nonneg (A : Mat3) : 0 ≤ mat3FrobSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mat3FrobSq_eq_zero_iff (A : Mat3) : mat3FrobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hcol : ∀ j : Fin 3, A (basisVec3 j) = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        sq_nonneg ‖A (basisVec3 k)‖)).mp h j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    ext v
    have hv : v = v 0 • basisVec3 0 + v 1 • basisVec3 1 + v 2 • basisVec3 2 := by
      ext k
      fin_cases k <;> simp [basisVec3]
    rw [hv]
    simp [map_add, map_smul, hcol]
  · rintro rfl
    simp [mat3FrobSq]

private lemma mat3_inner_mul_le (A M : Mat3) :
    ∑ j : Fin 3, inner ℝ (A (basisVec3 j)) ((A * M) (basisVec3 j)) ≤
      3 * ‖M‖ * mat3FrobSq A := by
  have h1 : ∀ j : Fin 3, (A * M) (basisVec3 j) =
      ∑ k : Fin 3, (M (basisVec3 j) k) • A (basisVec3 k) := by
    intro j
    have hMj : M (basisVec3 j) = ∑ k : Fin 3, (M (basisVec3 j) k) • basisVec3 k := by
      ext r
      fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    change A (M (basisVec3 j)) = _
    conv_lhs => rw [hMj]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul A _ _
  have hsum : ∑ j : Fin 3, inner ℝ (A (basisVec3 j)) ((A * M) (basisVec3 j)) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        (M (basisVec3 j) k) * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j, inner_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
  rw [hsum]
  have hle : ∑ j : Fin 3, ∑ k : Fin 3,
      (M (basisVec3 j) k) * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) ≤
      ∑ j : Fin 3, ∑ k : Fin 3,
        ‖M‖ * (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have hMkj : |M (basisVec3 j) k| ≤ ‖M‖ := by
      have h_a : |M (basisVec3 j) k| ≤ ‖M (basisVec3 j)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (basisVec3 j)) k
      have h_b : ‖M (basisVec3 j)‖ ≤ ‖M‖ * ‖basisVec3 j‖ := M.le_opNorm _
      have h_c : ‖basisVec3 j‖ = 1 := by simp [basisVec3]
      rw [h_c, mul_one] at h_b
      linarith
    have hcs : |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| ≤
        ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ := abs_real_inner_le_norm _ _
    have hterm : M (basisVec3 j) k * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) ≤
        |M (basisVec3 j) k| * |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| := by
      calc _ ≤ |M (basisVec3 j) k * inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| := le_abs_self _
        _ = _ := abs_mul _ _
    have hprod : |M (basisVec3 j) k| * |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| ≤
        ‖M‖ * (‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖) := by
      gcongr
    have ham : ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ ≤
        (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖A (basisVec3 j)‖ - ‖A (basisVec3 k)‖)]
    have hMnn : 0 ≤ ‖M‖ := norm_nonneg M
    nlinarith
  refine hle.trans (le_of_eq ?_)
  unfold mat3FrobSq
  simp [Fin.sum_univ_three]
  ring

private lemma mat3_linear_ode_unique_right {W M : ℝ → Mat3} (hM : Continuous M)
    (hW : ∀ t : ℝ, HasDerivAt W (W t * M t) t) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (h0 : W t₀ = 0) :
    W t₁ = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hM.continuousOn
  let K' : ℝ := max K 0
  have hK' : ∀ t ∈ Set.Icc t₀ t₁, ‖M t‖ ≤ K' := fun t ht => (hK t ht).trans (le_max_left K 0)
  let φ : ℝ → ℝ := fun t => Real.exp (-6 * K' * t) * mat3FrobSq (W t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (Real.exp (-6 * K' * t) *
        (-6 * K' * mat3FrobSq (W t) +
          2 * ∑ j : Fin 3, inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j)))) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (-6 * K' * s))
        (Real.exp (-6 * K' * t) * (-6 * K')) t := by
      have hlin : HasDerivAt (fun s : ℝ => -6 * K' * s) (-6 * K') t := by
        simpa using (hasDerivAt_id t).const_mul (-6 * K')
      exact hlin.exp
    have hfrob : HasDerivAt (fun s => mat3FrobSq (W s))
        (2 * ∑ j : Fin 3, inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j))) t := by
      unfold mat3FrobSq
      have hterm : ∀ j : Fin 3, HasDerivAt (fun s => ‖W s (basisVec3 j)‖ ^ 2)
          (2 * inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j))) t := by
        intro j
        have hj : HasDerivAt (fun s => W s (basisVec3 j)) ((W t * M t) (basisVec3 j)) t :=
          (ContinuousLinearMap.apply ℝ E3 (basisVec3 j)).hasFDerivAt.comp_hasDerivAt t (hW t)
        have hinner := hj.inner ℝ hj
        have hfun : (fun s => ‖W s (basisVec3 j)‖ ^ 2) =
            fun s => inner ℝ (W s (basisVec3 j)) (W s (basisVec3 j)) := by
          funext s; rw [real_inner_self_eq_norm_sq]
        rw [hfun]
        refine hinner.congr_deriv ?_
        rw [real_inner_comm ((W t * M t) (basisVec3 j)) (W t (basisVec3 j))]
        ring
      have hsum : HasDerivAt (fun s => ∑ j : Fin 3, ‖W s (basisVec3 j)‖ ^ 2)
          (∑ j : Fin 3, 2 * inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j))) t :=
        HasDerivAt.fun_sum fun j _ => hterm j
      exact hsum.congr_deriv (Finset.mul_sum _ _ _).symm
    refine (hexp.fun_mul hfrob).congr_deriv ?_
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hφ_deriv t).deriv]
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    have hMle : ‖M t‖ ≤ K' := hK' t htIcc
    have hin := mat3_inner_mul_le (W t) (M t)
    have hnn := mat3FrobSq_nonneg (W t)
    have hexp_pos : 0 ≤ Real.exp (-6 * K' * t) := (Real.exp_pos _).le
    refine mul_nonpos_of_nonneg_of_nonpos hexp_pos ?_
    nlinarith
  have hφ_le : φ t₁ ≤ φ t₀ := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hφ0 : φ t₀ = 0 := by simp [φ, h0, mat3FrobSq]
  have hφ1_nn : 0 ≤ φ t₁ := mul_nonneg (Real.exp_pos _).le (mat3FrobSq_nonneg (W t₁))
  have hφ1_eq : φ t₁ = 0 := le_antisymm (hφ_le.trans_eq hφ0) hφ1_nn
  have hfrob0 : mat3FrobSq (W t₁) = 0 := by
    rcases mul_eq_zero.mp hφ1_eq with hexp | h
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact h
  exact (mat3FrobSq_eq_zero_iff (W t₁)).mp hfrob0

private lemma mat3_linear_ode_unique {W M : ℝ → Mat3} (hM : Continuous M)
    (hW : ∀ t : ℝ, HasDerivAt W (W t * M t) t) (t₀ : ℝ) (h0 : W t₀ = 0) :
    ∀ t : ℝ, W t = 0 := by
  intro t
  rcases le_total t₀ t with hle | hle
  · exact mat3_linear_ode_unique_right hM hW hle h0
  · let W' : ℝ → Mat3 := fun s => W (-s)
    let M' : ℝ → Mat3 := fun s => -(M (-s))
    have hM' : Continuous M' := (hM.comp continuous_neg).neg
    have hW' : ∀ s : ℝ, HasDerivAt W' (W' s * M' s) s := by
      intro s
      have hcomp : HasDerivAt W' ((-1 : ℝ) • (W (-s) * M (-s))) s :=
        (hW (-s)).scomp s (hasDerivAt_neg s)
      refine hcomp.congr_deriv ?_
      ext v
      simp [W', M']
    have h0' : W' (-t₀) = 0 := by simp [W', h0]
    have hres := mat3_linear_ode_unique_right hM' hW' (neg_le_neg hle) h0'
    simpa [W'] using hres

private lemma norm_integral_abs_sub_pow_le {f : ℝ → Mat3} {v₀ v C : ℝ} {n : ℕ}
    (_hC : 0 ≤ C) (hf : ∀ t ∈ Set.uIcc v₀ v, ‖f t‖ ≤ C * |t - v₀| ^ n / (n.factorial : ℝ)) :
    ‖∫ t in v₀..v, f t‖ ≤ C * |v - v₀| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases le_total v₀ v with hle | hle
  · have hbound : ∀ t ∈ Set.Ioc v₀ v, ‖f t‖ ≤ C * (t - v₀) ^ n / (n.factorial : ℝ) := by
      intro t ht
      have ht' : t ∈ Set.uIcc v₀ v := by rw [Set.uIcc_of_le hle]; exact ⟨ht.1.le, ht.2⟩
      have := hf t ht'
      rwa [abs_of_nonneg (by linarith [ht.1])] at this
    have hint : IntervalIntegrable (fun t => C * (t - v₀) ^ n / (n.factorial : ℝ)) volume v₀ v :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow n)).div_const _).intervalIntegrable v₀ v
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall hbound) hint
    have hval : ∫ t in v₀..v, C * (t - v₀) ^ n / (n.factorial : ℝ) =
        C * (v - v₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hderiv : ∀ t ∈ Set.uIcc v₀ v,
          HasDerivAt (fun s => C * (s - v₀) ^ (n + 1) / ((n + 1).factorial : ℝ))
            (C * (t - v₀) ^ n / (n.factorial : ℝ)) t := by
        intro t _
        have hd0 : HasDerivAt (fun s : ℝ => s - v₀) 1 t := (hasDerivAt_id t).sub_const v₀
        have hd1 : HasDerivAt (fun s : ℝ => (s - v₀) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (t - v₀) ^ n * 1) t := hd0.fun_pow (n + 1)
        have hd2 := (hd1.const_mul C).div_const ((n + 1).factorial : ℝ)
        refine hd2.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    rw [hval] at h1
    rwa [abs_of_nonneg (by linarith)]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hbound : ∀ t ∈ Set.Ioc v v₀, ‖f t‖ ≤ C * (v₀ - t) ^ n / (n.factorial : ℝ) := by
      intro t ht
      have ht' : t ∈ Set.uIcc v₀ v := by rw [Set.uIcc_of_ge hle]; exact ⟨ht.1.le, ht.2⟩
      have := hf t ht'
      rwa [abs_of_nonpos (by linarith [ht.2]), neg_sub] at this
    have hint : IntervalIntegrable (fun t => C * (v₀ - t) ^ n / (n.factorial : ℝ)) volume v v₀ :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).div_const _).intervalIntegrable v v₀
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall hbound) hint
    have hval : ∫ t in v..v₀, C * (v₀ - t) ^ n / (n.factorial : ℝ) =
        C * (v₀ - v) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hderiv : ∀ t ∈ Set.uIcc v v₀,
          HasDerivAt (fun s => -(C * (v₀ - s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
            (C * (v₀ - t) ^ n / (n.factorial : ℝ)) t := by
        intro t _
        have hd0 : HasDerivAt (fun s : ℝ => v₀ - s) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t v₀).fun_sub (hasDerivAt_id t)
        have hd1 : HasDerivAt (fun s : ℝ => (v₀ - s) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (v₀ - t) ^ n * (-1 : ℝ)) t := hd0.fun_pow (n + 1)
        have hd2 := ((hd1.const_mul C).div_const ((n + 1).factorial : ℝ)).fun_neg
        refine hd2.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    rw [hval] at h1
    rwa [abs_of_nonpos (by linarith), neg_sub]

private noncomputable def pbSeq (A : ℝ → Mat3) (M : ℝ → ℝ → Mat3) (v₀ : ℝ) :
    ℕ → ℝ → ℝ → Mat3
  | 0 => fun u _ => A u
  | n + 1 => fun u v => ∫ t in v₀..v, pbSeq A M v₀ n u t * M u t

private noncomputable def pbSeqU (A A' : ℝ → Mat3) (M Mu : ℝ → ℝ → Mat3) (v₀ : ℝ) :
    ℕ → ℝ → ℝ → Mat3
  | 0 => fun u _ => A' u
  | n + 1 => fun u v =>
      ∫ t in v₀..v, (pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t)

private lemma pbSeq_continuous {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} (v₀ : ℝ)
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) :
    ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => pbSeq A M v₀ n p.1 p.2)
  | 0 => hA.comp continuous_fst
  | n + 1 => by
      have ih := pbSeq_continuous v₀ hA hM n
      have hprod : Continuous (fun p : ℝ × ℝ => pbSeq A M v₀ n p.1 p.2 * M p.1 p.2) := ih.mul hM
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := v₀) (f := fun (p : ℝ × ℝ) t => pbSeq A M v₀ n p.1 t * M p.1 t)
        (by
          have : Function.uncurry (fun (p : ℝ × ℝ) t => pbSeq A M v₀ n p.1 t * M p.1 t) =
              (fun q : ℝ × ℝ => pbSeq A M v₀ n q.1 q.2 * M q.1 q.2) ∘
                (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2)) := rfl
          rw [this]
          exact hprod.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_snd

private lemma pbSeqU_continuous {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} (v₀ : ℝ)
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) :
    ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => pbSeqU A A' M Mu v₀ n p.1 p.2)
  | 0 => hA'.comp continuous_fst
  | n + 1 => by
      have ih := pbSeqU_continuous v₀ hA hA' hM hMu n
      have ihY := pbSeq_continuous v₀ hA hM n
      have hcomb : Continuous (fun q : ℝ × ℝ =>
          pbSeqU A A' M Mu v₀ n q.1 q.2 * M q.1 q.2 +
          pbSeq A M v₀ n q.1 q.2 * Mu q.1 q.2) :=
        (ih.mul hM).add (ihY.mul hMu)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := v₀)
        (f := fun (p : ℝ × ℝ) t =>
          pbSeqU A A' M Mu v₀ n p.1 t * M p.1 t + pbSeq A M v₀ n p.1 t * Mu p.1 t)
        (by
          have : Function.uncurry (fun (p : ℝ × ℝ) t =>
              pbSeqU A A' M Mu v₀ n p.1 t * M p.1 t + pbSeq A M v₀ n p.1 t * Mu p.1 t) =
              (fun q : ℝ × ℝ =>
                pbSeqU A A' M Mu v₀ n q.1 q.2 * M q.1 q.2 +
                pbSeq A M v₀ n q.1 q.2 * Mu q.1 q.2) ∘
                (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2)) := rfl
          rw [this]
          exact hcomb.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_snd

private lemma pbSeq_norm_le {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ C B : ℝ}
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA_bd : ∀ u ∈ Set.Icc u₁ u₂, ‖A u‖ ≤ C)
    (hM_bd : ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂, ‖M u v‖ ≤ B) :
    ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
      ‖pbSeq A M v₀ n u v‖ ≤ C * (B * |v - v₀|) ^ n / (n.factorial : ℝ)
  | 0, u, hu, _, _ => by
      simp [pbSeq]
      exact hA_bd u hu
  | n + 1, u, hu, v, hv => by
      have ih := pbSeq_norm_le hv₀ hC hB hA_bd hM_bd n
      have hcb : 0 ≤ C * B ^ (n + 1) := by positivity
      have hbound : ∀ t ∈ Set.uIcc v₀ v,
          ‖pbSeq A M v₀ n u t * M u t‖ ≤
            (C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
        intro t ht
        have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIcc_subset_Icc hv₀ hv ht
        have hY := ih u hu t ht_Icc
        have hM := hM_bd u hu t ht_Icc
        have hmul := norm_mul_le (pbSeq A M v₀ n u t) (M u t)
        have hpow : (B * |t - v₀|) ^ n = B ^ n * |t - v₀| ^ n := mul_pow B |t - v₀| n
        calc ‖pbSeq A M v₀ n u t * M u t‖
            ≤ ‖pbSeq A M v₀ n u t‖ * ‖M u t‖ := hmul
          _ ≤ (C * (B * |t - v₀|) ^ n / (n.factorial : ℝ)) * B := by gcongr
          _ = (C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
              rw [hpow, pow_succ]; ring
      have hres := norm_integral_abs_sub_pow_le hcb hbound
      simpa [pbSeq, mul_pow, mul_assoc] using hres

private lemma pbSeqU_norm_le {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ C B : ℝ}
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA_bd : ∀ u ∈ Set.Icc u₁ u₂, ‖A u‖ ≤ C)
    (hA'_bd : ∀ u ∈ Set.Icc u₁ u₂, ‖A' u‖ ≤ C)
    (hM_bd : ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂, ‖M u v‖ ≤ B)
    (hMu_bd : ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂, ‖Mu u v‖ ≤ B) :
    ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
      ‖pbSeqU A A' M Mu v₀ n u v‖ ≤ ((n + 1 : ℕ) : ℝ) * C * (B * |v - v₀|) ^ n / (n.factorial : ℝ)
  | 0, u, hu, _, _ => by
      simp [pbSeqU]
      exact hA'_bd u hu
  | n + 1, u, hu, v, hv => by
      have ihZ := pbSeqU_norm_le hv₀ hC hB hA_bd hA'_bd hM_bd hMu_bd n
      have hY_all := pbSeq_norm_le hv₀ hC hB hA_bd hM_bd n
      have hcb : 0 ≤ ((n + 2 : ℕ) : ℝ) * C * B ^ (n + 1) := by positivity
      have hbound : ∀ t ∈ Set.uIcc v₀ v,
          ‖pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t‖ ≤
            (((n + 2 : ℕ) : ℝ) * C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
        intro t ht
        have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIcc_subset_Icc hv₀ hv ht
        have hZ := ihZ u hu t ht_Icc
        have hY := hY_all u hu t ht_Icc
        have hM := hM_bd u hu t ht_Icc
        have hMu := hMu_bd u hu t ht_Icc
        have hpow : (B * |t - v₀|) ^ n = B ^ n * |t - v₀| ^ n := mul_pow B |t - v₀| n
        calc ‖pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t‖
            ≤ ‖pbSeqU A A' M Mu v₀ n u t * M u t‖ + ‖pbSeq A M v₀ n u t * Mu u t‖ :=
              norm_add_le _ _
          _ ≤ ‖pbSeqU A A' M Mu v₀ n u t‖ * ‖M u t‖ +
                ‖pbSeq A M v₀ n u t‖ * ‖Mu u t‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ (((n + 1 : ℕ) : ℝ) * C * (B * |t - v₀|) ^ n / (n.factorial : ℝ)) * B +
                (C * (B * |t - v₀|) ^ n / (n.factorial : ℝ)) * B := by gcongr
          _ = (((n + 2 : ℕ) : ℝ) * C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
              rw [hpow, pow_succ]
              push_cast
              ring
      have hres := norm_integral_abs_sub_pow_le hcb hbound
      change ‖∫ t in v₀..v, _‖ ≤ _
      refine hres.trans (le_of_eq ?_)
      rw [mul_pow]
      push_cast
      ring

private lemma pbSeq_hasDerivAt_u {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} (v₀ : ℝ)
    (hA : ∀ u : ℝ, HasDerivAt A (A' u) u) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2))
    (hMd : ∀ u v : ℝ, HasDerivAt (fun s => M s v) (Mu u v) u) :
    ∀ (n : ℕ) (u v : ℝ), HasDerivAt (fun s => pbSeq A M v₀ n s v) (pbSeqU A A' M Mu v₀ n u v) u
  | 0, u, _ => hA u
  | n + 1, u, v => by
      have ih := pbSeq_hasDerivAt_u v₀ hA hA' hM hMu hMd n
      have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
      have hYn_cont := pbSeq_continuous v₀ hA_cont hM n
      have hZn_cont := pbSeqU_continuous v₀ hA_cont hA' hM hMu n
      let F : ℝ → ℝ → Mat3 := fun s t => pbSeq A M v₀ n s t * M s t
      let F' : ℝ → ℝ → Mat3 := fun s t =>
        pbSeqU A A' M Mu v₀ n s t * M s t + pbSeq A M v₀ n s t * Mu s t
      have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hYn_cont.mul hM
      have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) :=
        (hZn_cont.mul hM).add (hYn_cont.mul hMu)
      let s_nbhd : Set ℝ := Set.Ioo (u - 1) (u + 1)
      have hs_mem : s_nbhd ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨K, hK⟩ := ((isCompact_Icc (a := u - 1) (b := u + 1)).prod
        (isCompact_uIcc (a := v₀) (b := v))).exists_bound_of_continuousOn hF'_cont.continuousOn
      have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := F') (x₀ := u) (a := v₀) (b := v) (μ := volume)
        (bound := fun _ => max K 0) hs_mem
        (Filter.Eventually.of_forall fun x =>
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v₀ v)
        ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ht x hx => by
          have ht' : t ∈ Set.uIcc v₀ v := Set.uIoc_subset_uIcc ht
          have hx' : x ∈ Set.Icc (u - 1) (u + 1) := ⟨hx.1.le, hx.2.le⟩
          exact (hK (x, t) ⟨hx', ht'⟩).trans (le_max_left K 0))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t _ x _ => (ih x t).fun_mul (hMd x t))
      exact hmain.2

private lemma summable_pow_div_fact (C x : ℝ) :
    Summable (fun n : ℕ => C * x ^ n / (n.factorial : ℝ)) := by
  have h := (Real.summable_pow_div_factorial x).mul_left C
  simpa [mul_div_assoc] using h

private lemma summable_succ_mul_pow_div_fact (C x : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * C * x ^ n / (n.factorial : ℝ)) := by
  have h1 := summable_pow_div_fact C x
  have h2 : Summable (fun n : ℕ => (n : ℝ) * C * x ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * C * x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ => (C * x) * x ^ n / (n.factorial : ℝ) := by
      funext n
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hshift]
    exact summable_pow_div_fact (C * x) x
  have hsum := h2.add h1
  refine hsum.congr fun n => ?_
  push_cast
  ring

private noncomputable def pbSol (A : ℝ → Mat3) (M : ℝ → ℝ → Mat3) (v₀ : ℝ) (u v : ℝ) : Mat3 :=
  ∑' n : ℕ, pbSeq A M v₀ n u v

private noncomputable def pbSolU (A A' : ℝ → Mat3) (M Mu : ℝ → ℝ → Mat3) (v₀ : ℝ) (u v : ℝ) : Mat3 :=
  ∑' n : ℕ, pbSeqU A A' M Mu v₀ n u v

private lemma pbSol_init (A : ℝ → Mat3) (M : ℝ → ℝ → Mat3) (v₀ u : ℝ) :
    pbSol A M v₀ u v₀ = A u := by
  unfold pbSol
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ k => simp [pbSeq]

private lemma pbSol_box_bounds {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
        ‖pbSeq A M v₀ n u v‖ ≤ C * (B * max |v₁ - v₀| |v₂ - v₀|) ^ n / (n.factorial : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨K₀, hK₀⟩ := ((isCompact_Icc (a := u₁) (b := u₂)).prod
    (isCompact_Icc (a := v₁) (b := v₂))).exists_bound_of_continuousOn hM.continuousOn
  let C : ℝ := max C₀ 0
  let B : ℝ := max K₀ 0
  refine ⟨C, B, le_max_right C₀ 0, le_max_right K₀ 0, fun n u hu v hv => ?_⟩
  have h1 := pbSeq_norm_le (C := C) (B := B) hv₀ (le_max_right C₀ 0) (le_max_right K₀ 0)
    (fun x hx => (hC₀ x hx).trans (le_max_left C₀ 0))
    (fun x hx y hy => (hK₀ (x, y) ⟨hx, hy⟩).trans (le_max_left K₀ 0))
    n u hu v hv
  refine h1.trans ?_
  have habs : |v - v₀| ≤ max |v₁ - v₀| |v₂ - v₀| := by
    rw [abs_le]
    constructor
    · have := neg_le_abs (v₁ - v₀)
      linarith [hv.1, hv₀.1, le_max_left |v₁ - v₀| |v₂ - v₀|]
    · have := le_abs_self (v₂ - v₀)
      linarith [hv.2, hv₀.2, le_max_right |v₁ - v₀| |v₂ - v₀|]
  gcongr

private lemma pbSol_continuous {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => pbSol A M v₀ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u, v⟩
  let u₁ := u - 1
  let u₂ := u + 1
  let v₁ := min v₀ v - 1
  let v₂ := max v₀ v + 1
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨by linarith [min_le_left v₀ v], by linarith [le_max_left v₀ v]⟩
  obtain ⟨C, B, _, _, hbd⟩ := pbSol_box_bounds (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) hA hM hv₀
  let s : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => pbSol A M v₀ p.1 p.2) s := by
    refine continuousOn_tsum (fun n => (pbSeq_continuous v₀ hA hM n).continuousOn)
      (summable_pow_div_fact C (B * max |v₁ - v₀| |v₂ - v₀|)) ?_
    intro n p hp
    exact hbd n p.1 hp.1 p.2 hp.2
  have hs_nhds : s ∈ 𝓝 (u, v) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by dsimp [u₁]; linarith) (by dsimp [u₂]; linarith))
      (Icc_mem_nhds (by dsimp [v₁]; linarith [min_le_right v₀ v])
        (by dsimp [v₂]; linarith [le_max_right v₀ v]))
  exact hcontOn.continuousAt hs_nhds

private lemma pbSol_integral_eq {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) (u v : ℝ) :
    pbSol A M v₀ u v = A u + ∫ t in v₀..v, pbSol A M v₀ u t * M u t := by
  let v₁ := min v₀ v
  let v₂ := max v₀ v
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C, B, hC, hB, hbd⟩ := pbSol_box_bounds (u₁ := u) (u₂ := u) (v₁ := v₁) (v₂ := v₂) hA hM hv₀
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := v₁) (b := v₂)).exists_bound_of_continuousOn
    (hM.comp (continuous_const.prodMk continuous_id)).continuousOn
  let K' := max K 0
  let R := B * max |v₁ - v₀| |v₂ - v₀|
  have hsum_Y : ∀ t ∈ Set.Icc v₁ v₂, Summable (fun n => pbSeq A M v₀ n u t) := by
    intro t ht
    exact Summable.of_norm_bounded (summable_pow_div_fact C R) fun n =>
      hbd n u ⟨le_rfl, le_rfl⟩ t ht
  have hhasSum_int : HasSum (fun n : ℕ => ∫ t in v₀..v, pbSeq A M v₀ n u t * M u t)
      (∫ t in v₀..v, pbSol A M v₀ u t * M u t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ => (K' * C) * R ^ n / (n.factorial : ℝ))
      (fun n => (((pbSeq_continuous v₀ hA hM n).mul hM).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ ?_ ?_ ?_
    · intro n
      filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      have hm := norm_mul_le (pbSeq A M v₀ n u t) (M u t)
      have hY := hbd n u ⟨le_rfl, le_rfl⟩ t ht_Icc
      have hMt : ‖M u t‖ ≤ K' := (hK t ht_Icc).trans (le_max_left K 0)
      have hK'nn : 0 ≤ K' := le_max_right K 0
      calc ‖pbSeq A M v₀ n u t * M u t‖
          ≤ ‖pbSeq A M v₀ n u t‖ * ‖M u t‖ := hm
        _ ≤ (C * R ^ n / (n.factorial : ℝ)) * K' := by gcongr
        _ = (K' * C) * R ^ n / (n.factorial : ℝ) := by ring
    · filter_upwards with _ _
      exact summable_pow_div_fact (K' * C) R
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      have hlim : HasSum (fun n => pbSeq A M v₀ n u t) (pbSol A M v₀ u t) :=
        (hsum_Y t ht_Icc).hasSum
      let mulR : Mat3 →L[ℝ] Mat3 :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X * M u t
            map_add' := fun X Y => add_mul X Y (M u t)
            map_smul' := fun r X => by ext v; simp }
      exact mulR.hasSum hlim
  have hsum_all := hsum_Y v ⟨min_le_right _ _, le_max_right _ _⟩
  unfold pbSol
  rw [hsum_all.tsum_eq_zero_add]
  change A u + ∑' n : ℕ, ∫ t in v₀..v, pbSeq A M v₀ n u t * M u t =
    A u + ∫ t in v₀..v, pbSol A M v₀ u t * M u t
  rw [hhasSum_int.tsum_eq]

private lemma pbSol_hasDerivAt_v {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) (u v : ℝ) :
    HasDerivAt (fun t => pbSol A M v₀ u t) (pbSol A M v₀ u v * M u v) v := by
  have hfun : (fun t => pbSol A M v₀ u t) =
      fun t => A u + ∫ s in v₀..t, pbSol A M v₀ u s * M u s := by
    funext t; exact pbSol_integral_eq hA hM u t
  rw [hfun]
  have hcont : Continuous (fun s => pbSol A M v₀ u s * M u s) :=
    ((pbSol_continuous hA hM).mul hM).comp (continuous_const.prodMk continuous_id)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable v₀ v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v))
    hcont.continuousAt
  exact hd.const_add (A u)

private lemma pbSolU_box_bounds {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2))
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
        ‖pbSeq A M v₀ n u v‖ ≤ C * (B * max |v₁ - v₀| |v₂ - v₀|) ^ n / (n.factorial : ℝ) ∧
        ‖pbSeqU A A' M Mu v₀ n u v‖ ≤
          ((n + 1 : ℕ) : ℝ) * C * (B * max |v₁ - v₀| |v₂ - v₀|) ^ n / (n.factorial : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn hA'.continuousOn
  obtain ⟨K₁, hK₁⟩ := ((isCompact_Icc (a := u₁) (b := u₂)).prod
    (isCompact_Icc (a := v₁) (b := v₂))).exists_bound_of_continuousOn hM.continuousOn
  obtain ⟨K₂, hK₂⟩ := ((isCompact_Icc (a := u₁) (b := u₂)).prod
    (isCompact_Icc (a := v₁) (b := v₂))).exists_bound_of_continuousOn hMu.continuousOn
  let C : ℝ := max (max C₁ C₂) 0
  let B : ℝ := max (max K₁ K₂) 0
  have hC : 0 ≤ C := le_max_right (max C₁ C₂) 0
  have hB : 0 ≤ B := le_max_right (max K₁ K₂) 0
  refine ⟨C, B, hC, hB, fun n u hu v hv => ?_⟩
  have habs : |v - v₀| ≤ max |v₁ - v₀| |v₂ - v₀| := by
    rw [abs_le]
    constructor
    · have := neg_le_abs (v₁ - v₀)
      linarith [hv.1, hv₀.1, le_max_left |v₁ - v₀| |v₂ - v₀|]
    · have := le_abs_self (v₂ - v₀)
      linarith [hv.2, hv₀.2, le_max_right |v₁ - v₀| |v₂ - v₀|]
  have hA_bd : ∀ x ∈ Set.Icc u₁ u₂, ‖A x‖ ≤ C :=
    fun x hx => (hC₁ x hx).trans ((le_max_left C₁ C₂).trans (le_max_left (max C₁ C₂) 0))
  have hA'_bd : ∀ x ∈ Set.Icc u₁ u₂, ‖A' x‖ ≤ C :=
    fun x hx => (hC₂ x hx).trans ((le_max_right C₁ C₂).trans (le_max_left (max C₁ C₂) 0))
  have hM_bd : ∀ x ∈ Set.Icc u₁ u₂, ∀ y ∈ Set.Icc v₁ v₂, ‖M x y‖ ≤ B :=
    fun x hx y hy => (hK₁ (x, y) ⟨hx, hy⟩).trans ((le_max_left K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
  have hMu_bd : ∀ x ∈ Set.Icc u₁ u₂, ∀ y ∈ Set.Icc v₁ v₂, ‖Mu x y‖ ≤ B :=
    fun x hx y hy => (hK₂ (x, y) ⟨hx, hy⟩).trans ((le_max_right K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
  constructor
  · exact (pbSeq_norm_le hv₀ hC hB hA_bd hM_bd n u hu v hv).trans (by gcongr)
  · exact (pbSeqU_norm_le hv₀ hC hB hA_bd hA'_bd hM_bd hMu_bd n u hu v hv).trans (by gcongr)

private lemma pbSolU_continuous {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => pbSolU A A' M Mu v₀ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u, v⟩
  let u₁ := u - 1
  let u₂ := u + 1
  let v₁ := min v₀ v - 1
  let v₂ := max v₀ v + 1
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨by linarith [min_le_left v₀ v], by linarith [le_max_left v₀ v]⟩
  obtain ⟨C, B, _, _, hbd⟩ := pbSolU_box_bounds (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
    hA hA' hM hMu hv₀
  let s : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => pbSolU A A' M Mu v₀ p.1 p.2) s := by
    refine continuousOn_tsum (fun n => (pbSeqU_continuous v₀ hA hA' hM hMu n).continuousOn)
      (summable_succ_mul_pow_div_fact C (B * max |v₁ - v₀| |v₂ - v₀|)) ?_
    intro n p hp
    exact (hbd n p.1 hp.1 p.2 hp.2).2
  have hs_nhds : s ∈ 𝓝 (u, v) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by dsimp [u₁]; linarith) (by dsimp [u₂]; linarith))
      (Icc_mem_nhds (by dsimp [v₁]; linarith [min_le_right v₀ v])
        (by dsimp [v₂]; linarith [le_max_right v₀ v]))
  exact hcontOn.continuousAt hs_nhds

private lemma pbSol_hasDerivAt_u {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : ∀ u : ℝ, HasDerivAt A (A' u) u) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2))
    (hMd : ∀ u v : ℝ, HasDerivAt (fun s => M s v) (Mu u v) u) (u v : ℝ) :
    HasDerivAt (fun s => pbSol A M v₀ s v) (pbSolU A A' M Mu v₀ u v) u := by
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  let u₁ := u - 1
  let u₂ := u + 1
  let v₁ := min v₀ v
  let v₂ := max v₀ v
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C, B, _, _, hbd⟩ := pbSolU_box_bounds (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
    hA_cont hA' hM hMu hv₀
  let R := B * max |v₁ - v₀| |v₂ - v₀|
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun n => ((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ))
    (t := Set.Ioo u₁ u₂)
    (summable_succ_mul_pow_div_fact C R)
    isOpen_Ioo
    isPreconnected_Ioo
    (fun n x _ => pbSeq_hasDerivAt_u v₀ hA hA' hM hMu hMd n x v)
    (fun n x hx => (hbd n x ⟨hx.1.le, hx.2.le⟩ v ⟨min_le_right _ _, le_max_right _ _⟩).2)
    (y₀ := u)
    ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩
    (Summable.of_norm_bounded (summable_pow_div_fact C R) fun n =>
      (hbd n u ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩ v
        ⟨min_le_right _ _, le_max_right _ _⟩).1)
    ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩

private lemma pbSolU_integral_eq {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) (u v : ℝ) :
    pbSolU A A' M Mu v₀ u v =
      A' u + ∫ t in v₀..v, (pbSolU A A' M Mu v₀ u t * M u t + pbSol A M v₀ u t * Mu u t) := by
  let v₁ := min v₀ v
  let v₂ := max v₀ v
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C, B, hC, hB, hbd⟩ := pbSolU_box_bounds (u₁ := u) (u₂ := u) (v₁ := v₁) (v₂ := v₂)
    hA hA' hM hMu hv₀
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := v₁) (b := v₂)).exists_bound_of_continuousOn
    (hM.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := v₁) (b := v₂)).exists_bound_of_continuousOn
    (hMu.comp (continuous_const.prodMk continuous_id)).continuousOn
  let K' := max (max K₁ K₂) 0
  have hK'nn : 0 ≤ K' := le_max_right (max K₁ K₂) 0
  let R := B * max |v₁ - v₀| |v₂ - v₀|
  have hsum_Y : ∀ t ∈ Set.Icc v₁ v₂, Summable (fun n => pbSeq A M v₀ n u t) := fun t ht =>
    Summable.of_norm_bounded (summable_pow_div_fact C R) fun n =>
      (hbd n u ⟨le_rfl, le_rfl⟩ t ht).1
  have hsum_Z : ∀ t ∈ Set.Icc v₁ v₂, Summable (fun n => pbSeqU A A' M Mu v₀ n u t) := fun t ht =>
    Summable.of_norm_bounded (summable_succ_mul_pow_div_fact C R) fun n =>
      (hbd n u ⟨le_rfl, le_rfl⟩ t ht).2
  have hhasSum_int : HasSum
      (fun n : ℕ => ∫ t in v₀..v,
        (pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t))
      (∫ t in v₀..v, (pbSolU A A' M Mu v₀ u t * M u t + pbSol A M v₀ u t * Mu u t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ => ((n + 1 : ℕ) : ℝ) * (2 * K' * C) * R ^ n / (n.factorial : ℝ))
      (fun n => ((((pbSeqU_continuous v₀ hA hA' hM hMu n).mul hM).add
        ((pbSeq_continuous v₀ hA hM n).mul hMu)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ ?_ ?_ ?_
    · intro n
      filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      have hY := (hbd n u ⟨le_rfl, le_rfl⟩ t ht_Icc).1
      have hZ := (hbd n u ⟨le_rfl, le_rfl⟩ t ht_Icc).2
      have hMt : ‖M u t‖ ≤ K' :=
        (hK₁ t ht_Icc).trans ((le_max_left K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
      have hMut : ‖Mu u t‖ ≤ K' :=
        (hK₂ t ht_Icc).trans ((le_max_right K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hRnn : 0 ≤ R ^ n := by positivity
      calc ‖pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t‖
          ≤ ‖pbSeqU A A' M Mu v₀ n u t * M u t‖ + ‖pbSeq A M v₀ n u t * Mu u t‖ :=
            norm_add_le _ _
        _ ≤ ‖pbSeqU A A' M Mu v₀ n u t‖ * ‖M u t‖ +
              ‖pbSeq A M v₀ n u t‖ * ‖Mu u t‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ)) * K' +
              (C * R ^ n / (n.factorial : ℝ)) * K' := by gcongr
        _ ≤ (((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ)) * K' +
              (((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ)) * K' := by
            gcongr
            nlinarith [mul_nonneg hC hRnn]
        _ = ((n + 1 : ℕ) : ℝ) * (2 * K' * C) * R ^ n / (n.factorial : ℝ) := by ring
    · filter_upwards with _ _
      exact summable_succ_mul_pow_div_fact (2 * K' * C) R
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      let mulM : Mat3 →L[ℝ] Mat3 :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X * M u t
            map_add' := fun X Y => add_mul X Y (M u t)
            map_smul' := fun r X => by ext v; simp }
      let mulMu : Mat3 →L[ℝ] Mat3 :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X * Mu u t
            map_add' := fun X Y => add_mul X Y (Mu u t)
            map_smul' := fun r X => by ext v; simp }
      exact (mulM.hasSum (hsum_Z t ht_Icc).hasSum).add (mulMu.hasSum (hsum_Y t ht_Icc).hasSum)
  have hsum_all := hsum_Z v ⟨min_le_right _ _, le_max_right _ _⟩
  unfold pbSolU
  rw [hsum_all.tsum_eq_zero_add]
  change A' u + ∑' n : ℕ, ∫ t in v₀..v,
      (pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t) =
    A' u + ∫ t in v₀..v, (pbSolU A A' M Mu v₀ u t * M u t + pbSol A M v₀ u t * Mu u t)
  rw [hhasSum_int.tsum_eq]

private lemma pbSolU_hasDerivAt_v {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) (u v : ℝ) :
    HasDerivAt (fun t => pbSolU A A' M Mu v₀ u t)
      (pbSolU A A' M Mu v₀ u v * M u v + pbSol A M v₀ u v * Mu u v) v := by
  have hfun : (fun t => pbSolU A A' M Mu v₀ u t) =
      fun t => A' u + ∫ s in v₀..t,
        (pbSolU A A' M Mu v₀ u s * M u s + pbSol A M v₀ u s * Mu u s) := by
    funext t; exact pbSolU_integral_eq hA hA' hM hMu u t
  rw [hfun]
  have hcont : Continuous (fun s =>
      pbSolU A A' M Mu v₀ u s * M u s + pbSol A M v₀ u s * Mu u s) :=
    (((pbSolU_continuous hA hA' hM hMu).mul hM).add
      ((pbSol_continuous hA hM).mul hMu)).comp
      (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable v₀ v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v))
    hcont.continuousAt).const_add (A' u)

private lemma pbSolU_init (A A' : ℝ → Mat3) (M Mu : ℝ → ℝ → Mat3) (v₀ u : ℝ) :
    pbSolU A A' M Mu v₀ u v₀ = A' u := by
  unfold pbSolU
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ k => simp [pbSeqU]

private theorem global_linear_frobenius_R2
    (M0 M1 : E2 → Mat3)
    (hM0 : ContDiff ℝ 1 M0) (hM1 : ContDiff ℝ 1 M1)
    (hfrob : ∀ y : E2,
      fderiv ℝ M0 y (basisVec2 1) - fderiv ℝ M1 y (basisVec2 0) +
        M1 y * M0 y - M0 y * M1 y = 0)
    (y₀ : E2) (E₀ : Mat3) :
    ∃ E : E2 → Mat3,
      ContDiff ℝ 2 E ∧
      E y₀ = E₀ ∧
      (∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y) ∧
      (∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y) := by
  let u₀ : ℝ := y₀ 0
  let v₀ : ℝ := y₀ 1
  let M0p : ℝ → ℝ → Mat3 := fun u v => M0 (toE2 u v)
  let M1p : ℝ → ℝ → Mat3 := fun u v => M1 (toE2 u v)
  let M1u : ℝ → ℝ → Mat3 := fun u v => fderiv ℝ M1 (toE2 u v) (basisVec2 0)
  let M0v : ℝ → ℝ → Mat3 := fun u v => fderiv ℝ M0 (toE2 u v) (basisVec2 1)
  have hM0_cont : Continuous (fun p : ℝ × ℝ => M0p p.1 p.2) := hM0.continuous.comp continuous_toE2
  have hM1_cont : Continuous (fun p : ℝ × ℝ => M1p p.1 p.2) := hM1.continuous.comp continuous_toE2
  have hM1u_cont : Continuous (fun p : ℝ × ℝ => M1u p.1 p.2) := by
    have h1 : Continuous (fun y : E2 => fderiv ℝ M1 y (basisVec2 0)) :=
      (ContinuousLinearMap.apply ℝ Mat3 (basisVec2 0)).continuous.comp (hM1.continuous_fderiv one_ne_zero)
    exact h1.comp continuous_toE2
  have hM1_du : ∀ u v : ℝ, HasDerivAt (fun s => M1p s v) (M1u u v) u := fun u v =>
    ((hM1.differentiable one_ne_zero (toE2 u v)).hasFDerivAt).comp_hasDerivAt u (hasDerivAt_toE2_fst u v)
  have hM0_dv : ∀ u v : ℝ, HasDerivAt (fun t => M0p u t) (M0v u v) v := fun u v =>
    ((hM0.differentiable one_ne_zero (toE2 u v)).hasFDerivAt).comp_hasDerivAt v (hasDerivAt_toE2_snd u v)
  let A : ℝ → Mat3 := fun u => pbSol (fun _ => E₀) (fun _ s => M0p s v₀) u₀ 0 u
  have hM0_line_cont : Continuous (fun p : ℝ × ℝ => M0p p.2 v₀) :=
    hM0_cont.comp (continuous_snd.prodMk continuous_const)
  have hA_init : A u₀ = E₀ := pbSol_init _ _ u₀ 0
  have hA_deriv : ∀ u : ℝ, HasDerivAt A (A u * M0p u v₀) u := fun u =>
    pbSol_hasDerivAt_v continuous_const hM0_line_cont 0 u
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun u => (hA_deriv u).continuousAt
  let A' : ℝ → Mat3 := fun u => A u * M0p u v₀
  have hA'_cont : Continuous A' :=
    hA_cont.mul (hM0_cont.comp (continuous_id.prodMk continuous_const))
  let Ep : ℝ → ℝ → Mat3 := pbSol A M1p v₀
  let Epu : ℝ → ℝ → Mat3 := pbSolU A A' M1p M1u v₀
  have hEp_init : ∀ u : ℝ, Ep u v₀ = A u := pbSol_init A M1p v₀
  have hEpu_init : ∀ u : ℝ, Epu u v₀ = A' u := pbSolU_init A A' M1p M1u v₀
  have hEp_dv : ∀ u v : ℝ, HasDerivAt (fun t => Ep u t) (Ep u v * M1p u v) v :=
    pbSol_hasDerivAt_v hA_cont hM1_cont
  have hEp_du : ∀ u v : ℝ, HasDerivAt (fun s => Ep s v) (Epu u v) u :=
    pbSol_hasDerivAt_u hA_deriv hA'_cont hM1_cont hM1u_cont hM1_du
  have hEpu_dv : ∀ u v : ℝ, HasDerivAt (fun t => Epu u t)
      (Epu u v * M1p u v + Ep u v * M1u u v) v :=
    pbSolU_hasDerivAt_v hA_cont hA'_cont hM1_cont hM1u_cont
  have hW_zero : ∀ u v : ℝ, Epu u v = Ep u v * M0p u v := by
    intro u v
    let W : ℝ → Mat3 := fun t => Epu u t - Ep u t * M0p u t
    have hW0 : W v₀ = 0 := by
      simp [W, hEpu_init u, hEp_init u, A']
    have hW_deriv : ∀ t : ℝ, HasDerivAt W (W t * M1p u t) t := by
      intro t
      have hd1 := hEpu_dv u t
      have hd2 := (hEp_dv u t).fun_mul (hM0_dv u t)
      have hd := hd1.fun_sub hd2
      refine hd.congr_deriv ?_
      have hf := hfrob (toE2 u t)
      change M0v u t - M1u u t + M1p u t * M0p u t - M0p u t * M1p u t = 0 at hf
      have hkey : M1u u t - M1p u t * M0p u t - M0v u t = -(M0p u t * M1p u t) := by
        calc M1u u t - M1p u t * M0p u t - M0v u t
            = -(M0v u t - M1u u t + M1p u t * M0p u t - M0p u t * M1p u t) -
                M0p u t * M1p u t := by abel
          _ = -0 - M0p u t * M1p u t := by rw [hf]
          _ = -(M0p u t * M1p u t) := by abel
      change _ = (Epu u t - Ep u t * M0p u t) * M1p u t
      rw [sub_mul, mul_assoc, mul_assoc]
      calc Epu u t * M1p u t + Ep u t * M1u u t -
              (Ep u t * (M1p u t * M0p u t) + Ep u t * M0v u t)
          = Epu u t * M1p u t + Ep u t * (M1u u t - M1p u t * M0p u t - M0v u t) := by
              rw [mul_sub, mul_sub]; abel
        _ = Epu u t * M1p u t + Ep u t * (-(M0p u t * M1p u t)) := by
              rw [hkey]
        _ = Epu u t * M1p u t - Ep u t * (M0p u t * M1p u t) := by
              ext w; simp; abel
    have hW_eq := mat3_linear_ode_unique
      (hM1_cont.comp (continuous_const.prodMk continuous_id)) hW_deriv v₀ hW0 v
    exact sub_eq_zero.mp hW_eq
  let E : E2 → Mat3 := fun y => Ep (y 0) (y 1)
  have hE_cont : Continuous E := by
    have hproj : Continuous (fun y : E2 => (y 0, y 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (pbSol_continuous hA_cont hM1_cont).comp hproj
  have hE_fderiv : ∀ y : E2, HasFDerivAt E
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (E y * M0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (E y * M1 y))) y := by
    intro y
    refine hasFDerivAt_of_continuous_partials (D0 := fun z => E z * M0 z) (D1 := fun z => E z * M1 z) y
      (hE_cont.mul hM0.continuous).continuousAt ?_ ?_
    · intro u v
      have hfun : (fun s => E (toE2 s v)) = fun s => Ep s v := by
        funext s; simp [E, toE2_apply_zero, toE2_apply_one]
      rw [hfun]
      have hd := hEp_du u v
      rw [hW_zero u v] at hd
      simpa [E, M0p, toE2_apply_zero, toE2_apply_one] using hd
    · have hfun : (fun t => E (toE2 (y 0) t)) = fun t => Ep (y 0) t := by
        funext t; simp [E, toE2_apply_zero, toE2_apply_one]
      rw [hfun]
      simpa [E, M1p, toE2_eta] using hEp_dv (y 0) (y 1)
  have hE_d0 : ∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y := by
    intro y
    rw [(hE_fderiv y).fderiv]
    simp [basisVec2]
  have hE_d1 : ∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y := by
    intro y
    rw [(hE_fderiv y).fderiv]
    simp [basisVec2]
  have hE_diff : Differentiable ℝ E := fun y => (hE_fderiv y).differentiableAt
  have hE_fderiv_eq : ∀ (v : E2) (y : E2),
      fderiv ℝ E y v = v 0 • (E y * M0 y) + v 1 • (E y * M1 y) := by
    intro v y
    rw [(hE_fderiv y).fderiv]
    rfl
  have hE_c1 : ContDiff ℝ 1 E := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨hE_diff, by simp, fun v => ?_⟩
    have hfun : (fun x => fderiv ℝ E x v) = fun x => v 0 • (E x * M0 x) + v 1 • (E x * M1 x) :=
      funext (hE_fderiv_eq v)
    rw [hfun, Nat.cast_zero, contDiff_zero]
    exact ((continuous_const (y := v 0)).smul (hE_cont.mul hM0.continuous)).add
      ((continuous_const (y := v 1)).smul (hE_cont.mul hM1.continuous))
  have hE_c2 : ContDiff ℝ 2 E := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨hE_diff, by simp, fun v => ?_⟩
    have hfun : (fun x => fderiv ℝ E x v) = fun x => v 0 • (E x * M0 x) + v 1 • (E x * M1 x) :=
      funext (hE_fderiv_eq v)
    rw [hfun]
    exact ((hE_c1.mul hM0).const_smul (v 0)).add ((hE_c1.mul hM1).const_smul (v 1))
  refine ⟨E, hE_c2, ?_, hE_d0, hE_d1⟩
  simp [E, Ep, u₀, v₀, hEp_init, hA_init]


end OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H3.global_linear_frobenius_R2
