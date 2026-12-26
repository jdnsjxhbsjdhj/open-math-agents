import OMAReductions.R_mo_283568_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H2.R1.H1.R1.H1` (Single-chart Bonnet existence on stereographic
chart `(extChartAt (𝓡 2) p₀).source`).

We decompose single-chart Bonnet existence into three clean, independent modules:
- `H1`: Chart-level smoothness (`C²`), symmetry of the second fundamental form, and Gram-matrix
  compatibility `∂_j G = M_jᵀ G + G M_j` for the `3 × 3` Gauss-Weingarten matrices `gwMat B p₀ j`.
- `H2`: Chart-level Frobenius integrability `∂_1 M_0 - ∂_0 M_1 + M_1 M_0 - M_0 M_1 = 0` of
  `gwMat B p₀` (following from chart-invariance of the Gauss and Codazzi equations).
- `H3`: Global Linear Frobenius Theorem on `ℝ²` — any `C¹` integrable linear Pfaffian system
  `∂_0 E = E M_0`, `∂_1 E = E M_1` on `ℝ²` has a global `C²` solution matching any initial matrix `E₀`.

Inside this reduction file we prove unconditionally:
1. Gram-matrix conservation `(E y).adjoint * E y = G y` via a Sylvester-type linear ODE uniqueness
   argument along horizontal and vertical coordinate lines.
2. Curl-freeness `∂_1 e_0 = ∂_0 e_1` and global `C³` Poincaré integration of `(e_0, e_1)` into
   `F_E2 : E2 → E3` via an explicit L-shaped path integral.
3. Pullback of `(F_E2, N_E2)` along `extChartAt (𝓡 2) p₀` to obtain `(F_loc, N_loc)` on
   `(extChartAt (𝓡 2) p₀).source` satisfying all regularity, isometry, unit-normal, Weingarten,
   and initial-value conditions.
-/

namespace OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_283568 OMA.R_mo_283568_R1_H2_R1_H1_R1 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1: Chart-level `C²` regularity, symmetry of `sff = g * B`, and Gram-matrix
compatibility `∂_j G = M_jᵀ G + G M_j` for the `3 × 3` Gauss-Weingarten matrices in chart `p₀`. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∀ (p₀ : S2),
      let sff : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => metricInChart p₀ y * endomInChart B p₀ y
      let gw : Fin 2 → E2 → Matrix (Fin 3) (Fin 3) ℝ := fun j y =>
        Matrix.of fun r c =>
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 0 0 j y
          | ⟨0, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 0 1 j y
          | ⟨0, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 0 j
          | ⟨1, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 1 0 j y
          | ⟨1, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 1 1 j y
          | ⟨1, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 1 j
          | ⟨2, _⟩, ⟨0, _⟩ => -sff y 0 j
          | ⟨2, _⟩, ⟨1, _⟩ => -sff y 1 j
          | ⟨2, _⟩, ⟨2, _⟩ => 0
      let gram : E2 → Matrix (Fin 3) (Fin 3) ℝ := fun y =>
        Matrix.of fun r c =>
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => metricInChart p₀ y 0 0
          | ⟨0, _⟩, ⟨1, _⟩ => metricInChart p₀ y 0 1
          | ⟨1, _⟩, ⟨0, _⟩ => metricInChart p₀ y 1 0
          | ⟨1, _⟩, ⟨1, _⟩ => metricInChart p₀ y 1 1
          | ⟨2, _⟩, ⟨2, _⟩ => 1
          | _, _ => 0
      (∀ (j : Fin 2) (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gw j y r c)) ∧
      (∀ (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gram y r c)) ∧
      (∀ y : E2, sff y 0 1 = sff y 1 0) ∧
      (∀ (j : Fin 2) (y : E2),
        Matrix.of (fun r c => partialDeriv2 (fun z => gram z r c) j y) =
          (gw j y).transpose * gram y + gram y * gw j y)

/-- Pillar 2: Chart-level Frobenius integrability `∂_1 M_0 - ∂_0 M_1 + M_1 M_0 - M_0 M_1 = 0`
of the Gauss-Weingarten matrices in chart `p₀` (from chart invariance of Gauss-Codazzi). -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∀ (p₀ : S2) (y : E2),
      let sff : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => metricInChart p₀ z * endomInChart B p₀ z
      let gw : Fin 2 → E2 → Matrix (Fin 3) (Fin 3) ℝ := fun j z =>
        Matrix.of fun r c =>
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 0 0 j z
          | ⟨0, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 0 1 j z
          | ⟨0, _⟩, ⟨2, _⟩ => endomInChart B p₀ z 0 j
          | ⟨1, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 1 0 j z
          | ⟨1, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 1 1 j z
          | ⟨1, _⟩, ⟨2, _⟩ => endomInChart B p₀ z 1 j
          | ⟨2, _⟩, ⟨0, _⟩ => -sff z 0 j
          | ⟨2, _⟩, ⟨1, _⟩ => -sff z 1 j
          | ⟨2, _⟩, ⟨2, _⟩ => 0
      Matrix.of (fun r c => partialDeriv2 (fun z => gw 0 z r c) 1 y) -
      Matrix.of (fun r c => partialDeriv2 (fun z => gw 1 z r c) 0 y) +
      gw 1 y * gw 0 y -
      gw 0 y * gw 1 y = 0

/-- Pillar 3 (Global Linear Frobenius Theorem on `ℝ²`): any `C¹` integrable linear Pfaffian system
`∂_0 E = E M_0`, `∂_1 E = E M_1` on `ℝ²` has a global `C²` solution matching any initial data
`E y₀ = E₀`. -/
def H3 : Prop :=
  ∀ (M0 M1 : E2 → E3 →L[ℝ] E3),
    ContDiff ℝ 1 M0 → ContDiff ℝ 1 M1 →
    (∀ y : E2,
      fderiv ℝ M0 y (basisVec2 1) - fderiv ℝ M1 y (basisVec2 0) +
        M1 y * M0 y - M0 y * M1 y = 0) →
    ∀ (y₀ : E2) (E₀ : E3 →L[ℝ] E3),
      ∃ E : E2 → E3 →L[ℝ] E3,
        ContDiff ℝ 2 E ∧
        E y₀ = E₀ ∧
        (∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y) ∧
        (∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y)

section Helpers

private abbrev Mat3 := E3 →L[ℝ] E3

private noncomputable def sffInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  metricInChart p₀ y * endomInChart B p₀ y

private noncomputable def gwMat
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ : S2) (j : Fin 2) (y : E2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 0 0 j y
    | ⟨0, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 0 1 j y
    | ⟨0, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 0 j
    | ⟨1, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 1 0 j y
    | ⟨1, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 1 1 j y
    | ⟨1, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 1 j
    | ⟨2, _⟩, ⟨0, _⟩ => -sffInChart B p₀ y 0 j
    | ⟨2, _⟩, ⟨1, _⟩ => -sffInChart B p₀ y 1 j
    | ⟨2, _⟩, ⟨2, _⟩ => 0

private noncomputable def gramMat
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p₀ : S2) (y : E2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => metricInChart p₀ y 0 0
    | ⟨0, _⟩, ⟨1, _⟩ => metricInChart p₀ y 0 1
    | ⟨1, _⟩, ⟨0, _⟩ => metricInChart p₀ y 1 0
    | ⟨1, _⟩, ⟨1, _⟩ => metricInChart p₀ y 1 1
    | ⟨2, _⟩, ⟨2, _⟩ => 1
    | _, _ => 0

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
    ext i; fin_cases i
    · simp [toE2_apply_zero]
    · simp [toE2_apply_one]
  have hy_f : f y = f (toE2 (y 0) (y 1)) := by rw [toE2_eta]
  have hsplit : f (y + h) - f y - L h =
      ((f (toE2 (y 0 + h 0) (y 1 + h 1)) - (y 0 + h 0) • D0 y) -
       (f (toE2 (y 0) (y 1 + h 1)) - (y 0) • D0 y)) +
      (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y) := by
    rw [hyh, hy_f, hL, add_smul]; abel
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
      ext i; fin_cases i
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
    simpa [Real.norm_eq_abs] using hball₂ hdist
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
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • basisVec3 0 + v 1 • basisVec3 1 + v 2 • basisVec3 2 := by
      ext k; fin_cases k <;> simp [basisVec3]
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
      ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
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
        ‖M‖ * (‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖) := by gcongr
    have ham : ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ ≤
        (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖A (basisVec3 j)‖ - ‖A (basisVec3 k)‖)]
    have hMnn : 0 ≤ ‖M‖ := norm_nonneg M
    nlinarith
  refine hle.trans (le_of_eq ?_)
  unfold mat3FrobSq
  simp [Fin.sum_univ_three]
  ring

private noncomputable def matToCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    M i j • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec3 i)

private lemma matToCLM_basis (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    matToCLM M (basisVec3 j) = ∑ i : Fin 3, M i j • basisVec3 i := by
  unfold matToCLM
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [basisVec3]
  · intro k _ hkj
    simp [basisVec3, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma matToCLM_inner_basis (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    inner ℝ (basisVec3 i) (matToCLM M (basisVec3 j)) = M i j := by
  rw [matToCLM_basis, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp [basisVec3]
  · intro k _ hki
    rw [real_inner_smul_right]
    have h0 : inner ℝ (basisVec3 i) (basisVec3 k) = 0 := by
      simp [basisVec3, EuclideanSpace.inner_single_left, hki.symm]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma matToCLM_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM (A + B) = matToCLM A + matToCLM B := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hv, map_sum, ContinuousLinearMap.add_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, map_smul, ← smul_add]
  congr 1
  rw [matToCLM_basis, matToCLM_basis, matToCLM_basis, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.add_apply, add_smul]

private lemma matToCLM_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM (A - B) = matToCLM A - matToCLM B := by
  have h := matToCLM_add (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma matToCLM_zero : matToCLM (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hv, map_sum, ContinuousLinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, matToCLM_basis]
  simp

private lemma matToCLM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM (A * B) = matToCLM A * matToCLM B := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => congr_arg (fun w : E3 => v j • w) ?_
  change matToCLM (A * B) (basisVec3 j) = matToCLM A (matToCLM B (basisVec3 j))
  rw [matToCLM_basis, matToCLM_basis, map_sum]
  simp_rw [map_smul, matToCLM_basis, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]

private lemma matToCLM_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM A.transpose = (matToCLM A).adjoint := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hu : u = ∑ i : Fin 3, u i • basisVec3 i := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hu, hv]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congr_arg (fun r : ℝ => v j * (u i * r)) ?_
  rw [matToCLM_inner_basis A.transpose i j, real_inner_comm, matToCLM_inner_basis A j i]
  rfl

private lemma matToCLM_contDiff {n : WithTop ℕ∞} {f : E2 → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : ∀ i j : Fin 3, ContDiff ℝ n (fun y => f y i j)) :
    ContDiff ℝ n (fun y => matToCLM (f y)) := by
  unfold matToCLM
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (hf i j).smul contDiff_const

private lemma matToCLM_fderiv {f : E2 → Matrix (Fin 3) (Fin 3) ℝ} (y : E2) (v : E2)
    (hf : ∀ i j : Fin 3, DifferentiableAt ℝ (fun z => f z i j) y) :
    fderiv ℝ (fun z => matToCLM (f z)) y v =
      matToCLM (Matrix.of fun i j => fderiv ℝ (fun z => f z i j) y v) := by
  have hhas : HasFDerivAt (fun z => matToCLM (f z))
      (∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ (fun z => f z i j) y).smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec3 i))) y := by
    unfold matToCLM
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact (hf i j).hasFDerivAt.smul_const ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec3 i))
  rw [hhas.fderiv]
  simp [matToCLM]

private lemma clm_adjoint_mul (A B : Mat3) : (A * B).adjoint = B.adjoint * A.adjoint := by
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℝ fun z => ?_
  change inner ℝ z ((A.comp B).adjoint w) = inner ℝ z (B.adjoint (A.adjoint w))
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma mat3_sylvester_ode_unique_right {H M : ℝ → Mat3} (hM : Continuous M)
    (hH : ∀ t : ℝ, HasDerivAt H ((M t).adjoint * H t + H t * M t) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (h0 : H t₀ = 0) : H t₁ = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hM.continuousOn
  let K' : ℝ := max K 0
  have hK' : ∀ t ∈ Set.Icc t₀ t₁, ‖M t‖ ≤ K' := fun t ht => (hK t ht).trans (le_max_left K 0)
  let φ : ℝ → ℝ := fun t => Real.exp (-12 * K' * t) * mat3FrobSq (H t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (Real.exp (-12 * K' * t) *
        (-12 * K' * mat3FrobSq (H t) +
          2 * ∑ j : Fin 3,
            inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j)))) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (-12 * K' * s))
        (Real.exp (-12 * K' * t) * (-12 * K')) t := by
      have hlin : HasDerivAt (fun s : ℝ => -12 * K' * s) (-12 * K') t := by
        simpa using (hasDerivAt_id t).const_mul (-12 * K')
      exact hlin.exp
    have hfrob : HasDerivAt (fun s => mat3FrobSq (H s))
        (2 * ∑ j : Fin 3,
          inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j))) t := by
      unfold mat3FrobSq
      have hterm : ∀ j : Fin 3, HasDerivAt (fun s => ‖H s (basisVec3 j)‖ ^ 2)
          (2 * inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j))) t := by
        intro j
        have hj : HasDerivAt (fun s => H s (basisVec3 j))
            (((M t).adjoint * H t + H t * M t) (basisVec3 j)) t :=
          (ContinuousLinearMap.apply ℝ E3 (basisVec3 j)).hasFDerivAt.comp_hasDerivAt t (hH t)
        have hinner := hj.inner ℝ hj
        have hfun : (fun s => ‖H s (basisVec3 j)‖ ^ 2) =
            fun s => inner ℝ (H s (basisVec3 j)) (H s (basisVec3 j)) := by
          funext s; rw [real_inner_self_eq_norm_sq]
        rw [hfun]
        refine hinner.congr_deriv ?_
        rw [real_inner_comm (((M t).adjoint * H t + H t * M t) (basisVec3 j)) (H t (basisVec3 j))]
        ring
      have hsum : HasDerivAt (fun s => ∑ j : Fin 3, ‖H s (basisVec3 j)‖ ^ 2)
          (∑ j : Fin 3,
            2 * inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j))) t :=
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
    have hin1 : ∑ j : Fin 3,
        inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t) (basisVec3 j)) ≤
        ‖M t‖ * mat3FrobSq (H t) := by
      unfold mat3FrobSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      change inner ℝ (H t (basisVec3 j)) ((M t).adjoint (H t (basisVec3 j))) ≤ _
      rw [ContinuousLinearMap.adjoint_inner_right]
      calc inner ℝ (M t (H t (basisVec3 j))) (H t (basisVec3 j))
          ≤ |inner ℝ (M t (H t (basisVec3 j))) (H t (basisVec3 j))| := le_abs_self _
        _ ≤ ‖M t (H t (basisVec3 j))‖ * ‖H t (basisVec3 j)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖M t‖ * ‖H t (basisVec3 j)‖) * ‖H t (basisVec3 j)‖ := by
            gcongr; exact (M t).le_opNorm _
        _ = ‖M t‖ * ‖H t (basisVec3 j)‖ ^ 2 := by ring
    have hin2 := mat3_inner_mul_le (H t) (M t)
    have hsplit : ∑ j : Fin 3,
        inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j)) =
        (∑ j : Fin 3, inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t) (basisVec3 j))) +
        (∑ j : Fin 3, inner ℝ (H t (basisVec3 j)) ((H t * M t) (basisVec3 j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [add_apply, inner_add_right]
    rw [hsplit]
    have hnn := mat3FrobSq_nonneg (H t)
    have hexp_pos : 0 ≤ Real.exp (-12 * K' * t) := (Real.exp_pos _).le
    refine mul_nonpos_of_nonneg_of_nonpos hexp_pos ?_
    nlinarith [norm_nonneg (M t)]
  have hφ_le : φ t₁ ≤ φ t₀ := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hφ0 : φ t₀ = 0 := by simp [φ, h0, mat3FrobSq]
  have hφ1_nn : 0 ≤ φ t₁ := mul_nonneg (Real.exp_pos _).le (mat3FrobSq_nonneg (H t₁))
  have hφ1_eq : φ t₁ = 0 := le_antisymm (hφ_le.trans_eq hφ0) hφ1_nn
  have hfrob0 : mat3FrobSq (H t₁) = 0 := by
    rcases mul_eq_zero.mp hφ1_eq with hexp | h
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact h
  exact (mat3FrobSq_eq_zero_iff (H t₁)).mp hfrob0

private lemma mat3_sylvester_ode_unique {H M : ℝ → Mat3} (hM : Continuous M)
    (hH : ∀ t : ℝ, HasDerivAt H ((M t).adjoint * H t + H t * M t) t)
    (t₀ : ℝ) (h0 : H t₀ = 0) : ∀ t : ℝ, H t = 0 := by
  intro t
  rcases le_total t₀ t with hle | hle
  · exact mat3_sylvester_ode_unique_right hM hH hle h0
  · let H' : ℝ → Mat3 := fun s => H (-s)
    let M' : ℝ → Mat3 := fun s => -(M (-s))
    have hM' : Continuous M' := (hM.comp continuous_neg).neg
    have hH' : ∀ s : ℝ, HasDerivAt H' ((M' s).adjoint * H' s + H' s * M' s) s := by
      intro s
      have hcomp : HasDerivAt H'
          ((-1 : ℝ) • ((M (-s)).adjoint * H (-s) + H (-s) * M (-s))) s :=
        (hH (-s)).scomp s (hasDerivAt_neg s)
      refine hcomp.congr_deriv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [H', M', map_neg]
    have h0' : H' (-t₀) = 0 := by simp [H', h0]
    have hres := mat3_sylvester_ode_unique_right hM' hH' (neg_le_neg hle) h0'
    simpa [H'] using hres

private lemma hasDerivAt_adjoint {f : ℝ → Mat3} {f' : Mat3} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).adjoint) f'.adjoint t := by
  let adjL : Mat3 →L[ℝ] Mat3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => A.adjoint
        map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A => by simp }
  exact adjL.hasFDerivAt.comp_hasDerivAt t hf

private lemma frame_gram_conserved
    (M0 M1 G E : E2 → Mat3)
    (hM0 : ContDiff ℝ 2 M0) (hM1 : ContDiff ℝ 2 M1)
    (hG : ContDiff ℝ 2 G) (hE : ContDiff ℝ 2 E)
    (hE_d0 : ∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y)
    (hE_d1 : ∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y)
    (hG_d0 : ∀ y : E2, fderiv ℝ G y (basisVec2 0) = (M0 y).adjoint * G y + G y * M0 y)
    (hG_d1 : ∀ y : E2, fderiv ℝ G y (basisVec2 1) = (M1 y).adjoint * G y + G y * M1 y)
    (y₀ : E2) (hinit : (E y₀).adjoint * E y₀ = G y₀) :
    ∀ y : E2, (E y).adjoint * E y = G y := by
  let H : E2 → Mat3 := fun y => (E y).adjoint * E y - G y
  have hH0 : H y₀ = 0 := sub_eq_zero.mpr hinit
  have hH_du : ∀ u v : ℝ,
      HasDerivAt (fun s => H (toE2 s v))
        ((M0 (toE2 u v)).adjoint * H (toE2 u v) + H (toE2 u v) * M0 (toE2 u v)) u := by
    intro u v
    have hEd : HasDerivAt (fun s => E (toE2 s v)) (E (toE2 u v) * M0 (toE2 u v)) u := by
      have h1 := ((hE.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt u
        (hasDerivAt_toE2_fst u v)
      exact h1.congr_deriv (hE_d0 (toE2 u v))
    have hGd : HasDerivAt (fun s => G (toE2 s v))
        ((M0 (toE2 u v)).adjoint * G (toE2 u v) + G (toE2 u v) * M0 (toE2 u v)) u := by
      have h1 := ((hG.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt u
        (hasDerivAt_toE2_fst u v)
      exact h1.congr_deriv (hG_d0 (toE2 u v))
    have hd := ((hasDerivAt_adjoint hEd).fun_mul hEd).fun_sub hGd
    refine hd.congr_deriv ?_
    rw [clm_adjoint_mul]
    dsimp only [H]
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
    abel
  have hH_dv : ∀ u v : ℝ,
      HasDerivAt (fun t => H (toE2 u t))
        ((M1 (toE2 u v)).adjoint * H (toE2 u v) + H (toE2 u v) * M1 (toE2 u v)) v := by
    intro u v
    have hEd : HasDerivAt (fun t => E (toE2 u t)) (E (toE2 u v) * M1 (toE2 u v)) v := by
      have h1 := ((hE.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt v
        (hasDerivAt_toE2_snd u v)
      exact h1.congr_deriv (hE_d1 (toE2 u v))
    have hGd : HasDerivAt (fun t => G (toE2 u t))
        ((M1 (toE2 u v)).adjoint * G (toE2 u v) + G (toE2 u v) * M1 (toE2 u v)) v := by
      have h1 := ((hG.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt v
        (hasDerivAt_toE2_snd u v)
      exact h1.congr_deriv (hG_d1 (toE2 u v))
    have hd := ((hasDerivAt_adjoint hEd).fun_mul hEd).fun_sub hGd
    refine hd.congr_deriv ?_
    rw [clm_adjoint_mul]
    dsimp only [H]
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
    abel
  have hH_line : ∀ u : ℝ, H (toE2 u (y₀ 1)) = 0 :=
    mat3_sylvester_ode_unique
      (hM0.continuous.comp (continuous_toE2.comp (continuous_id.prodMk continuous_const)))
      (fun s => hH_du s (y₀ 1)) (y₀ 0) (by simpa [toE2_eta] using hH0)
  intro y
  have hHy : H (toE2 (y 0) (y 1)) = 0 :=
    mat3_sylvester_ode_unique
      (hM1.continuous.comp (continuous_toE2.comp (continuous_const.prodMk continuous_id)))
      (fun t => hH_dv (y 0) t) (y₀ 1) (hH_line (y 0)) (y 1)
  rw [toE2_eta] at hHy
  exact sub_eq_zero.mp hHy

private lemma poincare_integrate_R2 (e0 e1 : E2 → E3)
    (he0 : ContDiff ℝ 2 e0) (he1 : ContDiff ℝ 2 e1)
    (hcurl : ∀ y : E2, fderiv ℝ e0 y (basisVec2 1) = fderiv ℝ e1 y (basisVec2 0))
    (y₀ : E2) (x₀ : E3) :
    ∃ F : E2 → E3,
      ContDiff ℝ 3 F ∧
      F y₀ = x₀ ∧
      (∀ y : E2, fderiv ℝ F y (basisVec2 0) = e0 y) ∧
      (∀ y : E2, fderiv ℝ F y (basisVec2 1) = e1 y) := by
  let u₀ := y₀ 0
  let v₀ := y₀ 1
  let F : E2 → E3 := fun y =>
    x₀ + (∫ s in u₀..(y 0), e0 (toE2 s v₀)) + (∫ t in v₀..(y 1), e1 (toE2 (y 0) t))
  have hF_init : F y₀ = x₀ := by simp [F, u₀, v₀]
  have hF_dv : ∀ u v : ℝ, HasDerivAt (fun t => F (toE2 u t)) (e1 (toE2 u v)) v := by
    intro u v
    have hfun : (fun t => F (toE2 u t)) =
        fun t => (x₀ + ∫ s in u₀..u, e0 (toE2 s v₀)) + ∫ r in v₀..t, e1 (toE2 u r) := by
      funext t; simp [F, toE2_apply_zero, toE2_apply_one]
    rw [hfun]
    have hcont : Continuous (fun r => e1 (toE2 u r)) :=
      he1.continuous.comp (continuous_toE2.comp (continuous_const.prodMk continuous_id))
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable v₀ v)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 v))
      hcont.continuousAt).const_add _
  have hF_du : ∀ u v : ℝ, HasDerivAt (fun s => F (toE2 s v)) (e0 (toE2 u v)) u := by
    intro u v
    have hfun : (fun s => F (toE2 s v)) =
        fun s => (x₀ + ∫ r in u₀..s, e0 (toE2 r v₀)) + ∫ t in v₀..v, e1 (toE2 s t) := by
      funext s; simp [F, toE2_apply_zero, toE2_apply_one]
    rw [hfun]
    have hcont0 : Continuous (fun r => e0 (toE2 r v₀)) :=
      he0.continuous.comp (continuous_toE2.comp (continuous_id.prodMk continuous_const))
    have hd1 : HasDerivAt (fun s => x₀ + ∫ r in u₀..s, e0 (toE2 r v₀)) (e0 (toE2 u v₀)) u :=
      (intervalIntegral.integral_hasDerivAt_right
        (hcont0.intervalIntegrable u₀ u)
        (hcont0.stronglyMeasurableAtFilter volume (𝓝 u))
        hcont0.continuousAt).const_add x₀
    let G : ℝ → ℝ → E3 := fun s t => e1 (toE2 s t)
    let G' : ℝ → ℝ → E3 := fun s t => fderiv ℝ e1 (toE2 s t) (basisVec2 0)
    have hG_cont : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := he1.continuous.comp continuous_toE2
    have hG'_cont : Continuous (fun p : ℝ × ℝ => G' p.1 p.2) :=
      ((ContinuousLinearMap.apply ℝ E3 (basisVec2 0)).continuous.comp
        (he1.continuous_fderiv (by norm_num))).comp continuous_toE2
    obtain ⟨K, hK⟩ := ((isCompact_Icc (a := u - 1) (b := u + 1)).prod
      (isCompact_uIcc (a := v₀) (b := v))).exists_bound_of_continuousOn hG'_cont.continuousOn
    have hd2_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (x₀ := u) (a := v₀) (b := v) (μ := volume)
      (s := Set.Ioo (u - 1) (u + 1)) (bound := fun _ => max K 0)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun x =>
        (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v₀ v)
      ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht x hx =>
        (hK (x, t) ⟨⟨hx.1.le, hx.2.le⟩, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left K 0))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ x _ =>
        ((he1.differentiable (by norm_num) (toE2 x t)).hasFDerivAt).comp_hasDerivAt x
          (hasDerivAt_toE2_fst x t))
    have hftc : ∫ t in v₀..v, G' u t = e0 (toE2 u v) - e0 (toE2 u v₀) := by
      have hderiv_e0 : ∀ t ∈ Set.uIcc v₀ v,
          HasDerivAt (fun r => e0 (toE2 u r)) (G' u t) t := by
        intro t _
        have h1 := ((he0.differentiable (by norm_num) (toE2 u t)).hasFDerivAt).comp_hasDerivAt t
          (hasDerivAt_toE2_snd u t)
        exact h1.congr_deriv (hcurl (toE2 u t))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_e0
        ((hG'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v₀ v)
    have hsum := hd1.fun_add hd2_int.2
    refine hsum.congr_deriv ?_
    rw [hftc]
    abel
  have hF_fderiv : ∀ y : E2, HasFDerivAt F
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e1 y))) y := by
    intro y
    refine hasFDerivAt_of_continuous_partials (D0 := e0) (D1 := e1) y
      he0.continuous.continuousAt hF_du ?_
    simpa [toE2_eta] using hF_dv (y 0) (y 1)
  have hF_d0 : ∀ y : E2, fderiv ℝ F y (basisVec2 0) = e0 y := by
    intro y; rw [(hF_fderiv y).fderiv]; simp [basisVec2]
  have hF_d1 : ∀ y : E2, fderiv ℝ F y (basisVec2 1) = e1 y := by
    intro y; rw [(hF_fderiv y).fderiv]; simp [basisVec2]
  have hF_c3 : ContDiff ℝ 3 F := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => (hF_fderiv y).differentiableAt, by simp, fun v => ?_⟩
    have hfun : (fun x => fderiv ℝ F x v) = fun x => v 0 • e0 x + v 1 • e1 x := by
      funext x; rw [(hF_fderiv x).fderiv]; rfl
    rw [hfun]
    exact (he0.const_smul (v 0)).add (he1.const_smul (v 1))
  exact ⟨F, hF_c3, hF_init, hF_d0, hF_d1⟩

private lemma extChartAt_target_S2 (p : S2) :
    (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma mfderiv_extChartAt_symm_comp (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [extChartAt_target_S2]; trivial
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma christoffelInChart_symm
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k i j : Fin 2) (y : E2) :
    christoffelInChart p k i j y = christoffelInChart p k j i y := by
  unfold christoffelInChart
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsym : (fun z => metricInChart p z i j) = fun z => metricInChart p z j i := by
    funext z; simp only [metricInChart, Matrix.of_apply]; exact real_inner_comm _ _
  rw [hsym]
  ring

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_283568_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 _ _ B hB p₀ q₀ hq₀ x₀ L₀ n₀ hL₀_iso hn₀_norm hn₀_orth
  obtain ⟨hgw_c2, hgram_c2, hsff_sym, hgram_compat⟩ := h1 B hB p₀
  change ∀ (j : Fin 2) (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gwMat B p₀ j y r c) at hgw_c2
  change ∀ (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gramMat p₀ y r c) at hgram_c2
  change ∀ y : E2, sffInChart B p₀ y 0 1 = sffInChart B p₀ y 1 0 at hsff_sym
  change ∀ (j : Fin 2) (y : E2),
    Matrix.of (fun r c => partialDeriv2 (fun z => gramMat p₀ z r c) j y) =
      (gwMat B p₀ j y).transpose * gramMat p₀ y + gramMat p₀ y * gwMat B p₀ j y at hgram_compat
  have h2_gw : ∀ y : E2,
      Matrix.of (fun r c => partialDeriv2 (fun z => gwMat B p₀ 0 z r c) 1 y) -
      Matrix.of (fun r c => partialDeriv2 (fun z => gwMat B p₀ 1 z r c) 0 y) +
      gwMat B p₀ 1 y * gwMat B p₀ 0 y -
      gwMat B p₀ 0 y * gwMat B p₀ 1 y = 0 := h2 B hB p₀
  let e := extChartAt (𝓡 2) p₀
  have he_open : IsOpen e.source := isOpen_extChartAt_source p₀
  have he_tgt : e.target = Set.univ := extChartAt_target_S2 p₀
  have he_right : ∀ y : E2, e (e.symm y) = y := fun y => e.right_inv (by rw [he_tgt]; trivial)
  obtain ⟨y₀, rfl⟩ : ∃ y : E2, q₀ = e.symm y := ⟨e q₀, (e.left_inv hq₀).symm⟩
  let M0 : E2 → Mat3 := fun y => matToCLM (gwMat B p₀ 0 y)
  let M1 : E2 → Mat3 := fun y => matToCLM (gwMat B p₀ 1 y)
  let G : E2 → Mat3 := fun y => matToCLM (gramMat p₀ y)
  have hM0_c2 : ContDiff ℝ 2 M0 := matToCLM_contDiff (hgw_c2 0)
  have hM1_c2 : ContDiff ℝ 2 M1 := matToCLM_contDiff (hgw_c2 1)
  have hG_c2 : ContDiff ℝ 2 G := matToCLM_contDiff hgram_c2
  have hfrob : ∀ y : E2,
      fderiv ℝ M0 y (basisVec2 1) - fderiv ℝ M1 y (basisVec2 0) +
        M1 y * M0 y - M0 y * M1 y = 0 := by
    intro y
    rw [matToCLM_fderiv y (basisVec2 1) (fun r c => (hgw_c2 0 r c).differentiable (by norm_num) y),
      matToCLM_fderiv y (basisVec2 0) (fun r c => (hgw_c2 1 r c).differentiable (by norm_num) y)]
    dsimp only [M0, M1]
    rw [← matToCLM_mul, ← matToCLM_mul, ← matToCLM_sub, ← matToCLM_add, ← matToCLM_sub]
    exact (congr_arg matToCLM (h2_gw y)).trans matToCLM_zero
  let v₀ : Fin 2 → E3 := fun i => L₀ (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 i))
  let E₀ : Mat3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (v₀ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (v₀ 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight n₀
  have hE₀_0 : E₀ (basisVec3 0) = v₀ 0 := by simp [E₀, basisVec3]
  have hE₀_1 : E₀ (basisVec3 1) = v₀ 1 := by simp [E₀, basisVec3]
  have hE₀_2 : E₀ (basisVec3 2) = n₀ := by simp [E₀, basisVec3]
  have hE₀_gram : E₀.adjoint * E₀ = G y₀ := by
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℝ fun u => ?_
    have hu : u = ∑ i : Fin 3, u i • basisVec3 i := by
      ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    have hw : w = ∑ j : Fin 3, w j • basisVec3 j := by
      ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    rw [hu, hw]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congr_arg (fun r : ℝ => w j * (u i * r)) ?_
    change inner ℝ (basisVec3 i) (E₀.adjoint (E₀ (basisVec3 j))) =
      inner ℝ (basisVec3 i) (matToCLM (gramMat p₀ y₀) (basisVec3 j))
    rw [ContinuousLinearMap.adjoint_inner_right, matToCLM_inner_basis]
    have hinner_v : ∀ a b : Fin 2, inner ℝ (v₀ a) (v₀ b) = metricInChart p₀ y₀ a b := by
      intro a b; dsimp only [v₀]; rw [hL₀_iso]; rfl
    have hinner_vn : ∀ a : Fin 2, inner ℝ (v₀ a) n₀ = 0 := fun a => by
      rw [real_inner_comm]; exact hn₀_orth _
    have hinner_nv : ∀ a : Fin 2, inner ℝ n₀ (v₀ a) = 0 := fun a => hn₀_orth _
    have hinner_nn : inner ℝ n₀ n₀ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_norm]; norm_num
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hE₀_0, hE₀_1, hE₀_2, hinner_v, hinner_vn, hinner_nv, hinner_nn, gramMat, Matrix.of_apply] <;>
      rfl
  obtain ⟨E, hE_c2, hE_init, hE_d0, hE_d1⟩ :=
    h3 M0 M1 (hM0_c2.of_le (by norm_num)) (hM1_c2.of_le (by norm_num)) hfrob y₀ E₀
  have hG_d0 : ∀ y : E2, fderiv ℝ G y (basisVec2 0) = (M0 y).adjoint * G y + G y * M0 y := by
    intro y
    rw [matToCLM_fderiv y (basisVec2 0) (fun r c => (hgram_c2 r c).differentiable (by norm_num) y)]
    dsimp only [M0, G]
    rw [← matToCLM_transpose, ← matToCLM_mul, ← matToCLM_mul, ← matToCLM_add]
    exact congr_arg matToCLM (hgram_compat 0 y)
  have hG_d1 : ∀ y : E2, fderiv ℝ G y (basisVec2 1) = (M1 y).adjoint * G y + G y * M1 y := by
    intro y
    rw [matToCLM_fderiv y (basisVec2 1) (fun r c => (hgram_c2 r c).differentiable (by norm_num) y)]
    dsimp only [M1, G]
    rw [← matToCLM_transpose, ← matToCLM_mul, ← matToCLM_mul, ← matToCLM_add]
    exact congr_arg matToCLM (hgram_compat 1 y)
  have hE_gram : ∀ y : E2, (E y).adjoint * E y = G y :=
    frame_gram_conserved M0 M1 G E hM0_c2 hM1_c2 hG_c2 hE_c2 hE_d0 hE_d1 hG_d0 hG_d1 y₀
      (by rw [hE_init]; exact hE₀_gram)
  let e0 : E2 → E3 := fun y => E y (basisVec3 0)
  let e1 : E2 → E3 := fun y => E y (basisVec3 1)
  let N_E2 : E2 → E3 := fun y => E y (basisVec3 2)
  have he0_c2 : ContDiff ℝ 2 e0 :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec3 0)).contDiff.comp hE_c2
  have he1_c2 : ContDiff ℝ 2 e1 :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec3 1)).contDiff.comp hE_c2
  have hN_c2 : ContDiff ℝ 2 N_E2 :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec3 2)).contDiff.comp hE_c2
  have hcol_deriv : ∀ (k : Fin 3) (j : Fin 2) (y : E2),
      fderiv ℝ (fun z => E z (basisVec3 k)) y (basisVec2 j) =
        (E y * (if j = 0 then M0 y else M1 y)) (basisVec3 k) := by
    intro k j y
    have hcomp := ((ContinuousLinearMap.apply ℝ E3 (basisVec3 k)).hasFDerivAt.comp y
      ((hE_c2.differentiable (by norm_num) y).hasFDerivAt)).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ E3 (basisVec3 k)) ∘ E) y (basisVec2 j) = _
    rw [hcomp]
    change fderiv ℝ E y (basisVec2 j) (basisVec3 k) = _
    fin_cases j
    · simp [hE_d0 y]
    · simp [hE_d1 y]
  have hcurl : ∀ y : E2, fderiv ℝ e0 y (basisVec2 1) = fderiv ℝ e1 y (basisVec2 0) := by
    intro y
    change fderiv ℝ (fun z => E z (basisVec3 0)) y (basisVec2 1) =
      fderiv ℝ (fun z => E z (basisVec3 1)) y (basisVec2 0)
    rw [hcol_deriv 0 1 y, hcol_deriv 1 0 y]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    change E y (M1 y (basisVec3 0)) = E y (M0 y (basisVec3 1))
    congr 1
    dsimp only [M0, M1]
    rw [matToCLM_basis, matToCLM_basis]
    simp only [Fin.sum_univ_three, gwMat, Matrix.of_apply, Fin.isValue]
    rw [christoffelInChart_symm p₀ 0 0 1 y, christoffelInChart_symm p₀ 1 0 1 y, hsff_sym y]
  obtain ⟨F_E2, hF_c3, hF_init, hF_d0, hF_d1⟩ := poincare_integrate_R2 e0 e1 he0_c2 he1_c2 hcurl y₀ x₀
  let F_loc : S2 → E3 := fun p => F_E2 (e p)
  let N_loc : S2 → E3 := fun p => N_E2 (e p)
  have he_cinfty : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source := by
    simpa [e, extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 2) (x := p₀))
  have he_c1 : ContMDiffOn (𝓡 2) (𝓡 2) 1 e e.source :=
    he_cinfty.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hF_loc_c3 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F_loc e.source :=
    (contMDiff_iff_contDiff.mpr hF_c3).comp_contMDiffOn
      (he_cinfty.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))
  have hN_loc_c2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N_loc e.source :=
    (contMDiff_iff_contDiff.mpr hN_c2).comp_contMDiffOn
      (he_cinfty.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hdF_loc : ∀ p ∈ e.source, ∀ u : TangentSpace (𝓡 2) p,
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p u = w 0 • e0 (e p) + w 1 • e1 (e p) := by
    intro p hp u
    dsimp only
    have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) F_E2 (e p) (fderiv ℝ F_E2 (e p)) :=
      (hF_c3.differentiable (by norm_num) (e p)).hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) e p (mfderiv (𝓡 2) (𝓡 2) e p) :=
      ((he_c1.contMDiffAt (he_open.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := (h1.comp p h2).mfderiv
    change (mfderiv (𝓡 2) 𝓘(ℝ, E3) (F_E2 ∘ e) p) u = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
    have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := (toE2_eta w).symm
    change fderiv ℝ F_E2 (e p) w = w 0 • e0 (e p) + w 1 • e1 (e p)
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hF_d0 (e p), hF_d1 (e p)]
  have hdN_loc : ∀ p ∈ e.source, ∀ u : TangentSpace (𝓡 2) p,
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_loc p u =
        w 0 • (fderiv ℝ N_E2 (e p) (basisVec2 0)) +
        w 1 • (fderiv ℝ N_E2 (e p) (basisVec2 1)) := by
    intro p hp u
    dsimp only
    have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) N_E2 (e p) (fderiv ℝ N_E2 (e p)) :=
      (hN_c2.differentiable (by norm_num) (e p)).hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) e p (mfderiv (𝓡 2) (𝓡 2) e p) :=
      ((he_c1.contMDiffAt (he_open.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := (h1.comp p h2).mfderiv
    change (mfderiv (𝓡 2) 𝓘(ℝ, E3) (N_E2 ∘ e) p) u = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
    have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := (toE2_eta w).symm
    change fderiv ℝ N_E2 (e p) w =
      w 0 • (fderiv ℝ N_E2 (e p) (basisVec2 0)) + w 1 • (fderiv ℝ N_E2 (e p) (basisVec2 1))
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  have hinner_cols : ∀ (y : E2) (i j : Fin 3),
      inner ℝ (E y (basisVec3 i)) (E y (basisVec3 j)) = gramMat p₀ y i j := by
    intro y i j
    have hg := congr_arg (fun T : Mat3 => inner ℝ (basisVec3 i) (T (basisVec3 j))) (hE_gram y)
    change inner ℝ (basisVec3 i) ((E y).adjoint (E y (basisVec3 j))) =
      inner ℝ (basisVec3 i) (matToCLM (gramMat p₀ y) (basisVec3 j)) at hg
    rw [ContinuousLinearMap.adjoint_inner_right, matToCLM_inner_basis] at hg
    exact hg
  have htan_decomp : ∀ (y : E2) (v : TangentSpace (𝓡 2) (e.symm y)),
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
      v = w 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
          w 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := by
    intro y v
    dsimp only
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    have hrec : v = mfderiv (𝓡 2) (𝓡 2) e.symm y w :=
      (congr_arg (fun T => T v) (mfderiv_extChartAt_symm_comp p₀ y)).symm
    let T : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) (e.symm y) :=
      mfderiv (𝓡 2) (𝓡 2) e.symm y
    let b0 : TangentSpace (𝓡 2) y := basisVec2 0
    let b1 : TangentSpace (𝓡 2) y := basisVec2 1
    let wt : TangentSpace (𝓡 2) y := w
    have hw : wt = w 0 • b0 + w 1 • b1 := (toE2_eta w).symm
    calc v = T wt := hrec
      _ = T (w 0 • b0 + w 1 • b1) := congr_arg T hw
      _ = T (w 0 • b0) + T (w 1 • b1) := T.map_add (w 0 • b0) (w 1 • b1)
      _ = w 0 • T b0 + w 1 • T b1 :=
        congr_arg₂ (· + ·) (T.map_smul (w 0) b0) (T.map_smul (w 1) b1)
  refine ⟨F_loc, N_loc, hF_loc_c3, hN_loc_c2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp u v
    obtain ⟨y, rfl⟩ : ∃ y : E2, p = e.symm y := ⟨e p, (e.left_inv hp).symm⟩
    let wu : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) u
    let wv : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    have he0_eq : e0 (e (e.symm y)) = e0 y := congr_arg e0 (he_right y)
    have he1_eq : e1 (e (e.symm y)) = e1 y := congr_arg e1 (he_right y)
    have hdF_u : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc (e.symm y) u = wu 0 • e0 y + wu 1 • e1 y := by
      rw [hdF_loc (e.symm y) hp u, he0_eq, he1_eq]
    have hdF_v : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc (e.symm y) v = wv 0 • e0 y + wv 1 • e1 y := by
      rw [hdF_loc (e.symm y) hp v, he0_eq, he1_eq]
    rw [hdF_u, hdF_v]
    change inner ℝ (wu 0 • e0 y + wu 1 • e1 y) (wv 0 • e0 y + wv 1 • e1 y) = inner ℝ u v
    have h00 : inner ℝ (e0 y) (e0 y) = metricInChart p₀ y 0 0 := hinner_cols y 0 0
    have h01 : inner ℝ (e0 y) (e1 y) = metricInChart p₀ y 0 1 := hinner_cols y 0 1
    have h10 : inner ℝ (e1 y) (e0 y) = metricInChart p₀ y 1 0 := hinner_cols y 1 0
    have h11 : inner ℝ (e1 y) (e1 y) = metricInChart p₀ y 1 1 := hinner_cols y 1 1
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h00, h01, h10, h11]
    have hu_eq : u = wu 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
        wu 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := htan_decomp y u
    have hv_eq : v = wv 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
        wv 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := htan_decomp y v
    conv_rhs => rw [hu_eq, hv_eq]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    rfl
  · intro p hp
    refine ⟨?_, ?_⟩
    · have hnn : inner ℝ (N_E2 (e p)) (N_E2 (e p)) = 1 := hinner_cols (e p) 2 2
      rw [real_inner_self_eq_norm_sq] at hnn
      have hpos : 0 ≤ ‖N_loc p‖ := norm_nonneg _
      nlinarith
    · intro v
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p v
      have hdF_v : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p v = w 0 • e0 (e p) + w 1 • e1 (e p) :=
        hdF_loc p hp v
      rw [hdF_v]
      have h20 : inner ℝ (N_E2 (e p)) (e0 (e p)) = 0 := hinner_cols (e p) 2 0
      have h21 : inner ℝ (N_E2 (e p)) (e1 (e p)) = 0 := hinner_cols (e p) 2 1
      change inner ℝ (N_E2 (e p)) (w 0 • e0 (e p) + w 1 • e1 (e p)) = 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h20, h21]
      ring
  · intro p hp v
    obtain ⟨y, rfl⟩ : ∃ y : E2, p = e.symm y := ⟨e p, (e.left_inv hp).symm⟩
    rw [hdN_loc (e.symm y) hp v, hdF_loc (e.symm y) hp (B (e.symm y) v)]
    have he0_eq : e0 (e (e.symm y)) = e0 y := congr_arg e0 (he_right y)
    have he1_eq : e1 (e (e.symm y)) = e1 y := congr_arg e1 (he_right y)
    have hdN_eq : fderiv ℝ N_E2 (e (e.symm y)) = fderiv ℝ N_E2 y :=
      congr_arg (fderiv ℝ N_E2) (he_right y)
    rw [he0_eq, he1_eq, hdN_eq]
    have hN0 : fderiv ℝ N_E2 y (basisVec2 0) =
        endomInChart B p₀ y 0 0 • e0 y + endomInChart B p₀ y 1 0 • e1 y := by
      have h := hcol_deriv 2 0 y
      simp only [↓reduceIte] at h
      change _ = E y (M0 y (basisVec3 2)) at h
      rw [h]; dsimp only [M0]; rw [matToCLM_basis, map_sum]
      simp [Fin.sum_univ_three, gwMat, map_smul, e0, e1]
    have hN1 : fderiv ℝ N_E2 y (basisVec2 1) =
        endomInChart B p₀ y 0 1 • e0 y + endomInChart B p₀ y 1 1 • e1 y := by
      have h := hcol_deriv 2 1 y
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at h
      change _ = E y (M1 y (basisVec3 2)) at h
      rw [h]; dsimp only [M1]; rw [matToCLM_basis, map_sum]
      simp [Fin.sum_univ_three, gwMat, map_smul, e0, e1]
    rw [hN0, hN1]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    let Bw : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (B (e.symm y) v)
    have hBw : ∀ k : Fin 2, Bw k =
        endomInChart B p₀ y k 0 * w 0 + endomInChart B p₀ y k 1 * w 1 := by
      intro k
      have hv_eq : v = w 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
          w 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := htan_decomp y v
      dsimp only [Bw]
      rw [hv_eq, map_add (B (e.symm y)), map_smul (B (e.symm y)), map_smul (B (e.symm y)),
        map_add (mfderiv (𝓡 2) (𝓡 2) e (e.symm y)),
        map_smul (mfderiv (𝓡 2) (𝓡 2) e (e.symm y)),
        map_smul (mfderiv (𝓡 2) (𝓡 2) e (e.symm y))]
      change w 0 * endomInChart B p₀ y k 0 + w 1 * endomInChart B p₀ y k 1 =
        endomInChart B p₀ y k 0 * w 0 + endomInChart B p₀ y k 1 * w 1
      ring
    change w 0 • (endomInChart B p₀ y 0 0 • e0 y + endomInChart B p₀ y 1 0 • e1 y) +
        w 1 • (endomInChart B p₀ y 0 1 • e0 y + endomInChart B p₀ y 1 1 • e1 y) =
      Bw 0 • e0 y + Bw 1 • e1 y
    rw [hBw 0, hBw 1]
    simp only [smul_add, add_smul, smul_smul]
    have hc0 : w 0 * endomInChart B p₀ y 0 0 = endomInChart B p₀ y 0 0 * w 0 := mul_comm _ _
    have hc1 : w 0 * endomInChart B p₀ y 1 0 = endomInChart B p₀ y 1 0 * w 0 := mul_comm _ _
    have hc2 : w 1 * endomInChart B p₀ y 0 1 = endomInChart B p₀ y 0 1 * w 1 := mul_comm _ _
    have hc3 : w 1 * endomInChart B p₀ y 1 1 = endomInChart B p₀ y 1 1 * w 1 := mul_comm _ _
    rw [hc0, hc1, hc2, hc3]
    abel
  · change F_E2 (e (e.symm y₀)) = x₀
    rw [he_right y₀, hF_init]
  · intro v
    rw [hdF_loc (e.symm y₀) hq₀ v]
    have he0_y0 : e0 (e (e.symm y₀)) = v₀ 0 := by
      rw [he_right y₀]; change E y₀ (basisVec3 0) = v₀ 0; rw [hE_init, hE₀_0]
    have he1_y0 : e1 (e (e.symm y₀)) = v₀ 1 := by
      rw [he_right y₀]; change E y₀ (basisVec3 1) = v₀ 1; rw [hE_init, hE₀_1]
    rw [he0_y0, he1_y0]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y₀) v
    have hv_eq : v = w 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 0) +
        w 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 1) := htan_decomp y₀ v
    change w 0 • L₀ (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 0)) +
      w 1 • L₀ (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 1)) = L₀ v
    rw [hv_eq, map_add L₀, map_smul L₀, map_smul L₀]
  · change E (e (e.symm y₀)) (basisVec3 2) = n₀
    rw [he_right y₀, hE_init, hE₀_2]

end OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1
