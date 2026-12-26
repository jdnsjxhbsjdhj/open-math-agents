import OMAReductions.R_mo_283568_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H4` (uniform convergence of regularized minimizers).

- `H1`: polynomial approximation with rate. The regularized objective has an `O(1/(n+1))` value
  at some admissible polynomial tensor of degree at most `n` (Jackson or Bernstein estimate).
- `H2`: scalar Sobolev compactness on the round sphere. An `H⁴(g₀)`-bounded sequence of
  polynomial functions has a subsequence that converges in `C¹` to a `C²` function.
- `H3`: transfer from ambient matrix entries to `(1,1)`-tensor fields in charts.
- `H4`: the Gauss-Codazzi-positivity equations are closed under this convergence.

The compactness argument (bounds for minimizers, extraction for the nine entries, uniqueness of
the limit, contradiction) is proved here.
-/

namespace OMA.R_mo_283568_R1_H4_R1

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-- Polynomial approximation with rate for the shape operator of a smooth convex surface. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3)
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsSmoothConvexEmbedding K F →
    IsExtrinsicShapeOperator K F B →
    IsIntrinsicShapeOperator B →
    ∃ C : ℝ, ∀ n : ℕ, ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
      IsPolySym3 n A ∧ regularizedObj n A ≤ C * (n + 1 : ℝ)⁻¹

/-- Scalar compactness: `H⁴(S²)` embeds compactly in `C¹`, with limits in `C²`. -/
def H2 : Prop :=
  ∀ (f : ℕ → S2 → ℝ) (C : ℝ),
    (∀ n : ℕ, ∃ P : MvPolynomial (Fin 3) ℝ, ∀ x : S2,
      f n x = MvPolynomial.eval (fun k => (x : E3) k) P) →
    (∀ n : ℕ, sphereH4NormSq (f n) ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : S2 → ℝ,
      ContDiffOn ℝ 2 (radialExtend u) {0}ᶜ ∧
      TendstoUniformly (fun n => f (φ n)) u atTop ∧
      ∀ (i : Fin 3) (x : S2),
        Tendsto (fun n => partialDeriv3 (radialExtend (f (φ n))) i (x : E3)) atTop
          (𝓝 (partialDeriv3 (radialExtend u) i (x : E3)))

/-- Convergence of ambient matrix entries gives convergence of `(1,1)`-tensor fields in charts. -/
def H3 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (T : Fin 3 → Fin 3 → S2 → ℝ),
    (∀ n : ℕ, (A n).IsSymm) →
    (∀ r s : Fin 3, ContDiffOn ℝ 2 (radialExtend (T r s)) {0}ᶜ) →
    (∀ r s : Fin 3, TendstoUniformly (fun n x => tangAmbientMatrix (A n) x r s) (T r s) atTop) →
    (∀ (r s i : Fin 3) (x : S2),
      Tendsto (fun n => partialDeriv3 (radialExtend (fun z => tangAmbientMatrix (A n) z r s))
        i (x : E3)) atTop (𝓝 (partialDeriv3 (radialExtend (T r s)) i (x : E3)))) →
    ∃ B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsC2Endom B' ∧ IsSelfAdjointEndom B' ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
        ‖polyShapeOp (A n) p - B' p‖ < ε) ∧
      ∀ (p : S2) (k j i : Fin 2),
        Tendsto (fun n => partialDeriv2 (fun y => endomInChart (polyShapeOp (A n)) p y k j) i
          (extChartAt (𝓡 2) p p)) atTop
          (𝓝 (partialDeriv2 (fun y => endomInChart B' p y k j) i (extChartAt (𝓡 2) p p)))

/-- The Gauss-Codazzi-positivity equations pass to `C¹` limits with vanishing residual. -/
def H4 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3)
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)),
    IsSmoothConvexEmbedding K F →
    IsExtrinsicShapeOperator K F B →
    IsIntrinsicShapeOperator B →
    (∀ n : ℕ, (A n).IsSymm) →
    IsC2Endom B' → IsSelfAdjointEndom B' →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
      ‖polyShapeOp (A n) p - B' p‖ < ε) →
    (∀ (p : S2) (k j i : Fin 2),
      Tendsto (fun n => partialDeriv2 (fun y => endomInChart (polyShapeOp (A n)) p y k j) i
        (extChartAt (𝓡 2) p p)) atTop
        (𝓝 (partialDeriv2 (fun y => endomInChart B' p y k j) i (extChartAt (𝓡 2) p p)))) →
    Tendsto (fun n => residualObj (A n)) atTop (𝓝 0) →
    IsIntrinsicShapeOperator B'

section Helpers

private lemma mfderiv_extChartAt_comp_symm (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma sum6_nonneg_of_posDef (g h : Matrix (Fin 2) (Fin 2) ℝ)
    (hg_symm : g 0 1 = g 1 0) (hg0 : 0 < g 0 0) (hg_det : 0 < g 0 0 * g 1 1 - g 0 1 * g 1 0)
    (hh_symm : h 0 1 = h 1 0) (hh0 : 0 < h 0 0) (hh_det : 0 < h 0 0 * h 1 1 - h 0 1 * h 1 0)
    (C : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
      g a b * h i i' * h j j' * C a i j * C b i' j' := by
  let α : Fin 2 → ℝ := ![ (g 0 0)⁻¹, (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g 0 0 ]
  let u : Fin 2 → Fin 2 → ℝ := ![ ![g 0 0, g 0 1], ![0, 1] ]
  let β : Fin 2 → ℝ := ![ (h 0 0)⁻¹, (h 0 0 * h 1 1 - h 0 1 * h 1 0) / h 0 0 ]
  let w : Fin 2 → Fin 2 → ℝ := ![ ![h 0 0, h 0 1], ![0, 1] ]
  have hg_eq : ∀ a b : Fin 2, g a b = ∑ r : Fin 2, α r * u r a * u r b := by
    intro a b
    match a, b with
    | 0, 0 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hg0.ne']; ring
    | 0, 1 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hg0.ne']; ring
    | 1, 0 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hg_symm]; field_simp [hg0.ne']; ring
    | 1, 1 =>
      simp only [α, u, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hg_symm]; field_simp [hg0.ne']; ring
  have hh_eq : ∀ i j : Fin 2, h i j = ∑ r : Fin 2, β r * w r i * w r j := by
    intro i j
    match i, j with
    | 0, 0 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hh0.ne']; ring
    | 0, 1 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hh0.ne']; ring
    | 1, 0 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hh_symm]; field_simp [hh0.ne']; ring
    | 1, 1 =>
      simp only [β, w, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hh_symm]; field_simp [hh0.ne']; ring
  have hα : ∀ r : Fin 2, 0 ≤ α r := by
    intro r; fin_cases r
    · simp [α]; exact hg0.le
    · simp [α]; exact div_nonneg hg_det.le hg0.le
  have hβ : ∀ r : Fin 2, 0 ≤ β r := by
    intro r; fin_cases r
    · simp [β]; exact hh0.le
    · simp [β]; exact div_nonneg hh_det.le hh0.le
  have hid :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ i' : Fin 2, ∑ j : Fin 2, ∑ j' : Fin 2,
        g a b * h i i' * h j j' * C a i j * C b i' j') =
      ∑ r1 : Fin 2, ∑ r2 : Fin 2, ∑ r3 : Fin 2,
        α r1 * β r2 * β r3 *
          (∑ a : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, u r1 a * w r2 i * w r3 j * C a i j) ^ 2 := by
    simp only [hg_eq, hh_eq, sq]
    simp only [Fin.sum_univ_two]
    ring
  rw [hid]
  refine Finset.sum_nonneg fun r1 _ => Finset.sum_nonneg fun r2 _ => Finset.sum_nonneg fun r3 _ => ?_
  have h1 := hα r1
  have h2 := hβ r2
  have h3 := hβ r3
  positivity

private lemma codazziNormSq_nonneg
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) :
    0 ≤ codazziNormSq B p := by
  unfold codazziNormSq
  set y := extChartAt (𝓡 2) p p
  set g := metricInChart p y
  set gInv := invMetricInChart p y
  have hy : y ∈ (extChartAt (𝓡 2) p).target := (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  set dInv := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y
  set dFwd := mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)
  have hcomp : dFwd.comp dInv = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) :=
    mfderiv_extChartAt_comp_symm p hy
  have hdInv_inj : Function.Injective dInv := by
    intro v1 v2 hv
    have h1 : dFwd (dInv v1) = v1 := congr_arg (fun f => f v1) hcomp
    have h2 : dFwd (dInv v2) = v2 := congr_arg (fun f => f v2) hcomp
    exact h1.symm.trans ((congr_arg dFwd hv).trans h2)
  set v0 := dInv (basisVec2 0)
  set v1 := dInv (basisVec2 1)
  have hg_symm : g 0 1 = g 1 0 := by
    simp only [g, metricInChart, Matrix.of_apply]
    exact real_inner_comm _ _
  have hv0_ne : v0 ≠ 0 := by
    intro h
    have := hdInv_inj (h.trans (map_zero dInv).symm)
    have h0 := congr_arg (fun v : E2 => v 0) this
    simp [basisVec2] at h0
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hg0 : 0 < g 0 0 := by
    simp only [g, metricInChart, Matrix.of_apply]
    exact real_inner_self_pos.mpr hv0_ne
  have hg_det : 0 < g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
      intro c hc
      let e0 : TangentSpace (𝓡 2) y := basisVec2 0
      let e1 : TangentSpace (𝓡 2) y := basisVec2 1
      have hsub : dInv (e1 - c • e0) = 0 := by
        rw [map_sub, map_smul]
        exact hc
      have hzero : e1 - c • e0 = 0 := hdInv_inj (hsub.trans (map_zero dInv).symm)
      have h1 := congr_arg (fun v : E2 => v 1) hzero
      have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
      simp only [basisVec2, EuclideanSpace.single_apply, Fin.isValue, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
      change (1 : ℝ) = 0 at h1'
      norm_num at h1'
    let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
    have hg0' : 0 < inner ℝ v0 v0 := hg0
    have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
    have hexp : inner ℝ (v1 - c • v0) (v1 - c • v0) =
        (inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v1 v0) / inner ℝ v0 v0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm v1 v0]
      simp only [conj_trivial, c]
      have hne : inner ℝ v0 v0 ≠ 0 := hg0'.ne'
      field_simp [hne]
      ring
    rw [hexp] at hpos
    have hmul := (div_pos_iff_of_pos_right hg0').mp hpos
    exact hmul
  have hdet_eq : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  have hgInv_eq : gInv = (g.det)⁻¹ • Matrix.adjugate g := by
    show g⁻¹ = (g.det)⁻¹ • Matrix.adjugate g
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hgInv_00 : gInv 0 0 = g 1 1 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hgInv_11 : gInv 1 1 = g 0 0 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hgInv_01 : gInv 0 1 = -g 0 1 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hgInv_10 : gInv 1 0 = -g 1 0 / g.det := by
    rw [hgInv_eq]
    simp [Matrix.adjugate_fin_two, div_eq_inv_mul]
  have hh_symm : gInv 0 1 = gInv 1 0 := by
    rw [hgInv_01, hgInv_10, hg_symm]
  have hg11_pos : 0 < g 1 1 := by
    have hsq : 0 ≤ g 0 1 * g 1 0 := by rw [hg_symm]; exact mul_self_nonneg _
    nlinarith
  have hh0 : 0 < gInv 0 0 := by
    rw [hgInv_00, hdet_eq]
    exact div_pos hg11_pos hg_det
  have hh_det : 0 < gInv 0 0 * gInv 1 1 - gInv 0 1 * gInv 1 0 := by
    rw [hgInv_00, hgInv_11, hgInv_01, hgInv_10]
    have hne : g.det ≠ 0 := by rw [hdet_eq]; exact hg_det.ne'
    have hcalc : g 1 1 / g.det * (g 0 0 / g.det) - -g 0 1 / g.det * (-g 1 0 / g.det) = (g.det)⁻¹ := by
      rw [hdet_eq] at hne ⊢
      field_simp [hne]
    rw [hcalc, hdet_eq]
    exact inv_pos.mpr hg_det
  exact sum6_nonneg_of_posDef g gInv hg_symm hg0 hg_det hh_symm hh0 hh_det
    (fun a i j => codazziInChart B p a i j y)

private lemma residualObj_nonneg
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) :
    0 ≤ residualObj A := by
  unfold residualObj
  refine MeasureTheory.integral_nonneg fun p => ?_
  refine mul_nonneg ?_ (Real.sqrt_nonneg _)
  have hc := codazziNormSq_nonneg (polyShapeOp A) p
  have hn : 0 ≤ negPartNormSq (polyShapeOp A) p := by
    unfold negPartNormSq
    positivity
  have hs : 0 ≤ ((endomInChart (polyShapeOp A) p (extChartAt (𝓡 2) p p)).det - gaussCurvature p) ^ 2 :=
    sq_nonneg _
  linarith

private lemma sphereH4NormSq_nonneg (f : S2 → ℝ) : 0 ≤ sphereH4NormSq f := by
  unfold sphereH4NormSq
  refine MeasureTheory.integral_nonneg fun _ => ?_
  positivity

private lemma tensorH4NormSq_nonneg
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) : 0 ≤ tensorH4NormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sphereH4NormSq_nonneg _

private lemma entry_le_tensor
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (r s : Fin 3) :
    sphereH4NormSq (fun x => tangAmbientMatrix A x r s) ≤ tensorH4NormSq A := by
  unfold tensorH4NormSq
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun r => ∑ s : Fin 3, sphereH4NormSq (fun x => tangAmbientMatrix A x r s))
    (fun _ _ => Finset.sum_nonneg fun _ _ => sphereH4NormSq_nonneg _) (Finset.mem_univ r))
  exact Finset.single_le_sum (f := fun s => sphereH4NormSq (fun x => tangAmbientMatrix A x r s))
    (fun _ _ => sphereH4NormSq_nonneg _) (Finset.mem_univ s)

private lemma tang_poly
    (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) (r s : Fin 3) :
    ∃ P : MvPolynomial (Fin 3) ℝ, ∀ x : S2,
      tangAmbientMatrix A x r s = MvPolynomial.eval (fun k => (x : E3) k) P := by
  let Q : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ) :=
    Matrix.of fun i j => (if i = j then 1 else 0) - MvPolynomial.X i * MvPolynomial.X j
  refine ⟨(Q * A * Q) r s, fun x => ?_⟩
  have hQ : ∀ i j, tangProj x i j = MvPolynomial.eval (fun k => (x : E3) k) (Q i j) := by
    intro i j
    simp only [tangProj, Q, Matrix.of_apply, map_sub, map_mul, MvPolynomial.eval_X]
    split_ifs <;> simp
  simp only [tangAmbientMatrix, Matrix.mul_apply, map_sum, map_mul, hQ, evalPolyMat,
    Matrix.of_apply]

private lemma extract (h2 : H2) {ι : Type} (S : Finset ι) (f : ι → ℕ → S2 → ℝ) (C : ℝ)
    (hP : ∀ a n, ∃ P : MvPolynomial (Fin 3) ℝ, ∀ x : S2,
      f a n x = MvPolynomial.eval (fun k => (x : E3) k) P)
    (hC : ∀ a n, sphereH4NormSq (f a n) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a ∈ S, ∃ u : S2 → ℝ,
      ContDiffOn ℝ 2 (radialExtend u) {0}ᶜ ∧
      TendstoUniformly (fun n => f a (φ n)) u atTop ∧
      ∀ (i : Fin 3) (x : S2),
        Tendsto (fun n => partialDeriv3 (radialExtend (f a (φ n))) i (x : E3)) atTop
          (𝓝 (partialDeriv3 (radialExtend u) i (x : E3))) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a S _ ih =>
    obtain ⟨φ, hφ, hS⟩ := ih
    obtain ⟨ψ, hψ, u, hu1, hu2, hu3⟩ :=
      h2 (fun n => f a (φ n)) C (fun n => hP a (φ n)) (fun n => hC a (φ n))
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨u, hu1, hu2, hu3⟩
    · obtain ⟨v, hv1, hv2, hv3⟩ := hS b hb
      refine ⟨v, hv1, ?_, fun i x => (hv3 i x).comp hψ.tendsto_atTop⟩
      intro U hU
      exact hψ.tendsto_atTop.eventually (hv2 U hU)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_283568_R1.H4 := by
  intro h1 h2 h3 h4 _ _ K F B hF hBe hBi hU A hA ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := h1 K F B hF hBe hBi
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℝ)⁻¹ := fun n => by positivity
  have hobj : ∀ n, regularizedObj n (A n) ≤ (C + 1) * (n + 1 : ℝ)⁻¹ := by
    intro n
    obtain ⟨A₀, hA₀, hle⟩ := hC n
    have hbdd : BddBelow {r : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
        IsPolySym3 n A ∧ r = regularizedObj n A} := by
      refine ⟨0, ?_⟩
      rintro r ⟨A', -, rfl⟩
      exact add_nonneg (residualObj_nonneg A') (mul_nonneg (hpos n).le (tensorH4NormSq_nonneg A'))
    have hinf : regularizedInf n ≤ regularizedObj n A₀ := csInf_le hbdd ⟨A₀, hA₀, rfl⟩
    have := (hA n).2
    linarith
  have hH4 : ∀ n, tensorH4NormSq (A n) ≤ C + 1 := by
    intro n
    have h := hobj n
    have hr := residualObj_nonneg (A n)
    unfold regularizedObj at h
    have h' : (n + 1 : ℝ)⁻¹ * tensorH4NormSq (A n) ≤ (n + 1 : ℝ)⁻¹ * (C + 1) := by linarith
    exact le_of_mul_le_mul_left h' (hpos n)
  have hres : ∀ n, residualObj (A n) ≤ (C + 1) * (n + 1 : ℝ)⁻¹ := by
    intro n
    have h := hobj n
    have hr := mul_nonneg (hpos n).le (tensorH4NormSq_nonneg (A n))
    unfold regularizedObj at h
    linarith
  have hres0 : Tendsto (fun n => residualObj (A n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => residualObj_nonneg (A n)) hres ?_
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C + 1)
    simpa [one_div] using h
  obtain ⟨θ, hθ, hbad⟩ : ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ n, ∃ p : S2,
      ε ≤ ‖polyShapeOp (A (θ n)) p - B p‖ := by
    have hf : ∃ᶠ n in atTop, ∃ p : S2, ε ≤ ‖polyShapeOp (A n) p - B p‖ := by
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hn, p, hp⟩ := hcon N
      exact ⟨n, hn, p, hp⟩
    exact extraction_of_frequently_atTop hf
  obtain ⟨φ, hφ, hlim⟩ := extract h2 (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun a n x => tangAmbientMatrix (A (θ n)) x a.1 a.2) (C + 1)
    (fun a n => tang_poly _ _ _) (fun a n => (entry_le_tensor _ _ _).trans (hH4 _))
  choose T hT1 hT2 hT3 using fun a => hlim a (Finset.mem_univ a)
  have hsymm : ∀ n, (A (θ (φ n))).IsSymm := fun n => (hA _).1.1
  obtain ⟨B', hB1, hB2, hB3, hB4⟩ := h3 (fun n => A (θ (φ n))) (fun r s => T (r, s)) hsymm
    (fun r s => hT1 (r, s)) (fun r s => hT2 (r, s)) (fun r s i x => hT3 (r, s) i x)
  have hB' : IsIntrinsicShapeOperator B' :=
    h4 K F B B' (fun n => A (θ (φ n))) hF hBe hBi hsymm hB1 hB2 hB3 hB4
      (hres0.comp (hθ.comp hφ).tendsto_atTop)
  have hEq := hU B' hB'
  obtain ⟨N, hN⟩ := hB3 ε hε
  obtain ⟨p, hp⟩ := hbad (φ N)
  have hlt := hN N le_rfl p
  rw [hEq] at hlt
  exact absurd hlt (not_lt.mpr hp)

end OMA.R_mo_283568_R1_H4_R1
