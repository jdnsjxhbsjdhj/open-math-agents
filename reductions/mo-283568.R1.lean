import OMAStatements.S_mo_283568
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568` (Intrinsic vs Extrinsic geometry of convex surfaces).

We decompose the main theorem into four geometric and analytic pillars:
- `H1`: Existence of the extrinsic shape operator `B` satisfying Gauss-Codazzi (`IsIntrinsicShapeOperator B`).
- `H2`: Global rigidity / uniqueness of solutions to `IsIntrinsicShapeOperator` (Bonnet + Sacksteder + Pogorelov).
- `H3`: Existence of an umbilic point for every `C²` self-adjoint endomorphism field on `S²`.
- `H4`: Uniform operator-norm convergence of `H⁴`-regularized polynomial minimizers `polyShapeOp (A n)` to `B`.

Inside this reduction file we prove all remaining parts unconditionally:
1. Existence of `(n + 1)⁻¹`-approximate minimizers at every degree `n` (via positivity of `codazziNormSq`,
   `residualObj`, and `tensorH4NormSq`).
2. Uniform convergence of the umbilic defect `umbilicDefect (polyShapeOp (A n))` to `umbilicDefect B`.
3. Convergence of approximate minimizers of `umbilicDefect (polyShapeOp (A n))` to `umbilicSet B`.
4. Eventual sublevel bracketing `umbilicSet B ⊆ {f_n ≤ ε} ⊆ {f ≤ 2ε}`.
-/

namespace OMA.R_mo_283568_R1

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1: Every smooth closed convex surface `(S², g) ↪ ℝ³` admits an extrinsic shape operator `B`
that satisfies the intrinsic Gauss-Codazzi-positivity characterization. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3),
    IsSmoothConvexEmbedding K F →
    ∃ B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsExtrinsicShapeOperator K F B ∧ IsIntrinsicShapeOperator B

/-- Pillar 2: For any smooth convex surface metric on `S²`, the intrinsic Gauss-Codazzi-positivity
shape operator is unique. -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3),
    IsSmoothConvexEmbedding K F →
    ∀ B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsIntrinsicShapeOperator B → IsIntrinsicShapeOperator B' → B' = B

/-- Pillar 3: Every `C²`, `g`-self-adjoint endomorphism field on `TS²` has at least one umbilic point. -/
def H3 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsC2Endom B → IsSelfAdjointEndom B → (umbilicSet B).Nonempty

/-- Pillar 4: Every sequence of `(n + 1)⁻¹`-approximate minimizers of the `H⁴(g₀)`-regularized
Gauss-Codazzi-positivity objective yields shape operators converging uniformly to `B`. -/
def H4 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3)
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsSmoothConvexEmbedding K F →
    IsExtrinsicShapeOperator K F B →
    IsIntrinsicShapeOperator B →
    (∀ B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsIntrinsicShapeOperator B' → B' = B) →
    ∀ A : ℕ → Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
      (∀ n : ℕ, IsApproxMinimizer n (A n)) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
        ‖polyShapeOp (A n) p - B p‖ < ε

section Helpers

private lemma mfderiv_extChartAt_comp_symm (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma mfderiv_extChartAt_symm_comp (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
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

private lemma regularizedObj_nonneg
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (n : ℕ) (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ)) :
    0 ≤ regularizedObj n A := by
  unfold regularizedObj
  have h1 : 0 ≤ residualObj A := by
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
  have h2 : 0 ≤ tensorH4NormSq A := by
    unfold tensorH4NormSq
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    unfold sphereH4NormSq
    refine MeasureTheory.integral_nonneg fun _ => ?_
    positivity
  have h3 : 0 ≤ ((n + 1 : ℝ)⁻¹) := by positivity
  linarith [mul_nonneg h3 h2]

private lemma exists_isApproxMinimizer
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (n : ℕ) :
    ∃ A₀ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ), IsApproxMinimizer n A₀ := by
  set S : Set ℝ :=
    {r : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
      IsPolySym3 n A ∧ r = regularizedObj n A}
  have hne : S.Nonempty := by
    refine ⟨regularizedObj n 0, 0, ⟨?_, ?_⟩, rfl⟩
    · ext i j; simp
    · intro i j; simp
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨A, -, rfl⟩
    exact regularizedObj_nonneg n A
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  have hlt : sInf S < sInf S + (n + 1 : ℝ)⁻¹ := lt_add_of_pos_right _ hpos
  obtain ⟨r, ⟨A₀, hA₀, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨A₀, hA₀, le_of_lt hr⟩

private noncomputable def chartBasis (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  let e := extChartAt (𝓡 2) p
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd := mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
  have hcomp1 : dFwd.comp dInv = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) :=
    mfderiv_extChartAt_comp_symm p hy
  have hcomp2 : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) (e.symm y)) :=
    mfderiv_extChartAt_symm_comp p hy
  let equiv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (e.symm y) :=
    { toFun := dInv
      map_add' := map_add dInv
      map_smul' := map_smul dInv
      invFun := dFwd
      left_inv := fun v => congr_arg (fun f => f v) hcomp1
      right_inv := fun v => congr_arg (fun f => f v) hcomp2 }
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map equiv

private lemma endomInChart_eq_toMatrix
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    endomInChart B p y =
      LinearMap.toMatrix (chartBasis p hy) (chartBasis p hy)
        (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  ext k j
  simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, chartBasis,
    Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    basisVec2, ContinuousLinearMap.coe_coe]
  rfl

private lemma endomInChart_trace_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).trace =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y))
        (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, ← LinearMap.trace_eq_matrix_trace ℝ (chartBasis p hy)]

private lemma endomInChart_det_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).det =
      LinearMap.det (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, LinearMap.det_toMatrix]

private lemma trace_endom_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q₁ q₂ : S2} (h : q₁ = q₂) :
    LinearMap.trace ℝ (TangentSpace (𝓡 2) q₁) (B q₁).toLinearMap =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) q₂) (B q₂).toLinearMap := by
  subst h; rfl

private lemma det_endom_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q₁ q₂ : S2} (h : q₁ = q₂) :
    LinearMap.det (B q₁).toLinearMap = LinearMap.det (B q₂).toLinearMap := by
  subst h; rfl

private lemma finrank_tangentSpace_S2 (p : S2) :
    Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
  show Module.finrank ℝ E2 = 2
  simp [E2]

private noncomputable def orthoBasisAt
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr (finrank_tangentSpace_S2 p))

private lemma orthoMatrix_entry_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] {p : S2}
    (T : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (i j : Fin 2) :
    LinearMap.toMatrix (orthoBasisAt p).toBasis (orthoBasisAt p).toBasis T.toLinearMap i j =
      inner ℝ (orthoBasisAt p i) (T (orthoBasisAt p j)) := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe]

private lemma abs_sub_sqrt_le_sqrt_abs_sub (u v : ℝ) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  by_cases hu : 0 ≤ u
  · by_cases hv : 0 ≤ v
    · rw [← Real.sqrt_sq (abs_nonneg (Real.sqrt u - Real.sqrt v))]
      refine Real.sqrt_le_sqrt ?_
      rw [sq_abs]
      rcases le_total u v with huv | hvu
      · have hs : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
        rw [abs_of_nonpos (sub_nonpos.mpr huv)]
        have h1 : (Real.sqrt v - Real.sqrt u) ^ 2 ≤ (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
          nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
        have h2 : (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) = v - u := by
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
        nlinarith
      · have hs : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt hvu
        rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
        have h1 : (Real.sqrt u - Real.sqrt v) ^ 2 ≤ (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) := by
          nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
        have h2 : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
        nlinarith
    · push Not at hv
      rw [Real.sqrt_eq_zero_of_nonpos hv.le, sub_zero, abs_of_nonneg (Real.sqrt_nonneg u)]
      refine Real.sqrt_le_sqrt ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
  · push Not at hu
    by_cases hv : 0 ≤ v
    · rw [Real.sqrt_eq_zero_of_nonpos hu.le, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg v)]
      refine Real.sqrt_le_sqrt ?_
      rw [abs_of_nonpos (by linarith)]
      linarith
    · push Not at hv
      rw [Real.sqrt_eq_zero_of_nonpos hu.le, Real.sqrt_eq_zero_of_nonpos hv.le, sub_self, abs_zero]
      exact Real.sqrt_nonneg _

private lemma abs_sub_umbilicDefect_le
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (T₁ T₂ : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) :
    |umbilicDefect T₁ p - umbilicDefect T₂ p| ≤
      Real.sqrt (6 * (‖T₁ p‖ + ‖T₂ p‖) * ‖T₁ p - T₂ p‖) := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M₁ := LinearMap.toMatrix ob.toBasis ob.toBasis (T₁ p).toLinearMap
  set M₂ := LinearMap.toMatrix ob.toBasis ob.toBasis (T₂ p).toLinearMap
  have htr₁ : (endomInChart T₁ p (extChartAt (𝓡 2) p p)).trace = M₁.trace := by
    rw [endomInChart_trace_eq T₁ p hy, trace_endom_congr T₁ hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have htr₂ : (endomInChart T₂ p (extChartAt (𝓡 2) p p)).trace = M₂.trace := by
    rw [endomInChart_trace_eq T₂ p hy, trace_endom_congr T₂ hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet₁ : (endomInChart T₁ p (extChartAt (𝓡 2) p p)).det = M₁.det := by
    rw [endomInChart_det_eq T₁ p hy, det_endom_congr T₁ hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hdet₂ : (endomInChart T₂ p (extChartAt (𝓡 2) p p)).det = M₂.det := by
    rw [endomInChart_det_eq T₂ p hy, det_endom_congr T₂ hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hentry₁ : ∀ i j : Fin 2, |M₁ i j| ≤ ‖T₁ p‖ := by
    intro i j
    rw [show M₁ i j = inner ℝ (ob i) (T₁ p (ob j)) from orthoMatrix_entry_eq (T₁ p) i j]
    calc |inner ℝ (ob i) (T₁ p (ob j))|
        ≤ ‖ob i‖ * ‖T₁ p (ob j)‖ := abs_real_inner_le_norm _ _
      _ = ‖T₁ p (ob j)‖ := by rw [ob.norm_eq_one i, one_mul]
      _ ≤ ‖T₁ p‖ * ‖ob j‖ := (T₁ p).le_opNorm (ob j)
      _ = ‖T₁ p‖ := by rw [ob.norm_eq_one j, mul_one]
  have hentry₂ : ∀ i j : Fin 2, |M₂ i j| ≤ ‖T₂ p‖ := by
    intro i j
    rw [show M₂ i j = inner ℝ (ob i) (T₂ p (ob j)) from orthoMatrix_entry_eq (T₂ p) i j]
    calc |inner ℝ (ob i) (T₂ p (ob j))|
        ≤ ‖ob i‖ * ‖T₂ p (ob j)‖ := abs_real_inner_le_norm _ _
      _ = ‖T₂ p (ob j)‖ := by rw [ob.norm_eq_one i, one_mul]
      _ ≤ ‖T₂ p‖ * ‖ob j‖ := (T₂ p).le_opNorm (ob j)
      _ = ‖T₂ p‖ := by rw [ob.norm_eq_one j, mul_one]
  have hdiff : ∀ i j : Fin 2, |M₁ i j - M₂ i j| ≤ ‖T₁ p - T₂ p‖ := by
    intro i j
    have heq : M₁ i j - M₂ i j = inner ℝ (ob i) ((T₁ p - T₂ p) (ob j)) := by
      rw [show M₁ i j = inner ℝ (ob i) (T₁ p (ob j)) from orthoMatrix_entry_eq (T₁ p) i j,
          show M₂ i j = inner ℝ (ob i) (T₂ p (ob j)) from orthoMatrix_entry_eq (T₂ p) i j,
          ContinuousLinearMap.sub_apply, inner_sub_right]
    rw [heq]
    calc |inner ℝ (ob i) ((T₁ p - T₂ p) (ob j))|
        ≤ ‖ob i‖ * ‖(T₁ p - T₂ p) (ob j)‖ := abs_real_inner_le_norm _ _
      _ = ‖(T₁ p - T₂ p) (ob j)‖ := by rw [ob.norm_eq_one i, one_mul]
      _ ≤ ‖T₁ p - T₂ p‖ * ‖ob j‖ := (T₁ p - T₂ p).le_opNorm (ob j)
      _ = ‖T₁ p - T₂ p‖ := by rw [ob.norm_eq_one j, mul_one]
  unfold umbilicDefect
  simp only [htr₁, htr₂, hdet₁, hdet₂]
  refine (abs_sub_sqrt_le_sqrt_abs_sub _ _).trans (Real.sqrt_le_sqrt ?_)
  have htr_abs₁ : |M₁.trace| ≤ 2 * ‖T₁ p‖ := by
    rw [Matrix.trace_fin_two]
    linarith [abs_add_le (M₁ 0 0) (M₁ 1 1), hentry₁ 0 0, hentry₁ 1 1]
  have htr_abs₂ : |M₂.trace| ≤ 2 * ‖T₂ p‖ := by
    rw [Matrix.trace_fin_two]
    linarith [abs_add_le (M₂ 0 0) (M₂ 1 1), hentry₂ 0 0, hentry₂ 1 1]
  have htr_diff : |M₁.trace - M₂.trace| ≤ 2 * ‖T₁ p - T₂ p‖ := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    have hsplit : M₁ 0 0 + M₁ 1 1 - (M₂ 0 0 + M₂ 1 1) = (M₁ 0 0 - M₂ 0 0) + (M₁ 1 1 - M₂ 1 1) := by ring
    rw [hsplit]
    linarith [abs_add_le (M₁ 0 0 - M₂ 0 0) (M₁ 1 1 - M₂ 1 1), hdiff 0 0, hdiff 1 1]
  have htr_sq : |M₁.trace ^ 2 - M₂.trace ^ 2| ≤ 4 * (‖T₁ p‖ + ‖T₂ p‖) * ‖T₁ p - T₂ p‖ := by
    have hfac : M₁.trace ^ 2 - M₂.trace ^ 2 = (M₁.trace + M₂.trace) * (M₁.trace - M₂.trace) := by ring
    rw [hfac, abs_mul]
    have hsum : |M₁.trace + M₂.trace| ≤ 2 * (‖T₁ p‖ + ‖T₂ p‖) := by
      linarith [abs_add_le M₁.trace M₂.trace]
    nlinarith [abs_nonneg (M₁.trace + M₂.trace), abs_nonneg (M₁.trace - M₂.trace),
      norm_nonneg (T₁ p), norm_nonneg (T₂ p), norm_nonneg (T₁ p - T₂ p)]
  have hdet_diff : |M₁.det - M₂.det| ≤ 2 * (‖T₁ p‖ + ‖T₂ p‖) * ‖T₁ p - T₂ p‖ := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    have hsplit : M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 - (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0) =
        ((M₁ 0 0 - M₂ 0 0) * M₁ 1 1 + M₂ 0 0 * (M₁ 1 1 - M₂ 1 1)) +
        (-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0 - M₂ 0 1 * (M₁ 1 0 - M₂ 1 0)) := by ring
    rw [hsplit]
    have t1 : |(M₁ 0 0 - M₂ 0 0) * M₁ 1 1| ≤ ‖T₁ p - T₂ p‖ * ‖T₁ p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hdiff 0 0) (hentry₁ 1 1) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have t2 : |M₂ 0 0 * (M₁ 1 1 - M₂ 1 1)| ≤ ‖T₂ p‖ * ‖T₁ p - T₂ p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hentry₂ 0 0) (hdiff 1 1) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have t3 : |-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0| ≤ ‖T₁ p - T₂ p‖ * ‖T₁ p‖ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hdiff 0 1) (hentry₁ 1 0) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have t4 : |M₂ 0 1 * (M₁ 1 0 - M₂ 1 0)| ≤ ‖T₂ p‖ * ‖T₁ p - T₂ p‖ := by
      rw [abs_mul]
      exact mul_le_mul (hentry₂ 0 1) (hdiff 1 0) (abs_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)
    have h12 := abs_add_le ((M₁ 0 0 - M₂ 0 0) * M₁ 1 1) (M₂ 0 0 * (M₁ 1 1 - M₂ 1 1))
    have h34 := abs_sub (-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0) (M₂ 0 1 * (M₁ 1 0 - M₂ 1 0))
    have hall := abs_add_le ((M₁ 0 0 - M₂ 0 0) * M₁ 1 1 + M₂ 0 0 * (M₁ 1 1 - M₂ 1 1))
      (-(M₁ 0 1 - M₂ 0 1) * M₁ 1 0 - M₂ 0 1 * (M₁ 1 0 - M₂ 1 0))
    linarith
  have hQ : |(M₁.trace ^ 2 - 4 * M₁.det) / 2 - (M₂.trace ^ 2 - 4 * M₂.det) / 2| ≤
      (|M₁.trace ^ 2 - M₂.trace ^ 2| + 4 * |M₁.det - M₂.det|) / 2 := by
    have hsplit : (M₁.trace ^ 2 - 4 * M₁.det) / 2 - (M₂.trace ^ 2 - 4 * M₂.det) / 2 =
        ((M₁.trace ^ 2 - M₂.trace ^ 2) - 4 * (M₁.det - M₂.det)) / 2 := by ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs := abs_sub (M₁.trace ^ 2 - M₂.trace ^ 2) (4 * (M₁.det - M₂.det))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hs
    linarith
  linarith

private lemma umbilicDefect_eq_zero_iff
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hSA : IsSelfAdjointEndom B) (p : S2) :
    umbilicDefect B p = 0 ↔ p ∈ umbilicSet B := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have htr : (endomInChart B p (extChartAt (𝓡 2) p p)).trace = M.trace := by
    rw [endomInChart_trace_eq B p hy, trace_endom_congr B hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = M.det := by
    rw [endomInChart_det_eq B p hy, det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hMsymm : M 0 1 = M 1 0 := by
    rw [show M 0 1 = inner ℝ (ob 0) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 0 1,
        show M 1 0 = inner ℝ (ob 1) (B p (ob 0)) from orthoMatrix_entry_eq (B p) 1 0]
    exact (hSA p (ob 0) (ob 1)).symm.trans (real_inner_comm _ _)
  have hdisc : (M.trace ^ 2 - 4 * M.det) / 2 = ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2) / 2 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, ← hMsymm]; ring
  unfold umbilicDefect
  simp only [htr, hdet, hdisc]
  have hnn : 0 ≤ ((M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1) ^ 2) / 2 := by positivity
  rw [Real.sqrt_eq_zero hnn]
  constructor
  · intro h0
    have hdiag : M 0 0 = M 1 1 := by nlinarith
    have hoff : M 0 1 = 0 := by nlinarith
    have hoff' : M 1 0 = 0 := by linarith
    refine ⟨M 0 0, ?_⟩
    ext v
    have hv : v = ob.repr v 0 • ob 0 + ob.repr v 1 • ob 1 := by
      have hsum := ob.sum_repr v
      rw [Fin.sum_univ_two] at hsum
      exact hsum.symm
    have hB0 : B p (ob 0) = M 0 0 • ob 0 := by
      have hs := ob.sum_repr (B p (ob 0))
      rw [Fin.sum_univ_two] at hs
      have c0 : ob.repr (B p (ob 0)) 0 = M 0 0 := by
        rw [OrthonormalBasis.repr_apply_apply]; exact (orthoMatrix_entry_eq (B p) 0 0).symm
      have c1 : ob.repr (B p (ob 0)) 1 = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (orthoMatrix_entry_eq (B p) 1 0).symm.trans hoff'
      rw [c0, c1, zero_smul, add_zero] at hs
      exact hs.symm
    have hB1 : B p (ob 1) = M 0 0 • ob 1 := by
      have hs := ob.sum_repr (B p (ob 1))
      rw [Fin.sum_univ_two] at hs
      have c0 : ob.repr (B p (ob 1)) 0 = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (orthoMatrix_entry_eq (B p) 0 1).symm.trans hoff
      have c1 : ob.repr (B p (ob 1)) 1 = M 0 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        exact (orthoMatrix_entry_eq (B p) 1 1).symm.trans hdiag.symm
      rw [c0, c1, zero_smul, zero_add] at hs
      exact hs.symm
    calc B p v = ob.repr v 0 • B p (ob 0) + ob.repr v 1 • B p (ob 1) := by
            conv_lhs => rw [hv]
            rw [map_add, map_smul, map_smul]
      _ = M 0 0 • (ob.repr v 0 • ob 0 + ob.repr v 1 • ob 1) := by
            rw [hB0, hB1, smul_add, smul_comm (ob.repr v 0), smul_comm (ob.repr v 1)]
      _ = (M 0 0 • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p)) v := by
            rw [← hv]; simp
  · rintro ⟨c, hc⟩
    have h00 : M 0 0 = c := by
      rw [show M 0 0 = inner ℝ (ob 0) (B p (ob 0)) from orthoMatrix_entry_eq (B p) 0 0,
        hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, ob.orthonormal.1 0]
      ring
    have h11 : M 1 1 = c := by
      rw [show M 1 1 = inner ℝ (ob 1) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 1 1,
        hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, ob.orthonormal.1 1]
      ring
    have h01 : M 0 1 = 0 := by
      rw [show M 0 1 = inner ℝ (ob 0) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 0 1,
        hc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        ob.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), mul_zero]
    rw [h00, h11, h01]
    ring

private lemma continuous_trace_and_det_of_isC2
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) :
    Continuous (fun p : S2 => (endomInChart B p (extChartAt (𝓡 2) p p)).trace) ∧
    Continuous (fun p : S2 => (endomInChart B p (extChartAt (𝓡 2) p p)).det) := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro p₀
    have hopen : (extChartAt (𝓡 2) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    have hcont_chart : ContinuousAt (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace) p₀ := by
      have h00 : ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0) p₀ := by
        have h1 : ContinuousOn (fun y => endomInChart B p₀ y 0 0) (extChartAt (𝓡 2) p₀).target :=
          (hC2 p₀ 0 0).continuousOn
        have h2 : ContinuousAt (fun y => endomInChart B p₀ y 0 0) (extChartAt (𝓡 2) p₀ p₀) :=
          h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
            ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
        exact h2.comp (continuousAt_extChartAt p₀)
      have h11 : ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1) p₀ := by
        have h1 : ContinuousOn (fun y => endomInChart B p₀ y 1 1) (extChartAt (𝓡 2) p₀).target :=
          (hC2 p₀ 1 1).continuousOn
        have h2 : ContinuousAt (fun y => endomInChart B p₀ y 1 1) (extChartAt (𝓡 2) p₀ p₀) :=
          h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
            ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
        exact h2.comp (continuousAt_extChartAt p₀)
      have heq : (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace) =
          (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0 +
            endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1) := by
        ext q; exact Matrix.trace_fin_two _
      rw [heq]
      exact h00.add h11
    refine hcont_chart.congr ?_
    filter_upwards [hopen] with q hq
    have h1 := endomInChart_trace_eq B p₀ ((extChartAt (𝓡 2) p₀).map_source hq)
    have h2 := endomInChart_trace_eq B q ((extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q))
    have hs1 : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q := (extChartAt (𝓡 2) p₀).left_inv hq
    have hs2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
      (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
    rw [h1, h2, trace_endom_congr B hs1, trace_endom_congr B hs2]
  · rw [continuous_iff_continuousAt]
    intro p₀
    have hopen : (extChartAt (𝓡 2) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
    have hcont_entry : ∀ k j : Fin 2,
        ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) k j) p₀ := by
      intro k j
      have h1 : ContinuousOn (fun y => endomInChart B p₀ y k j) (extChartAt (𝓡 2) p₀).target :=
        (hC2 p₀ k j).continuousOn
      have h2 : ContinuousAt (fun y => endomInChart B p₀ y k j) (extChartAt (𝓡 2) p₀ p₀) :=
        h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
          ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
      exact h2.comp (continuousAt_extChartAt p₀)
    have hcont_chart : ContinuousAt (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).det) p₀ := by
      have heq : (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).det) =
          (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0 *
              endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1 -
            endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 1 *
              endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 0) := by
        ext q; exact Matrix.det_fin_two _
      rw [heq]
      exact ((hcont_entry 0 0).mul (hcont_entry 1 1)).sub ((hcont_entry 0 1).mul (hcont_entry 1 0))
    refine hcont_chart.congr ?_
    filter_upwards [hopen] with q hq
    have h1 := endomInChart_det_eq B p₀ ((extChartAt (𝓡 2) p₀).map_source hq)
    have h2 := endomInChart_det_eq B q ((extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q))
    have hs1 : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q := (extChartAt (𝓡 2) p₀).left_inv hq
    have hs2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
      (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
    rw [h1, h2, det_endom_congr B hs1, det_endom_congr B hs2]

private lemma exists_opNorm_bound_of_isC2_selfAdjoint
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) (hSA : IsSelfAdjointEndom B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : S2, ‖B p‖ ≤ C := by
  obtain ⟨htr, hdet⟩ := continuous_trace_and_det_of_isC2 hC2
  let φ : S2 → ℝ := fun p =>
    (endomInChart B p (extChartAt (𝓡 2) p p)).trace ^ 2 -
      2 * (endomInChart B p (extChartAt (𝓡 2) p p)).det
  have hφ_cont : Continuous φ := (htr.pow 2).sub (continuous_const.mul hdet)
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨Real.sqrt (max C₀ 0), Real.sqrt_nonneg _, fun p => ?_⟩
  have hφ_le : φ p ≤ max C₀ 0 := (le_abs_self (φ p)).trans ((hC₀ p (Set.mem_univ p)).trans (le_max_left _ _))
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have htr_eq : (endomInChart B p (extChartAt (𝓡 2) p p)).trace = M.trace := by
    rw [endomInChart_trace_eq B p hy, trace_endom_congr B hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdet_eq : (endomInChart B p (extChartAt (𝓡 2) p p)).det = M.det := by
    rw [endomInChart_det_eq B p hy, det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  have hMsymm : M 0 1 = M 1 0 := by
    rw [show M 0 1 = inner ℝ (ob 0) (B p (ob 1)) from orthoMatrix_entry_eq (B p) 0 1,
        show M 1 0 = inner ℝ (ob 1) (B p (ob 0)) from orthoMatrix_entry_eq (B p) 1 0]
    exact (hSA p (ob 0) (ob 1)).symm.trans (real_inner_comm _ _)
  have hφ_eq : φ p = (M 0 0) ^ 2 + 2 * (M 0 1) ^ 2 + (M 1 1) ^ 2 := by
    dsimp only [φ]
    rw [htr_eq, hdet_eq, Matrix.trace_fin_two, Matrix.det_fin_two, ← hMsymm]
    ring
  refine ContinuousLinearMap.opNorm_le_bound (B p) (Real.sqrt_nonneg _) fun v => ?_
  have hv_norm : ‖v‖ ^ 2 = (ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2 := by
    have h1 := ob.repr.norm_map v
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hBv_norm : ‖B p v‖ ^ 2 = (ob.repr (B p v) 0) ^ 2 + (ob.repr (B p v) 1) ^ 2 := by
    have h1 := ob.repr.norm_map (B p v)
    rw [← h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoord : ∀ i : Fin 2, ob.repr (B p v) i = M i 0 * ob.repr v 0 + M i 1 * ob.repr v 1 := by
    intro i
    have hv_sum := ob.sum_repr v
    rw [Fin.sum_univ_two] at hv_sum
    have hBv : B p v = ob.repr v 0 • B p (ob 0) + ob.repr v 1 • B p (ob 1) := by
      conv_lhs => rw [← hv_sum]
      rw [map_add, map_smul, map_smul]
    rw [hBv, map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
    rw [← orthoMatrix_entry_eq (B p) i 0, ← orthoMatrix_entry_eq (B p) i 1]
    ring
  have hsq_bound : ‖B p v‖ ^ 2 ≤ (Real.sqrt (max C₀ 0) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right C₀ 0), hBv_norm, hv_norm, hcoord 0, hcoord 1]
    have hcs1 : (M 0 0 * ob.repr v 0 + M 0 1 * ob.repr v 1) ^ 2 ≤
        ((M 0 0) ^ 2 + (M 0 1) ^ 2) * ((ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2) := by
      nlinarith [sq_nonneg (M 0 0 * ob.repr v 1 - M 0 1 * ob.repr v 0)]
    have hcs2 : (M 1 0 * ob.repr v 0 + M 1 1 * ob.repr v 1) ^ 2 ≤
        ((M 1 0) ^ 2 + (M 1 1) ^ 2) * ((ob.repr v 0) ^ 2 + (ob.repr v 1) ^ 2) := by
      nlinarith [sq_nonneg (M 1 0 * ob.repr v 1 - M 1 1 * ob.repr v 0)]
    rw [← hMsymm] at hcs2 ⊢
    nlinarith [hφ_eq, hφ_le, sq_nonneg (ob.repr v 0), sq_nonneg (ob.repr v 1)]
  nlinarith [norm_nonneg (B p v), mul_nonneg (Real.sqrt_nonneg (max C₀ 0)) (norm_nonneg v)]

end Helpers

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_283568.main := by
  intro h1 h2 h3 h4 _ _ K F hF
  obtain ⟨B, hB_ext, hB_int⟩ := h1 K F hF
  have hB_uniq : ∀ B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p,
      IsIntrinsicShapeOperator B' → B' = B := fun B' hB' => h2 K F hF B B' hB_int hB'
  have hUmb : (umbilicSet B).Nonempty := h3 B hB_int.1 hB_int.2.1
  have hApprox : ∀ n : ℕ, ∃ A₀ : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℝ),
      IsApproxMinimizer n A₀ := fun n => exists_isApproxMinimizer n
  refine ⟨B, hB_ext, hB_int, hB_uniq, hUmb, hApprox, ?_⟩
  intro A hA
  have hUnifOp : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
      ‖polyShapeOp (A n) p - B p‖ < ε := h4 K F B hF hB_ext hB_int hB_uniq A hA
  obtain ⟨C, hC_nn, hB_bound⟩ := exists_opNorm_bound_of_isC2_selfAdjoint hB_int.1 hB_int.2.1
  have hUnifDef : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : S2,
      |umbilicDefect (polyShapeOp (A n)) p - umbilicDefect B p| < ε := by
    intro ε hε
    let δ : ℝ := min 1 (ε ^ 2 / (6 * (2 * C + 2)))
    have hδ_pos : 0 < δ := by
      refine lt_min zero_lt_one ?_
      have hden : 0 < 6 * (2 * C + 2) := by linarith
      exact div_pos (sq_pos_of_pos hε) hden
    obtain ⟨N, hN⟩ := hUnifOp δ hδ_pos
    refine ⟨N, fun n hn p => ?_⟩
    have hdiff : ‖polyShapeOp (A n) p - B p‖ < δ := hN n hn p
    have hdiff_lt1 : ‖polyShapeOp (A n) p - B p‖ < 1 := hdiff.trans_le (min_le_left _ _)
    have hAn_bound : ‖polyShapeOp (A n) p‖ ≤ C + 1 := by
      have htri := norm_sub_norm_le (polyShapeOp (A n) p) (B p)
      linarith [hB_bound p]
    have hsum_bound : ‖polyShapeOp (A n) p‖ + ‖B p‖ ≤ 2 * C + 1 := by linarith [hB_bound p]
    have hle := abs_sub_umbilicDefect_le (polyShapeOp (A n)) B p
    refine hle.trans_lt ?_
    rw [Real.sqrt_lt' hε]
    have hden : 0 < 6 * (2 * C + 2) := by linarith
    have hδ_le : δ ≤ ε ^ 2 / (6 * (2 * C + 2)) := min_le_right _ _
    have hmul : 6 * (‖polyShapeOp (A n) p‖ + ‖B p‖) * ‖polyShapeOp (A n) p - B p‖ <
        6 * (2 * C + 2) * δ := by
      have h1 : 6 * (‖polyShapeOp (A n) p‖ + ‖B p‖) < 6 * (2 * C + 2) := by linarith
      have h2 : 0 ≤ ‖polyShapeOp (A n) p‖ + ‖B p‖ := by positivity
      nlinarith
    calc 6 * (‖polyShapeOp (A n) p‖ + ‖B p‖) * ‖polyShapeOp (A n) p - B p‖
        < 6 * (2 * C + 2) * δ := hmul
      _ ≤ 6 * (2 * C + 2) * (ε ^ 2 / (6 * (2 * C + 2))) :=
          mul_le_mul_of_nonneg_left hδ_le hden.le
      _ = ε ^ 2 := mul_div_cancel₀ _ hden.ne'
  refine ⟨hUnifOp, hUnifDef, ?_, ?_⟩
  · intro x hx
    obtain ⟨p₀, hp₀⟩ := hUmb
    have hf_cont : Continuous (umbilicDefect B) := by
      obtain ⟨htr, hdet⟩ := continuous_trace_and_det_of_isC2 hB_int.1
      unfold umbilicDefect
      exact Continuous.sqrt (((htr.pow 2).sub (continuous_const.mul hdet)).div_const 2)
    have hfp₀ : umbilicDefect B p₀ = 0 := (umbilicDefect_eq_zero_iff hB_int.2.1 p₀).mpr hp₀
    have hfx_tendsto : Tendsto (fun n => umbilicDefect B (x n)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hUnifDef (ε / 3) (by linarith)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
      have hinv : (n + 1 : ℝ)⁻¹ < ε / 3 := by
        have hgt : 3 / ε < (n + 1 : ℝ) := by
          have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
          linarith
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [inv_lt_comm₀ hpos (by linarith : (0 : ℝ) < ε / 3)]
        have : (ε / 3)⁻¹ = 3 / ε := by field_simp
        rwa [this]
      have hbdd : BddBelow (Set.range (umbilicDefect (polyShapeOp (A n)))) :=
        ⟨0, by rintro _ ⟨q, rfl⟩; exact Real.sqrt_nonneg _⟩
      have hsInf_le : sInf (Set.range (umbilicDefect (polyShapeOp (A n)))) ≤
          umbilicDefect (polyShapeOp (A n)) p₀ := csInf_le hbdd ⟨p₀, rfl⟩
      have h1 := hN₁ n hn1 (x n)
      have h2 := hN₁ n hn1 p₀
      have h3 := hx n
      have hnn : 0 ≤ umbilicDefect B (x n) := Real.sqrt_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      rw [abs_lt] at h1 h2
      linarith
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let Kδ : Set S2 := {p : S2 | δ ≤ Metric.infDist p (umbilicSet B)}
    have hKδ_closed : IsClosed Kδ :=
      isClosed_le continuous_const (Metric.continuous_infDist_pt (umbilicSet B))
    have hKδ_compact : IsCompact Kδ := hKδ_closed.isCompact
    have hex_eta : ∃ η : ℝ, 0 < η ∧ ∀ p : S2, δ ≤ Metric.infDist p (umbilicSet B) → η ≤ umbilicDefect B p := by
      by_cases hne : Kδ.Nonempty
      · obtain ⟨q, hqK, hqMin⟩ := hKδ_compact.exists_isMinOn hne hf_cont.continuousOn
        have hq_pos : 0 < umbilicDefect B q := by
          have hnn : 0 ≤ umbilicDefect B q := Real.sqrt_nonneg _
          rcases hnn.lt_or_eq with hlt | heq
          · exact hlt
          · exfalso
            have hqU : q ∈ umbilicSet B := (umbilicDefect_eq_zero_iff hB_int.2.1 q).mp heq.symm
            have hdist0 : Metric.infDist q (umbilicSet B) = 0 := Metric.infDist_zero_of_mem hqU
            have hqδ : δ ≤ Metric.infDist q (umbilicSet B) := hqK
            linarith
        exact ⟨umbilicDefect B q, hq_pos, fun p hp => hqMin hp⟩
      · refine ⟨1, zero_lt_one, fun p hp => ?_⟩
        exact False.elim (hne ⟨p, hp⟩)
    obtain ⟨η, hη_pos, hη⟩ := hex_eta
    rw [Metric.tendsto_atTop] at hfx_tendsto
    obtain ⟨N, hN⟩ := hfx_tendsto η hη_pos
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    by_contra hge
    push Not at hge
    have h1 := hη (x n) hge
    have h2 := hN n hn
    have hnn : 0 ≤ umbilicDefect B (x n) := Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2
    linarith
  · intro ε hε
    obtain ⟨N, hN⟩ := hUnifDef ε hε
    refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
    · intro p hp
      have h0 : umbilicDefect B p = 0 := (umbilicDefect_eq_zero_iff hB_int.2.1 p).mpr hp
      have h1 := hN n hn p
      have hnn : 0 ≤ umbilicDefect (polyShapeOp (A n)) p := Real.sqrt_nonneg _
      rw [h0, sub_zero, abs_of_nonneg hnn] at h1
      exact h1.le
    · intro p hp
      have h1 := hN n hn p
      rw [abs_lt] at h1
      change umbilicDefect (polyShapeOp (A n)) p ≤ ε at hp
      change umbilicDefect B p ≤ 2 * ε
      linarith

end OMA.R_mo_283568_R1
