import OMAReductions.R_mo_283568_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H2.R1.H3` (Pogorelov global rigidity for C³ closed convex surfaces).

We decompose `OMA.R_mo_283568_R1_H2_R1.H3` into three classical differential-geometric pillars:
- `H1`: Existence of the `C²` outward unit normal `N` and `C¹` self-adjoint positive-semidefinite
  shape operator `B` satisfying the Weingarten, Gauss, and Codazzi equations for any `C³` convex
  isometric embedding `F : (S², g) → ∂K`.
- `H2`: Herglotz integral inequality on `S²`: for any two `C³` convex isometric embeddings of the
  same metric `g` with shape operators `B` and `B'`, `det(B' - B) = 0` pointwise everywhere on `S²`.
- `H3`: Ruling propagation across flat/parabolic regions `{K_g = 0}`: if `det(B' - B) = 0`
  everywhere and `B' = B` on `closure {K_g > 0}`, then `B' = B` everywhere on `S²`.

Inside this reduction file we prove unconditionally:
1. Pointwise equality on `{K_g > 0}` and its closure: for two `C¹` `g`-self-adjoint
   positive-semidefinite endomorphism fields with `det B = det B' = K_g` and `det(B' - B) = 0`,
   we have `B' p = B p` for every `p ∈ closure {q | 0 < K_g q}`.
2. Full Bonnet Uniqueness on connected `S²`: if two `C³` isometric immersions `F, F' : S² → ℝ³`
   with `C²` unit normals `N, N'` have the same shape operator `B' = B` everywhere on `S²`,
   then `F' p = R (F p) + v` for a constant ambient rigid motion `(R, v) ∈ O(3) × ℝ³`.
-/

namespace OMA.R_mo_283568_R1_H2_R1_H3_R1

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1: Every `C³` convex isometric embedding `F : (S², g) → ∂K` admits a `C²` outward unit
normal `N` and a `C¹` self-adjoint positive-semidefinite shape operator `B` satisfying the
Weingarten, Gauss, and Codazzi equations. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F → Function.Injective F → Set.range F = frontier K →
    (∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v) →
    ∃ (N : S2 → E3) (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
      ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N ∧
      (∀ p, ‖N p‖ = 1 ∧ (∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) ∧
        (∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0)) ∧
      (∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)) ∧
      (∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target) ∧
      IsSelfAdjointEndom B ∧ IsPosSemidefEndom B ∧
      (∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)

/-- Pillar 2 (Herglotz integral inequality): For any two `C³` convex isometric immersions of the
same metric `g` on `S²` with outward normals `N, N'` and shape operators `B, B'`, we have
`det(B' - B) = 0` everywhere on `S²`. -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K K' : Set E3) (F F' N N' : S2 → E3)
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    (interior K).Nonempty → (interior K').Nonempty →
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F → ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F' →
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N → ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N' →
    (∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v) →
    (∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v) →
    (∀ p, ‖N p‖ = 1 ∧ (∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) ∧
      (∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0)) →
    (∀ p, ‖N' p‖ = 1 ∧ (∀ v, inner ℝ (N' p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = 0) ∧
      (∀ x ∈ K', inner ℝ (x - F' p) (N' p) ≤ 0)) →
    (∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)) →
    (∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v)) →
    (∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target) →
    (∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B' p y k j) (extChartAt (𝓡 2) p).target) →
    IsSelfAdjointEndom B → IsPosSemidefEndom B →
    IsSelfAdjointEndom B' → IsPosSemidefEndom B' →
    (∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p) →
    (∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p) →
    ∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p) - endomInChart B p (extChartAt (𝓡 2) p p)).det = 0

/-- Pillar 3 (One-sided ruling propagation on `{K_g = 0}`): If `(F, N, B)` embeds `S²` onto the
frontier of a compact set `K` and `(F', N', B')` is a `C³` isometric immersion of the same metric
with `det(B' - B) = 0` everywhere and `B' = B` on `closure {K_g > 0}`, then `B' p = B p` at every
point `p` where `B p ≠ 0`. -/
def H3 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F F' N N' : S2 → E3)
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsCompact K → Function.Injective F → Set.range F = frontier K →
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F → ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F' →
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N → ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N' →
    (∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v) →
    (∀ p u v, inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v) →
    (∀ p, ‖N p‖ = 1 ∧ ∀ v, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) →
    (∀ p, ‖N' p‖ = 1 ∧ ∀ v, inner ℝ (N' p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = 0) →
    (∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v)) →
    (∀ p v, mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B' p v)) →
    (∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target) →
    (∀ p k j, ContDiffOn ℝ 1 (fun y => endomInChart B' p y k j) (extChartAt (𝓡 2) p).target) →
    IsSelfAdjointEndom B → IsPosSemidefEndom B →
    IsSelfAdjointEndom B' → IsPosSemidefEndom B' →
    (∀ p, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p) →
    (∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p) →
    (∀ p, (endomInChart B' p (extChartAt (𝓡 2) p p) - endomInChart B p (extChartAt (𝓡 2) p p)).det = 0) →
    (∀ p ∈ closure {q : S2 | 0 < gaussCurvature q}, B' p = B p) →
    ∀ p, B p ≠ 0 → B' p = B p

section Helpers

private lemma isConnected_S2 : IsConnected (Set.univ : Set S2) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hfin]
    norm_num
  have hc : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp hc
  exact isConnected_univ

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

private lemma endomInChart_det_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).det =
      LinearMap.det (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, LinearMap.det_toMatrix]

private lemma endomInChart_sub_det_eq
    (B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B' p y - endomInChart B p y).det =
      LinearMap.det (B' ((extChartAt (𝓡 2) p).symm y) - B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B' p hy, endomInChart_eq_toMatrix B p hy,
    ← map_sub, ← ContinuousLinearMap.coe_sub, LinearMap.det_toMatrix]

private lemma symm_posDef_eq_of_det_eq_and_det_sub_zero
    {M M' : Matrix (Fin 2) (Fin 2) ℝ}
    (hMs : M 0 1 = M 1 0) (hM's : M' 0 1 = M' 1 0)
    (hM0 : 0 ≤ M 0 0) (hM1 : 0 ≤ M 1 1)
    (hM'0 : 0 ≤ M' 0 0) (hM'1 : 0 ≤ M' 1 1)
    (hK : 0 < M.det) (hdet : M'.det = M.det)
    (hsub : (M' - M).det = 0) :
    M' = M := by
  set a := M 0 0
  set b := M 0 1
  set c := M 1 1
  set a' := M' 0 0
  set b' := M' 0 1
  set c' := M' 1 1
  set K := M.det
  have hKeq : a * c - b ^ 2 = K := by
    have := Matrix.det_fin_two M
    rw [← hMs] at this
    linarith [sq b]
  have hK'eq : a' * c' - b' ^ 2 = K := by
    have := Matrix.det_fin_two M'
    rw [← hM's, hdet] at this
    linarith [sq b']
  have hsub_eq : (a' - a) * (c' - c) - (b' - b) ^ 2 = 0 := by
    have := Matrix.det_fin_two (M' - M)
    simp only [Matrix.sub_apply] at this
    rw [← hMs, ← hM's] at this
    linarith [sq (b' - b)]
  have ha_pos : 0 < a := by
    rcases hM0.eq_or_lt with h0 | hpos
    · exfalso; have : 0 ≤ b ^ 2 := sq_nonneg b; nlinarith
    · exact hpos
  have ha'_pos : 0 < a' := by
    rcases hM'0.eq_or_lt with h0 | hpos
    · exfalso; have : 0 ≤ b' ^ 2 := sq_nonneg b'; nlinarith
    · exact hpos
  have hident : K * (a' - a) ^ 2 + (a' * b - a * b') ^ 2 = 0 := by
    have h1 : a' * c + a * c' - 2 * b * b' - 2 * K = 0 := by nlinarith
    calc K * (a' - a) ^ 2 + (a' * b - a * b') ^ 2
        = a' ^ 2 * (a * c - b ^ 2) + a ^ 2 * (a' * c' - b' ^ 2)
          - 2 * a * a' * K + (a' ^ 2 * b ^ 2 - 2 * a * a' * b * b' + a ^ 2 * b' ^ 2) := by
          rw [hKeq, hK'eq]; ring
      _ = a * a' * (a' * c + a * c' - 2 * b * b' - 2 * K) := by ring
      _ = 0 := by rw [h1, mul_zero]
  have ha_eq : a' = a := by
    have hsq1 : 0 ≤ (a' - a) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (a' * b - a * b') ^ 2 := sq_nonneg _
    have h0 : (a' - a) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp h0]
  have hb_eq : b' = b := by
    have hsq2 : (a' * b - a * b') ^ 2 = 0 := by nlinarith [sq_nonneg (a' - a)]
    have h0 : a' * b - a * b' = 0 := sq_eq_zero_iff.mp hsq2
    rw [ha_eq] at h0
    nlinarith
  have hc_eq : c' = c := by
    rw [ha_eq, hb_eq] at hK'eq
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha_eq
  · exact hb_eq
  · change M' 1 0 = M 1 0; rw [← hM's, ← hMs]; exact hb_eq
  · exact hc_eq

private lemma eq_at_pos_gaussCurvature
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    (hB_det : ∀ p : S2, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hB'_sa : IsSelfAdjointEndom B') (hB'_psd : IsPosSemidefEndom B')
    (hB'_det : ∀ p : S2, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hsub : ∀ p : S2,
      (endomInChart B' p (extChartAt (𝓡 2) p p) -
        endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    {p : S2} (hK : 0 < gaussCurvature p) :
    B' p = B p := by
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    show Module.finrank ℝ E2 = 2
    simp [E2]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr hfin)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  let M' : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix ob.toBasis ob.toBasis (B' p).toLinearMap
  have hM_entry : ∀ i j : Fin 2, M i j = inner ℝ (ob i) (B p (ob j)) := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hM'_entry : ∀ i j : Fin 2, M' i j = inner ℝ (ob i) (B' p (ob j)) := by
    intro i j
    simp only [M', LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.repr_apply_apply]
  have hMs : M 0 1 = M 1 0 := by
    rw [hM_entry, hM_entry, ← hB_sa p (ob 0) (ob 1), real_inner_comm]
  have hM's : M' 0 1 = M' 1 0 := by
    rw [hM'_entry, hM'_entry, ← hB'_sa p (ob 0) (ob 1), real_inner_comm]
  have hM0 : 0 ≤ M 0 0 := by rw [hM_entry, real_inner_comm]; exact hB_psd p (ob 0)
  have hM1 : 0 ≤ M 1 1 := by rw [hM_entry, real_inner_comm]; exact hB_psd p (ob 1)
  have hM'0 : 0 ≤ M' 0 0 := by rw [hM'_entry, real_inner_comm]; exact hB'_psd p (ob 0)
  have hM'1 : 0 ≤ M' 1 1 := by rw [hM'_entry, real_inner_comm]; exact hB'_psd p (ob 1)
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  have hM_det : M.det = gaussCurvature p := by
    rw [LinearMap.det_toMatrix, ← hB_det p, endomInChart_det_eq B p hy, hsymm]
  have hM'_det : M'.det = gaussCurvature p := by
    rw [LinearMap.det_toMatrix, ← hB'_det p, endomInChart_det_eq B' p hy, hsymm]
  have hsub_det : (M' - M).det = 0 := by
    have h1 : M' - M = LinearMap.toMatrix ob.toBasis ob.toBasis (B' p - B p).toLinearMap := by
      dsimp only [M, M']; rw [← map_sub, ← ContinuousLinearMap.coe_sub]
    rw [h1, LinearMap.det_toMatrix, ← hsymm, ← endomInChart_sub_det_eq B B' p hy, hsub p]
  have hMeq : M' = M :=
    symm_posDef_eq_of_det_eq_and_det_sub_zero hMs hM's hM0 hM1 hM'0 hM'1
      (hM_det.symm ▸ hK) (hM'_det.trans hM_det.symm) hsub_det
  have hlin : (B' p).toLinearMap = (B p).toLinearMap :=
    (LinearMap.toMatrix ob.toBasis ob.toBasis).injective hMeq
  exact ContinuousLinearMap.ext fun v => congr_arg (fun f => f v) hlin

private lemma isClosed_eq_of_isC1Endom
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target)
    (hB' : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B' p y k j) (extChartAt (𝓡 2) p).target) :
    IsClosed {p : S2 | B' p = B p} := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro p₀ hp₀
  have hne : B' p₀ ≠ B p₀ := hp₀
  let e := extChartAt (𝓡 2) p₀
  have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
  have hsymm₀ : e.symm (e p₀) = p₀ := e.left_inv (mem_extChartAt_source p₀)
  have hmat_ne : endomInChart B' p₀ (e p₀) ≠ endomInChart B p₀ (e p₀) := by
    intro heq
    rw [endomInChart_eq_toMatrix B' p₀ hy₀, endomInChart_eq_toMatrix B p₀ hy₀] at heq
    have hlin := (LinearMap.toMatrix (chartBasis p₀ hy₀) (chartBasis p₀ hy₀)).injective heq
    rw [hsymm₀] at hlin
    exact hne (ContinuousLinearMap.ext fun v => congr_arg (fun f => f v) hlin)
  have hex : ∃ k j : Fin 2, endomInChart B' p₀ (e p₀) k j ≠ endomInChart B p₀ (e p₀) k j := by
    by_contra hall
    push Not at hall
    apply hmat_ne
    ext k j
    exact hall k j
  obtain ⟨k, j, hkj⟩ := hex
  have hcont_sub : ContinuousOn (fun y => endomInChart B' p₀ y k j - endomInChart B p₀ y k j) e.target :=
    (hB' p₀ k j).continuousOn.sub (hB p₀ k j).continuousOn
  have hcont_at : ContinuousAt (fun y => endomInChart B' p₀ y k j - endomInChart B p₀ y k j) (e p₀) :=
    hcont_sub.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds hy₀)
  have hev_y : ∀ᶠ y in 𝓝 (e p₀), endomInChart B' p₀ y k j ≠ endomInChart B p₀ y k j := by
    have hne0 : endomInChart B' p₀ (e p₀) k j - endomInChart B p₀ (e p₀) k j ≠ 0 := sub_ne_zero.mpr hkj
    filter_upwards [hcont_at.eventually_ne hne0] with y hy
    exact sub_ne_zero.mp hy
  have he_cont : ContinuousAt e p₀ := continuousAt_extChartAt p₀
  have he_mem : ∀ᶠ q in 𝓝 p₀, q ∈ e.source := extChartAt_source_mem_nhds p₀
  filter_upwards [he_cont.eventually hev_y, he_mem] with q hq_ne hq_src
  intro hBq
  have hq_tgt : e q ∈ e.target := e.map_source hq_src
  have hsymm_q : e.symm (e q) = q := e.left_inv hq_src
  apply hq_ne
  rw [endomInChart_eq_toMatrix B' p₀ hq_tgt, endomInChart_eq_toMatrix B p₀ hq_tgt, hsymm_q, hBq]

private lemma eq_on_closure_pos_gaussCurvature
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B B' : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hB_c1 : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B p y k j) (extChartAt (𝓡 2) p).target)
    (hB_sa : IsSelfAdjointEndom B) (hB_psd : IsPosSemidefEndom B)
    (hB_det : ∀ p : S2, (endomInChart B p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hB'_c1 : ∀ (p : S2) (k j : Fin 2),
      ContDiffOn ℝ 1 (fun y => endomInChart B' p y k j) (extChartAt (𝓡 2) p).target)
    (hB'_sa : IsSelfAdjointEndom B') (hB'_psd : IsPosSemidefEndom B')
    (hB'_det : ∀ p : S2, (endomInChart B' p (extChartAt (𝓡 2) p p)).det = gaussCurvature p)
    (hsub : ∀ p : S2,
      (endomInChart B' p (extChartAt (𝓡 2) p p) -
        endomInChart B p (extChartAt (𝓡 2) p p)).det = 0) :
    ∀ p : S2, p ∈ closure {q : S2 | 0 < gaussCurvature q} → B' p = B p := by
  have hsub_set : {q : S2 | 0 < gaussCurvature q} ⊆ {q : S2 | B' q = B q} :=
    fun q hq => eq_at_pos_gaussCurvature hB_sa hB_psd hB_det hB'_sa hB'_psd hB'_det hsub hq
  exact closure_minimal hsub_set (isClosed_eq_of_isC1Endom hB_c1 hB'_c1)

private lemma mfderiv_comp_extChartAt_symm
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G) (p₀ : S2)
    {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) (u : E2) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) := by
  have hG_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y) :=
    (hG ((extChartAt (𝓡 2) p₀).symm y)).mdifferentiableAt (by simp)
  have hsymm_diff : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := (1 : ℕ∞)) p₀ y hy).mdifferentiableWithinAt (by simp)
    exact h.mdifferentiableAt ((isOpen_extChartAt_target p₀).mem_nhds hy)
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) :=
    congr_arg (fun T => T u) (mfderiv_comp y hG_diff hsymm_diff)
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y =
      fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y := mfderiv_eq_fderiv
  exact (congr_arg (fun T => T u) h2).symm.trans h1

private lemma contDiffOn_comp_extChartAt_symm
    {G : S2 → E3} {m : ℕ∞} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) m G) (p₀ : S2) :
    ContDiffOn ℝ m (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀).target := by
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2) m (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀).target :=
    contMDiffOn_extChartAt_symm p₀
  have h2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) m (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀).target :=
    hG.comp_contMDiffOn h1
  exact contMDiffOn_iff_contDiffOn.mp h2

private lemma mem_orth_eq_smul_unit
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {p : S2} (L : TangentSpace (𝓡 2) p →L[ℝ] E3)
    (hL_iso : ∀ u v : TangentSpace (𝓡 2) p, inner ℝ (L u) (L v) = inner ℝ u v)
    {n z : E3} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ n (L v) = 0)
    (hz_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ z (L v) = 0) :
    z = (inner ℝ z n) • n := by
  let W : Submodule ℝ E3 := LinearMap.range L.toLinearMap
  have hL_inj : Function.Injective L.toLinearMap := by
    intro u₁ u₂ h
    have h0 : L (u₁ - u₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hnorm : inner ℝ (u₁ - u₂) (u₁ - u₂) = 0 := by
      rw [← hL_iso, h0, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [LinearMap.finrank_range_of_inj hL_inj]
    show Module.finrank ℝ E2 = 2
    simp [E2]
  have hE3_dim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hW_orth_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    omega
  have hn_mem : n ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm]
    exact hn_orth v
  have hz_mem : z ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm]
    exact hz_orth v
  let u : E3 := z - (inner ℝ z n) • n
  have hu_mem : u ∈ Wᗮ := Wᗮ.sub_mem hz_mem (Wᗮ.smul_mem _ hn_mem)
  have hu_orth_n : inner ℝ u n = 0 := by
    dsimp only [u]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn_norm]
    simp
  by_contra hne
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne
  let f : Fin 2 → Wᗮ := ![⟨n, hn_mem⟩, ⟨u, hu_mem⟩]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb : g 0 • n + g 1 • u = 0 := by
      have := congr_arg Subtype.val hg
      simpa [f, Fin.sum_univ_two] using this
    have h0 : g 0 = 0 := by
      have hdot := congr_arg (fun w => inner ℝ w n) hcomb
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq, hn_norm, hu_orth_n] at hdot
      simp at hdot
      exact hdot
    have h1 : g 1 = 0 := by
      rw [h0, zero_smul, zero_add, smul_eq_zero] at hcomb
      exact hcomb.resolve_right hu_ne
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hle : 2 ≤ Module.finrank ℝ Wᗮ := by
    simpa using hli.fintype_card_le_finrank
  omega

/-- The pointwise ambient orthogonal frame map `R(p) ∈ O(3)` sending `dF_p(u) ↦ dF'_p(u)` and
`N(p) ↦ N'(p)`. -/
private noncomputable def frameMap
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (F F' N N' : S2 → E3) (p : S2) : E3 →L[ℝ] E3 :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  letI : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  let dF' : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p
  dF'.comp dF.adjoint + (innerSL ℝ (N p)).smulRight (N' p)

private lemma frameMap_apply_dF
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3} {p : S2}
    (hF_iso : ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (u : TangentSpace (𝓡 2) p) :
    frameMap F F' N N' p (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  let : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  set dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  set dF' : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p
  have hadj : dF.adjoint (dF u) = u := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hF_iso u v
  change (dF'.comp dF.adjoint + (innerSL ℝ (N p)).smulRight (N' p)) (dF u) = dF' u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hadj,
    show inner ℝ (N p) (dF u) = 0 from hN_orth u, zero_smul, add_zero]

private lemma frameMap_apply_N
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3} {p : S2}
    (hN_norm : ‖N p‖ = 1)
    (hN_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0) :
    frameMap F F' N N' p (N p) = N' p := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  let : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  set dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  set dF' : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p
  have hadj : dF.adjoint (N p) = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact hN_orth v
  change (dF'.comp dF.adjoint + (innerSL ℝ (N p)).smulRight (N' p)) (N p) = N' p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hadj, map_zero, zero_add,
    real_inner_self_eq_norm_sq, hN_norm, one_pow, one_smul]

private lemma decompose_E3
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} {p : S2}
    (hF_iso : ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_norm : ‖N p‖ = 1)
    (hN_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (w : E3) :
    ∃ (u : TangentSpace (𝓡 2) p) (c : ℝ),
      w - c • N p = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u := by
  let : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  let : CompleteSpace (TangentSpace (𝓡 2) p) :=
    FiniteDimensional.complete ℝ (TangentSpace (𝓡 2) p)
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  have hdF_iso : ∀ a b : TangentSpace (𝓡 2) p, inner ℝ (dF a) (dF b) = inner ℝ a b := hF_iso
  let u : TangentSpace (𝓡 2) p := dF.adjoint w
  let z : E3 := w - dF u
  have hz_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ z (dF v) = 0 := by
    intro v
    dsimp only [z, u]
    rw [inner_sub_left, hdF_iso, ContinuousLinearMap.adjoint_inner_left, sub_self]
  have hz_eq := mem_orth_eq_smul_unit dF hF_iso hN_norm hN_orth hz_orth
  refine ⟨u, inner ℝ z (N p), ?_⟩
  change w - inner ℝ z (N p) • N p = dF u
  dsimp only [z] at hz_eq ⊢
  rw [← hz_eq]
  abel

private lemma frameMap_inner_map_map
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3} {p : S2}
    (hF_iso : ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN_norm : ‖N p‖ = 1)
    (hN_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hN'_norm : ‖N' p‖ = 1)
    (hN'_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N' p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = 0)
    (w₁ w₂ : E3) :
    inner ℝ (frameMap F F' N N' p w₁) (frameMap F F' N N' p w₂) = inner ℝ w₁ w₂ := by
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  let dF' : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p
  have hdF_iso : ∀ a b, inner ℝ (dF a) (dF b) = inner ℝ a b := hF_iso
  have hdF'_iso : ∀ a b, inner ℝ (dF' a) (dF' b) = inner ℝ a b := hF'_iso
  have hdN_orth : ∀ a, inner ℝ (N p) (dF a) = 0 := hN_orth
  have hdN'_orth : ∀ a, inner ℝ (N' p) (dF' a) = 0 := hN'_orth
  have hmap_dF : ∀ a, frameMap F F' N N' p (dF a) = dF' a := frameMap_apply_dF hF_iso hN_orth
  obtain ⟨u₁, c₁, hw₁⟩ := decompose_E3 hF_iso hN_norm hN_orth w₁
  obtain ⟨u₂, c₂, hw₂⟩ := decompose_E3 hF_iso hN_norm hN_orth w₂
  have hw₁' : w₁ = dF u₁ + c₁ • N p := eq_add_of_sub_eq hw₁
  have hw₂' : w₂ = dF u₂ + c₂ • N p := eq_add_of_sub_eq hw₂
  rw [hw₁', hw₂', map_add, map_smul, map_add, map_smul,
    hmap_dF u₁, hmap_dF u₂, frameMap_apply_N hN_norm hN_orth]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [hdF_iso, hdF'_iso, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hN_norm, hN'_norm]
  rw [hdN_orth u₂, hdN'_orth u₂, real_inner_comm (N p) (dF u₁), hdN_orth u₁,
    real_inner_comm (N' p) (dF' u₁), hdN'_orth u₁]

private lemma eq_of_inner_basis_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} {p : S2}
    (hF_iso : ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_norm : ‖N p‖ = 1)
    (hN_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    {z₁ z₂ : E3}
    (ht : ∀ u : TangentSpace (𝓡 2) p,
      inner ℝ z₁ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) = inner ℝ z₂ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u))
    (hn : inner ℝ z₁ (N p) = inner ℝ z₂ (N p)) :
    z₁ = z₂ := by
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  have hsub_orth : ∀ u : TangentSpace (𝓡 2) p, inner ℝ (z₁ - z₂) (dF u) = 0 := by
    intro u
    have ht' : inner ℝ z₁ (dF u) = inner ℝ z₂ (dF u) := ht u
    rw [inner_sub_left, ht', sub_self]
  have hsmul := mem_orth_eq_smul_unit dF hF_iso hN_norm hN_orth hsub_orth
  have hn0 : inner ℝ (z₁ - z₂) (N p) = 0 := by rw [inner_sub_left, hn, sub_self]
  rw [hn0, zero_smul] at hsmul
  exact sub_eq_zero.mp hsmul

private lemma clm_eq_zero_of_basis
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F N : S2 → E3} {p : S2}
    (hF_iso : ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_norm : ‖N p‖ = 1)
    (hN_orth : ∀ v : TangentSpace (𝓡 2) p,
      inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    {T : E3 →L[ℝ] E3}
    (ht : ∀ u : TangentSpace (𝓡 2) p, T (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) = 0)
    (hn : T (N p) = 0) :
    T = 0 := by
  let dF : TangentSpace (𝓡 2) p →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨u, c, hw⟩ := decompose_E3 hF_iso hN_norm hN_orth w
  have hw' : w = dF u + c • N p := eq_add_of_sub_eq hw
  rw [hw', map_add, map_smul, show T (dF u) = 0 from ht u, hn, smul_zero, add_zero,
    ContinuousLinearMap.zero_apply]

private lemma contDiffOn_frameMap_chart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N)
    (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (p₀ : S2) :
    ContDiffOn ℝ 1 (fun y => frameMap F F' N N' ((extChartAt (𝓡 2) p₀).symm y))
      (extChartAt (𝓡 2) p₀).target := by
  let e := extChartAt (𝓡 2) p₀
  have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
  let f : E2 → E3 := F ∘ e.symm
  let f' : E2 → E3 := F' ∘ e.symm
  let n : E2 → E3 := N ∘ e.symm
  let n' : E2 → E3 := N' ∘ e.symm
  have hf_c3 : ContDiffOn ℝ 3 f e.target := contDiffOn_comp_extChartAt_symm hF_c3 p₀
  have hf'_c3 : ContDiffOn ℝ 3 f' e.target := contDiffOn_comp_extChartAt_symm hF'_c3 p₀
  have hn_c2 : ContDiffOn ℝ 2 n e.target := contDiffOn_comp_extChartAt_symm hN_c2 p₀
  have hn'_c2 : ContDiffOn ℝ 2 n' e.target := contDiffOn_comp_extChartAt_symm hN'_c2 p₀
  let E : Fin 2 → E2 → E3 := fun i y => fderiv ℝ f y (basisVec2 i)
  let E' : Fin 2 → E2 → E3 := fun i y => fderiv ℝ f' y (basisVec2 i)
  have hE_c1 : ∀ i : Fin 2, ContDiffOn ℝ 1 (E i) e.target := by
    intro i
    have h1 : ContDiffOn ℝ 2 (fderiv ℝ f) e.target :=
      hf_c3.fderiv_of_isOpen hopen (by norm_num)
    exact (h1.of_le (by norm_num)).clm_apply contDiffOn_const
  have hE'_c1 : ∀ i : Fin 2, ContDiffOn ℝ 1 (E' i) e.target := by
    intro i
    have h1 : ContDiffOn ℝ 2 (fderiv ℝ f') e.target :=
      hf'_c3.fderiv_of_isOpen hopen (by norm_num)
    exact (h1.of_le (by norm_num)).clm_apply contDiffOn_const
  let g00 : E2 → ℝ := fun y => inner ℝ (E 0 y) (E 0 y)
  let g01 : E2 → ℝ := fun y => inner ℝ (E 0 y) (E 1 y)
  let g11 : E2 → ℝ := fun y => inner ℝ (E 1 y) (E 1 y)
  let detg : E2 → ℝ := fun y => g00 y * g11 y - g01 y * g01 y
  have hg00_c1 : ContDiffOn ℝ 1 g00 e.target := (hE_c1 0).inner ℝ (hE_c1 0)
  have hg01_c1 : ContDiffOn ℝ 1 g01 e.target := (hE_c1 0).inner ℝ (hE_c1 1)
  have hg11_c1 : ContDiffOn ℝ 1 g11 e.target := (hE_c1 1).inner ℝ (hE_c1 1)
  have hdetg_c1 : ContDiffOn ℝ 1 detg e.target :=
    (hg00_c1.mul hg11_c1).sub (hg01_c1.mul hg01_c1)
  have hdetg_ne : ∀ y ∈ e.target, detg y ≠ 0 := by
    intro y hy
    have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
    have hE_eq : ∀ i : Fin 2, E i y = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y)
        (mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 i)) :=
      fun i => mfderiv_comp_extChartAt_symm hF_c1 p₀ hy (basisVec2 i)
    set v0 := mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0)
    set v1 := mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1)
    have hcomp := mfderiv_extChartAt_comp_symm p₀ hy
    have hdInv_inj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e.symm y) := by
      intro a b hab
      have ha : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y a) = a :=
        congr_arg (fun T => T a) hcomp
      have hb : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y b) = b :=
        congr_arg (fun T => T b) hcomp
      exact ha.symm.trans ((congr_arg _ hab).trans hb)
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have := hdInv_inj (h0.trans (map_zero _).symm)
      have hc := congr_arg (fun v : E2 => v 0) this
      simp [basisVec2] at hc
      change (1 : ℝ) = 0 at hc
      norm_num at hc
    have hlin : ∀ c : ℝ, v1 - c • v0 ≠ 0 := by
      intro c hc
      let e0 : TangentSpace (𝓡 2) y := basisVec2 0
      let e1 : TangentSpace (𝓡 2) y := basisVec2 1
      have hsub : mfderiv (𝓡 2) (𝓡 2) e.symm y (e1 - c • e0) = 0 := by
        rw [map_sub, map_smul]; exact hc
      have hzero := hdInv_inj (hsub.trans (map_zero _).symm)
      have h1 := congr_arg (fun v : E2 => v 1) hzero
      have h1' : (basisVec2 1) 1 - c * (basisVec2 0) 1 = (0 : E2) 1 := h1
      simp only [basisVec2, PiLp.single_apply, Fin.isValue, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_zero, sub_zero] at h1'
      change (1 : ℝ) = 0 at h1'
      norm_num at h1'
    have hg00_pos : 0 < inner ℝ v0 v0 := real_inner_self_pos.mpr hv0_ne
    let c : ℝ := inner ℝ v1 v0 / inner ℝ v0 v0
    have hpos : 0 < inner ℝ (v1 - c • v0) (v1 - c • v0) := real_inner_self_pos.mpr (hlin c)
    have hexp : inner ℝ (v1 - c • v0) (v1 - c • v0) =
        (inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v0 v1) / inner ℝ v0 v0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_comm v1 v0]
      simp only [conj_trivial, c]
      have hne : inner ℝ v0 v0 ≠ 0 := hg00_pos.ne'
      field_simp [hne]
      ring
    rw [hexp] at hpos
    have hdet_pos : 0 < inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v0 v1 :=
      (div_pos_iff_of_pos_right hg00_pos).mp hpos
    have h00 : g00 y = inner ℝ v0 v0 := by dsimp only [g00]; rw [hE_eq 0]; exact hF_iso (e.symm y) v0 v0
    have h01 : g01 y = inner ℝ v0 v1 := by dsimp only [g01]; rw [hE_eq 0, hE_eq 1]; exact hF_iso (e.symm y) v0 v1
    have h11 : g11 y = inner ℝ v1 v1 := by dsimp only [g11]; rw [hE_eq 1]; exact hF_iso (e.symm y) v1 v1
    have hdet_eq : detg y = inner ℝ v0 v0 * inner ℝ v1 v1 - inner ℝ v0 v1 * inner ℝ v0 v1 := by
      dsimp only [detg]; rw [h00, h01, h11]
    rw [hdet_eq]
    exact hdet_pos.ne'
  let gInv : Fin 2 → Fin 2 → E2 → ℝ := fun i j y =>
    match i, j with
    | 0, 0 => g11 y / detg y
    | 0, 1 => -g01 y / detg y
    | 1, 0 => -g01 y / detg y
    | 1, 1 => g00 y / detg y
  have hgInv_c1 : ∀ i j : Fin 2, ContDiffOn ℝ 1 (gInv i j) e.target := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hg11_c1.div hdetg_c1 hdetg_ne
    · exact hg01_c1.neg.div hdetg_c1 hdetg_ne
    · exact hg01_c1.neg.div hdetg_c1 hdetg_ne
    · exact hg00_c1.div hdetg_c1 hdetg_ne
  let Rexpr : E2 → (E3 →L[ℝ] E3) := fun y =>
    ((gInv 0 0 y • ((innerSL ℝ (E 0 y)).smulRight (E' 0 y)) +
      gInv 0 1 y • ((innerSL ℝ (E 0 y)).smulRight (E' 1 y))) +
     (gInv 1 0 y • ((innerSL ℝ (E 1 y)).smulRight (E' 0 y)) +
      gInv 1 1 y • ((innerSL ℝ (E 1 y)).smulRight (E' 1 y)))) +
    (innerSL ℝ (n y)).smulRight (n' y)
  have hsmulRight_c1 : ∀ {a b : E2 → E3},
      ContDiffOn ℝ 1 a e.target → ContDiffOn ℝ 1 b e.target →
      ContDiffOn ℝ 1 (fun y => (innerSL ℝ (a y)).smulRight (b y)) e.target := by
    intro a b ha hb
    have h1 : ContDiffOn ℝ 1 (fun y => innerSL ℝ (a y)) e.target :=
      (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn ha
    exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E3) (F := E3)).contDiff.comp_contDiffOn
      (h1.prodMk hb)
  have hRexpr_c1 : ContDiffOn ℝ 1 Rexpr e.target := by
    refine ContDiffOn.add ?_ (hsmulRight_c1 (hn_c2.of_le (by norm_num)) (hn'_c2.of_le (by norm_num)))
    refine ContDiffOn.add ?_ ?_
    · exact ((hgInv_c1 0 0).smul (hsmulRight_c1 (hE_c1 0) (hE'_c1 0))).add
        ((hgInv_c1 0 1).smul (hsmulRight_c1 (hE_c1 0) (hE'_c1 1)))
    · exact ((hgInv_c1 1 0).smul (hsmulRight_c1 (hE_c1 1) (hE'_c1 0))).add
        ((hgInv_c1 1 1).smul (hsmulRight_c1 (hE_c1 1) (hE'_c1 1)))
  refine hRexpr_c1.congr fun y hy => ?_
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F' := hF'_c3.of_le (by norm_num)
  let dInv : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd : TangentSpace (𝓡 2) (e.symm y) →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
  let dF : TangentSpace (𝓡 2) (e.symm y) →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y)
  let dF' : TangentSpace (𝓡 2) (e.symm y) →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (e.symm y)
  have hE_eq : ∀ i : Fin 2, E i y = dF (dInv (basisVec2 i)) :=
    fun i => mfderiv_comp_extChartAt_symm hF_c1 p₀ hy (basisVec2 i)
  have hE'_eq : ∀ i : Fin 2, E' i y = dF' (dInv (basisVec2 i)) :=
    fun i => mfderiv_comp_extChartAt_symm hF'_c1 p₀ hy (basisVec2 i)
  have hmap_dF : ∀ v : TangentSpace (𝓡 2) (e.symm y),
      frameMap F F' N N' (e.symm y) (dF v) = dF' v :=
    frameMap_apply_dF (hF_iso (e.symm y)) (hN_unit (e.symm y)).2
  have hdiff_zero : frameMap F F' N N' (e.symm y) - Rexpr y = 0 := by
    apply clm_eq_zero_of_basis (hF_iso (e.symm y)) (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2
    · intro u
      set w : E2 := dFwd u
      have hu_decomp : u = w 0 • dInv (basisVec2 0) + w 1 • dInv (basisVec2 1) := by
        have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := by
          ext k; fin_cases k <;> simp [basisVec2]
        have hcomp : dInv (dFwd u) = u :=
          congr_arg (fun T => T u) (mfderiv_extChartAt_symm_comp p₀ hy)
        change dInv w = u at hcomp
        conv_lhs => rw [← hcomp, hw, map_add, map_smul, map_smul]
      have hbasis_eq : ∀ k : Fin 2,
          (frameMap F F' N N' (e.symm y) - Rexpr y) (E k y) = 0 := by
        intro k
        rw [ContinuousLinearMap.sub_apply, hE_eq k, hmap_dF, ← hE'_eq k]
        have hnk : inner ℝ (n y) (E k y) = 0 := by
          rw [hE_eq k]; exact (hN_unit (e.symm y)).2 (dInv (basisVec2 k))
        have hdet_ne := hdetg_ne y hy
        simp only [Rexpr, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply, hnk, zero_smul, add_zero, gInv]
        match k with
        | 0 =>
          rw [← hE_eq 0]
          have h00 : inner ℝ (E 0 y) (E 0 y) = g00 y := rfl
          have h10 : inner ℝ (E 1 y) (E 0 y) = g01 y := real_inner_comm _ _
          rw [h00, h10]
          have hc0 : g11 y / detg y * g00 y + -g01 y / detg y * g01 y = 1 := by
            field_simp [hdet_ne]; dsimp only [detg]; ring
          have hc1 : -g01 y / detg y * g00 y + g00 y / detg y * g01 y = 0 := by
            field_simp [hdet_ne]; ring
          have hsum : ((g11 y / detg y) • (g00 y • E' 0 y) + (-g01 y / detg y) • (g00 y • E' 1 y)) +
              ((-g01 y / detg y) • (g01 y • E' 0 y) + (g00 y / detg y) • (g01 y • E' 1 y)) =
              (g11 y / detg y * g00 y + -g01 y / detg y * g01 y) • E' 0 y +
              (-g01 y / detg y * g00 y + g00 y / detg y * g01 y) • E' 1 y := by
            simp only [smul_smul, add_smul]; abel
          rw [hsum, hc0, hc1, one_smul, zero_smul, add_zero, hnk, zero_smul, add_zero, sub_self]
        | 1 =>
          rw [← hE_eq 1]
          have h01 : inner ℝ (E 0 y) (E 1 y) = g01 y := rfl
          have h11 : inner ℝ (E 1 y) (E 1 y) = g11 y := rfl
          rw [h01, h11]
          have hc0 : g11 y / detg y * g01 y + -g01 y / detg y * g11 y = 0 := by
            field_simp [hdet_ne]; ring
          have hc1 : -g01 y / detg y * g01 y + g00 y / detg y * g11 y = 1 := by
            field_simp [hdet_ne]; dsimp only [detg]; ring
          have hsum : ((g11 y / detg y) • (g01 y • E' 0 y) + (-g01 y / detg y) • (g01 y • E' 1 y)) +
              ((-g01 y / detg y) • (g11 y • E' 0 y) + (g00 y / detg y) • (g11 y • E' 1 y)) =
              (g11 y / detg y * g01 y + -g01 y / detg y * g11 y) • E' 0 y +
              (-g01 y / detg y * g01 y + g00 y / detg y * g11 y) • E' 1 y := by
            simp only [smul_smul, add_smul]; abel
          rw [hsum, hc0, hc1, zero_smul, one_smul, zero_add, hnk, zero_smul, add_zero, sub_self]
      change (frameMap F F' N N' (e.symm y) - Rexpr y) (dF u) = 0
      rw [hu_decomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        ← hE_eq 0, ← hE_eq 1, hbasis_eq 0, hbasis_eq 1, smul_zero, smul_zero, add_zero]
    · rw [ContinuousLinearMap.sub_apply, frameMap_apply_N (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2]
      have hEn : ∀ i : Fin 2, inner ℝ (E i y) (N (e.symm y)) = 0 := by
        intro i; rw [hE_eq i, real_inner_comm]; exact (hN_unit (e.symm y)).2 (dInv (basisVec2 i))
      simp only [Rexpr, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, hEn, zero_smul, smul_zero, add_zero, zero_add, n, n',
        Function.comp_apply, real_inner_self_eq_norm_sq, (hN_unit (e.symm y)).1, one_pow,
        one_smul, sub_self]
  exact sub_eq_zero.mp hdiff_zero

private lemma fderiv_frameMap_chart_eq_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N)
    (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hN'_unit : ∀ p : S2, ‖N' p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N' p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B p v))
    (p₀ : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) :
    fderiv ℝ (fun z => frameMap F F' N N' ((extChartAt (𝓡 2) p₀).symm z)) y = 0 := by
  let e := extChartAt (𝓡 2) p₀
  have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
  have hnhds : e.target ∈ 𝓝 y := hopen.mem_nhds hy
  let R : E2 → (E3 →L[ℝ] E3) := fun z => frameMap F F' N N' (e.symm z)
  let f : E2 → E3 := F ∘ e.symm
  let f' : E2 → E3 := F' ∘ e.symm
  let n : E2 → E3 := N ∘ e.symm
  let n' : E2 → E3 := N' ∘ e.symm
  let E : Fin 2 → E2 → E3 := fun i z => fderiv ℝ f z (basisVec2 i)
  let E' : Fin 2 → E2 → E3 := fun i z => fderiv ℝ f' z (basisVec2 i)
  have hR_c1 : ContDiffOn ℝ 1 R e.target :=
    contDiffOn_frameMap_chart hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hN_unit p₀
  have hR_diff : DifferentiableAt ℝ R y :=
    (hR_c1.contDiffAt hnhds).differentiableAt (by simp)
  have hf_c3 : ContDiffAt ℝ 3 f y := (contDiffOn_comp_extChartAt_symm hF_c3 p₀).contDiffAt hnhds
  have hf'_c3 : ContDiffAt ℝ 3 f' y := (contDiffOn_comp_extChartAt_symm hF'_c3 p₀).contDiffAt hnhds
  have hn_c2 : ContDiffAt ℝ 2 n y := (contDiffOn_comp_extChartAt_symm hN_c2 p₀).contDiffAt hnhds
  have hn'_c2 : ContDiffAt ℝ 2 n' y := (contDiffOn_comp_extChartAt_symm hN'_c2 p₀).contDiffAt hnhds
  have hE_diff : ∀ i : Fin 2, DifferentiableAt ℝ (E i) y := fun i =>
    ((hf_c3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hE'_diff : ∀ i : Fin 2, DifferentiableAt ℝ (E' i) y := fun i =>
    ((hf'_c3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hn_diff : DifferentiableAt ℝ n y := hn_c2.differentiableAt (by norm_num)
  have hn'_diff : DifferentiableAt ℝ n' y := hn'_c2.differentiableAt (by norm_num)
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F' := hF'_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  have hN'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N' := hN'_c2.of_le (by norm_num)
  have hE_eq : ∀ z ∈ e.target, ∀ i : Fin 2, E i z = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm z)
      (mfderiv (𝓡 2) (𝓡 2) e.symm z (basisVec2 i)) :=
    fun z hz i => mfderiv_comp_extChartAt_symm hF_c1 p₀ hz (basisVec2 i)
  have hE'_eq : ∀ z ∈ e.target, ∀ i : Fin 2, E' i z = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (e.symm z)
      (mfderiv (𝓡 2) (𝓡 2) e.symm z (basisVec2 i)) :=
    fun z hz i => mfderiv_comp_extChartAt_symm hF'_c1 p₀ hz (basisVec2 i)
  have hdN_eq : ∀ k : Fin 2, fderiv ℝ n' y (basisVec2 k) = R y (fderiv ℝ n y (basisVec2 k)) := by
    intro k
    have h1 := mfderiv_comp_extChartAt_symm hN_c1 p₀ hy (basisVec2 k)
    have h2 := mfderiv_comp_extChartAt_symm hN'_c1 p₀ hy (basisVec2 k)
    rw [h1, h2, hWeing, hWeing']
    exact (frameMap_apply_dF (hF_iso (e.symm y)) (hN_unit (e.symm y)).2 _).symm
  have hsymm_E : ∀ a b : Fin 2, fderiv ℝ (E b) y (basisVec2 a) = fderiv ℝ (E a) y (basisVec2 b) := by
    intro a b
    have hmin : minSmoothness ℝ 2 ≤ (3 : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      norm_num
    have hs := hf_c3.isSymmSndFDerivAt hmin
    have hda : fderiv ℝ (E b) y (basisVec2 a) = fderiv ℝ (fderiv ℝ f) y (basisVec2 a) (basisVec2 b) := by
      have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
        ((hf_c3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hclm := hd.clm_apply (hasFDerivAt_const (basisVec2 b) y)
      simpa [E] using congr_arg (fun T => T (basisVec2 a)) hclm.fderiv
    have hdb : fderiv ℝ (E a) y (basisVec2 b) = fderiv ℝ (fderiv ℝ f) y (basisVec2 b) (basisVec2 a) := by
      have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
        ((hf_c3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hclm := hd.clm_apply (hasFDerivAt_const (basisVec2 a) y)
      simpa [E] using congr_arg (fun T => T (basisVec2 b)) hclm.fderiv
    rw [hda, hdb]
    exact hs.eq (basisVec2 a) (basisVec2 b)
  have hsymm_E' : ∀ a b : Fin 2, fderiv ℝ (E' b) y (basisVec2 a) = fderiv ℝ (E' a) y (basisVec2 b) := by
    intro a b
    have hmin : minSmoothness ℝ 2 ≤ (3 : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      norm_num
    have hs := hf'_c3.isSymmSndFDerivAt hmin
    have hda : fderiv ℝ (E' b) y (basisVec2 a) = fderiv ℝ (fderiv ℝ f') y (basisVec2 a) (basisVec2 b) := by
      have hd : HasFDerivAt (fderiv ℝ f') (fderiv ℝ (fderiv ℝ f') y) y :=
        ((hf'_c3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hclm := hd.clm_apply (hasFDerivAt_const (basisVec2 b) y)
      simpa [E'] using congr_arg (fun T => T (basisVec2 a)) hclm.fderiv
    have hdb : fderiv ℝ (E' a) y (basisVec2 b) = fderiv ℝ (fderiv ℝ f') y (basisVec2 b) (basisVec2 a) := by
      have hd : HasFDerivAt (fderiv ℝ f') (fderiv ℝ (fderiv ℝ f') y) y :=
        ((hf'_c3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hclm := hd.clm_apply (hasFDerivAt_const (basisVec2 a) y)
      simpa [E'] using congr_arg (fun T => T (basisVec2 b)) hclm.fderiv
    rw [hda, hdb]
    exact hs.eq (basisVec2 a) (basisVec2 b)
  have hdg_eq : ∀ a b c : Fin 2,
      inner ℝ (fderiv ℝ (E b) y (basisVec2 a)) (E c y) +
        inner ℝ (E b y) (fderiv ℝ (E c) y (basisVec2 a)) =
      inner ℝ (fderiv ℝ (E' b) y (basisVec2 a)) (E' c y) +
        inner ℝ (E' b y) (fderiv ℝ (E' c) y (basisVec2 a)) := by
    intro a b c
    have heq_ev : (fun z => inner ℝ (E' b z) (E' c z)) =ᶠ[𝓝 y]
        (fun z => inner ℝ (E b z) (E c z)) := by
      filter_upwards [hnhds] with z hz
      rw [hE_eq z hz b, hE_eq z hz c, hE'_eq z hz b, hE'_eq z hz c]
      exact (hF'_iso (e.symm z) _ _).trans (hF_iso (e.symm z) _ _).symm
    have h1 := ((hE_diff b).hasFDerivAt.inner ℝ (hE_diff c).hasFDerivAt)
    have h2 := ((hE'_diff b).hasFDerivAt.inner ℝ (hE'_diff c).hasFDerivAt)
    have h3 := h1.congr_of_eventuallyEq heq_ev
    have huniq := h3.unique h2
    have hv := congr_arg (fun T => T (basisVec2 a)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply] at hv
    linarith
  have hkoszul : ∀ k j l : Fin 2,
      inner ℝ (fderiv ℝ (E j) y (basisVec2 k)) (E l y) =
        inner ℝ (fderiv ℝ (E' j) y (basisVec2 k)) (E' l y) := by
    intro k j l
    have h1 := hdg_eq k j l
    have h2 := hdg_eq j k l
    have h3 := hdg_eq l j k
    rw [hsymm_E j k, hsymm_E' j k] at h2
    rw [hsymm_E l j, hsymm_E l k, hsymm_E' l j, hsymm_E' l k] at h3
    rw [real_inner_comm (E k y) (fderiv ℝ (E l) y (basisVec2 j)),
      real_inner_comm (E' k y) (fderiv ℝ (E' l) y (basisVec2 j))] at h3
    linarith
  let dInv : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd : TangentSpace (𝓡 2) (e.symm y) →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
  let dF : TangentSpace (𝓡 2) (e.symm y) →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm y)
  let dF' : TangentSpace (𝓡 2) (e.symm y) →L[ℝ] E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (e.symm y)
  have hE_eq_y : ∀ i : Fin 2, E i y = dF (dInv (basisVec2 i)) := hE_eq y hy
  have hE'_eq_y : ∀ i : Fin 2, E' i y = dF' (dInv (basisVec2 i)) := hE'_eq y hy
  have hdR_basis : ∀ k : Fin 2, fderiv ℝ R y (basisVec2 k) = 0 := by
    intro k
    apply clm_eq_zero_of_basis (hF_iso (e.symm y)) (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2
    · intro u
      set w : E2 := dFwd u
      have hu_decomp : u = w 0 • dInv (basisVec2 0) + w 1 • dInv (basisVec2 1) := by
        have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := by
          ext i; fin_cases i <;> simp [basisVec2]
        have hcomp : dInv (dFwd u) = u :=
          congr_arg (fun T => T u) (mfderiv_extChartAt_symm_comp p₀ hy)
        change dInv w = u at hcomp
        conv_lhs => rw [← hcomp, hw, map_add, map_smul, map_smul]
      have hEj_zero : ∀ j : Fin 2, fderiv ℝ R y (basisVec2 k) (E j y) = 0 := by
        intro j
        have hRE_ev : E' j =ᶠ[𝓝 y] (fun z => R z (E j z)) := by
          filter_upwards [hnhds] with z hz
          dsimp only [R]
          rw [hE_eq z hz j, hE'_eq z hz j]
          exact (frameMap_apply_dF (hF_iso (e.symm z)) (hN_unit (e.symm z)).2 _).symm
        have hprod := hR_diff.hasFDerivAt.clm_apply (hE_diff j).hasFDerivAt
        have huniq := (hprod.congr_of_eventuallyEq hRE_ev).unique (hE'_diff j).hasFDerivAt
        have hv : R y (fderiv ℝ (E j) y (basisVec2 k)) + fderiv ℝ R y (basisVec2 k) (E j y) =
            fderiv ℝ (E' j) y (basisVec2 k) := by
          simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.flip_apply] using congr_arg (fun T => T (basisVec2 k)) huniq
        have hReq : R y (fderiv ℝ (E j) y (basisVec2 k)) = fderiv ℝ (E' j) y (basisVec2 k) := by
          apply eq_of_inner_basis_eq (hF'_iso (e.symm y)) (hN'_unit (e.symm y)).1 (hN'_unit (e.symm y)).2
          · intro w
            set ww : E2 := dFwd w
            have hw_decomp : w = ww 0 • dInv (basisVec2 0) + ww 1 • dInv (basisVec2 1) := by
              have hww : ww = ww 0 • basisVec2 0 + ww 1 • basisVec2 1 := by
                ext i; fin_cases i <;> simp [basisVec2]
              have hcomp : dInv (dFwd w) = w :=
                congr_arg (fun T => T w) (mfderiv_extChartAt_symm_comp p₀ hy)
              change dInv ww = w at hcomp
              conv_lhs => rw [← hcomp, hww, map_add, map_smul, map_smul]
            have hl_eq : ∀ l : Fin 2,
                inner ℝ (R y (fderiv ℝ (E j) y (basisVec2 k))) (E' l y) =
                  inner ℝ (fderiv ℝ (E' j) y (basisVec2 k)) (E' l y) := by
              intro l
              have hREl : E' l y = R y (E l y) := by
                dsimp only [R]; rw [hE_eq y hy l, hE'_eq y hy l]
                exact (frameMap_apply_dF (hF_iso (e.symm y)) (hN_unit (e.symm y)).2 _).symm
              rw [hREl, frameMap_inner_map_map (hF_iso (e.symm y)) (hF'_iso (e.symm y))
                (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2
                (hN'_unit (e.symm y)).1 (hN'_unit (e.symm y)).2, ← hREl]
              exact hkoszul k j l
            change inner ℝ (R y (fderiv ℝ (E j) y (basisVec2 k))) (dF' w) =
              inner ℝ (fderiv ℝ (E' j) y (basisVec2 k)) (dF' w)
            rw [hw_decomp, map_add, map_smul, map_smul, ← hE'_eq_y 0, ← hE'_eq_y 1,
              inner_add_right, inner_smul_right, inner_smul_right,
              inner_add_right, inner_smul_right, inner_smul_right, hl_eq 0, hl_eq 1]
          · have hRn : N' (e.symm y) = R y (n y) := by
              dsimp only [R, n, Function.comp_apply]
              exact (frameMap_apply_N (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2).symm
            rw [hRn, frameMap_inner_map_map (hF_iso (e.symm y)) (hF'_iso (e.symm y))
              (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2
              (hN'_unit (e.symm y)).1 (hN'_unit (e.symm y)).2, ← hRn]
            have hEn0 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] (fun z => inner ℝ (E j z) (n z)) := by
              filter_upwards [hnhds] with z hz
              rw [real_inner_comm, hE_eq z hz j]
              exact ((hN_unit (e.symm z)).2 _).symm
            have hE'n0 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] (fun z => inner ℝ (E' j z) (n' z)) := by
              filter_upwards [hnhds] with z hz
              rw [real_inner_comm, hE'_eq z hz j]
              exact ((hN'_unit (e.symm z)).2 _).symm
            have hd1 := ((hE_diff j).hasFDerivAt.inner ℝ hn_diff.hasFDerivAt).congr_of_eventuallyEq hEn0
            have hd2 := ((hE'_diff j).hasFDerivAt.inner ℝ hn'_diff.hasFDerivAt).congr_of_eventuallyEq hE'n0
            have hz1 := congr_arg (fun T => T (basisVec2 k)) (hd1.unique (hasFDerivAt_const (0 : ℝ) y))
            have hz2 := congr_arg (fun T => T (basisVec2 k)) (hd2.unique (hasFDerivAt_const (0 : ℝ) y))
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.zero_apply, fderivInnerCLM_apply] at hz1 hz2
            have hREj : E' j y = R y (E j y) := by
              dsimp only [R]; rw [hE_eq y hy j, hE'_eq y hy j]
              exact (frameMap_apply_dF (hF_iso (e.symm y)) (hN_unit (e.symm y)).2 _).symm
            have hdot_eq : inner ℝ (E' j y) (fderiv ℝ n' y (basisVec2 k)) =
                inner ℝ (E j y) (fderiv ℝ n y (basisVec2 k)) := by
              rw [hREj, hdN_eq k]
              exact frameMap_inner_map_map (hF_iso (e.symm y)) (hF'_iso (e.symm y))
                (hN_unit (e.symm y)).1 (hN_unit (e.symm y)).2
                (hN'_unit (e.symm y)).1 (hN'_unit (e.symm y)).2 _ _
            change inner ℝ (fderiv ℝ (E j) y (basisVec2 k)) (n y) =
              inner ℝ (fderiv ℝ (E' j) y (basisVec2 k)) (n' y)
            linarith
        rw [hReq] at hv
        have hsub := eq_sub_of_add_eq' hv
        rwa [sub_self] at hsub
      change fderiv ℝ R y (basisVec2 k) (dF u) = 0
      rw [hu_decomp, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        ← hE_eq_y 0, ← hE_eq_y 1, hEj_zero 0, hEj_zero 1, smul_zero, smul_zero, add_zero]
    · have hRn_ev : n' =ᶠ[𝓝 y] (fun z => R z (n z)) := by
        filter_upwards [hnhds] with z hz
        dsimp only [R, n, n', Function.comp_apply]
        exact (frameMap_apply_N (hN_unit (e.symm z)).1 (hN_unit (e.symm z)).2).symm
      have hprod := hR_diff.hasFDerivAt.clm_apply hn_diff.hasFDerivAt
      have huniq := (hprod.congr_of_eventuallyEq hRn_ev).unique hn'_diff.hasFDerivAt
      have hv : R y (fderiv ℝ n y (basisVec2 k)) + fderiv ℝ R y (basisVec2 k) (n y) =
          fderiv ℝ n' y (basisVec2 k) := by
        simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply] using congr_arg (fun T => T (basisVec2 k)) huniq
      rw [hdN_eq k] at hv
      have hsub := eq_sub_of_add_eq' hv
      rwa [sub_self] at hsub
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v 0 • basisVec2 0 + v 1 • basisVec2 1 := by
    ext i; fin_cases i <;> simp [basisVec2]
  change fderiv ℝ R y v = 0
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, hdR_basis 0, hdR_basis 1]
  ext x
  simp

/-- Bonnet Uniqueness on `S²`: if two `C³` isometric immersions `F, F' : S² → ℝ³` with `C²`
unit normals `N, N'` have identical shape operator `B`, then `F' p = R (F p) + v` for a constant
ambient rigid motion `R ∈ O(3)` and `v ∈ ℝ³`. -/
private lemma congruent_of_shapeOp_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F F' N N' : S2 → E3}
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hF'_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F')
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N)
    (hN'_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N')
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hF'_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hN'_unit : ∀ p : S2, ‖N' p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N' p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hWeing' : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N' p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p (B p v)) :
    ∃ (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3), ∀ p : S2, F' p = R (F p) + v := by
  have hR_lc : IsLocallyConstant (frameMap F F' N N') := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p₀
    let e := extChartAt (𝓡 2) p₀
    have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
    have hy₀ : e p₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen (e p₀) hy₀
    have hR_c1 := contDiffOn_frameMap_chart hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hN_unit p₀
    have hconst_ball : ∀ y ∈ Metric.ball (e p₀) r,
        frameMap F F' N N' (e.symm y) = frameMap F F' N N' (e.symm (e p₀)) := by
      intro y hy
      have hconv : Convex ℝ (Metric.ball (e p₀) r) := convex_ball (e p₀) r
      have hdiff_ball : DifferentiableOn ℝ (fun z => frameMap F F' N N' (e.symm z))
          (Metric.ball (e p₀) r) :=
        (hR_c1.differentiableOn (by simp)).mono hball
      have hderiv0 : ∀ z ∈ Metric.ball (e p₀) r,
          fderivWithin ℝ (fun w => frameMap F F' N N' (e.symm w)) (Metric.ball (e p₀) r) z = 0 := by
        intro z hz
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        exact fderiv_frameMap_chart_eq_zero hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso
          hN_unit hN'_unit hWeing hWeing' p₀ (hball hz)
      exact hconv.is_const_of_fderivWithin_eq_zero hdiff_ball hderiv0 hy (Metric.mem_ball_self hr_pos)
    have he_cont : ContinuousAt e p₀ := continuousAt_extChartAt p₀
    have he_ball : ∀ᶠ q in 𝓝 p₀, e q ∈ Metric.ball (e p₀) r :=
      he_cont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    filter_upwards [he_ball, extChartAt_source_mem_nhds (I := 𝓡 2) p₀] with q hq_ball hq_src
    have h1 := hconst_ball (e q) hq_ball
    rw [e.left_inv hq_src, e.left_inv (mem_extChartAt_source p₀)] at h1
    exact h1
  obtain ⟨p₀, -⟩ := isConnected_S2.nonempty
  have hR_const : ∀ p : S2, frameMap F F' N N' p = frameMap F F' N N' p₀ := fun p =>
    hR_lc.apply_eq_of_isPreconnected isConnected_S2.isPreconnected (Set.mem_univ p) (Set.mem_univ p₀)
  let Rli : E3 →ₗᵢ[ℝ] E3 :=
    { toLinearMap := (frameMap F F' N N' p₀).toLinearMap
      norm_map' := fun w => by
        have h := frameMap_inner_map_map (hF_iso p₀) (hF'_iso p₀)
          (hN_unit p₀).1 (hN_unit p₀).2 (hN'_unit p₀).1 (hN'_unit p₀).2 w w
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
        have h1 : 0 ≤ ‖frameMap F F' N N' p₀ w‖ := norm_nonneg _
        have h2 : 0 ≤ ‖w‖ := norm_nonneg _
        change ‖frameMap F F' N N' p₀ w‖ = ‖w‖
        nlinarith }
  let R : E3 ≃ₗᵢ[ℝ] E3 := Rli.toLinearIsometryEquiv rfl
  have hR_apply : ∀ (p : S2) (w : E3), R w = frameMap F F' N N' p w := by
    intro p w
    rw [hR_const p]
    rfl
  let G : S2 → E3 := fun p => F' p - R (F p)
  have hG_lc : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q₀
    let e := extChartAt (𝓡 2) q₀
    have hopen : IsOpen e.target := isOpen_extChartAt_target q₀
    have hy₀ : e q₀ ∈ e.target := e.map_source (mem_extChartAt_source q₀)
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen (e q₀) hy₀
    have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
    have hF'_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F' := hF'_c3.of_le (by norm_num)
    have hG_c1 : ContDiffOn ℝ 1 (G ∘ e.symm) e.target := by
      have hf : ContDiffOn ℝ 1 (F ∘ e.symm) e.target :=
        (contDiffOn_comp_extChartAt_symm hF_c3 q₀).of_le (by norm_num)
      have hf' : ContDiffOn ℝ 1 (F' ∘ e.symm) e.target :=
        (contDiffOn_comp_extChartAt_symm hF'_c3 q₀).of_le (by norm_num)
      exact hf'.sub (R.toContinuousLinearMap.contDiff.comp_contDiffOn hf)
    have hconst_ball : ∀ y ∈ Metric.ball (e q₀) r,
        (G ∘ e.symm) y = (G ∘ e.symm) (e q₀) := by
      intro y hy
      have hconv : Convex ℝ (Metric.ball (e q₀) r) := convex_ball (e q₀) r
      have hdiff_ball : DifferentiableOn ℝ (G ∘ e.symm) (Metric.ball (e q₀) r) :=
        (hG_c1.differentiableOn (by simp)).mono hball
      have hderiv0 : ∀ z ∈ Metric.ball (e q₀) r,
          fderivWithin ℝ (G ∘ e.symm) (Metric.ball (e q₀) r) z = 0 := by
        intro z hz
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
        have hz_t : z ∈ e.target := hball hz
        have hnhds : e.target ∈ 𝓝 z := hopen.mem_nhds hz_t
        have hdf : HasFDerivAt (F ∘ e.symm) (fderiv ℝ (F ∘ e.symm) z) z :=
          (((contDiffOn_comp_extChartAt_symm hF_c3 q₀).contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
        have hdf' : HasFDerivAt (F' ∘ e.symm) (fderiv ℝ (F' ∘ e.symm) z) z :=
          (((contDiffOn_comp_extChartAt_symm hF'_c3 q₀).contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
        have hdG : HasFDerivAt (G ∘ e.symm)
            (fderiv ℝ (F' ∘ e.symm) z - R.toContinuousLinearMap.comp (fderiv ℝ (F ∘ e.symm) z)) z :=
          hdf'.sub (R.toContinuousLinearMap.hasFDerivAt.comp z hdf)
        rw [hdG.fderiv]
        refine ContinuousLinearMap.ext fun u => ?_
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.zero_apply]
        have h1 : fderiv ℝ (F ∘ e.symm) z u =
            mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm z) (mfderiv (𝓡 2) (𝓡 2) e.symm z u) :=
          mfderiv_comp_extChartAt_symm hF_c1 q₀ hz_t u
        have h2 : fderiv ℝ (F' ∘ e.symm) z u =
            mfderiv (𝓡 2) 𝓘(ℝ, E3) F' (e.symm z) (mfderiv (𝓡 2) (𝓡 2) e.symm z u) :=
          mfderiv_comp_extChartAt_symm hF'_c1 q₀ hz_t u
        rw [h1, h2]
        exact sub_eq_zero.mpr ((hR_apply (e.symm z) _).trans
          (frameMap_apply_dF (hF_iso (e.symm z)) (hN_unit (e.symm z)).2 _)).symm
      exact hconv.is_const_of_fderivWithin_eq_zero hdiff_ball hderiv0 hy (Metric.mem_ball_self hr_pos)
    have he_cont : ContinuousAt e q₀ := continuousAt_extChartAt q₀
    have he_ball : ∀ᶠ q in 𝓝 q₀, e q ∈ Metric.ball (e q₀) r :=
      he_cont.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))
    filter_upwards [he_ball, extChartAt_source_mem_nhds (I := 𝓡 2) q₀] with q hq_ball hq_src
    have h1 := hconst_ball (e q) hq_ball
    simp only [Function.comp_apply] at h1
    rw [e.left_inv hq_src, e.left_inv (mem_extChartAt_source q₀)] at h1
    exact h1
  refine ⟨R, G p₀, fun p => ?_⟩
  have hGp : G p = G p₀ :=
    hG_lc.apply_eq_of_isPreconnected isConnected_S2.isPreconnected (Set.mem_univ p) (Set.mem_univ p₀)
  dsimp only [G] at hGp ⊢
  rw [← hGp]
  abel

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_283568_R1_H2_R1.H3 := by
  intro h1 h2 h3 _ _ K K' F F' hF hK'_comp hK'_conv hK'_int hF'_c3 hF'_inj hF'_range hF'_iso
  rcases hF with ⟨hK_comp, hK_conv, hK_int, hF_inf, hF_inj, hF_range, hF_iso⟩
  have hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F := hF_inf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨N, B, hN_c2, hN_spec, hWeing, hB_c1, hB_sa, hB_psd, hB_det⟩ :=
    h1 K F hK_comp hK_conv hK_int hF_c3 hF_inj hF_range hF_iso
  obtain ⟨N', B', hN'_c2, hN'_spec, hWeing', hB'_c1, hB'_sa, hB'_psd, hB'_det⟩ :=
    h1 K' F' hK'_comp hK'_conv hK'_int hF'_c3 hF'_inj hF'_range hF'_iso
  have hdet0 := h2 K K' F F' N N' B B'
    hK_int hK'_int hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso
    hN_spec hN'_spec hWeing hWeing' hB_c1 hB'_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det
  have hcl := eq_on_closure_pos_gaussCurvature
    hB_c1 hB_sa hB_psd hB_det hB'_c1 hB'_sa hB'_psd hB'_det hdet0
  have hdet0_symm : ∀ p : S2,
      (endomInChart B p (extChartAt (𝓡 2) p p) - endomInChart B' p (extChartAt (𝓡 2) p p)).det = 0 := by
    intro p
    have h := hdet0 p
    rw [Matrix.det_fin_two] at h ⊢
    simp only [Matrix.sub_apply] at h ⊢
    linarith
  have hprop1 := h3 K F F' N N' B B'
    hK_comp hF_inj hF_range hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso
    (fun p => ⟨(hN_spec p).1, (hN_spec p).2.1⟩) (fun p => ⟨(hN'_spec p).1, (hN'_spec p).2.1⟩)
    hWeing hWeing' hB_c1 hB'_c1 hB_sa hB_psd hB'_sa hB'_psd hB_det hB'_det hdet0 hcl
  have hprop2 := h3 K' F' F N' N B' B
    hK'_comp hF'_inj hF'_range hF'_c3 hF_c3 hN'_c2 hN_c2 hF'_iso hF_iso
    (fun p => ⟨(hN'_spec p).1, (hN'_spec p).2.1⟩) (fun p => ⟨(hN_spec p).1, (hN_spec p).2.1⟩)
    hWeing' hWeing hB'_c1 hB_c1 hB'_sa hB'_psd hB_sa hB_psd hB'_det hB_det hdet0_symm
    (fun p hp => (hcl p hp).symm)
  have hBeq : B' = B := by
    funext p
    by_cases hBp : B p = 0
    · by_cases hB'p : B' p = 0
      · rw [hBp, hB'p]
      · exact (hprop2 p hB'p).symm
    · exact hprop1 p hBp
  subst hBeq
  exact congruent_of_shapeOp_eq hF_c3 hF'_c3 hN_c2 hN'_c2 hF_iso hF'_iso
    (fun p => ⟨(hN_spec p).1, (hN_spec p).2.1⟩)
    (fun p => ⟨(hN'_spec p).1, (hN'_spec p).2.1⟩)
    hWeing hWeing'

end OMA.R_mo_283568_R1_H2_R1_H3_R1
