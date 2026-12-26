import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# Proof of mo-379489.R1.H3.R1.H3.R1.H1 (Rectangular Prism Convex Wolff Axiom in ℝ³)

For any `δ ∈ (0, 1/2]` and any `δ`-separated finite family `Ω ⊆ S²` of directions with unit
`δ`-tubes contained in an isometric rectangular prism `R = U([0, a₀] × [0, a₁] × [0, a₂]) + x₀`,
each direction `ω ∈ Ω_R` generates a rotated cylinder `C_ω` of length `1/2` and cross-section
`[-δ/32, δ/32]²` (`volume = δ² / 512`) inside the difference body `R - R = U([-a₀, a₀] × [-a₁, a₁] × [-a₂, a₂])`
(`volume = 8 a₀ a₁ a₂`). Since `Ω` is `δ`-separated, the cylinders `C_ω` are pairwise disjoint,
yielding `|Ω_R| ≤ 4096 * a₀ * a₁ * a₂ / δ²`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1 OMA.R_mo_379489_R1_H3_R1
  OMA.R_mo_379489_R1_H3_R1_H3_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H1

private noncomputable def e0 : Space 3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def reflectToE0 (ω : Direction 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  (ℝ ∙ ((ω : Space 3) - e0))ᗮ.reflection

private lemma reflectToE0_apply (ω : Direction 3) : reflectToE0 ω (ω : Space 3) = e0 := by
  have h1 : reflectToE0 ω ((ω : Space 3) - e0) = -((ω : Space 3) - e0) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hω_norm : ‖(ω : Space 3)‖ = 1 := by simp
  have hmem : (ω : Space 3) + e0 ∈ (ℝ ∙ ((ω : Space 3) - e0))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e0 (ω : Space 3), hω_norm, norm_e0]
    ring
  have h2 : reflectToE0 ω ((ω : Space 3) + e0) = (ω : Space 3) + e0 :=
    Submodule.reflection_mem_subspace_eq_self hmem
  rw [map_sub] at h1
  rw [map_add] at h2
  have hsum : (2 : ℝ) • reflectToE0 ω (ω : Space 3) = (2 : ℝ) • e0 := by
    rw [two_smul, two_smul]
    calc reflectToE0 ω (ω : Space 3) + reflectToE0 ω (ω : Space 3)
        = (reflectToE0 ω (ω : Space 3) + reflectToE0 ω e0) +
            (reflectToE0 ω (ω : Space 3) - reflectToE0 ω e0) := by abel
      _ = ((ω : Space 3) + e0) + -((ω : Space 3) - e0) := by rw [h2, h1]
      _ = e0 + e0 := by abel
  exact smul_right_injective (Space 3) (by norm_num : (2 : ℝ) ≠ 0) hsum

private lemma volume_preimage_linearIsometryEquiv (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Set (Space 3)) :
    volume (U ⁻¹' s) = volume s := by
  have hmp : MeasurePreserving U.toMeasurableEquiv volume volume := by
    simpa [LinearIsometryEquiv.coe_toMeasurableEquiv] using U.measurePreserving
  have hpre : (U : Space 3 → Space 3) ⁻¹' s = U.toMeasurableEquiv ⁻¹' s := by
    ext x; simp [LinearIsometryEquiv.coe_toMeasurableEquiv]
  rw [hpre, hmp.measure_preimage_equiv s]

private noncomputable def toPi3 : Space 3 ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

private lemma mp_toPi3 : MeasurePreserving toPi3 volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)

private lemma volume_pi_box (S0 S1 S2 : Set ℝ) :
    volume {x : Space 3 | x 0 ∈ S0 ∧ x 1 ∈ S1 ∧ x 2 ∈ S2} =
      volume S0 * volume S1 * volume S2 := by
  let P : Set (Fin 3 → ℝ) := Set.univ.pi ![S0, S1, S2]
  have hpre : toPi3 ⁻¹' P = {x : Space 3 | x 0 ∈ S0 ∧ x 1 ∈ S1 ∧ x 2 ∈ S2} := by
    ext x
    simp only [mem_preimage, P, mem_univ_pi, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
  rw [← hpre, mp_toPi3.measure_preimage_equiv P, MeasureTheory.volume_pi_pi]
  simp [Fin.prod_univ_three, mul_assoc]

private noncomputable def cyl (ω : Direction 3) (δ : ℝ) : Set (Space 3) :=
  reflectToE0 ω ⁻¹'
    {z : Space 3 | z 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ z 1 ∈ Icc (-(δ / 32)) (δ / 32) ∧
      z 2 ∈ Icc (-(δ / 32)) (δ / 32)}

private lemma measurableSet_cyl (ω : Direction 3) (δ : ℝ) : MeasurableSet (cyl ω δ) := by
  let B : Set (Space 3) :=
    {z : Space 3 | z 0 ∈ Icc (1 / 2 : ℝ) 1 ∧ z 1 ∈ Icc (-(δ / 32)) (δ / 32) ∧
      z 2 ∈ Icc (-(δ / 32)) (δ / 32)}
  have hB : MeasurableSet B := by
    have heq : B =
        ((fun z : Space 3 => z 0) ⁻¹' Icc (1 / 2 : ℝ) 1) ∩
        ((fun z : Space 3 => z 1) ⁻¹' Icc (-(δ / 32)) (δ / 32)) ∩
        ((fun z : Space 3 => z 2) ⁻¹' Icc (-(δ / 32)) (δ / 32)) := by
      ext z; simp [B, and_assoc]
    rw [heq]
    exact ((measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable)).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable)
  exact hB.preimage (reflectToE0 ω).continuous.measurable

private lemma volume_cyl (ω : Direction 3) {δ : ℝ} (hδ : 0 < δ) :
    volume (cyl ω δ) = ENNReal.ofReal (δ ^ 2 / 512) := by
  rw [cyl, volume_preimage_linearIsometryEquiv, volume_pi_box]
  simp only [Real.volume_Icc]
  have h0 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  have h1 : δ / 32 - -(δ / 32) = δ / 16 := by ring
  rw [h0, h1, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma cyl_disjoint {δ : ℝ} (hδ : 0 < δ) {ω₁ ω₂ : Direction 3}
    (hsep : δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) :
    Disjoint (cyl ω₁ δ) (cyl ω₂ δ) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  let z₁ : Space 3 := reflectToE0 ω₁ x
  let z₂ : Space 3 := reflectToE0 ω₂ x
  let t₁ : ℝ := z₁ 0
  let t₂ : ℝ := z₂ 0
  have ht₁ : t₁ ∈ Icc (1 / 2 : ℝ) 1 := hx₁.1
  have ht₂ : t₂ ∈ Icc (1 / 2 : ℝ) 1 := hx₂.1
  let w₁ : Space 3 := x - t₁ • (ω₁ : Space 3)
  let w₂ : Space 3 := x - t₂ • (ω₂ : Space 3)
  have hw₁_lt : ‖w₁‖ < δ / 16 := by
    have h1 : ‖w₁‖ = ‖z₁ - t₁ • e0‖ := by
      dsimp [w₁, z₁]
      rw [← LinearIsometryEquiv.norm_map (reflectToE0 ω₁), map_sub, map_smul, reflectToE0_apply]
    rw [h1]
    have hsq : ‖z₁ - t₁ • e0‖ ^ 2 < (δ / 16) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hc0 : (z₁ - t₁ • e0) 0 = 0 := by simp [t₁, e0]
      have hc1 : (z₁ - t₁ • e0) 1 = z₁ 1 := by simp [e0]
      have hc2 : (z₁ - t₁ • e0) 2 = z₁ 2 := by simp [e0]
      rw [hc0, hc1, hc2]
      simp only [Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      have hsq1 : (z₁ 1) ^ 2 ≤ (δ / 32) ^ 2 := by nlinarith [hx₁.2.1.1, hx₁.2.1.2]
      have hsq2 : (z₁ 2) ^ 2 ≤ (δ / 32) ^ 2 := by nlinarith [hx₁.2.2.1, hx₁.2.2.2]
      nlinarith
    nlinarith [norm_nonneg (z₁ - t₁ • e0)]
  have hw₂_lt : ‖w₂‖ < δ / 16 := by
    have h2 : ‖w₂‖ = ‖z₂ - t₂ • e0‖ := by
      dsimp [w₂, z₂]
      rw [← LinearIsometryEquiv.norm_map (reflectToE0 ω₂), map_sub, map_smul, reflectToE0_apply]
    rw [h2]
    have hsq : ‖z₂ - t₂ • e0‖ ^ 2 < (δ / 16) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hc0 : (z₂ - t₂ • e0) 0 = 0 := by simp [t₂, e0]
      have hc1 : (z₂ - t₂ • e0) 1 = z₂ 1 := by simp [e0]
      have hc2 : (z₂ - t₂ • e0) 2 = z₂ 2 := by simp [e0]
      rw [hc0, hc1, hc2]
      simp only [Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      have hsq1 : (z₂ 1) ^ 2 ≤ (δ / 32) ^ 2 := by nlinarith [hx₂.2.1.1, hx₂.2.1.2]
      have hsq2 : (z₂ 2) ^ 2 ≤ (δ / 32) ^ 2 := by nlinarith [hx₂.2.2.1, hx₂.2.2.2]
      nlinarith
    nlinarith [norm_nonneg (z₂ - t₂ • e0)]
  have hω₁_norm : ‖(ω₁ : Space 3)‖ = 1 := by simp
  have hω₂_norm : ‖(ω₂ : Space 3)‖ = 1 := by simp
  have ht₁_diff : |‖x‖ - t₁| < δ / 16 := by
    have hnt : ‖t₁ • (ω₁ : Space 3)‖ = t₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht₁.1]), hω₁_norm, mul_one]
    rw [← hnt]
    exact (abs_norm_sub_norm_le x (t₁ • (ω₁ : Space 3))).trans_lt hw₁_lt
  have ht₂_diff : |‖x‖ - t₂| < δ / 16 := by
    have hnt : ‖t₂ • (ω₂ : Space 3)‖ = t₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht₂.1]), hω₂_norm, mul_one]
    rw [← hnt]
    exact (abs_norm_sub_norm_le x (t₂ • (ω₂ : Space 3))).trans_lt hw₂_lt
  have htdiff : |t₂ - t₁| < δ / 8 := by
    have h1 := abs_lt.mp ht₁_diff
    have h2 := abs_lt.mp ht₂_diff
    rw [abs_lt]
    constructor <;> linarith
  have hid : t₁ • ((ω₁ : Space 3) - (ω₂ : Space 3)) =
      (t₂ - t₁) • (ω₂ : Space 3) + (w₂ - w₁) := by
    dsimp [w₁, w₂]
    module
  have hub : ‖t₁ • ((ω₁ : Space 3) - (ω₂ : Space 3))‖ < δ / 4 := by
    rw [hid]
    calc ‖(t₂ - t₁) • (ω₂ : Space 3) + (w₂ - w₁)‖
        ≤ ‖(t₂ - t₁) • (ω₂ : Space 3)‖ + ‖w₂ - w₁‖ := norm_add_le _ _
      _ ≤ ‖(t₂ - t₁) • (ω₂ : Space 3)‖ + (‖w₂‖ + ‖w₁‖) := add_le_add le_rfl (norm_sub_le _ _)
      _ = |t₂ - t₁| + (‖w₂‖ + ‖w₁‖) := by
          rw [norm_smul, Real.norm_eq_abs, hω₂_norm, mul_one]
      _ < δ / 8 + (δ / 16 + δ / 16) := by linarith
      _ = δ / 4 := by ring
  have hlb : δ / 2 ≤ ‖t₁ • ((ω₁ : Space 3) - (ω₂ : Space 3))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht₁.1]), ← dist_eq_norm]
    nlinarith [ht₁.1]
  linarith

private noncomputable def diffBox (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (a₀ a₁ a₂ : ℝ) : Set (Space 3) :=
  U.symm ⁻¹' {z : Space 3 | z 0 ∈ Icc (-a₀) a₀ ∧ z 1 ∈ Icc (-a₁) a₁ ∧ z 2 ∈ Icc (-a₂) a₂}

private lemma volume_diffBox (U : Space 3 ≃ₗᵢ[ℝ] Space 3) {a₀ a₁ a₂ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂) :
    volume (diffBox U a₀ a₁ a₂) = ENNReal.ofReal (8 * (a₀ * a₁ * a₂)) := by
  rw [diffBox, volume_preimage_linearIsometryEquiv, volume_pi_box]
  simp only [Real.volume_Icc]
  have h0 : a₀ - -a₀ = 2 * a₀ := by ring
  have h1 : a₁ - -a₁ = 2 * a₁ := by ring
  have h2 : a₂ - -a₂ = 2 * a₂ := by ring
  rw [h0, h1, h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma cyl_subset_diffBox {δ : ℝ} (hδ : 0 < δ) {ω : Direction 3} {a : Space 3}
    {U : Space 3 ≃ₗᵢ[ℝ] Space 3} {x₀ : Space 3} {a₀ a₁ a₂ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hsub : {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (a + t • (ω : Space 3)) ≤ δ} ⊆
      (fun z : Space 3 => U z + x₀) ''
        {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) :
    cyl ω δ ⊆ diffBox U a₀ a₁ a₂ := by
  intro x hx
  let z : Space 3 := reflectToE0 ω x
  let t : ℝ := z 0
  have ht0 : 1 / 2 ≤ t := hx.1.1
  have ht1 : t ≤ 1 := hx.1.2
  have htpos : 0 < t := by linarith
  let v : Space 3 := t⁻¹ • x
  have hv_dist : dist v (ω : Space 3) ≤ δ := by
    have h1 : dist v (ω : Space 3) = ‖t⁻¹ • z - e0‖ := by
      rw [dist_eq_norm, ← LinearIsometryEquiv.norm_map (reflectToE0 ω), map_sub, map_smul,
        reflectToE0_apply]
    rw [h1]
    have hsq : ‖t⁻¹ • z - e0‖ ^ 2 ≤ δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hc0 : (t⁻¹ • z - e0) 0 = 0 := by
        simp [e0, t, inv_mul_cancel₀ htpos.ne']
      have hc1 : (t⁻¹ • z - e0) 1 = t⁻¹ * z 1 := by simp [e0]
      have hc2 : (t⁻¹ • z - e0) 2 = t⁻¹ * z 2 := by simp [e0]
      rw [hc0, hc1, hc2]
      simp only [Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      have hinv_le : t⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ htpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hinv_pos : 0 ≤ t⁻¹ := inv_nonneg.mpr htpos.le
      have hz1_abs : |z 1| ≤ δ / 32 := abs_le.mpr hx.2.1
      have hz2_abs : |z 2| ≤ δ / 32 := abs_le.mpr hx.2.2
      have hb1 : |t⁻¹ * z 1| ≤ δ / 16 := by
        rw [abs_mul, abs_of_nonneg hinv_pos]
        nlinarith
      have hb2 : |t⁻¹ * z 2| ≤ δ / 16 := by
        rw [abs_mul, abs_of_nonneg hinv_pos]
        nlinarith
      have hsq1 : (t⁻¹ * z 1) ^ 2 ≤ (δ / 16) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have hsq2 : (t⁻¹ * z 2) ^ 2 ≤ (δ / 16) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb2 2
      nlinarith
    nlinarith [norm_nonneg (t⁻¹ • z - e0)]
  have ha_in : a ∈ {x : Space 3 | ∃ s ∈ Icc (0 : ℝ) 1, dist x (a + s • (ω : Space 3)) ≤ δ} :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hδ.le⟩
  have hav_in : a + v ∈ {x : Space 3 | ∃ s ∈ Icc (0 : ℝ) 1, dist x (a + s • (ω : Space 3)) ≤ δ} := by
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    simpa [dist_eq_norm] using hv_dist
  rcases hsub ha_in with ⟨y₁, hy₁, hy₁_eq⟩
  rcases hsub hav_in with ⟨y₂, hy₂, hy₂_eq⟩
  have hv_eq : v = U (y₂ - y₁) := by
    have h1 : U y₂ - U y₁ = (a + v) - a := by rw [← hy₂_eq, ← hy₁_eq]; dsimp only; abel
    rw [← map_sub, add_sub_cancel_left] at h1
    exact h1.symm
  have hx_eq : x = t • v := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
  have hUx : U.symm x = t • (y₂ - y₁) := by
    rw [hx_eq, hv_eq, map_smul, LinearIsometryEquiv.symm_apply_apply]
  change U.symm x ∈ {z : Space 3 | z 0 ∈ Icc (-a₀) a₀ ∧ z 1 ∈ Icc (-a₁) a₁ ∧ z 2 ∈ Icc (-a₂) a₂}
  rw [hUx]
  simp only [mem_ofPred_eq, mem_Icc, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  refine ⟨⟨by nlinarith [hy₁.1.1, hy₁.1.2, hy₂.1.1, hy₂.1.2],
      by nlinarith [hy₁.1.1, hy₁.1.2, hy₂.1.1, hy₂.1.2]⟩,
    ⟨by nlinarith [hy₁.2.1.1, hy₁.2.1.2, hy₂.2.1.1, hy₂.2.1.2],
      by nlinarith [hy₁.2.1.1, hy₁.2.1.2, hy₂.2.1.1, hy₂.2.1.2]⟩,
    ⟨by nlinarith [hy₁.2.2.1, hy₁.2.2.2, hy₂.2.2.1, hy₂.2.2.2],
      by nlinarith [hy₁.2.2.1, hy₁.2.2.2, hy₂.2.2.1, hy₂.2.2.2]⟩⟩

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1.H1 := by
  open OMA.P_mo_379489_R1_H3_R1_H3_R1_H1 in
  intro δ hδpos _hδhalf Ω c hsep U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ Ω_R hΩ_R_sub hΩ_R_in
  have hdisj : Set.PairwiseDisjoint (Ω_R : Set (Direction 3)) (fun ω => cyl ω δ) := by
    intro ω₁ h₁ ω₂ h₂ hne
    exact cyl_disjoint hδpos (hsep ω₁ (hΩ_R_sub h₁) ω₂ (hΩ_R_sub h₂) hne)
  have hsub : (⋃ ω ∈ Ω_R, cyl ω δ) ⊆ diffBox U a₀ a₁ a₂ :=
    iUnion₂_subset fun ω hω => cyl_subset_diffBox hδpos ha₀ ha₁ ha₂ (hΩ_R_in ω hω)
  have henn : (Ω_R.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 / 512) ≤
      ENNReal.ofReal (8 * (a₀ * a₁ * a₂)) := by
    calc (Ω_R.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 / 512)
        = ∑ _ω ∈ Ω_R, ENNReal.ofReal (δ ^ 2 / 512) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ ω ∈ Ω_R, volume (cyl ω δ) :=
          Finset.sum_congr rfl fun ω _ => (volume_cyl ω hδpos).symm
      _ = volume (⋃ ω ∈ Ω_R, cyl ω δ) :=
          (measure_biUnion_finset hdisj (fun ω _ => measurableSet_cyl ω δ)).symm
      _ ≤ volume (diffBox U a₀ a₁ a₂) := measure_mono hsub
      _ = ENNReal.ofReal (8 * (a₀ * a₁ * a₂)) := volume_diffBox U ha₀ ha₁ ha₂
  have hreal : (Ω_R.card : ℝ) * (δ ^ 2 / 512) ≤ 8 * (a₀ * a₁ * a₂) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h
  rw [le_div_iff₀ (sq_pos_of_pos hδpos)]
  linarith
