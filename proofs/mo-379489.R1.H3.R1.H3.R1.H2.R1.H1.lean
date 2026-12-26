import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Proof of mo-379489.R1.H3.R1.H3.R1.H2.R1.H1 (L^2 Cordoba-Bush bound under Prism Convex Wolff Axiom)

For every `ε > 1`, we prove the shaded `δ`-tube volume estimate under the rectangular prism
Convex Wolff Axiom with `η = (ε - 1) / 3`, `δ₀ = 1 / 2`, and `C = 1 / 49536`.

For each tube `p ∈ T`, we partition intersecting tubes `q ∈ T` into dyadic angular shells
by `sPerp p.1 q.1 = ‖q.1 - ⟪q.1, p.1⟫ p.1‖`. Every intersecting `q` with `sPerp p.1 q.1 ≤ θ`
lies in an explicit rectangular prism of volume `(3 + 6δ)(2θ + 6δ)^2`, while every `q` with
`sPerp p.1 q.1 ≥ θ / 2` has `vol(tube p ∩ tube q) ≤ 80 δ^3 / θ`. Summing the convergent dyadic
series gives `∫ (∑ 1_{tube p})^2 ≤ 49536 δ^{-η} δ^3 |T|^2`, and an AM-GM Cauchy-Schwarz
argument on `V` yields `vol(V) ≥ (1 / 49536) δ^{1 + 3η} = (1 / 49536) δ^ε`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H1

private noncomputable def e0 : Space 3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma inner_e0 (z : Space 3) : ⟪z, e0⟫ = z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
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

private lemma reflectToE0_coord0 (ω : Direction 3) (v : Space 3) :
    (reflectToE0 ω v) 0 = ⟪v, (ω : Space 3)⟫ := by
  rw [← inner_e0, ← reflectToE0_apply ω, (reflectToE0 ω).inner_map_map]

private noncomputable def perpVec (ω : Direction 3) (v : Space 3) : Space 3 :=
  v - ⟪v, (ω : Space 3)⟫ • (ω : Space 3)

private lemma perpVec_self (ω : Direction 3) : perpVec ω (ω : Space 3) = 0 := by
  have hω : ‖(ω : Space 3)‖ = 1 := by simp
  dsimp [perpVec]
  rw [real_inner_self_eq_norm_sq, hω]
  simp

private lemma perpVec_add (ω : Direction 3) (u v : Space 3) :
    perpVec ω (u + v) = perpVec ω u + perpVec ω v := by
  dsimp [perpVec]
  rw [inner_add_left, add_smul]
  module

private lemma perpVec_sub (ω : Direction 3) (u v : Space 3) :
    perpVec ω (u - v) = perpVec ω u - perpVec ω v := by
  dsimp [perpVec]
  rw [inner_sub_left, sub_smul]
  module

private lemma perpVec_smul (ω : Direction 3) (c : ℝ) (v : Space 3) :
    perpVec ω (c • v) = c • perpVec ω v := by
  dsimp [perpVec]
  rw [inner_smul_left]
  simp only [RCLike.conj_to_real]
  module

private lemma norm_perpVec_le (ω : Direction 3) (v : Space 3) : ‖perpVec ω v‖ ≤ ‖v‖ := by
  have hω : ‖(ω : Space 3)‖ = 1 := by simp
  have hsq : ‖perpVec ω v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    dsimp [perpVec]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (ω : Space 3) v, hω]
    simp only [RCLike.conj_to_real]
    nlinarith [sq_nonneg ⟪v, (ω : Space 3)⟫]
  nlinarith [norm_nonneg (perpVec ω v), norm_nonneg v]

private lemma abs_reflectToE0_coord1_le (ω : Direction 3) (v : Space 3) :
    |(reflectToE0 ω v) 1| ≤ ‖perpVec ω v‖ := by
  let z := reflectToE0 ω v
  have hmap : reflectToE0 ω (perpVec ω v) = z - (z 0) • e0 := by
    dsimp [perpVec, z]
    rw [map_sub, map_smul, reflectToE0_apply, reflectToE0_coord0]
  have hnorm : ‖z - (z 0) • e0‖ = ‖perpVec ω v‖ := by
    rw [← hmap, LinearIsometryEquiv.norm_map]
  have hsq : (z 1) ^ 2 ≤ ‖perpVec ω v‖ ^ 2 := by
    rw [← hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc1 : (z - (z 0) • e0) 1 = z 1 := by simp [e0]
    rw [hc1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((z - (z 0) • e0) 0), sq_nonneg ((z - (z 0) • e0) 2)]
  nlinarith [abs_nonneg (z 1), norm_nonneg (perpVec ω v), sq_abs (z 1)]

private lemma abs_reflectToE0_coord2_le (ω : Direction 3) (v : Space 3) :
    |(reflectToE0 ω v) 2| ≤ ‖perpVec ω v‖ := by
  let z := reflectToE0 ω v
  have hmap : reflectToE0 ω (perpVec ω v) = z - (z 0) • e0 := by
    dsimp [perpVec, z]
    rw [map_sub, map_smul, reflectToE0_apply, reflectToE0_coord0]
  have hnorm : ‖z - (z 0) • e0‖ = ‖perpVec ω v‖ := by
    rw [← hmap, LinearIsometryEquiv.norm_map]
  have hsq : (z 2) ^ 2 ≤ ‖perpVec ω v‖ ^ 2 := by
    rw [← hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc2 : (z - (z 0) • e0) 2 = z 2 := by simp [e0]
    rw [hc2]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((z - (z 0) • e0) 0), sq_nonneg ((z - (z 0) • e0) 1)]
  nlinarith [abs_nonneg (z 2), norm_nonneg (perpVec ω v), sq_abs (z 2)]

private lemma abs_reflectToE0_coord_le_norm (ω : Direction 3) (v : Space 3) (i : Fin 3) :
    |(reflectToE0 ω v) i| ≤ ‖v‖ := by
  have h1 : |(reflectToE0 ω v) i| ≤ ‖reflectToE0 ω v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (reflectToE0 ω v) i
  simpa using h1

private noncomputable def sPerp (ω₁ ω₂ : Direction 3) : ℝ :=
  ‖perpVec ω₁ (ω₂ : Space 3)‖

private lemma sPerp_nonneg (ω₁ ω₂ : Direction 3) : 0 ≤ sPerp ω₁ ω₂ :=
  norm_nonneg _

private lemma sPerp_le_one (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ ≤ 1 := by
  calc sPerp ω₁ ω₂ = ‖perpVec ω₁ (ω₂ : Space 3)‖ := rfl
    _ ≤ ‖(ω₂ : Space 3)‖ := norm_perpVec_le ω₁ (ω₂ : Space 3)
    _ = 1 := by simp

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

private lemma volume_affine_box (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (_ha₂ : 0 ≤ a₂) :
    volume ((fun z : Space 3 => U z + x₀) ''
      {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
      ENNReal.ofReal (a₀ * a₁ * a₂) := by
  let S : Set (Space 3) := {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  have heq : (fun z : Space 3 => U z + x₀) '' S =
      (fun y : Space 3 => y + (-x₀)) ⁻¹' (U.symm ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [add_assoc] using hz
    · intro hy
      refine ⟨U.symm (y + (-x₀)), hy, ?_⟩
      simp [add_assoc]
  rw [heq, MeasureTheory.measure_preimage_add_right, volume_preimage_linearIsometryEquiv,
    volume_pi_box]
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_mul (mul_nonneg ha₀ ha₁)]

private def tube (δ : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
  {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private lemma measurableSet_tube (δ : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet (tube δ p) := by
  have heq : tube δ p =
      (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : Space 3))), ⟨ht, ?_⟩, by exact add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space 3) δ)
  have hcont : Continuous (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) := by
    fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

private lemma volume_tube_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (p : Direction 3 × Space 3) :
    volume (tube δ p) ≤ ENNReal.ofReal (8 * δ ^ 2) := by
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
  let shift : Space 3 := WithLp.toLp 2 ![δ, δ, δ]
  let x₀ : Space 3 := p.2 - U shift
  let B : Set (Space 3) := (fun z : Space 3 => U z + x₀) ''
    {z : Space 3 | z 0 ∈ Icc 0 (1 + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
  have hsub : tube δ p ⊆ B := by
    rintro x ⟨t, ht, hdist⟩
    let u : Space 3 := x - (p.2 + t • (p.1 : Space 3))
    have hu : ‖u‖ ≤ δ := by simpa [u, dist_eq_norm] using hdist
    let z : Space 3 := reflectToE0 p.1 (x - p.2) + shift
    have hz_eq : U z + x₀ = x := by
      dsimp [z, U, x₀]
      rw [map_add, LinearIsometryEquiv.symm_apply_apply]
      abel
    have hxm : x - p.2 = t • (p.1 : Space 3) + u := by dsimp [u]; abel
    have hmap : reflectToE0 p.1 (x - p.2) = t • e0 + reflectToE0 p.1 u := by
      rw [hxm, map_add, map_smul, reflectToE0_apply]
    have hu0 : |(reflectToE0 p.1 u) 0| ≤ δ := (abs_reflectToE0_coord_le_norm p.1 u 0).trans hu
    have hu1 : |(reflectToE0 p.1 u) 1| ≤ δ := (abs_reflectToE0_coord_le_norm p.1 u 1).trans hu
    have hu2 : |(reflectToE0 p.1 u) 2| ≤ δ := (abs_reflectToE0_coord_le_norm p.1 u 2).trans hu
    have hu0' := abs_le.mp hu0
    have hu1' := abs_le.mp hu1
    have hu2' := abs_le.mp hu2
    refine ⟨z, ?_, hz_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · have hz0 : z 0 = t + (reflectToE0 p.1 u) 0 + δ := by
        simp [z, hmap, e0, shift]
      rw [hz0]; constructor <;> linarith [ht.1, ht.2, hu0'.1, hu0'.2]
    · have hz1 : z 1 = (reflectToE0 p.1 u) 1 + δ := by
        simp [z, hmap, e0, shift]
      rw [hz1]; constructor <;> linarith [hu1'.1, hu1'.2]
    · have hz2 : z 2 = (reflectToE0 p.1 u) 2 + δ := by
        simp [z, hmap, e0, shift]
      rw [hz2]; constructor <;> linarith [hu2'.1, hu2'.2]
  calc volume (tube δ p)
      ≤ volume B := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * δ) * (2 * δ) * (2 * δ)) :=
        volume_affine_box U x₀ (by positivity) (by positivity) (by positivity)
    _ ≤ ENNReal.ofReal (8 * δ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

private lemma volume_tube_inter_le {δ : ℝ} (hδ : 0 < δ)
    (p q : Direction 3 × Space 3) (hs : 0 < sPerp p.1 q.1) :
    volume (tube δ p ∩ tube δ q) ≤
      ENNReal.ofReal ((8 * δ / sPerp p.1 q.1 + 2 * δ) * (2 * δ) * (2 * δ)) := by
  by_cases hne : (tube δ p ∩ tube δ q).Nonempty
  · obtain ⟨x₀, ⟨t₁, ht₁, hd₁⟩, ⟨s₁, hs₁, hdq₁⟩⟩ := hne
    let u₁ : Space 3 := x₀ - (p.2 + t₁ • (p.1 : Space 3))
    let v₁ : Space 3 := x₀ - (q.2 + s₁ • (q.1 : Space 3))
    have hu₁ : ‖u₁‖ ≤ δ := by simpa [u₁, dist_eq_norm] using hd₁
    have hv₁ : ‖v₁‖ ≤ δ := by simpa [v₁, dist_eq_norm] using hdq₁
    let L : ℝ := 4 * δ / sPerp p.1 q.1
    have hL : 0 ≤ L := by positivity
    let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 q.1).symm
    let shift : Space 3 := WithLp.toLp 2 ![L + δ, δ, δ]
    let base : Space 3 := q.2 + s₁ • (q.1 : Space 3) - U shift
    let B : Set (Space 3) := (fun z : Space 3 => U z + base) ''
      {z : Space 3 | z 0 ∈ Icc 0 (2 * L + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
    have hsub : tube δ p ∩ tube δ q ⊆ B := by
      rintro y ⟨⟨t₂, ht₂, hd₂⟩, ⟨s₂, hs₂, hdq₂⟩⟩
      let u₂ : Space 3 := y - (p.2 + t₂ • (p.1 : Space 3))
      let v₂ : Space 3 := y - (q.2 + s₂ • (q.1 : Space 3))
      have hu₂ : ‖u₂‖ ≤ δ := by simpa [u₂, dist_eq_norm] using hd₂
      have hv₂ : ‖v₂‖ ≤ δ := by simpa [v₂, dist_eq_norm] using hdq₂
      have hdiff : (s₂ - s₁) • (q.1 : Space 3) =
          (t₂ - t₁) • (p.1 : Space 3) + ((u₂ - u₁) - (v₂ - v₁)) := by
        dsimp [u₁, u₂, v₁, v₂]
        module
      have hperp : (s₂ - s₁) • perpVec p.1 (q.1 : Space 3) =
          perpVec p.1 ((u₂ - u₁) - (v₂ - v₁)) := by
        calc (s₂ - s₁) • perpVec p.1 (q.1 : Space 3)
            = perpVec p.1 ((s₂ - s₁) • (q.1 : Space 3)) := (perpVec_smul p.1 _ _).symm
          _ = perpVec p.1 ((t₂ - t₁) • (p.1 : Space 3) + ((u₂ - u₁) - (v₂ - v₁))) := by rw [hdiff]
          _ = (t₂ - t₁) • perpVec p.1 (p.1 : Space 3) +
                perpVec p.1 ((u₂ - u₁) - (v₂ - v₁)) := by rw [perpVec_add, perpVec_smul]
          _ = perpVec p.1 ((u₂ - u₁) - (v₂ - v₁)) := by rw [perpVec_self, smul_zero, zero_add]
      have hs_diff : |s₂ - s₁| ≤ L := by
        have h1 : |s₂ - s₁| * sPerp p.1 q.1 ≤ 4 * δ := by
          calc |s₂ - s₁| * sPerp p.1 q.1
              = ‖(s₂ - s₁) • perpVec p.1 (q.1 : Space 3)‖ := by
                  rw [norm_smul, Real.norm_eq_abs]; rfl
            _ = ‖perpVec p.1 ((u₂ - u₁) - (v₂ - v₁))‖ := by rw [hperp]
            _ ≤ ‖(u₂ - u₁) - (v₂ - v₁)‖ := norm_perpVec_le p.1 _
            _ ≤ ‖u₂ - u₁‖ + ‖v₂ - v₁‖ := norm_sub_le _ _
            _ ≤ (‖u₂‖ + ‖u₁‖) + (‖v₂‖ + ‖v₁‖) :=
                add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
            _ ≤ 4 * δ := by linarith
        exact (le_div_iff₀ hs).mpr h1
      let z : Space 3 := reflectToE0 q.1 (y - (q.2 + s₁ • (q.1 : Space 3))) + shift
      have hz_eq : U z + base = y := by
        dsimp [z, U, base]
        rw [map_add, LinearIsometryEquiv.symm_apply_apply]
        abel
      have hym : y - (q.2 + s₁ • (q.1 : Space 3)) = (s₂ - s₁) • (q.1 : Space 3) + v₂ := by
        dsimp [v₂]; module
      have hmap : reflectToE0 q.1 (y - (q.2 + s₁ • (q.1 : Space 3))) =
          (s₂ - s₁) • e0 + reflectToE0 q.1 v₂ := by
        rw [hym, map_add, map_smul, reflectToE0_apply]
      have hv0' := abs_le.mp ((abs_reflectToE0_coord_le_norm q.1 v₂ 0).trans hv₂)
      have hv1' := abs_le.mp ((abs_reflectToE0_coord_le_norm q.1 v₂ 1).trans hv₂)
      have hv2' := abs_le.mp ((abs_reflectToE0_coord_le_norm q.1 v₂ 2).trans hv₂)
      have hs_diff' := abs_le.mp hs_diff
      refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
      · have hz0 : z 0 = (s₂ - s₁) + (reflectToE0 q.1 v₂) 0 + (L + δ) := by
          simp [z, hmap, e0, shift]
        rw [hz0]; constructor <;> linarith [hs_diff'.1, hs_diff'.2, hv0'.1, hv0'.2]
      · have hz1 : z 1 = (reflectToE0 q.1 v₂) 1 + δ := by
          simp [z, hmap, e0, shift]
        rw [hz1]; constructor <;> linarith [hv1'.1, hv1'.2]
      · have hz2 : z 2 = (reflectToE0 q.1 v₂) 2 + δ := by
          simp [z, hmap, e0, shift]
        rw [hz2]; constructor <;> linarith [hv2'.1, hv2'.2]
    calc volume (tube δ p ∩ tube δ q)
        ≤ volume B := measure_mono hsub
      _ = ENNReal.ofReal ((2 * L + 2 * δ) * (2 * δ) * (2 * δ)) :=
          volume_affine_box U base (by positivity) (by positivity) (by positivity)
      _ = ENNReal.ofReal ((8 * δ / sPerp p.1 q.1 + 2 * δ) * (2 * δ) * (2 * δ)) := by
          congr 1; dsimp [L]; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

private lemma volume_tube_inter_le_of_theta {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hθ2 : θ ≤ 2)
    (p q : Direction 3 × Space 3) (hlo : θ / 2 ≤ sPerp p.1 q.1) :
    volume (tube δ p ∩ tube δ q) ≤ ENNReal.ofReal (80 * δ ^ 3 / θ) := by
  have hs : 0 < sPerp p.1 q.1 := by linarith
  refine (volume_tube_inter_le hδ p q hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h1 : 8 * δ / sPerp p.1 q.1 ≤ 16 * δ / θ := by
    rw [div_le_div_iff₀ hs hθ]
    nlinarith
  have h2 : 2 * δ ≤ 4 * δ / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith
  have h3 : (8 * δ / sPerp p.1 q.1 + 2 * δ) * (2 * δ) * (2 * δ) ≤
      (16 * δ / θ + 4 * δ / θ) * (2 * δ) * (2 * δ) := by
    gcongr
  have h4 : (16 * δ / θ + 4 * δ / θ) * (2 * δ) * (2 * δ) = 80 * δ ^ 3 / θ := by
    field_simp [hθ.ne']
    ring
  linarith

private lemma tube_subset_shell_prism {δ θ : ℝ} (_hδ : 0 < δ) (_hθ : 0 ≤ θ)
    (p q : Direction 3 × Space 3)
    (hne : (tube δ p ∩ tube δ q).Nonempty) (hs : sPerp p.1 q.1 ≤ θ) :
    tube δ q ⊆
      (fun z : Space 3 => (reflectToE0 p.1).symm z +
        (p.2 - (reflectToE0 p.1).symm (WithLp.toLp 2 ![1 + 3 * δ, θ + 3 * δ, θ + 3 * δ]))) ''
      {z : Space 3 | z 0 ∈ Icc 0 (3 + 6 * δ) ∧ z 1 ∈ Icc 0 (2 * θ + 6 * δ) ∧
        z 2 ∈ Icc 0 (2 * θ + 6 * δ)} := by
  obtain ⟨x₀, ⟨t₀, ht₀, hdp₀⟩, ⟨s₀, hs₀, hdq₀⟩⟩ := hne
  let u₀ : Space 3 := x₀ - (p.2 + t₀ • (p.1 : Space 3))
  let v₀ : Space 3 := x₀ - (q.2 + s₀ • (q.1 : Space 3))
  have hu₀ : ‖u₀‖ ≤ δ := by simpa [u₀, dist_eq_norm] using hdp₀
  have hv₀ : ‖v₀‖ ≤ δ := by simpa [v₀, dist_eq_norm] using hdq₀
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
  let shift : Space 3 := WithLp.toLp 2 ![1 + 3 * δ, θ + 3 * δ, θ + 3 * δ]
  rintro y ⟨s, hsI, hdq⟩
  let w : Space 3 := y - (q.2 + s • (q.1 : Space 3))
  have hw : ‖w‖ ≤ δ := by simpa [w, dist_eq_norm] using hdq
  let err : Space 3 := u₀ - v₀ + w
  have herr : ‖err‖ ≤ 3 * δ := by
    calc ‖err‖ = ‖u₀ - v₀ + w‖ := rfl
      _ ≤ ‖u₀ - v₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖u₀‖ + ‖v₀‖) + ‖w‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 3 * δ := by linarith
  have hydiff : y - p.2 = t₀ • (p.1 : Space 3) + (s - s₀) • (q.1 : Space 3) + err := by
    dsimp [u₀, v₀, w, err]
    module
  have hs_abs : |s - s₀| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hsI.1, hsI.2, hs₀.1, hs₀.2]
  have hcoord0 : |⟪y - p.2, (p.1 : Space 3)⟫ - t₀| ≤ 1 + 3 * δ := by
    have hωp : ‖(p.1 : Space 3)‖ = 1 := by simp
    have hωq : ‖(q.1 : Space 3)‖ = 1 := by simp
    have hexp : ⟪y - p.2, (p.1 : Space 3)⟫ - t₀ =
        (s - s₀) * ⟪(q.1 : Space 3), (p.1 : Space 3)⟫ + ⟪err, (p.1 : Space 3)⟫ := by
      rw [hydiff, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hωp]
      simp only [RCLike.conj_to_real]
      ring
    rw [hexp]
    have hq1 : |⟪(q.1 : Space 3), (p.1 : Space 3)⟫| ≤ 1 := by
      calc |⟪(q.1 : Space 3), (p.1 : Space 3)⟫|
          ≤ ‖(q.1 : Space 3)‖ * ‖(p.1 : Space 3)‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hωq, hωp, mul_one]
    have hq2 : |⟪err, (p.1 : Space 3)⟫| ≤ 3 * δ := by
      calc |⟪err, (p.1 : Space 3)⟫|
          ≤ ‖err‖ * ‖(p.1 : Space 3)‖ := abs_real_inner_le_norm _ _
        _ = ‖err‖ := by rw [hωp, mul_one]
        _ ≤ 3 * δ := herr
    calc |(s - s₀) * ⟪(q.1 : Space 3), (p.1 : Space 3)⟫ + ⟪err, (p.1 : Space 3)⟫|
        ≤ |(s - s₀) * ⟪(q.1 : Space 3), (p.1 : Space 3)⟫| + |⟪err, (p.1 : Space 3)⟫| :=
          abs_add_le _ _
      _ = |s - s₀| * |⟪(q.1 : Space 3), (p.1 : Space 3)⟫| + |⟪err, (p.1 : Space 3)⟫| := by
          rw [abs_mul]
      _ ≤ 1 * 1 + 3 * δ := by nlinarith [abs_nonneg (s - s₀), abs_nonneg ⟪(q.1 : Space 3), (p.1 : Space 3)⟫]
      _ = 1 + 3 * δ := by ring
  have hperp_bd : ‖perpVec p.1 (y - p.2)‖ ≤ θ + 3 * δ := by
    have hp : perpVec p.1 (y - p.2) =
        (s - s₀) • perpVec p.1 (q.1 : Space 3) + perpVec p.1 err := by
      rw [hydiff, perpVec_add, perpVec_add, perpVec_smul, perpVec_smul, perpVec_self,
        smul_zero, zero_add]
    rw [hp]
    calc ‖(s - s₀) • perpVec p.1 (q.1 : Space 3) + perpVec p.1 err‖
        ≤ ‖(s - s₀) • perpVec p.1 (q.1 : Space 3)‖ + ‖perpVec p.1 err‖ := norm_add_le _ _
      _ = |s - s₀| * sPerp p.1 q.1 + ‖perpVec p.1 err‖ := by
          rw [norm_smul, Real.norm_eq_abs]; rfl
      _ ≤ 1 * θ + ‖err‖ := by
          have h1 : |s - s₀| * sPerp p.1 q.1 ≤ 1 * θ :=
            mul_le_mul hs_abs hs (sPerp_nonneg _ _) (by norm_num)
          exact add_le_add h1 (norm_perpVec_le p.1 err)
      _ ≤ θ + 3 * δ := by linarith
  let z : Space 3 := reflectToE0 p.1 (y - p.2) + shift
  have hz_eq : U z + (p.2 - U shift) = y := by
    dsimp [z, U]
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
    abel
  have hc0' := abs_le.mp hcoord0
  have hc1' := abs_le.mp ((abs_reflectToE0_coord1_le p.1 (y - p.2)).trans hperp_bd)
  have hc2' := abs_le.mp ((abs_reflectToE0_coord2_le p.1 (y - p.2)).trans hperp_bd)
  refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
  · have hz0 : z 0 = ⟪y - p.2, (p.1 : Space 3)⟫ + (1 + 3 * δ) := by
      simp [z, reflectToE0_coord0, shift, inner_sub_left]
    rw [hz0]; constructor <;> linarith [ht₀.1, ht₀.2, hc0'.1, hc0'.2]
  · have hz1 : z 1 = (reflectToE0 p.1 (y - p.2)) 1 + (θ + 3 * δ) := by
      simp [z, shift]
    rw [hz1]; constructor <;> linarith [hc1'.1, hc1'.2]
  · have hz2 : z 2 = (reflectToE0 p.1 (y - p.2)) 2 + (θ + 3 * δ) := by
      simp [z, shift]
    rw [hz2]; constructor <;> linarith [hc2'.1, hc2'.2]

private lemma sum_geom_two_pow (K : ℕ) :
    ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) = 2 * ((2 : ℝ) ^ K - 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_inter_le {δ η : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (T : Finset (Direction 3 × Space 3))
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (p : Direction 3 × Space 3) :
    ∑ q ∈ T, volume (tube δ p ∩ tube δ q) ≤
      ENNReal.ofReal (49536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ (2 : ℝ) ^ n * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 1 < (2 : ℝ) ^ n * δ := (div_lt_iff₀ hδ).mp (hn.trans h2n)
    exact h1.le
  let K : ℕ := Nat.find hex
  have hK_ge : 1 ≤ (2 : ℝ) ^ K * δ := Nat.find_spec hex
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, pow_zero, one_mul] at hK_ge
    linarith
  have hK_lt : (2 : ℝ) ^ K * δ < 2 := by
    have hprev : ¬ (1 ≤ (2 : ℝ) ^ (K - 1) * δ) :=
      Nat.find_min hex (Nat.sub_lt hK_pos Nat.one_pos)
    push Not at hprev
    have h2 : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
    rw [h2]
    linarith
  let A₀ : Finset (Direction 3 × Space 3) :=
    T.filter (fun q => (tube δ p ∩ tube δ q).Nonempty ∧ sPerp p.1 q.1 ≤ δ)
  let A : ℕ → Finset (Direction 3 × Space 3) := fun k =>
    T.filter (fun q => (tube δ p ∩ tube δ q).Nonempty ∧
      (2 : ℝ) ^ k * δ < sPerp p.1 q.1 ∧ sPerp p.1 q.1 ≤ (2 : ℝ) ^ (k + 1) * δ)
  have hcover : ∀ q ∈ T,
      volume (tube δ p ∩ tube δ q) ≤
        (if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
        ∑ k ∈ Finset.range K, (if q ∈ A k then volume (tube δ p ∩ tube δ q) else 0) := by
    intro q hq
    by_cases hne : (tube δ p ∩ tube δ q).Nonempty
    · by_cases hle : sPerp p.1 q.1 ≤ δ
      · have hmem : q ∈ A₀ := Finset.mem_filter.mpr ⟨hq, hne, hle⟩
        rw [if_pos hmem]
        exact le_self_add
      · push Not at hle
        have hexm : ∃ m : ℕ, sPerp p.1 q.1 ≤ (2 : ℝ) ^ m * δ :=
          ⟨K, (sPerp_le_one p.1 q.1).trans hK_ge⟩
        let m : ℕ := Nat.find hexm
        have hm_spec : sPerp p.1 q.1 ≤ (2 : ℝ) ^ m * δ := Nat.find_spec hexm
        have hm_leK : m ≤ K := Nat.find_min' hexm ((sPerp_le_one p.1 q.1).trans hK_ge)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', pow_zero, one_mul] at hm_spec
          linarith
        let k : ℕ := m - 1
        have hk_lt : k < K := lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.one_pos) hm_leK
        have hk_gt : (2 : ℝ) ^ k * δ < sPerp p.1 q.1 := by
          have hnot := Nat.find_min hexm (Nat.sub_lt hm_pos Nat.one_pos)
          exact lt_of_not_ge hnot
        have hk_le : sPerp p.1 q.1 ≤ (2 : ℝ) ^ (k + 1) * δ := by
          rwa [Nat.sub_add_cancel hm_pos]
        have hmem : q ∈ A k := Finset.mem_filter.mpr ⟨hq, hne, hk_gt, hk_le⟩
        refine le_trans ?_ le_add_self
        have hterm : volume (tube δ p ∩ tube δ q) =
            (if q ∈ A k then volume (tube δ p ∩ tube δ q) else 0) := by
          rw [if_pos hmem]
        exact hterm.le.trans (Finset.single_le_sum
          (f := fun i => if q ∈ A i then volume (tube δ p ∩ tube δ q) else 0)
          (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr hk_lt))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  have hsum_split :
      ∑ q ∈ T, volume (tube δ p ∩ tube δ q) ≤
        ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
        ∑ k ∈ Finset.range K, ∑ q ∈ A k, volume (tube δ p ∩ tube δ q) := by
    calc ∑ q ∈ T, volume (tube δ p ∩ tube δ q)
        ≤ ∑ q ∈ T, ((if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
            ∑ k ∈ Finset.range K, (if q ∈ A k then volume (tube δ p ∩ tube δ q) else 0)) :=
          Finset.sum_le_sum hcover
      _ = (∑ q ∈ T, if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
            ∑ q ∈ T, ∑ k ∈ Finset.range K,
              (if q ∈ A k then volume (tube δ p ∩ tube δ q) else 0) :=
          Finset.sum_add_distrib
      _ = ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
            ∑ k ∈ Finset.range K, ∑ q ∈ A k, volume (tube δ p ∩ tube δ q) := by
          congr 1
          · rw [← Finset.sum_filter]
            have hf : T.filter (fun q => q ∈ A₀) = A₀ := by
              ext q; simp [A₀]
            rw [hf]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter]
            have hf : T.filter (fun q => q ∈ A k) = A k := by
              ext q; simp [A]
            rw [hf]
  have hA₀_card : (A₀.card : ℝ) ≤ 384 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ) := by
    have hw := hWolff (reflectToE0 p.1).symm
      (p.2 - (reflectToE0 p.1).symm (WithLp.toLp 2 ![1 + 3 * δ, δ + 3 * δ, δ + 3 * δ]))
      (3 + 6 * δ) (2 * δ + 6 * δ) (2 * δ + 6 * δ)
      (by positivity) (by positivity) (by positivity)
      A₀ (Finset.filter_subset _ T)
      (fun q hq => by
        have hq' := (Finset.mem_filter.mp hq).2
        exact tube_subset_shell_prism hδ hδ.le p q hq'.1 hq'.2)
    have hvol : (3 + 6 * δ) * (2 * δ + 6 * δ) * (2 * δ + 6 * δ) ≤ 384 * δ ^ 2 := by
      have h1 : 3 + 6 * δ ≤ 6 := by linarith
      have h2 : (2 * δ + 6 * δ) * (2 * δ + 6 * δ) = 64 * δ ^ 2 := by ring
      calc (3 + 6 * δ) * (2 * δ + 6 * δ) * (2 * δ + 6 * δ)
          = (3 + 6 * δ) * ((2 * δ + 6 * δ) * (2 * δ + 6 * δ)) := by ring
        _ = (3 + 6 * δ) * (64 * δ ^ 2) := by rw [h2]
        _ ≤ 6 * (64 * δ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 384 * δ ^ 2 := by ring
    calc (A₀.card : ℝ)
        ≤ δ ^ (-η) * ((3 + 6 * δ) * (2 * δ + 6 * δ) * (2 * δ + 6 * δ)) * (T.card : ℝ) := hw
      _ ≤ δ ^ (-η) * (384 * δ ^ 2) * (T.card : ℝ) := by gcongr
      _ = 384 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ) := by ring
  have hA₀_sum :
      ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (1536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
    calc ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _q ∈ A₀, ENNReal.ofReal (8 * δ ^ 2) := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact (measure_mono Set.inter_subset_left).trans (volume_tube_le hδ hδ2 p)
      _ = (A₀.card : ℝ≥0∞) * ENNReal.ofReal (8 * δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((A₀.card : ℝ) * (8 * δ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (A₀.card : ℝ) * (8 * δ ^ 2) ≤
              (384 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ)) * (8 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right hA₀_card (by positivity)
          have h2 : (384 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ)) * (8 * δ ^ 2) =
              3072 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * δ := by ring
          have h3 : 3072 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * δ ≤
              3072 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * (1 / 2) := by
            have hnn : 0 ≤ 3072 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left hδ2 hnn
          linarith
  have hAk_sum : ∀ k ∈ Finset.range K,
      ∑ q ∈ A k, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * ((2 : ℝ) ^ (k + 1) * δ)) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    let θ : ℝ := (2 : ℝ) ^ (k + 1) * δ
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_ge : 2 * δ ≤ θ := by
      dsimp [θ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ']
      nlinarith
    have hθ_le2 : θ ≤ 2 := by
      dsimp [θ]
      have hk1 : k + 1 ≤ K := hk_lt
      have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ K :=
        pow_le_pow_right₀ (by norm_num) hk1
      nlinarith
    have hAk_card : ((A k).card : ℝ) ≤ 150 * δ ^ (-η) * θ ^ 2 * (T.card : ℝ) := by
      have hw := hWolff (reflectToE0 p.1).symm
        (p.2 - (reflectToE0 p.1).symm (WithLp.toLp 2 ![1 + 3 * δ, θ + 3 * δ, θ + 3 * δ]))
        (3 + 6 * δ) (2 * θ + 6 * δ) (2 * θ + 6 * δ)
        (by positivity) (by positivity) (by positivity)
        (A k) (Finset.filter_subset _ T)
        (fun q hq => by
          have hq' := (Finset.mem_filter.mp hq).2
          exact tube_subset_shell_prism hδ hθ_pos.le p q hq'.1 hq'.2.2)
      have h1 : 3 + 6 * δ ≤ 6 := by linarith
      have h2 : 2 * θ + 6 * δ ≤ 5 * θ := by linarith
      have hvol : (3 + 6 * δ) * (2 * θ + 6 * δ) * (2 * θ + 6 * δ) ≤ 150 * θ ^ 2 := by
        have h2sq : (2 * θ + 6 * δ) * (2 * θ + 6 * δ) ≤ (5 * θ) * (5 * θ) :=
          mul_le_mul h2 h2 (by positivity) (by positivity)
        calc (3 + 6 * δ) * (2 * θ + 6 * δ) * (2 * θ + 6 * δ)
            = (3 + 6 * δ) * ((2 * θ + 6 * δ) * (2 * θ + 6 * δ)) := by ring
          _ ≤ 6 * ((5 * θ) * (5 * θ)) := mul_le_mul h1 h2sq (by positivity) (by norm_num)
          _ = 150 * θ ^ 2 := by ring
      calc ((A k).card : ℝ)
          ≤ δ ^ (-η) * ((3 + 6 * δ) * (2 * θ + 6 * δ) * (2 * θ + 6 * δ)) * (T.card : ℝ) := hw
        _ ≤ δ ^ (-η) * (150 * θ ^ 2) * (T.card : ℝ) := by gcongr
        _ = 150 * δ ^ (-η) * θ ^ 2 * (T.card : ℝ) := by ring
    calc ∑ q ∈ A k, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _q ∈ A k, ENNReal.ofReal (80 * δ ^ 3 / θ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' := (Finset.mem_filter.mp hq).2
          have hlo : θ / 2 ≤ sPerp p.1 q.1 := by
            have hhalf : θ / 2 = (2 : ℝ) ^ k * δ := by
              dsimp [θ]; rw [pow_succ']; ring
            rw [hhalf]
            exact hq'.2.1.le
          exact volume_tube_inter_le_of_theta hδ hθ_pos hθ_le2 p q hlo
      _ = ((A k).card : ℝ≥0∞) * ENNReal.ofReal (80 * δ ^ 3 / θ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((A k).card : ℝ) * (80 * δ ^ 3 / θ)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * θ) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : ((A k).card : ℝ) * (80 * δ ^ 3 / θ) ≤
              (150 * δ ^ (-η) * θ ^ 2 * (T.card : ℝ)) * (80 * δ ^ 3 / θ) :=
            mul_le_mul_of_nonneg_right hAk_card (by positivity)
          have h2 : (150 * δ ^ (-η) * θ ^ 2 * (T.card : ℝ)) * (80 * δ ^ 3 / θ) =
              12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * θ := by
            field_simp [hθ_pos.ne']
            ring
          linarith
  have hshells_sum :
      ∑ k ∈ Finset.range K, ∑ q ∈ A k, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (48000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
    calc ∑ k ∈ Finset.range K, ∑ q ∈ A k, volume (tube δ p ∩ tube δ q)
        ≤ ∑ k ∈ Finset.range K,
            ENNReal.ofReal (12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * ((2 : ℝ) ^ (k + 1) * δ)) :=
          Finset.sum_le_sum hAk_sum
      _ = ENNReal.ofReal (∑ k ∈ Finset.range K,
            12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * ((2 : ℝ) ^ (k + 1) * δ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _; positivity
      _ ≤ ENNReal.ofReal (48000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hpull :
              ∑ k ∈ Finset.range K,
                12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) * ((2 : ℝ) ^ (k + 1) * δ) =
              12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) *
                ((∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1)) * δ) := by
            rw [← Finset.mul_sum, Finset.sum_mul]
          rw [hpull, sum_geom_two_pow]
          have hgeom : 2 * ((2 : ℝ) ^ K - 1) * δ ≤ 4 := by nlinarith
          have hnn : 0 ≤ 12000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) := by positivity
          nlinarith
  calc ∑ q ∈ T, volume (tube δ p ∩ tube δ q)
      ≤ ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
          ∑ k ∈ Finset.range K, ∑ q ∈ A k, volume (tube δ p ∩ tube δ q) := hsum_split
    _ ≤ ENNReal.ofReal (1536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) +
          ENNReal.ofReal (48000 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) :=
        add_le_add hA₀_sum hshells_sum
    _ = ENNReal.ofReal (49536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma am_gm_ennreal {lam : ℝ} (hlam : 0 < lam) (a : ℝ≥0∞) :
    2 * a ≤ ENNReal.ofReal lam + ENNReal.ofReal (lam⁻¹) * (a * a) := by
  by_cases ha : a = ⊤
  · subst ha
    have hne : ENNReal.ofReal (lam⁻¹) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith [inv_pos.mpr hlam]
    rw [ENNReal.top_mul_top, ENNReal.mul_top hne, add_top]
    exact le_top
  · have ha_eq : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    rw [ha_eq]
    have hr : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
      ← ENNReal.ofReal_add hlam.le (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmul : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    have hsq : 0 ≤ (lam - a.toReal) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ lam⁻¹ * (lam - a.toReal) ^ 2 := mul_nonneg (inv_nonneg.mpr hlam.le) hsq
    have hexp : lam⁻¹ * (lam - a.toReal) ^ 2 = lam - 2 * a.toReal + lam⁻¹ * (a.toReal * a.toReal) := by
      field_simp [hlam.ne']
      ring
    linarith

private lemma indicator_one_mul_indicator_one (s t : Set (Space 3)) (x : Space 3) :
    s.indicator (1 : Space 3 → ℝ≥0∞) x * t.indicator (1 : Space 3 → ℝ≥0∞) x =
      (s ∩ t).indicator (1 : Space 3 → ℝ≥0∞) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;>
    simp [Set.indicator, hs, ht]

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H1 := by
  open OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H1 in
  intro ε hε
  let η : ℝ := (ε - 1) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨η, hη, 1 / 2, by norm_num, 1 / 49536, by norm_num, ?_⟩
  intro δ hδpos hδ2 T V hVmeas hTne _hTbd hWolff hShade
  let f : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  have hf_meas : Measurable f :=
    Finset.measurable_sum T fun p _ => measurable_const.indicator (measurableSet_tube δ p)
  have hInt1 : ∫⁻ x in V, f x = ∑ p ∈ T, volume (tube δ p ∩ V) := by
    dsimp [f]
    rw [lintegral_finsetSum T (f := fun p x => (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_indicator_one (measurableSet_tube δ p),
      Measure.restrict_apply (measurableSet_tube δ p)]
  have hInt2 : ∫⁻ x, f x * f x = ∑ p ∈ T, ∑ q ∈ T, volume (tube δ p ∩ tube δ q) := by
    have hsq : ∀ x : Space 3,
        f x * f x = ∑ p ∈ T, ∑ q ∈ T, (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x := by
      intro x
      dsimp [f]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      exact indicator_one_mul_indicator_one (tube δ p) (tube δ q) x
    simp_rw [hsq]
    rw [lintegral_finsetSum T
      (f := fun p x => ∑ q ∈ T, (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun p _ => Finset.measurable_sum T fun q _ =>
        measurable_const.indicator ((measurableSet_tube δ p).inter (measurableSet_tube δ q)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_finsetSum T
      (f := fun q x => (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun q _ =>
        measurable_const.indicator ((measurableSet_tube δ p).inter (measurableSet_tube δ q)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact lintegral_indicator_one ((measurableSet_tube δ p).inter (measurableSet_tube δ q))
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  let Alb : ℝ := (T.card : ℝ) * (δ ^ η * δ ^ 2)
  let Bub : ℝ := 49536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) ^ 2
  have hAlb_pos : 0 < Alb := by dsimp [Alb]; positivity
  have hBub_pos : 0 < Bub := by dsimp [Bub]; positivity
  have hInt1_lb : ENNReal.ofReal Alb ≤ ∫⁻ x in V, f x := by
    rw [hInt1]
    calc ENNReal.ofReal Alb
        = (T.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ η * δ ^ 2) := by
          dsimp [Alb]
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ _p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, volume (tube δ p ∩ V) := Finset.sum_le_sum fun p hp => hShade p hp
  have hInt2_ub : ∫⁻ x, f x * f x ≤ ENNReal.ofReal Bub := by
    rw [hInt2]
    calc ∑ p ∈ T, ∑ q ∈ T, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _p ∈ T, ENNReal.ofReal (49536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) :=
          Finset.sum_le_sum fun p _ => sum_inter_le hδpos hδ2 T hWolff p
      _ = (T.card : ℝ≥0∞) * ENNReal.ofReal (49536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal Bub := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; dsimp [Bub]; ring
  let lam : ℝ := Bub / Alb
  have hlam : 0 < lam := div_pos hBub_pos hAlb_pos
  have hf2_meas : Measurable (fun x => f x * f x) := hf_meas.mul hf_meas
  have hAMGM :
      2 * ∫⁻ x in V, f x ≤
        ENNReal.ofReal lam * volume V + ENNReal.ofReal (lam⁻¹) * ∫⁻ x, f x * f x := by
    calc 2 * ∫⁻ x in V, f x
        = ∫⁻ x in V, 2 * f x := (lintegral_const_mul 2 hf_meas).symm
      _ ≤ ∫⁻ x in V, (ENNReal.ofReal lam + ENNReal.ofReal (lam⁻¹) * (f x * f x)) :=
          lintegral_mono fun x => am_gm_ennreal hlam (f x)
      _ = (∫⁻ _x in V, ENNReal.ofReal lam) +
            ∫⁻ x in V, ENNReal.ofReal (lam⁻¹) * (f x * f x) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal lam * volume V +
            ENNReal.ofReal (lam⁻¹) * ∫⁻ x in V, f x * f x := by
          rw [setLIntegral_const, lintegral_const_mul _ hf2_meas]
      _ ≤ ENNReal.ofReal lam * volume V +
            ENNReal.ofReal (lam⁻¹) * ∫⁻ x, f x * f x := by
          gcongr
          exact Measure.restrict_le_self
  have hcomb :
      ENNReal.ofReal Alb + ENNReal.ofReal Alb ≤
        ENNReal.ofReal lam * volume V + ENNReal.ofReal Alb := by
    have h2Alb : ENNReal.ofReal Alb + ENNReal.ofReal Alb = 2 * ENNReal.ofReal Alb := by
      rw [two_mul]
    have hlamBub : ENNReal.ofReal (lam⁻¹) * ENNReal.ofReal Bub = ENNReal.ofReal Alb := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
      congr 1
      dsimp [lam]
      field_simp [hAlb_pos.ne', hBub_pos.ne']
    calc ENNReal.ofReal Alb + ENNReal.ofReal Alb
        = 2 * ENNReal.ofReal Alb := h2Alb
      _ ≤ 2 * ∫⁻ x in V, f x := by gcongr
      _ ≤ ENNReal.ofReal lam * volume V + ENNReal.ofReal (lam⁻¹) * ∫⁻ x, f x * f x := hAMGM
      _ ≤ ENNReal.ofReal lam * volume V + ENNReal.ofReal (lam⁻¹) * ENNReal.ofReal Bub := by
          gcongr
      _ = ENNReal.ofReal lam * volume V + ENNReal.ofReal Alb := by rw [hlamBub]
  have hcancel : ENNReal.ofReal Alb ≤ ENNReal.ofReal lam * volume V :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hmul_inv :
      ENNReal.ofReal (lam⁻¹) * ENNReal.ofReal Alb ≤ volume V := by
    have h1 : ENNReal.ofReal (lam⁻¹) * ENNReal.ofReal Alb ≤
        ENNReal.ofReal (lam⁻¹) * (ENNReal.ofReal lam * volume V) := by gcongr
    have h2 : ENNReal.ofReal (lam⁻¹) * (ENNReal.ofReal lam * volume V) = volume V := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le),
        inv_mul_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul]
    rwa [h2] at h1
  have hfinal_eq : ENNReal.ofReal (lam⁻¹) * ENNReal.ofReal Alb =
      ENNReal.ofReal ((1 / 49536 : ℝ) * δ ^ ε) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
    congr 1
    have hexp : δ ^ (2 * η) / δ ^ (-η) = δ ^ (3 * η) := by
      rw [← Real.rpow_sub hδpos]
      congr 1; ring
    have hε_eq : 1 + 3 * η = ε := by dsimp [η]; ring
    have hpow_eps : δ * δ ^ (3 * η) = δ ^ ε := by
      calc δ * δ ^ (3 * η)
          = δ ^ (1 : ℝ) * δ ^ (3 * η) := by rw [Real.rpow_one]
        _ = δ ^ (1 + 3 * η) := (Real.rpow_add hδpos 1 (3 * η)).symm
        _ = δ ^ ε := by rw [hε_eq]
    have hsq_eta : (δ ^ η) ^ 2 = δ ^ (2 * η) := by
      rw [← Real.rpow_natCast (δ ^ η) 2, ← Real.rpow_mul hδpos.le]
      congr 1; push_cast; ring
    dsimp [lam, Alb, Bub]
    have hne1 : δ ^ (-η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
    have hne2 : δ ≠ 0 := hδpos.ne'
    have hne3 : (T.card : ℝ) ≠ 0 := hTcard_pos.ne'
    calc (49536 * δ ^ (-η) * δ ^ 3 * (T.card : ℝ) ^ 2 / ((T.card : ℝ) * (δ ^ η * δ ^ 2)))⁻¹ *
            ((T.card : ℝ) * (δ ^ η * δ ^ 2))
        = (1 / 49536 : ℝ) * (δ * ((δ ^ η) ^ 2 / δ ^ (-η))) := by
          field_simp [hne1, hne2, hne3]
      _ = (1 / 49536 : ℝ) * (δ * δ ^ (3 * η)) := by rw [hsq_eta, hexp]
      _ = (1 / 49536 : ℝ) * δ ^ ε := by rw [hpow_eps]
  rwa [hfinal_eq] at hmul_inv
