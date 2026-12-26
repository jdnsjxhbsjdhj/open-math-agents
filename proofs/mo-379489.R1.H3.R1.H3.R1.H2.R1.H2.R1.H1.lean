import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of mo-379489.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1 (Broad-angle Wolff hairbrush under CWA)

We prove the broad-angle Wolff hairbrush volume lower bound under the rectangular prism
Convex Wolff Axiom: for every `α ∈ (0, 1)` and `γ > 0`, choosing `η = min ((1 - α) / 2) (γ / 4)`,
a suitable explicit `δ₀ > 0`, and an explicit `C > 0`, any nonempty bounded tube family `T`
satisfying the prism Convex Wolff Axiom and shading `vol(tube δ p ∩ V) ≥ δ^η δ^2` whose
broad set `Bset` carries at least half the incidence mass satisfies
`vol(V) ≥ C * δ^(1/2 + α/2 + γ)`.

Proof outline:
1. By AM-GM Cauchy-Schwarz on `Bset` and the broadness inequality, extract a stem `p₀ ∈ T`
   and a dyadic angle scale `θ = 2^k δ^α ∈ [δ^α, 1)` with many intersecting tubes `H_θ`.
2. Exclude a cylinder `C_r` of radius `r = θ δ^η / 64` around the stem line; every `p ∈ H_θ`
   retains at least `(1/2) δ^η δ^2` shaded volume outside `C_r`.
3. Partition `H_θ` into `M = ⌈4 θ / δ⌉` planar slabs `slab j` of thickness `10 δ` around the
   stem line. Outside `C_r`, Jordan's inequality bounds the slab overlap by `3203 δ^(-η)`.
4. Inside each slab `T_j`, apply the prism Convex Wolff Axiom to thin sub-prisms `Q(p, ψ)`
   of volume `480 ψ δ` over dyadic angles `ψ` to obtain an `L^2` bound and AM-GM lower bound
   on `vol((V \ C_r) ∩ slab j)`. Summing over `j` closes the contradiction against a small `vol V`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

/-! ### Section 1: Basic Euclidean frames, rotations, and prism volumes -/

private noncomputable def e0 : Space 3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private noncomputable def e1 : Space 3 :=
  EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma norm_e1 : ‖e1‖ = 1 := by
  simp [e1]

private lemma inner_e0 (z : Space 3) : ⟪z, e0⟫ = z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e0]

private lemma inner_e1 (z : Space 3) : ⟪z, e1⟫ = z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e1]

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

private lemma norm_perpVec_sq_eq (ω : Direction 3) (v : Space 3) :
    ‖perpVec ω v‖ ^ 2 = (reflectToE0 ω v 1) ^ 2 + (reflectToE0 ω v 2) ^ 2 := by
  let z := reflectToE0 ω v
  have hmap : reflectToE0 ω (perpVec ω v) = z - (z 0) • e0 := by
    dsimp [perpVec, z]
    rw [map_sub, map_smul, reflectToE0_apply, reflectToE0_coord0]
  have hnorm : ‖perpVec ω v‖ = ‖z - (z 0) • e0‖ := by
    rw [← hmap, LinearIsometryEquiv.norm_map]
  rw [hnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 : (z - (z 0) • e0) 0 = 0 := by simp [e0]
  have h1 : (z - (z 0) • e0) 1 = z 1 := by simp [e0]
  have h2 : (z - (z 0) • e0) 2 = z 2 := by simp [e0]
  rw [h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rfl

private lemma abs_coord_le_norm (v : Space 3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma abs_reflectToE0_coord_le_norm (ω : Direction 3) (v : Space 3) (i : Fin 3) :
    |(reflectToE0 ω v) i| ≤ ‖v‖ := by
  simpa using abs_coord_le_norm (reflectToE0 ω v) i

private noncomputable def sPerp (ω₁ ω₂ : Direction 3) : ℝ :=
  ‖perpVec ω₁ (ω₂ : Space 3)‖

private lemma sPerp_nonneg (ω₁ ω₂ : Direction 3) : 0 ≤ sPerp ω₁ ω₂ :=
  norm_nonneg _

private lemma sPerp_le_one (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ ≤ 1 := by
  calc sPerp ω₁ ω₂ = ‖perpVec ω₁ (ω₂ : Space 3)‖ := rfl
    _ ≤ ‖(ω₂ : Space 3)‖ := norm_perpVec_le ω₁ (ω₂ : Space 3)
    _ = 1 := by simp

private noncomputable def rot12CS (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  { toLinearEquiv :=
      { toFun := fun z => WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]
        invFun := fun z => WithLp.toLp 2 ![z 0, c * z 1 - s * z 2, s * z 1 + c * z 2]
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp <;> ring
        left_inv := fun z => by
          ext i; fin_cases i
          · simp
          · simp; linear_combination (z 1) * hcs
          · simp; linear_combination (z 2) * hcs
        right_inv := fun z => by
          ext i; fin_cases i
          · simp
          · simp; linear_combination (z 1) * hcs
          · simp; linear_combination (z 2) * hcs }
    norm_map' := fun z => by
      change ‖WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]‖ = ‖z‖
      have hsq : ‖WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination ((z 1) ^ 2 + (z 2) ^ 2) * hcs
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 0, c * z 1 + s * z 2, -s * z 1 + c * z 2]),
        norm_nonneg z] }

private noncomputable def rot12 (φ : ℝ) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  rot12CS (Real.cos φ) (Real.sin φ) (Real.cos_sq_add_sin_sq φ)

private lemma rot12_apply_0 (φ : ℝ) (z : Space 3) : (rot12 φ z) 0 = z 0 := by
  simp [rot12, rot12CS]

private lemma rot12_apply_1 (φ : ℝ) (z : Space 3) :
    (rot12 φ z) 1 = Real.cos φ * z 1 + Real.sin φ * z 2 := by
  simp [rot12, rot12CS]

private lemma rot12_apply_2 (φ : ℝ) (z : Space 3) :
    (rot12 φ z) 2 = -Real.sin φ * z 1 + Real.cos φ * z 2 := by
  simp [rot12, rot12CS]

private noncomputable def rot01CS (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  { toLinearEquiv :=
      { toFun := fun z => WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]
        invFun := fun z => WithLp.toLp 2 ![c * z 0 - s * z 1, s * z 0 + c * z 1, z 2]
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp <;> ring
        left_inv := fun z => by
          ext i; fin_cases i
          · simp; linear_combination (z 0) * hcs
          · simp; linear_combination (z 1) * hcs
          · simp
        right_inv := fun z => by
          ext i; fin_cases i
          · simp; linear_combination (z 0) * hcs
          · simp; linear_combination (z 1) * hcs
          · simp }
    norm_map' := fun z => by
      change ‖WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]‖ = ‖z‖
      have hsq : ‖WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination ((z 0) ^ 2 + (z 1) ^ 2) * hcs
      nlinarith [norm_nonneg (WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1, z 2]),
        norm_nonneg z] }

private lemma rot01CS_apply_1 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : Space 3) :
    (rot01CS c s hcs z) 1 = -s * z 0 + c * z 1 := by
  simp [rot01CS]

private lemma rot01CS_apply_2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (z : Space 3) :
    (rot01CS c s hcs z) 2 = z 2 := by
  simp [rot01CS]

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

/-! ### Section 2: Tubes, intersections, and cylinder exclusion -/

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
    have hu0' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 u 0).trans hu)
    have hu1' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 u 1).trans hu)
    have hu2' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 u 2).trans hu)
    refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
    · have hz0 : z 0 = t + (reflectToE0 p.1 u) 0 + δ := by simp [z, hmap, e0, shift]
      rw [hz0]; constructor <;> linarith [ht.1, ht.2, hu0'.1, hu0'.2]
    · have hz1 : z 1 = (reflectToE0 p.1 u) 1 + δ := by simp [z, hmap, e0, shift]
      rw [hz1]; constructor <;> linarith [hu1'.1, hu1'.2]
    · have hz2 : z 2 = (reflectToE0 p.1 u) 2 + δ := by simp [z, hmap, e0, shift]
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
        dsimp [u₁, u₂, v₁, v₂]; module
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
      · have hz1 : z 1 = (reflectToE0 q.1 v₂) 1 + δ := by simp [z, hmap, e0, shift]
        rw [hz1]; constructor <;> linarith [hv1'.1, hv1'.2]
      · have hz2 : z 2 = (reflectToE0 q.1 v₂) 2 + δ := by simp [z, hmap, e0, shift]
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
    field_simp [hθ.ne']; ring
  linarith

private def cyl (p₀ : Direction 3 × Space 3) (r : ℝ) : Set (Space 3) :=
  {x : Space 3 | ‖perpVec p₀.1 (x - p₀.2)‖ ≤ r}

private lemma measurableSet_cyl (p₀ : Direction 3 × Space 3) (r : ℝ) :
    MeasurableSet (cyl p₀ r) := by
  have hcont : Continuous (fun x : Space 3 => ‖perpVec p₀.1 (x - p₀.2)‖) := by
    unfold perpVec
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma volume_tube_inter_cyl_le {δ θ r : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : 0 ≤ r) (p₀ p : Direction 3 × Space 3) (hlo : θ ≤ sPerp p₀.1 p.1) :
    volume (tube δ p ∩ cyl p₀ r) ≤ ENNReal.ofReal ((16 * r + 24 * δ) / θ * δ ^ 2) := by
  by_cases hne : (tube δ p ∩ cyl p₀ r).Nonempty
  · obtain ⟨x₁, ⟨t₁, ht₁, hd₁⟩, hcyl₁⟩ := hne
    let v₁ : Space 3 := x₁ - (p.2 + t₁ • (p.1 : Space 3))
    have hv₁ : ‖v₁‖ ≤ δ := by simpa [v₁, dist_eq_norm] using hd₁
    let L : ℝ := (2 * r + 2 * δ) / θ
    have hL : 0 ≤ L := by positivity
    let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
    let shift : Space 3 := WithLp.toLp 2 ![L + δ, δ, δ]
    let base : Space 3 := p.2 + t₁ • (p.1 : Space 3) - U shift
    let B : Set (Space 3) := (fun z : Space 3 => U z + base) ''
      {z : Space 3 | z 0 ∈ Icc 0 (2 * L + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
    have hsub : tube δ p ∩ cyl p₀ r ⊆ B := by
      rintro y ⟨⟨t₂, ht₂, hd₂⟩, hcyl₂⟩
      let v₂ : Space 3 := y - (p.2 + t₂ • (p.1 : Space 3))
      have hv₂ : ‖v₂‖ ≤ δ := by simpa [v₂, dist_eq_norm] using hd₂
      have hdiff : (t₂ - t₁) • (p.1 : Space 3) = ((y - p₀.2) - (x₁ - p₀.2)) - (v₂ - v₁) := by
        dsimp [v₁, v₂]; module
      have hperp : (t₂ - t₁) • perpVec p₀.1 (p.1 : Space 3) =
          (perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)) - perpVec p₀.1 (v₂ - v₁) := by
        calc (t₂ - t₁) • perpVec p₀.1 (p.1 : Space 3)
            = perpVec p₀.1 ((t₂ - t₁) • (p.1 : Space 3)) := (perpVec_smul p₀.1 _ _).symm
          _ = perpVec p₀.1 (((y - p₀.2) - (x₁ - p₀.2)) - (v₂ - v₁)) := by rw [hdiff]
          _ = (perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)) -
                perpVec p₀.1 (v₂ - v₁) := by rw [perpVec_sub, perpVec_sub]
      have ht_diff : |t₂ - t₁| ≤ L := by
        have h1 : |t₂ - t₁| * θ ≤ 2 * r + 2 * δ := by
          calc |t₂ - t₁| * θ
              ≤ |t₂ - t₁| * sPerp p₀.1 p.1 := mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
            _ = ‖(t₂ - t₁) • perpVec p₀.1 (p.1 : Space 3)‖ := by
                rw [norm_smul, Real.norm_eq_abs]; rfl
            _ = ‖(perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)) -
                  perpVec p₀.1 (v₂ - v₁)‖ := by rw [hperp]
            _ ≤ ‖perpVec p₀.1 (y - p₀.2) - perpVec p₀.1 (x₁ - p₀.2)‖ +
                  ‖perpVec p₀.1 (v₂ - v₁)‖ := norm_sub_le _ _
            _ ≤ (‖perpVec p₀.1 (y - p₀.2)‖ + ‖perpVec p₀.1 (x₁ - p₀.2)‖) +
                  ‖v₂ - v₁‖ := add_le_add (norm_sub_le _ _) (norm_perpVec_le p₀.1 _)
            _ ≤ (r + r) + (‖v₂‖ + ‖v₁‖) := by
                have hc1 : ‖perpVec p₀.1 (x₁ - p₀.2)‖ ≤ r := hcyl₁
                have hc2 : ‖perpVec p₀.1 (y - p₀.2)‖ ≤ r := hcyl₂
                linarith [norm_sub_le v₂ v₁]
            _ ≤ 2 * r + 2 * δ := by linarith
        exact (le_div_iff₀ hθ).mpr h1
      let z : Space 3 := reflectToE0 p.1 (y - (p.2 + t₁ • (p.1 : Space 3))) + shift
      have hz_eq : U z + base = y := by
        dsimp [z, U, base]
        rw [map_add, LinearIsometryEquiv.symm_apply_apply]
        abel
      have hym : y - (p.2 + t₁ • (p.1 : Space 3)) = (t₂ - t₁) • (p.1 : Space 3) + v₂ := by
        dsimp [v₂]; module
      have hmap : reflectToE0 p.1 (y - (p.2 + t₁ • (p.1 : Space 3))) =
          (t₂ - t₁) • e0 + reflectToE0 p.1 v₂ := by
        rw [hym, map_add, map_smul, reflectToE0_apply]
      have hv0' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 v₂ 0).trans hv₂)
      have hv1' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 v₂ 1).trans hv₂)
      have hv2' := abs_le.mp ((abs_reflectToE0_coord_le_norm p.1 v₂ 2).trans hv₂)
      have ht_diff' := abs_le.mp ht_diff
      refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
      · have hz0 : z 0 = (t₂ - t₁) + (reflectToE0 p.1 v₂) 0 + (L + δ) := by
          simp [z, hmap, e0, shift]
        rw [hz0]; constructor <;> linarith [ht_diff'.1, ht_diff'.2, hv0'.1, hv0'.2]
      · have hz1 : z 1 = (reflectToE0 p.1 v₂) 1 + δ := by simp [z, hmap, e0, shift]
        rw [hz1]; constructor <;> linarith [hv1'.1, hv1'.2]
      · have hz2 : z 2 = (reflectToE0 p.1 v₂) 2 + δ := by simp [z, hmap, e0, shift]
        rw [hz2]; constructor <;> linarith [hv2'.1, hv2'.2]
    calc volume (tube δ p ∩ cyl p₀ r)
        ≤ volume B := measure_mono hsub
      _ = ENNReal.ofReal ((2 * L + 2 * δ) * (2 * δ) * (2 * δ)) :=
          volume_affine_box U base (by positivity) (by positivity) (by positivity)
      _ ≤ ENNReal.ofReal ((16 * r + 24 * δ) / θ * δ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have h2δ : 2 * δ ≤ 2 * δ / θ := by
            rw [le_div_iff₀ hθ]; nlinarith
          have hstep : 2 * L + 2 * δ ≤ (4 * r + 6 * δ) / θ := by
            dsimp [L]
            have : (4 * r + 6 * δ) / θ = 2 * ((2 * r + 2 * δ) / θ) + 2 * δ / θ := by
              field_simp [hθ.ne']; ring
            linarith
          have hmul : (2 * L + 2 * δ) * (2 * δ) * (2 * δ) ≤
              ((4 * r + 6 * δ) / θ) * (2 * δ) * (2 * δ) := by gcongr
          have heq : ((4 * r + 6 * δ) / θ) * (2 * δ) * (2 * δ) = (16 * r + 24 * δ) / θ * δ ^ 2 := by
            field_simp [hθ.ne']; ring
          linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-! ### Section 3: Angle quantization, slabs, sub-prisms, and overlap bound -/

private lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + (k : ℝ) * Real.pi)| = |Real.sin x| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi by ring,
      Real.sin_add_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * Real.pi = (x + (-(n : ℝ)) * Real.pi) - Real.pi by ring,
      Real.sin_sub_pi, abs_neg, ih]

private lemma exists_angle_sector {M : ℕ} (hM : 0 < M) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ j : Fin M,
      |-Real.sin (Real.pi * (j.val : ℝ) / (M : ℝ)) * a +
        Real.cos (Real.pi * (j.val : ℝ) / (M : ℝ)) * b| ≤ Real.pi / (M : ℝ) := by
  let z : ℂ := ⟨a, b⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  have ha : a = Real.cos z.arg := by
    have h := Complex.norm_mul_cos_arg z
    rw [hz_norm, one_mul] at h
    exact h.symm
  have hb : b = Real.sin z.arg := by
    have h := Complex.sin_arg z
    rw [hz_norm, div_one] at h
    exact h.symm
  let k₀ : ℤ := ⌊z.arg / Real.pi⌋
  let β : ℝ := z.arg - (k₀ : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hβ_lo : 0 ≤ β := by
    dsimp [β, k₀]
    have hfl : (⌊z.arg / Real.pi⌋ : ℝ) ≤ z.arg / Real.pi := Int.floor_le _
    have hmul : (⌊z.arg / Real.pi⌋ : ℝ) * Real.pi ≤ z.arg := (le_div_iff₀ hpi).mp hfl
    linarith
  have hβ_hi : β < Real.pi := by
    dsimp [β, k₀]
    have hlt : z.arg / Real.pi < (⌊z.arg / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : z.arg < ((⌊z.arg / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hlt
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let t : ℝ := β * (M : ℝ) / Real.pi
  have ht_lo : 0 ≤ t := by dsimp [t]; positivity
  have ht_hi : t < (M : ℝ) := by
    dsimp [t]
    rw [div_lt_iff₀ hpi]
    nlinarith
  let jn : ℕ := Nat.floor t
  have hjn_lt : jn < M := by
    have : (jn : ℝ) < (M : ℝ) := (Nat.floor_le ht_lo).trans_lt ht_hi
    exact_mod_cast this
  refine ⟨⟨jn, hjn_lt⟩, ?_⟩
  let φ : ℝ := Real.pi * (jn : ℝ) / (M : ℝ)
  change |-Real.sin φ * a + Real.cos φ * b| ≤ Real.pi / (M : ℝ)
  have htrig : -Real.sin φ * a + Real.cos φ * b = Real.sin (z.arg - φ) := by
    rw [ha, hb, Real.sin_sub]
    ring
  rw [htrig]
  have hshift : |Real.sin (z.arg - φ)| = |Real.sin (β - φ)| := by
    have heq : z.arg - φ = (β - φ) + (k₀ : ℝ) * Real.pi := by dsimp [β]; ring
    rw [heq, abs_sin_add_int_mul_pi]
  rw [hshift]
  have hdiff_lo : 0 ≤ β - φ := by
    have hle : (jn : ℝ) ≤ t := Nat.floor_le ht_lo
    have h1 : (jn : ℝ) * Real.pi ≤ β * (M : ℝ) := (le_div_iff₀ hpi).mp hle
    have h2 : φ ≤ β := by
      dsimp [φ]
      rw [div_le_iff₀ hM_pos]
      linarith
    linarith
  have hdiff_hi : β - φ ≤ Real.pi / (M : ℝ) := by
    have hlt : t < (jn : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1 : β * (M : ℝ) < ((jn : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hlt
    have h2 : (β - φ) * (M : ℝ) = β * (M : ℝ) - Real.pi * (jn : ℝ) := by
      dsimp [φ]; field_simp [hM_pos.ne']
    rw [le_div_iff₀ hM_pos]
    linarith
  calc |Real.sin (β - φ)|
      ≤ |β - φ| := Real.abs_sin_le_abs
    _ = β - φ := abs_of_nonneg hdiff_lo
    _ ≤ Real.pi / (M : ℝ) := hdiff_hi

private lemma card_nat_in_real_Icc (S : Finset ℕ) (a b : ℝ) (hab : a ≤ b)
    (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    let n := S.max' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hn_mem : n ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc m n := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
    have hmn : m ≤ n := Finset.min'_le S n hn_mem
    have hcard : S.card ≤ n + 1 - m := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at this
    have hcard_r : (S.card : ℝ) ≤ (n : ℝ) - (m : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((n + 1 - m : ℕ) : ℝ) := by exact_mod_cast hcard
      have h2 : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ n + 1), Nat.cast_add, Nat.cast_one]
      linarith
    linarith [(hS m hm_mem).1, (hS n hn_mem).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

private lemma card_fin_sin_le {M : ℕ} (hM : 0 < M) (β τ : ℝ) (hτ : 0 ≤ τ) :
    open Classical in
    (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      |Real.sin (β - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ τ).card : ℝ) ≤
      2 * (M : ℝ) * τ + 3 := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let k₀ : ℤ := ⌊β / Real.pi⌋
  let β' : ℝ := β - (k₀ : ℝ) * Real.pi
  have hβ'_lo : 0 ≤ β' := by
    dsimp [β', k₀]
    have hfl : (⌊β / Real.pi⌋ : ℝ) ≤ β / Real.pi := Int.floor_le _
    linarith [(le_div_iff₀ hpi).mp hfl]
  have hβ'_hi : β' < Real.pi := by
    dsimp [β', k₀]
    have hlt : β / Real.pi < (⌊β / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ hpi).mp hlt]
  let F := (Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
    |Real.sin (β - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ τ
  let S : Finset ℕ := F.image Fin.val
  have hS_card : S.card = F.card := Finset.card_image_of_injective F Fin.val_injective
  let c : ℝ := (M : ℝ) * β' / Real.pi
  let h : ℝ := (M : ℝ) * τ / 2
  have hh : 0 ≤ h := by dsimp [h]; positivity
  let S1 : Finset ℕ := S.filter fun (n : ℕ) => c - h ≤ (n : ℝ) ∧ (n : ℝ) ≤ c + h
  let S2 : Finset ℕ := S.filter fun (n : ℕ) => (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ h
  let S3 : Finset ℕ := S.filter fun (n : ℕ) => (M : ℝ) - h ≤ (n : ℝ) ∧ (n : ℝ) ≤ (M : ℝ)
  have hcover : S ⊆ S1 ∪ (S2 ∪ S3) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hjF, rfl⟩
    have hsin0 : |Real.sin (β - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ τ :=
      (Finset.mem_filter.mp hjF).2
    let x : ℝ := β' - Real.pi * (j.val : ℝ) / (M : ℝ)
    have hsin : |Real.sin x| ≤ τ := by
      have heq : β - Real.pi * (j.val : ℝ) / (M : ℝ) = x + (k₀ : ℝ) * Real.pi := by
        dsimp [x, β']; ring
      rwa [heq, abs_sin_add_int_mul_pi] at hsin0
    have hj_lt : (j.val : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hx_gt : -Real.pi < x := by
      dsimp [x]
      have h1 : Real.pi * (j.val : ℝ) / (M : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hM_pos]; nlinarith
      linarith
    have hx_lt : x < Real.pi := by
      dsimp [x]
      have h1 : 0 ≤ Real.pi * (j.val : ℝ) / (M : ℝ) := by positivity
      linarith
    by_cases hmid : |x| ≤ Real.pi / 2
    · have hjor : 2 / Real.pi * |x| ≤ |Real.sin x| := Real.mul_abs_le_abs_sin hmid
      have hx_bd : |x| ≤ Real.pi / 2 * τ := by
        have h1 : 2 / Real.pi * |x| ≤ τ := hjor.trans hsin
        rw [div_mul_eq_mul_div] at h1
        have h2 : 2 * |x| ≤ τ * Real.pi := (div_le_iff₀ hpi).mp h1
        linarith
      have hxb := abs_le.mp hx_bd
      have hc1 : c - h ≤ (j.val : ℝ) := by
        have h1 : β' - Real.pi / 2 * τ ≤ Real.pi * (j.val : ℝ) / (M : ℝ) := by dsimp [x] at hxb; linarith
        have h2 : (β' - Real.pi / 2 * τ) * (M : ℝ) ≤ Real.pi * (j.val : ℝ) := (le_div_iff₀ hM_pos).mp h1
        have h3 : (c - h) * Real.pi = (β' - Real.pi / 2 * τ) * (M : ℝ) := by
          dsimp [c, h]; field_simp [hpi.ne']
        nlinarith
      have hc2 : (j.val : ℝ) ≤ c + h := by
        have h1 : Real.pi * (j.val : ℝ) / (M : ℝ) ≤ β' + Real.pi / 2 * τ := by dsimp [x] at hxb; linarith
        have h2 : Real.pi * (j.val : ℝ) ≤ (β' + Real.pi / 2 * τ) * (M : ℝ) := (div_le_iff₀ hM_pos).mp h1
        have h3 : (c + h) * Real.pi = (β' + Real.pi / 2 * τ) * (M : ℝ) := by
          dsimp [c, h]; field_simp [hpi.ne']
        nlinarith
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hc1, hc2⟩)
    · push Not at hmid
      rcases lt_abs.mp hmid with hpos | hneg
      · let y := Real.pi - x
        have hy_abs : |y| ≤ Real.pi / 2 := by
          rw [abs_le]; dsimp [y]; constructor <;> linarith
        have hys : |Real.sin y| = |Real.sin x| := by
          dsimp [y]; rw [Real.sin_pi_sub]
        have hjor : 2 / Real.pi * |y| ≤ |Real.sin y| := Real.mul_abs_le_abs_sin hy_abs
        have hy_bd : Real.pi - x ≤ Real.pi / 2 * τ := by
          have hy_nn : 0 ≤ y := by dsimp [y]; linarith
          have h1 : 2 / Real.pi * y ≤ τ := by rw [abs_of_nonneg hy_nn] at hjor; linarith
          rw [div_mul_eq_mul_div] at h1
          have h2 : 2 * y ≤ τ * Real.pi := (div_le_iff₀ hpi).mp h1
          dsimp [y] at h2; linarith
        have hj_hi : (j.val : ℝ) ≤ h := by
          have h1 : Real.pi * (j.val : ℝ) / (M : ℝ) ≤ Real.pi / 2 * τ := by dsimp [x] at hy_bd; linarith
          have h2 : Real.pi * (j.val : ℝ) ≤ Real.pi / 2 * τ * (M : ℝ) := (div_le_iff₀ hM_pos).mp h1
          have h3 : h * Real.pi = Real.pi / 2 * τ * (M : ℝ) := by dsimp [h]; ring
          nlinarith
        exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hj_nn, hj_hi⟩))
      · let y := x + Real.pi
        have hy_abs : |y| ≤ Real.pi / 2 := by
          rw [abs_le]; dsimp [y]; constructor <;> linarith
        have hys : |Real.sin y| = |Real.sin x| := by
          dsimp [y]; rw [Real.sin_add_pi, abs_neg]
        have hjor : 2 / Real.pi * |y| ≤ |Real.sin y| := Real.mul_abs_le_abs_sin hy_abs
        have hy_bd : x + Real.pi ≤ Real.pi / 2 * τ := by
          have hy_nn : 0 ≤ y := by dsimp [y]; linarith
          have h1 : 2 / Real.pi * y ≤ τ := by rw [abs_of_nonneg hy_nn] at hjor; linarith
          rw [div_mul_eq_mul_div] at h1
          have h2 : 2 * y ≤ τ * Real.pi := (div_le_iff₀ hpi).mp h1
          dsimp [y] at h2; linarith
        have hj_lo : (M : ℝ) - h ≤ (j.val : ℝ) := by
          have h1 : Real.pi - Real.pi / 2 * τ ≤ Real.pi * (j.val : ℝ) / (M : ℝ) := by
            dsimp [x] at hy_bd; linarith
          have h2 : (Real.pi - Real.pi / 2 * τ) * (M : ℝ) ≤ Real.pi * (j.val : ℝ) :=
            (le_div_iff₀ hM_pos).mp h1
          have h3 : ((M : ℝ) - h) * Real.pi = (Real.pi - Real.pi / 2 * τ) * (M : ℝ) := by
            dsimp [h]; ring
          nlinarith
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hj_lo, hj_lt.le⟩))
  have h1 : (S1.card : ℝ) ≤ (c + h) - (c - h) + 1 :=
    card_nat_in_real_Icc S1 (c - h) (c + h) (by linarith) (fun n hn => (Finset.mem_filter.mp hn).2)
  have h2 : (S2.card : ℝ) ≤ h - 0 + 1 :=
    card_nat_in_real_Icc S2 0 h hh (fun n hn => (Finset.mem_filter.mp hn).2)
  have h3 : (S3.card : ℝ) ≤ (M : ℝ) - ((M : ℝ) - h) + 1 :=
    card_nat_in_real_Icc S3 ((M : ℝ) - h) (M : ℝ) (by linarith)
      (fun n hn => (Finset.mem_filter.mp hn).2)
  have hcard_le : S.card ≤ S1.card + (S2.card + S3.card) := by
    calc S.card ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hcover
      _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2.card + S3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hcard_r : (F.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    rw [← hS_card]
    have : (S.card : ℝ) ≤ ((S1.card + (S2.card + S3.card) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at this
    linarith
  have h4h : 4 * h = 2 * (M : ℝ) * τ := by dsimp [h]; ring
  linarith

private noncomputable def slab (p₀ : Direction 3 × Space 3) (φ δ : ℝ) : Set (Space 3) :=
  {x : Space 3 | |(rot12 φ (reflectToE0 p₀.1 (x - p₀.2))) 2| ≤ 5 * δ}

private lemma measurableSet_slab (p₀ : Direction 3 × Space 3) (φ δ : ℝ) :
    MeasurableSet (slab p₀ φ δ) := by
  have hcont : Continuous (fun x : Space 3 => |(rot12 φ (reflectToE0 p₀.1 (x - p₀.2))) 2|) := by
    have h1 : Continuous (fun x : Space 3 => rot12 φ (reflectToE0 p₀.1 (x - p₀.2))) :=
      (rot12 φ).continuous.comp ((reflectToE0 p₀.1).continuous.comp (continuous_id.sub continuous_const))
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp h1).abs
  exact isClosed_le hcont continuous_const |>.measurableSet

private lemma tube_subset_slab {δ : ℝ} (_hδ : 0 < δ)
    (p₀ p : Direction 3 × Space 3) (φ : ℝ)
    (hne : (tube δ p₀ ∩ tube δ p).Nonempty)
    (hdir : |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ) :
    tube δ p ⊆ slab p₀ φ δ := by
  obtain ⟨x₀, ⟨t₀, ht₀, hd₀⟩, ⟨s₀, hs₀, hdp₀⟩⟩ := hne
  let u₀ : Space 3 := x₀ - (p₀.2 + t₀ • (p₀.1 : Space 3))
  let v₀ : Space 3 := x₀ - (p.2 + s₀ • (p.1 : Space 3))
  have hu₀ : ‖u₀‖ ≤ δ := by simpa [u₀, dist_eq_norm] using hd₀
  have hv₀ : ‖v₀‖ ≤ δ := by simpa [v₀, dist_eq_norm] using hdp₀
  rintro y ⟨s, hsI, hdp⟩
  let w : Space 3 := y - (p.2 + s • (p.1 : Space 3))
  have hw : ‖w‖ ≤ δ := by simpa [w, dist_eq_norm] using hdp
  let err : Space 3 := u₀ - v₀ + w
  have herr : ‖err‖ ≤ 3 * δ := by
    calc ‖err‖ = ‖u₀ - v₀ + w‖ := rfl
      _ ≤ ‖u₀ - v₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖u₀‖ + ‖v₀‖) + ‖w‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 3 * δ := by linarith
  have hydiff : y - p₀.2 = t₀ • (p₀.1 : Space 3) + (s - s₀) • (p.1 : Space 3) + err := by
    dsimp [u₀, v₀, w, err]; module
  let W : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p₀.1).trans (rot12 φ)
  have hW_p0 : (W (p₀.1 : Space 3)) 2 = 0 := by
    change (rot12 φ (reflectToE0 p₀.1 (p₀.1 : Space 3))) 2 = 0
    rw [reflectToE0_apply, rot12_apply_2]
    simp [e0]
  have hW_y : (W (y - p₀.2)) 2 = (s - s₀) * (W (p.1 : Space 3)) 2 + (W err) 2 := by
    rw [hydiff, map_add, map_add, map_smul, map_smul]
    simp [hW_p0]
  have hs_abs : |s - s₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hsI.1, hsI.2, hs₀.1, hs₀.2]
  have herr2 : |(W err) 2| ≤ 3 * δ := by
    calc |(W err) 2| ≤ ‖W err‖ := abs_coord_le_norm (W err) 2
      _ = ‖err‖ := W.norm_map err
      _ ≤ 3 * δ := herr
  have hdir' : |(W (p.1 : Space 3)) 2| ≤ 2 * δ := hdir
  show |(W (y - p₀.2)) 2| ≤ 5 * δ
  rw [hW_y]
  calc |(s - s₀) * (W (p.1 : Space 3)) 2 + (W err) 2|
      ≤ |(s - s₀) * (W (p.1 : Space 3)) 2| + |(W err) 2| := abs_add_le _ _
    _ = |s - s₀| * |(W (p.1 : Space 3)) 2| + |(W err) 2| := by rw [abs_mul]
    _ ≤ 1 * (2 * δ) + 3 * δ := by
        have hm := mul_le_mul hs_abs hdir' (abs_nonneg _) (by norm_num)
        linarith
    _ = 5 * δ := by ring

private lemma exists_slab_subprism {δ ψ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hδψ : δ ≤ ψ)
    (p₀ p : Direction 3 × Space 3) (φ : ℝ)
    (hdir : |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3),
      ∀ q : Direction 3 × Space 3,
        (tube δ p ∩ tube δ q).Nonempty →
        sPerp p.1 q.1 ≤ ψ →
        tube δ q ⊆ slab p₀ φ δ →
        tube δ q ⊆ (fun z : Space 3 => U z + x₀) ''
          {z : Space 3 | z 0 ∈ Icc 0 6 ∧ z 1 ∈ Icc 0 (8 * ψ) ∧ z 2 ∈ Icc 0 (10 * δ)} := by
  let W : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p₀.1).trans (rot12 φ)
  let dp : Space 3 := W (p.1 : Space 3)
  have hdp_norm : ‖dp‖ = 1 := by
    dsimp [dp]; rw [W.norm_map]; simp
  have hdp_sq : (dp 0) ^ 2 + (dp 1) ^ 2 + (dp 2) ^ 2 = 1 := by
    have h1 : ‖dp‖ ^ 2 = 1 := by rw [hdp_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    linarith
  have hdp2_sq : (dp 2) ^ 2 ≤ 1 / 4 := by
    have h1 : |dp 2| ≤ 1 / 2 := hdir.trans (by linarith)
    nlinarith [sq_abs (dp 2), abs_nonneg (dp 2)]
  have hr2_pos : 0 < (dp 0) ^ 2 + (dp 1) ^ 2 := by linarith
  let r₀ : ℝ := Real.sqrt ((dp 0) ^ 2 + (dp 1) ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hr2_pos
  let c : ℝ := dp 0 / r₀
  let s : ℝ := dp 1 / r₀
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    have hsq : r₀ ^ 2 = (dp 0) ^ 2 + (dp 1) ^ 2 := Real.sq_sqrt hr2_pos.le
    field_simp [hr₀_pos.ne']
    linarith
  let Q : Space 3 ≃ₗᵢ[ℝ] Space 3 := W.trans (rot01CS c s hcs)
  have hQ_p1 : (Q (p.1 : Space 3)) 1 = 0 := by
    change (rot01CS c s hcs dp) 1 = 0
    rw [rot01CS_apply_1]
    dsimp [c, s]
    field_simp [hr₀_pos.ne']
    ring
  have hQ_coord2 : ∀ v : Space 3, (Q v) 2 = (W v) 2 := fun v => rot01CS_apply_2 c s hcs (W v)
  let shift : Space 3 := WithLp.toLp 2 ![3, 4 * ψ, 5 * δ - (Q (p₀.2 - p.2)) 2]
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := Q.symm
  let x₀ : Space 3 := p.2 - U shift
  refine ⟨U, x₀, ?_⟩
  intro q hne hsp hq_slab
  obtain ⟨x₁, ⟨t₁, ht₁, hdp₁⟩, ⟨s₁, hs₁, hdq₁⟩⟩ := hne
  let u₁ : Space 3 := x₁ - (p.2 + t₁ • (p.1 : Space 3))
  let v₁ : Space 3 := x₁ - (q.2 + s₁ • (q.1 : Space 3))
  have hu₁ : ‖u₁‖ ≤ δ := by simpa [u₁, dist_eq_norm] using hdp₁
  have hv₁ : ‖v₁‖ ≤ δ := by simpa [v₁, dist_eq_norm] using hdq₁
  rintro y hyq
  rcases hyq with ⟨s₂, hs₂, hdq₂⟩
  let w : Space 3 := y - (q.2 + s₂ • (q.1 : Space 3))
  have hw : ‖w‖ ≤ δ := by simpa [w, dist_eq_norm] using hdq₂
  let err : Space 3 := u₁ - v₁ + w
  have herr : ‖err‖ ≤ 3 * δ := by
    calc ‖err‖ = ‖u₁ - v₁ + w‖ := rfl
      _ ≤ ‖u₁ - v₁‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖u₁‖ + ‖v₁‖) + ‖w‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 3 * δ := by linarith
  have hydiff : y - p.2 = t₁ • (p.1 : Space 3) + (s₂ - s₁) • (q.1 : Space 3) + err := by
    dsimp [u₁, v₁, w, err]; module
  have hs_abs : |s₂ - s₁| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hs₁.1, hs₁.2]
  have hq1_bound : |(Q (q.1 : Space 3)) 1| ≤ ψ := by
    have hperp_eq : (Q (q.1 : Space 3)) 1 = (Q (perpVec p.1 (q.1 : Space 3))) 1 := by
      dsimp [perpVec]
      rw [map_sub, map_smul]
      simp [hQ_p1]
    rw [hperp_eq]
    calc |(Q (perpVec p.1 (q.1 : Space 3))) 1|
        ≤ ‖Q (perpVec p.1 (q.1 : Space 3))‖ := abs_coord_le_norm _ 1
      _ = ‖perpVec p.1 (q.1 : Space 3)‖ := Q.norm_map _
      _ = sPerp p.1 q.1 := rfl
      _ ≤ ψ := hsp
  have hQ_y0 : |(Q (y - p.2)) 0| ≤ 3 := by
    have hexp : (Q (y - p.2)) 0 =
        t₁ * (Q (p.1 : Space 3)) 0 + (s₂ - s₁) * (Q (q.1 : Space 3)) 0 + (Q err) 0 := by
      rw [hydiff, map_add, map_add, map_smul, map_smul]
      simp
    have hp0 : |(Q (p.1 : Space 3)) 0| ≤ 1 := by
      calc |(Q (p.1 : Space 3)) 0| ≤ ‖Q (p.1 : Space 3)‖ := abs_coord_le_norm _ 0
        _ = ‖(p.1 : Space 3)‖ := Q.norm_map _
        _ = 1 := by simp
    have hq0 : |(Q (q.1 : Space 3)) 0| ≤ 1 := by
      calc |(Q (q.1 : Space 3)) 0| ≤ ‖Q (q.1 : Space 3)‖ := abs_coord_le_norm _ 0
        _ = ‖(q.1 : Space 3)‖ := Q.norm_map _
        _ = 1 := by simp
    have he0 : |(Q err) 0| ≤ 3 * δ := by
      calc |(Q err) 0| ≤ ‖Q err‖ := abs_coord_le_norm _ 0
        _ = ‖err‖ := Q.norm_map _
        _ ≤ 3 * δ := herr
    rw [hexp]
    have ht1_abs : |t₁| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2]
    calc |t₁ * (Q (p.1 : Space 3)) 0 + (s₂ - s₁) * (Q (q.1 : Space 3)) 0 + (Q err) 0|
        ≤ |t₁ * (Q (p.1 : Space 3)) 0 + (s₂ - s₁) * (Q (q.1 : Space 3)) 0| + |(Q err) 0| :=
          abs_add_le _ _
      _ ≤ |t₁ * (Q (p.1 : Space 3)) 0| + |(s₂ - s₁) * (Q (q.1 : Space 3)) 0| + |(Q err) 0| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |t₁| * |(Q (p.1 : Space 3)) 0| + |s₂ - s₁| * |(Q (q.1 : Space 3)) 0| + |(Q err) 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 + 3 * δ := by
          have m1 := mul_le_mul ht1_abs hp0 (abs_nonneg _) (by norm_num)
          have m2 := mul_le_mul hs_abs hq0 (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 3 := by linarith
  have hQ_y1 : |(Q (y - p.2)) 1| ≤ 4 * ψ := by
    have hexp : (Q (y - p.2)) 1 = (s₂ - s₁) * (Q (q.1 : Space 3)) 1 + (Q err) 1 := by
      rw [hydiff, map_add, map_add, map_smul, map_smul]
      simp [hQ_p1]
    have he1 : |(Q err) 1| ≤ 3 * δ := by
      calc |(Q err) 1| ≤ ‖Q err‖ := abs_coord_le_norm _ 1
        _ = ‖err‖ := Q.norm_map _
        _ ≤ 3 * δ := herr
    rw [hexp]
    calc |(s₂ - s₁) * (Q (q.1 : Space 3)) 1 + (Q err) 1|
        ≤ |(s₂ - s₁) * (Q (q.1 : Space 3)) 1| + |(Q err) 1| := abs_add_le _ _
      _ = |s₂ - s₁| * |(Q (q.1 : Space 3)) 1| + |(Q err) 1| := by rw [abs_mul]
      _ ≤ 1 * ψ + 3 * δ := by
          have m1 := mul_le_mul hs_abs hq1_bound (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ 4 * ψ := by linarith
  have hy_slab : |(W (y - p₀.2)) 2| ≤ 5 * δ := hq_slab ⟨s₂, hs₂, hdq₂⟩
  let z : Space 3 := Q (y - p.2) + shift
  have hz_eq : U z + x₀ = y := by
    dsimp [z, U, x₀]
    rw [map_add, LinearIsometryEquiv.symm_apply_apply]
    abel
  have hc0 := abs_le.mp hQ_y0
  have hc1 := abs_le.mp hQ_y1
  have hc2 := abs_le.mp hy_slab
  refine ⟨z, ⟨?_, ?_, ?_⟩, hz_eq⟩
  · have hz0 : z 0 = (Q (y - p.2)) 0 + 3 := by simp [z, shift]
    rw [hz0]; constructor <;> linarith
  · have hz1 : z 1 = (Q (y - p.2)) 1 + 4 * ψ := by simp [z, shift]
    rw [hz1]; constructor <;> linarith
  · have hz2 : z 2 = (W (y - p₀.2)) 2 + 5 * δ := by
      have hsub_eq : y - p.2 = (y - p₀.2) + (p₀.2 - p.2) := by abel
      have hq2 : (Q (y - p.2)) 2 = (Q (y - p₀.2)) 2 + (Q (p₀.2 - p.2)) 2 := by
        rw [hsub_eq, map_add]; rfl
      have hz2' : z 2 = (Q (y - p.2)) 2 + (5 * δ - (Q (p₀.2 - p.2)) 2) := by simp [z, shift]
      rw [hz2', hq2, hQ_coord2]
      ring
    rw [hz2]; constructor <;> linarith

private lemma slab_overlap_outside_cyl {M : ℕ} (hM : 0 < M) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (p₀ : Direction 3 × Space 3) {x : Space 3} (hx : x ∉ cyl p₀ r) :
    open Classical in
    (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).card : ℝ) ≤
      2 * (M : ℝ) * (5 * δ / r) + 3 := by
  classical
  let v : Space 3 := reflectToE0 p₀.1 (x - p₀.2)
  have hnorm_gt : r < ‖perpVec p₀.1 (x - p₀.2)‖ := lt_of_not_ge hx
  let w : ℂ := ⟨v 1, v 2⟩
  have hw_norm : ‖w‖ = ‖perpVec p₀.1 (x - p₀.2)‖ := by
    have hsq : ‖w‖ ^ 2 = ‖perpVec p₀.1 (x - p₀.2)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_perpVec_sq_eq]
      dsimp [w, v]; ring
    nlinarith [norm_nonneg w, norm_nonneg (perpVec p₀.1 (x - p₀.2))]
  have hw_pos : 0 < ‖w‖ := by linarith
  have hw1 : v 1 = ‖w‖ * Real.cos w.arg := by
    have h := Complex.norm_mul_cos_arg w
    exact h.symm
  have hw2 : v 2 = ‖w‖ * Real.sin w.arg := by
    have h := Complex.sin_arg w
    have h1 : Real.sin w.arg * ‖w‖ = v 2 := (eq_div_iff hw_pos.ne').mp h
    linarith
  have hsub :
      ((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
        x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ) ⊆
      ((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
        |Real.sin (w.arg - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ 5 * δ / r) := by
    intro j hj
    have hmem : |(rot12 (Real.pi * (j.val : ℝ) / (M : ℝ)) v) 2| ≤ 5 * δ :=
      (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    let φ := Real.pi * (j.val : ℝ) / (M : ℝ)
    have heq : (rot12 φ v) 2 = ‖w‖ * Real.sin (w.arg - φ) := by
      rw [rot12_apply_2, hw1, hw2, Real.sin_sub]
      ring
    rw [heq, abs_mul, abs_of_pos hw_pos] at hmem
    have h1 : r * |Real.sin (w.arg - φ)| ≤ 5 * δ := by
      calc r * |Real.sin (w.arg - φ)|
          ≤ ‖w‖ * |Real.sin (w.arg - φ)| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ 5 * δ := hmem
    exact (le_div_iff₀ hr).mpr (by linarith)
  have hle : (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).card : ℝ) ≤
      (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
      |Real.sin (w.arg - Real.pi * (j.val : ℝ) / (M : ℝ))| ≤ 5 * δ / r).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (card_fin_sin_le hM w.arg (5 * δ / r) (by positivity))

/-! ### Section 4: Analytical helpers (AM-GM, Bernoulli dyadic bound, averaging) -/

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
    have hsq : 0 ≤ (lam - a.toReal) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ lam⁻¹ * (lam - a.toReal) ^ 2 := mul_nonneg (inv_nonneg.mpr hlam.le) hsq
    have hexp : lam⁻¹ * (lam - a.toReal) ^ 2 = lam - 2 * a.toReal + lam⁻¹ * (a.toReal * a.toReal) := by
      field_simp [hlam.ne']; ring
    linarith

private lemma indicator_one_mul_indicator_one (s t : Set (Space 3)) (x : Space 3) :
    s.indicator (1 : Space 3 → ℝ≥0∞) x * t.indicator (1 : Space 3 → ℝ≥0∞) x =
      (s ∩ t).indicator (1 : Space 3 → ℝ≥0∞) x := by
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [Set.indicator, hs, ht]

private lemma exists_ge_div_card {ι : Type*} {S : Finset ι} (hSne : S.Nonempty)
    {g : ι → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (hsum : ENNReal.ofReal r ≤ ∑ x ∈ S, g x) :
    ∃ x ∈ S, ENNReal.ofReal (r / (S.card : ℝ)) ≤ g x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · obtain ⟨x, hx⟩ := hSne
    refine ⟨x, hx, ?_⟩
    simp
  · by_contra h
    push Not at h
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hlt_real : ∀ x ∈ S, (g x).toReal < r / (S.card : ℝ) := fun x hx => by
      have hfin : g x ≠ ⊤ := ne_top_of_lt ((h x hx).trans ENNReal.ofReal_lt_top)
      have h1 : ENNReal.ofReal (g x).toReal < ENNReal.ofReal (r / (S.card : ℝ)) := by
        rw [ENNReal.ofReal_toReal hfin]
        exact h x hx
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hr_pos hcard_pos)).mp h1
    have hsum_lt : ∑ x ∈ S, (g x).toReal < ∑ _x ∈ S, (r / (S.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hSne hlt_real
    have hrhs_real : ∑ _x ∈ S, (r / (S.card : ℝ)) = r := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    have hsum_eq : ∑ x ∈ S, g x = ENNReal.ofReal (∑ x ∈ S, (g x).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun x hx => ?_
      exact (ENNReal.ofReal_toReal (ne_top_of_lt ((h x hx).trans ENNReal.ofReal_lt_top))).symm
    have hstrict : ∑ x ∈ S, g x < ENNReal.ofReal r := by
      rw [hsum_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
    exact not_lt_of_ge hsum hstrict

private lemma dyadic_count_bernoulli {δ a η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : 0 < a) (hη : 0 < η) {K : ℕ} (hK : ∀ m : ℕ, m < K → (2 : ℝ) ^ m * δ ^ a < 1) :
    (K : ℝ) ≤ (1 + 1 / ((2 : ℝ) ^ (η / a) - 1)) * δ ^ (-η) := by
  have hb : (1 : ℝ) < (2 : ℝ) ^ (η / a) :=
    Real.one_lt_rpow (by norm_num) (div_pos hη ha)
  have ht : 0 < (2 : ℝ) ^ (η / a) - 1 := by linarith
  have h1_le : (1 : ℝ) ≤ δ ^ (-η) := by
    have h0 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδ.le η
    rw [h0, one_le_inv₀ (Real.rpow_pos_of_pos hδ η)]
    exact Real.rpow_le_one hδ.le hδ1 hη.le
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [Nat.cast_zero]
    positivity
  · let m := K - 1
    have hm_lt : m < K := Nat.sub_lt hKpos Nat.one_pos
    have h2m : (2 : ℝ) ^ m * δ ^ a < 1 := hK m hm_lt
    have h2m_le : (2 : ℝ) ^ m ≤ δ ^ (-a) := by
      rw [Real.rpow_neg hδ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hδ a)]
      exact h2m.le
    have hpow : ((2 : ℝ) ^ (η / a)) ^ m ≤ δ ^ (-η) := by
      calc ((2 : ℝ) ^ (η / a)) ^ m
          = ((2 : ℝ) ^ (η / a)) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
        _ = (2 : ℝ) ^ ((η / a) * (m : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((m : ℝ) * (η / a)) := by ring_nf
        _ = ((2 : ℝ) ^ (m : ℝ)) ^ (η / a) := Real.rpow_mul (by norm_num) _ _
        _ = ((2 : ℝ) ^ m) ^ (η / a) := by rw [Real.rpow_natCast]
        _ ≤ (δ ^ (-a)) ^ (η / a) :=
            Real.rpow_le_rpow (by positivity) h2m_le (div_pos hη ha).le
        _ = δ ^ ((-a) * (η / a)) := (Real.rpow_mul hδ.le _ _).symm
        _ = δ ^ (-η) := by congr 1; field_simp [ha.ne']
    have hbern : 1 + (m : ℝ) * ((2 : ℝ) ^ (η / a) - 1) ≤ ((2 : ℝ) ^ (η / a)) ^ m := by
      have := one_add_mul_le_pow (a := (2 : ℝ) ^ (η / a) - 1) (by linarith) m
      simpa [add_sub_cancel] using this
    have hm_le : (m : ℝ) ≤ δ ^ (-η) / ((2 : ℝ) ^ (η / a) - 1) := by
      rw [le_div_iff₀ ht]
      linarith
    have hKm : (K : ℝ) = (m : ℝ) + 1 := by
      dsimp [m]
      rw [Nat.cast_sub hKpos, Nat.cast_one]
      ring
    rw [hKm]
    calc (m : ℝ) + 1
        ≤ δ ^ (-η) / ((2 : ℝ) ^ (η / a) - 1) + δ ^ (-η) := add_le_add hm_le h1_le
      _ = (1 + 1 / ((2 : ℝ) ^ (η / a) - 1)) * δ ^ (-η) := by ring

/-! ### Section 5: Plate L^2 sum and broad-set measurability / counting -/

private lemma sum_inter_in_slab_le {δ η : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (T Tj : Finset (Direction 3 × Space 3)) (hTj_sub : Tj ⊆ T)
    (p₀ : Direction 3 × Space 3) (φ : ℝ)
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (hTj_slab : ∀ q ∈ Tj, tube δ q ⊆ slab p₀ φ δ)
    (L : ℕ) (hL_ge : 1 ≤ (2 : ℝ) ^ L * δ) (hL_lt : (2 : ℝ) ^ L * δ < 2)
    (p : Direction 3 × Space 3)
    (hdir : |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ) :
    ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q) ≤
      ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
  classical
  have hδ2 : δ ≤ 1 / 2 := by linarith
  let A₀ : Finset (Direction 3 × Space 3) :=
    Tj.filter (fun q => (tube δ p ∩ tube δ q).Nonempty ∧ sPerp p.1 q.1 ≤ δ)
  let A : ℕ → Finset (Direction 3 × Space 3) := fun b =>
    Tj.filter (fun q => (tube δ p ∩ tube δ q).Nonempty ∧
      (2 : ℝ) ^ b * δ < sPerp p.1 q.1 ∧ sPerp p.1 q.1 ≤ (2 : ℝ) ^ (b + 1) * δ)
  have hcover : ∀ q ∈ Tj,
      volume (tube δ p ∩ tube δ q) ≤
        (if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
        ∑ b ∈ Finset.range L, (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0) := by
    intro q hq
    by_cases hne : (tube δ p ∩ tube δ q).Nonempty
    · by_cases hle : sPerp p.1 q.1 ≤ δ
      · have hmem : q ∈ A₀ := Finset.mem_filter.mpr ⟨hq, hne, hle⟩
        rw [if_pos hmem]
        exact le_self_add
      · push Not at hle
        have hexm : ∃ m : ℕ, sPerp p.1 q.1 ≤ (2 : ℝ) ^ m * δ :=
          ⟨L, (sPerp_le_one p.1 q.1).trans hL_ge⟩
        let m : ℕ := Nat.find hexm
        have hm_spec : sPerp p.1 q.1 ≤ (2 : ℝ) ^ m * δ := Nat.find_spec hexm
        have hm_leL : m ≤ L := Nat.find_min' hexm ((sPerp_le_one p.1 q.1).trans hL_ge)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', pow_zero, one_mul] at hm_spec
          linarith
        let b : ℕ := m - 1
        have hb_lt : b < L := lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.one_pos) hm_leL
        have hb_gt : (2 : ℝ) ^ b * δ < sPerp p.1 q.1 := by
          have hnot := Nat.find_min hexm (Nat.sub_lt hm_pos Nat.one_pos)
          exact lt_of_not_ge hnot
        have hb_le : sPerp p.1 q.1 ≤ (2 : ℝ) ^ (b + 1) * δ := by
          rwa [Nat.sub_add_cancel hm_pos]
        have hmem : q ∈ A b := Finset.mem_filter.mpr ⟨hq, hne, hb_gt, hb_le⟩
        refine le_trans ?_ le_add_self
        have hterm : volume (tube δ p ∩ tube δ q) =
            (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0) := by
          rw [if_pos hmem]
        exact hterm.le.trans (Finset.single_le_sum
          (f := fun i => if q ∈ A i then volume (tube δ p ∩ tube δ q) else 0)
          (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr hb_lt))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  have hsum_split :
      ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q) ≤
        ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
        ∑ b ∈ Finset.range L, ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) := by
    calc ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q)
        ≤ ∑ q ∈ Tj, ((if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
            ∑ b ∈ Finset.range L, (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0)) :=
          Finset.sum_le_sum hcover
      _ = (∑ q ∈ Tj, if q ∈ A₀ then volume (tube δ p ∩ tube δ q) else 0) +
            ∑ q ∈ Tj, ∑ b ∈ Finset.range L,
              (if q ∈ A b then volume (tube δ p ∩ tube δ q) else 0) :=
          Finset.sum_add_distrib
      _ = ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
            ∑ b ∈ Finset.range L, ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) := by
          congr 1
          · rw [← Finset.sum_filter]
            have hf : Tj.filter (fun q => q ∈ A₀) = A₀ := by ext q; simp [A₀]
            rw [hf]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter]
            have hf : Tj.filter (fun q => q ∈ A b) = A b := by ext q; simp [A]
            rw [hf]
  have hA₀_sum :
      ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
    obtain ⟨U, x₀, hprism⟩ := exists_slab_subprism hδ hδ4 le_rfl p₀ p φ hdir
    have hA₀_card : (A₀.card : ℝ) ≤ 480 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ) := by
      have hw := hWolff U x₀ 6 (8 * δ) (10 * δ)
        (by norm_num) (by positivity) (by positivity)
        A₀ ((Finset.filter_subset _ Tj).trans hTj_sub)
        (fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          exact hprism q hq'.2.1 hq'.2.2 (hTj_slab q hq'.1))
      calc (A₀.card : ℝ)
          ≤ δ ^ (-η) * (6 * (8 * δ) * (10 * δ)) * (T.card : ℝ) := hw
        _ = 480 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ) := by ring
    calc ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _q ∈ A₀, ENNReal.ofReal (8 * δ ^ 2) :=
          Finset.sum_le_sum fun q _ => (measure_mono Set.inter_subset_left).trans
            (volume_tube_le hδ hδ2 p)
      _ = (A₀.card : ℝ≥0∞) * ENNReal.ofReal (8 * δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((A₀.card : ℝ) * (8 * δ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : (A₀.card : ℝ) * (8 * δ ^ 2) ≤
              (480 * δ ^ (-η) * δ ^ 2 * (T.card : ℝ)) * (8 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right hA₀_card (by positivity)
          have hnn : 0 ≤ δ ^ (-η) * δ ^ 4 * (T.card : ℝ) := by positivity
          nlinarith
  have hAb_sum : ∀ b ∈ Finset.range L,
      ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) ≤
        ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
    intro b hb
    have hb_lt : b < L := Finset.mem_range.mp hb
    let ψ : ℝ := (2 : ℝ) ^ (b + 1) * δ
    have hψ_pos : 0 < ψ := by dsimp [ψ]; positivity
    have hδψ : δ ≤ ψ := by
      dsimp [ψ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hψ_le2 : ψ ≤ 2 := by
      dsimp [ψ]
      have hpow : (2 : ℝ) ^ (b + 1) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hb_lt
      nlinarith
    obtain ⟨U, x₀, hprism⟩ := exists_slab_subprism hδ hδ4 hδψ p₀ p φ hdir
    have hAb_card : ((A b).card : ℝ) ≤ 480 * δ ^ (-η) * ψ * δ * (T.card : ℝ) := by
      have hw := hWolff U x₀ 6 (8 * ψ) (10 * δ)
        (by norm_num) (by positivity) (by positivity)
        (A b) ((Finset.filter_subset _ Tj).trans hTj_sub)
        (fun q hq => by
          have hq' := Finset.mem_filter.mp hq
          exact hprism q hq'.2.1 hq'.2.2.2 (hTj_slab q hq'.1))
      calc ((A b).card : ℝ)
          ≤ δ ^ (-η) * (6 * (8 * ψ) * (10 * δ)) * (T.card : ℝ) := hw
        _ = 480 * δ ^ (-η) * ψ * δ * (T.card : ℝ) := by ring
    calc ∑ q ∈ A b, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _q ∈ A b, ENNReal.ofReal (80 * δ ^ 3 / ψ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' := (Finset.mem_filter.mp hq).2
          have hlo : ψ / 2 ≤ sPerp p.1 q.1 := by
            have hhalf : ψ / 2 = (2 : ℝ) ^ b * δ := by dsimp [ψ]; rw [pow_succ']; ring
            rw [hhalf]
            exact hq'.2.1.le
          exact volume_tube_inter_le_of_theta hδ hψ_pos hψ_le2 p q hlo
      _ = ((A b).card : ℝ≥0∞) * ENNReal.ofReal (80 * δ ^ 3 / ψ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((A b).card : ℝ) * (80 * δ ^ 3 / ψ)) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : ((A b).card : ℝ) * (80 * δ ^ 3 / ψ) ≤
              (480 * δ ^ (-η) * ψ * δ * (T.card : ℝ)) * (80 * δ ^ 3 / ψ) :=
            mul_le_mul_of_nonneg_right hAb_card (by positivity)
          have h2 : (480 * δ ^ (-η) * ψ * δ * (T.card : ℝ)) * (80 * δ ^ 3 / ψ) =
              38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ) := by
            field_simp [hψ_pos.ne']; ring
          linarith
  calc ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q)
      ≤ ∑ q ∈ A₀, volume (tube δ p ∩ tube δ q) +
          ∑ b ∈ Finset.range L, ∑ q ∈ A b, volume (tube δ p ∩ tube δ q) := hsum_split
    _ ≤ ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) +
          ∑ _b ∈ Finset.range L, ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) :=
        add_le_add hA₀_sum (Finset.sum_le_sum hAb_sum)
    _ = ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) +
          (L : ℝ≥0∞) * ENNReal.ofReal (38400 * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma measurable_filter_card (δ : ℝ) (S : Finset (Direction 3 × Space 3)) :
    Measurable (fun x : Space 3 =>
      open Classical in (S.filter fun p => x ∈ tube δ p).card) := by
  classical
  have heq : (fun x : Space 3 => (S.filter fun p => x ∈ tube δ p).card) =
      fun x => ∑ p ∈ S, (tube δ p).indicator (fun _ => (1 : ℕ)) x := by
    ext x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : x ∈ tube δ p <;> simp [Set.indicator, h]
  rw [heq]
  exact Finset.measurable_sum S fun p _ =>
    measurable_const.indicator (measurableSet_tube δ p)

private lemma measurableSet_broadSet (δ α : ℝ) (T : Finset (Direction 3 × Space 3))
    {V : Set (Space 3)} (hVmeas : MeasurableSet V) :
    MeasurableSet {x ∈ V |
      open Classical in
      ∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
          (T.filter fun p => x ∈ tube δ p).card} := by
  classical
  have heq :
      {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
          (T.filter fun p => x ∈ tube δ p).card} =
      V ∩ ⋂ p₀ ∈ (T : Set (Direction 3 × Space 3)),
        ((tube δ p₀)ᶜ ∪
          {x : Space 3 |
            2 * ((T.filter fun p => sPerp p₀.1 p.1 ≤ δ ^ α).filter fun p => x ∈ tube δ p).card ≤
              (T.filter fun p => x ∈ tube δ p).card}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_coe, mem_union, mem_compl_iff]
    refine and_congr_right fun _ => forall₂_congr fun p₀ _ => ?_
    have hf : (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α) =
        ((T.filter fun p => sPerp p₀.1 p.1 ≤ δ ^ α).filter fun p => x ∈ tube δ p) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hf, imp_iff_not_or]
  rw [heq]
  refine hVmeas.inter (MeasurableSet.biInter T.countable_toSet fun p₀ _ => ?_)
  refine (measurableSet_tube δ p₀).compl.union ?_
  exact measurableSet_le
    (measurable_const.mul (measurable_filter_card δ (T.filter fun p => sPerp p₀.1 p.1 ≤ δ ^ α)))
    (measurable_filter_card δ T)

private lemma extract_stem_and_dyadic {δ α η V₀ : ℝ}
    (hδpos : 0 < δ) (_hα0 : 0 < α) (hδα_le : δ ^ α ≤ 1 / 2) (hV₀_pos : 0 < V₀)
    (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3))
    (_hVmeas : MeasurableSet V) (hTne : T.Nonempty)
    (hvol_le : volume V ≤ ENNReal.ofReal V₀)
    (hBroad :
      open Classical in
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
        ∫⁻ x in {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
          2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
            (T.filter fun p => x ∈ tube δ p).card},
          ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x) :
    ∃ (p₀ : Direction 3 × Space 3) (K : ℕ) (θ : ℝ) (Hθ : Finset (Direction 3 × Space 3)),
      0 < K ∧
      (∀ m : ℕ, m < K → (2 : ℝ) ^ m * δ ^ α < 1) ∧
      δ ^ α ≤ θ ∧ θ < 1 ∧
      Hθ ⊆ T ∧
      (∀ p ∈ Hθ, (tube δ p₀ ∩ tube δ p).Nonempty ∧ θ < sPerp p₀.1 p.1 ∧ sPerp p₀.1 p.1 ≤ 2 * θ) ∧
      θ * (T.card : ℝ) * δ ^ (2 * η) * δ / (320 * (K : ℝ) * V₀) ≤ (Hθ.card : ℝ) := by
  classical
  let Bset : Set (Space 3) := {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
    2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
      (T.filter fun p => x ∈ tube δ p).card}
  have hBvol_le : volume Bset ≤ ENNReal.ofReal V₀ :=
    (measure_mono (fun _ hx => hx.1)).trans hvol_le
  let f : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  have hf_meas : Measurable f :=
    Finset.measurable_sum T fun p _ => measurable_const.indicator (measurableSet_tube δ p)
  have hf2_meas : Measurable (fun x => f x * f x) := hf_meas.mul hf_meas
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  let A₁ : ℝ := (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2
  have hA₁_pos : 0 < A₁ := by dsimp [A₁]; positivity
  let lam₁ : ℝ := A₁ / V₀
  have hlam₁ : 0 < lam₁ := div_pos hA₁_pos hV₀_pos
  have hAMGM1 : 2 * ∫⁻ x in Bset, f x ≤
      ENNReal.ofReal lam₁ * volume Bset + ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
    calc 2 * ∫⁻ x in Bset, f x
        = ∫⁻ x in Bset, 2 * f x := (lintegral_const_mul 2 hf_meas).symm
      _ ≤ ∫⁻ x in Bset, (ENNReal.ofReal lam₁ + ENNReal.ofReal (lam₁⁻¹) * (f x * f x)) :=
          lintegral_mono fun x => am_gm_ennreal hlam₁ (f x)
      _ = (∫⁻ _x in Bset, ENNReal.ofReal lam₁) +
            ∫⁻ x in Bset, ENNReal.ofReal (lam₁⁻¹) * (f x * f x) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal lam₁ * volume Bset +
            ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
          rw [setLIntegral_const, lintegral_const_mul _ hf2_meas]
  have hInt2_B_lb : ENNReal.ofReal (A₁ ^ 2 / V₀) ≤ ∫⁻ x in Bset, f x * f x := by
    have hlamV₀ : ENNReal.ofReal lam₁ * ENNReal.ofReal V₀ = ENNReal.ofReal A₁ := by
      rw [← ENNReal.ofReal_mul hlam₁.le]
      congr 1; dsimp [lam₁]; field_simp [hV₀_pos.ne']
    have hcomb : ENNReal.ofReal A₁ + ENNReal.ofReal A₁ ≤
        ENNReal.ofReal A₁ + ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
      calc ENNReal.ofReal A₁ + ENNReal.ofReal A₁
          = 2 * ENNReal.ofReal A₁ := by rw [two_mul]
        _ ≤ 2 * ∫⁻ x in Bset, f x := by gcongr
        _ ≤ ENNReal.ofReal lam₁ * volume Bset +
              ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := hAMGM1
        _ ≤ ENNReal.ofReal lam₁ * ENNReal.ofReal V₀ +
              ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by gcongr
        _ = ENNReal.ofReal A₁ + ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x := by
            rw [hlamV₀]
    have hcancel : ENNReal.ofReal A₁ ≤ ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x :=
      (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hcomb
    have hmul : ENNReal.ofReal lam₁ * ENNReal.ofReal A₁ ≤ ∫⁻ x in Bset, f x * f x := by
      have h1 : ENNReal.ofReal lam₁ * ENNReal.ofReal A₁ ≤
          ENNReal.ofReal lam₁ * (ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x) := by gcongr
      have h2 : ENNReal.ofReal lam₁ * (ENNReal.ofReal (lam₁⁻¹) * ∫⁻ x in Bset, f x * f x) =
          ∫⁻ x in Bset, f x * f x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hlam₁.le, mul_inv_cancel₀ hlam₁.ne',
          ENNReal.ofReal_one, one_mul]
      rwa [h2] at h1
    rw [← ENNReal.ofReal_mul hlam₁.le] at hmul
    convert hmul using 2
    dsimp [lam₁]; ring
  have hbroad_pt : ∀ x ∈ Bset, f x * f x ≤
      2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
        (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
    intro x hxB
    have hfx_eq : f x = ((T.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := by
      dsimp [f]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : x ∈ tube δ p <;> simp [Set.indicator, hp]
    calc f x * f x
        = (∑ p₀ ∈ T, (tube δ p₀).indicator (1 : Space 3 → ℝ≥0∞) x) *
            ((T.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := by rw [← hfx_eq]
      _ = ∑ p₀ ∈ T, (tube δ p₀).indicator (1 : Space 3 → ℝ≥0∞) x *
            ((T.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := Finset.sum_mul _ _ _
      _ ≤ ∑ p₀ ∈ T, (tube δ p₀).indicator (1 : Space 3 → ℝ≥0∞) x *
            (2 * ((T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card : ℝ≥0∞)) := by
          refine Finset.sum_le_sum fun p₀ hp₀ => ?_
          by_cases hxp₀ : x ∈ tube δ p₀
          · simp only [Set.indicator_of_mem hxp₀, Pi.one_apply, one_mul]
            have hnar : 2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
                (T.filter fun p => x ∈ tube δ p).card := hxB.2 p₀ hp₀ hxp₀
            have hpart :
                (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card +
                (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card =
                (T.filter fun p => x ∈ tube δ p).card := by
              have h1 : (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α) =
                  (T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p₀.1 p.1 ≤ δ ^ α) := by
                ext p; simp [and_assoc]
              have h2 : (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1) =
                  (T.filter fun p => x ∈ tube δ p).filter (fun p => ¬ sPerp p₀.1 p.1 ≤ δ ^ α) := by
                ext p; simp [and_assoc, not_le]
              have hdisj : Disjoint
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p₀.1 p.1 ≤ δ ^ α))
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => ¬ sPerp p₀.1 p.1 ≤ δ ^ α)) :=
                Finset.disjoint_filter.mpr fun _ _ ha hb => hb ha
              have hunion :
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p₀.1 p.1 ≤ δ ^ α)) ∪
                  ((T.filter fun p => x ∈ tube δ p).filter (fun p => ¬ sPerp p₀.1 p.1 ≤ δ ^ α)) =
                  (T.filter fun p => x ∈ tube δ p) := by
                ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion]
            have hnat : (T.filter fun p => x ∈ tube δ p).card ≤
                2 * (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card := by omega
            exact_mod_cast hnat
          · simp [Set.indicator_of_notMem hxp₀]
      _ = 2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
            (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₀ _ => ?_
          have hcard_eq :
              ((T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1).card : ℝ≥0∞) =
              ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
                (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
            have hf : (T.filter fun p => x ∈ tube δ p ∧ δ ^ α < sPerp p₀.1 p.1) =
                (T.filter fun p => δ ^ α < sPerp p₀.1 p.1).filter (fun p => x ∈ tube δ p) := by
              ext p; simp only [Finset.mem_filter]; tauto
            rw [hf, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : x ∈ tube δ p <;> simp [Set.indicator, hp]
          rw [hcard_eq, mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          exact indicator_one_mul_indicator_one (tube δ p₀) (tube δ p) x
  have hbroad_int :
      ENNReal.ofReal (A₁ ^ 2 / (2 * V₀)) ≤
        ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := by
    have hrhs_meas : Measurable (fun x : Space 3 =>
        ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x) :=
      Finset.measurable_sum T fun p₀ _ =>
        Finset.measurable_sum _ fun p _ =>
          measurable_const.indicator ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p))
    have hstep1 : ∫⁻ x in Bset, f x * f x ≤
        2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := by
      calc ∫⁻ x in Bset, f x * f x
          ≤ ∫⁻ x in Bset, 2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x :=
            setLIntegral_mono_ae (measurable_const.mul hrhs_meas).aemeasurable
              (Filter.Eventually.of_forall fun x hx => hbroad_pt x hx)
        _ = 2 * ∫⁻ x in Bset, ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x :=
            lintegral_const_mul 2 hrhs_meas
        _ ≤ 2 * ∫⁻ x, ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
            gcongr; exact Measure.restrict_le_self
        _ = 2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              volume (tube δ p₀ ∩ tube δ p) := by
            congr 1
            rw [lintegral_finsetSum T
              (f := fun p₀ x => ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
                (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
              (fun p₀ _ => Finset.measurable_sum _ fun p _ =>
                measurable_const.indicator ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p)))]
            refine Finset.sum_congr rfl fun p₀ _ => ?_
            rw [lintegral_finsetSum (T.filter (fun p => δ ^ α < sPerp p₀.1 p.1))
              (f := fun p x => (tube δ p₀ ∩ tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
              (fun p _ =>
                measurable_const.indicator ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p)))]
            refine Finset.sum_congr rfl fun p _ =>
              lintegral_indicator_one ((measurableSet_tube δ p₀).inter (measurableSet_tube δ p))
    have h2 : ENNReal.ofReal (A₁ ^ 2 / V₀) ≤
        2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := hInt2_B_lb.trans hstep1
    have hmul : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (A₁ ^ 2 / V₀) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * (2 * ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p)) := by gcongr
    have hlhs : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (A₁ ^ 2 / V₀) =
        ENNReal.ofReal (A₁ ^ 2 / (2 * V₀)) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hhalf2 : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hrhs : ENNReal.ofReal (1 / 2 : ℝ) * (2 * ∑ p₀ ∈ T,
        ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1), volume (tube δ p₀ ∩ tube δ p)) =
        ∑ p₀ ∈ T, ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
          volume (tube δ p₀ ∩ tube δ p) := by
      rw [← mul_assoc, hhalf2, one_mul]
    rwa [hlhs, hrhs] at hmul
  obtain ⟨p₀, _hp₀T, hp₀_sum⟩ := exists_ge_div_card hTne (by positivity) hbroad_int
  have hexK : ∃ n : ℕ, 1 ≤ (2 : ℝ) ^ n * δ ^ α := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ ^ α)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 1 < (2 : ℝ) ^ n * δ ^ α := (div_lt_iff₀ (Real.rpow_pos_of_pos hδpos α)).mp (hn.trans h2n)
    exact h1.le
  let K : ℕ := Nat.find hexK
  have hK_ge : 1 ≤ (2 : ℝ) ^ K * δ ^ α := Nat.find_spec hexK
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, pow_zero, one_mul] at hK_ge
    linarith
  have hK_lt_all : ∀ m : ℕ, m < K → (2 : ℝ) ^ m * δ ^ α < 1 := fun m hm =>
    lt_of_not_ge (Nat.find_min hexK hm)
  let H_shell : ℕ → Finset (Direction 3 × Space 3) := fun k =>
    T.filter fun p => (tube δ p₀ ∩ tube δ p).Nonempty ∧
      (2 : ℝ) ^ k * δ ^ α < sPerp p₀.1 p.1 ∧ sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ (k + 1) * δ ^ α
  have hcover_H :
      ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1), volume (tube δ p₀ ∩ tube δ p) ≤
        ∑ k ∈ Finset.range K, ∑ p ∈ H_shell k, volume (tube δ p₀ ∩ tube δ p) := by
    have hpt : ∀ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
        volume (tube δ p₀ ∩ tube δ p) ≤
          ∑ k ∈ Finset.range K, if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      by_cases hne : (tube δ p₀ ∩ tube δ p).Nonempty
      · have hexm : ∃ m : ℕ, sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ m * δ ^ α :=
          ⟨K, (sPerp_le_one p₀.1 p.1).trans hK_ge⟩
        let m : ℕ := Nat.find hexm
        have hm_spec : sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ m * δ ^ α := Nat.find_spec hexm
        have hm_leK : m ≤ K := Nat.find_min' hexm ((sPerp_le_one p₀.1 p.1).trans hK_ge)
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [hm0', pow_zero, one_mul] at hm_spec
          linarith [hp'.2]
        let k : ℕ := m - 1
        have hk_lt : k < K := lt_of_lt_of_le (Nat.sub_lt hm_pos Nat.one_pos) hm_leK
        have hk_gt : (2 : ℝ) ^ k * δ ^ α < sPerp p₀.1 p.1 :=
          lt_of_not_ge (Nat.find_min hexm (Nat.sub_lt hm_pos Nat.one_pos))
        have hk_le : sPerp p₀.1 p.1 ≤ (2 : ℝ) ^ (k + 1) * δ ^ α := by
          rwa [Nat.sub_add_cancel hm_pos]
        have hmem : p ∈ H_shell k := Finset.mem_filter.mpr ⟨hp'.1, hne, hk_gt, hk_le⟩
        have hterm : volume (tube δ p₀ ∩ tube δ p) =
            (if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0) := by
          rw [if_pos hmem]
        exact hterm.le.trans (Finset.single_le_sum
          (f := fun i => if p ∈ H_shell i then volume (tube δ p₀ ∩ tube δ p) else 0)
          (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_range.mpr hk_lt))
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
        exact zero_le
    calc ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1), volume (tube δ p₀ ∩ tube δ p)
        ≤ ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
            ∑ k ∈ Finset.range K, if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ k ∈ Finset.range K,
            ∑ p ∈ T.filter (fun p => δ ^ α < sPerp p₀.1 p.1),
              if p ∈ H_shell k then volume (tube δ p₀ ∩ tube δ p) else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.range K, ∑ p ∈ H_shell k, volume (tube δ p₀ ∩ tube δ p) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter]
          have hf : (T.filter (fun p => δ ^ α < sPerp p₀.1 p.1)).filter (fun p => p ∈ H_shell k) =
              H_shell k := by
            ext p
            simp only [Finset.mem_filter, H_shell]
            constructor
            · rintro ⟨_, h⟩; exact h
            · intro h
              refine ⟨⟨h.1, ?_⟩, h⟩
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              have h2 : δ ^ α ≤ (2 : ℝ) ^ k * δ ^ α := by
                have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hδpos α).le
                simpa using this
              linarith [h.2.2.1]
          rw [hf]
  have hrangeK_ne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hK_pos.ne'
  obtain ⟨k, hk_mem, hk_sum⟩ := exists_ge_div_card hrangeK_ne (by positivity)
    (hp₀_sum.trans hcover_H)
  rw [Finset.card_range] at hk_sum
  have hk_lt : k < K := Finset.mem_range.mp hk_mem
  let θ : ℝ := (2 : ℝ) ^ k * δ ^ α
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_ge_da : δ ^ α ≤ θ := by
    dsimp [θ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hδpos α).le
    simpa using this
  have hθ_lt1 : θ < 1 := hK_lt_all k hk_lt
  let Hθ : Finset (Direction 3 × Space 3) := H_shell k
  have hHθ_sub : Hθ ⊆ T := Finset.filter_subset _ T
  have hHθ_inter_ub : ∑ p ∈ Hθ, volume (tube δ p₀ ∩ tube δ p) ≤
      ENNReal.ofReal ((Hθ.card : ℝ) * (40 * δ ^ 3 / θ)) := by
    calc ∑ p ∈ Hθ, volume (tube δ p₀ ∩ tube δ p)
        ≤ ∑ _p ∈ Hθ, ENNReal.ofReal (80 * δ ^ 3 / (2 * θ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := (Finset.mem_filter.mp hp).2
          have hlo : (2 * θ) / 2 ≤ sPerp p₀.1 p.1 := by
            rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
            exact hp'.2.1.le
          exact volume_tube_inter_le_of_theta hδpos (by linarith) (by linarith) p₀ p hlo
      _ = (Hθ.card : ℝ≥0∞) * ENNReal.ofReal (80 * δ ^ 3 / (2 * θ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Hθ.card : ℝ) * (40 * δ ^ 3 / θ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; field_simp [hθ_pos.ne']; ring
  have hHθ_card_lb :
      θ * (T.card : ℝ) * δ ^ (2 * η) * δ / (320 * (K : ℝ) * V₀) ≤ (Hθ.card : ℝ) := by
    have hchain := hk_sum.trans hHθ_inter_ub
    have hreal : A₁ ^ 2 / (2 * V₀) / (T.card : ℝ) / (K : ℝ) ≤ (Hθ.card : ℝ) * (40 * δ ^ 3 / θ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hsq_eta : (δ ^ η) ^ 2 = δ ^ (2 * η) := by
      rw [← Real.rpow_natCast (δ ^ η) 2, ← Real.rpow_mul hδpos.le]
      congr 1; push_cast; ring
    have hlhs_eq : A₁ ^ 2 / (2 * V₀) / (T.card : ℝ) / (K : ℝ) =
        (T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀) := by
      dsimp [A₁]
      field_simp [hTcard_pos.ne', hV₀_pos.ne', hK_rpos.ne']
      rw [← hsq_eta]; ring
    rw [hlhs_eq] at hreal
    have hmul : ((T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀)) * θ ≤
        (Hθ.card : ℝ) * (40 * δ ^ 3) := by
      have h1 := mul_le_mul_of_nonneg_right hreal hθ_pos.le
      have h2 : (Hθ.card : ℝ) * (40 * δ ^ 3 / θ) * θ = (Hθ.card : ℝ) * (40 * δ ^ 3) := by
        field_simp [hθ_pos.ne']
      linarith
    have hdiv : ((T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀)) * θ / (40 * δ ^ 3) ≤
        (Hθ.card : ℝ) := (div_le_iff₀ (by positivity : (0 : ℝ) < 40 * δ ^ 3)).mpr hmul
    have hsimp : ((T.card : ℝ) * δ ^ (2 * η) * δ ^ 4 / (8 * (K : ℝ) * V₀)) * θ / (40 * δ ^ 3) =
        θ * (T.card : ℝ) * δ ^ (2 * η) * δ / (320 * (K : ℝ) * V₀) := by
      field_simp [hδpos.ne', hK_rpos.ne', hV₀_pos.ne']; ring
    linarith
  refine ⟨p₀, K, θ, Hθ, hK_pos, hK_lt_all, hθ_ge_da, hθ_lt1, hHθ_sub, ?_, hHθ_card_lb⟩
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  refine ⟨hp'.1, hp'.2.1, ?_⟩
  have h2θ : (2 : ℝ) ^ (k + 1) * δ ^ α = 2 * θ := by dsimp [θ]; rw [pow_succ']; ring
  linarith [hp'.2.2]

private lemma single_slab_volume_bound {δ η : ℝ} (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (T Tj : Finset (Direction 3 × Space 3)) (hTne : T.Nonempty) (hTj_sub : Tj ⊆ T)
    (p₀ : Direction 3 × Space 3) (φ : ℝ)
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (hTj_dir : ∀ p ∈ Tj, |(rot12 φ (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ)
    (hTj_slab : ∀ p ∈ Tj, tube δ p ⊆ slab p₀ φ δ)
    (L : ℕ) (hL_ge : 1 ≤ (2 : ℝ) ^ L * δ) (hL_lt : (2 : ℝ) ^ L * δ < 2)
    (W : Set (Space 3))
    (hshade_W : ∀ p ∈ Tj, ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) ≤ volume (tube δ p ∩ W)) :
    ENNReal.ofReal ((Tj.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
      volume (W ∩ slab p₀ φ δ) := by
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  let lam_plate : ℝ := 76800 * ((L : ℝ) + 1) * δ ^ (-2 * η) * δ ^ 2 * (T.card : ℝ)
  have hlam_plate_pos : 0 < lam_plate := by dsimp [lam_plate]; positivity
  let Vj : Set (Space 3) := W ∩ slab p₀ φ δ
  let fj : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ Tj, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  have hfj_meas : Measurable fj :=
    Finset.measurable_sum _ fun p _ => measurable_const.indicator (measurableSet_tube δ p)
  have hfj2_meas : Measurable (fun x => fj x * fj x) := hfj_meas.mul hfj_meas
  let Aj : ℝ := (Tj.card : ℝ) * (δ ^ η * δ ^ 2 / 2)
  let Bj : ℝ := (Tj.card : ℝ) * (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ))
  have hInt1_j : ENNReal.ofReal Aj ≤ ∫⁻ x in Vj, fj x := by
    have heq : ∫⁻ x in Vj, fj x = ∑ p ∈ Tj, volume (tube δ p ∩ Vj) := by
      dsimp [fj]
      rw [lintegral_finsetSum Tj
        (f := fun p x => (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_indicator_one (measurableSet_tube δ p),
        Measure.restrict_apply (measurableSet_tube δ p)]
    rw [heq]
    calc ENNReal.ofReal Aj
        = (Tj.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
            dsimp [Aj]
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ _p ∈ Tj, ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Tj, volume (tube δ p ∩ Vj) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hsub : tube δ p ∩ W ⊆ tube δ p ∩ Vj := by
              intro x ⟨hxt, hxw⟩
              exact ⟨hxt, hxw, hTj_slab p hp hxt⟩
            exact (hshade_W p hp).trans (measure_mono hsub)
  have hInt2_j : ∫⁻ x, fj x * fj x ≤ ENNReal.ofReal Bj := by
    have hsq : ∀ x : Space 3,
        fj x * fj x = ∑ p ∈ Tj, ∑ q ∈ Tj,
          (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x := by
      intro x
      dsimp [fj]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        indicator_one_mul_indicator_one (tube δ p) (tube δ q) x
    have heq : ∫⁻ x, fj x * fj x = ∑ p ∈ Tj, ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q) := by
      simp_rw [hsq]
      rw [lintegral_finsetSum Tj
        (f := fun p x => ∑ q ∈ Tj, (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun p _ => Finset.measurable_sum _ fun q _ =>
          measurable_const.indicator ((measurableSet_tube δ p).inter (measurableSet_tube δ q)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_finsetSum Tj
        (f := fun q x => (tube δ p ∩ tube δ q).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun q _ =>
          measurable_const.indicator ((measurableSet_tube δ p).inter (measurableSet_tube δ q)))]
      refine Finset.sum_congr rfl fun q _ =>
        lintegral_indicator_one ((measurableSet_tube δ p).inter (measurableSet_tube δ q))
    rw [heq]
    calc ∑ p ∈ Tj, ∑ q ∈ Tj, volume (tube δ p ∩ tube δ q)
        ≤ ∑ _p ∈ Tj,
            ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) :=
          Finset.sum_le_sum fun p hp =>
            sum_inter_in_slab_le hδpos hδ4 T Tj hTj_sub p₀ φ hWolff hTj_slab L hL_ge hL_lt p
              (hTj_dir p hp)
      _ = (Tj.card : ℝ≥0∞) *
            ENNReal.ofReal (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal Bj := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hAMGM_j :
      2 * ∫⁻ x in Vj, fj x ≤
        ENNReal.ofReal lam_plate * volume Vj +
          ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x, fj x * fj x := by
    calc 2 * ∫⁻ x in Vj, fj x
        = ∫⁻ x in Vj, 2 * fj x := (lintegral_const_mul 2 hfj_meas).symm
      _ ≤ ∫⁻ x in Vj, (ENNReal.ofReal lam_plate + ENNReal.ofReal (lam_plate⁻¹) * (fj x * fj x)) :=
          lintegral_mono fun x => am_gm_ennreal hlam_plate_pos (fj x)
      _ = (∫⁻ _x in Vj, ENNReal.ofReal lam_plate) +
            ∫⁻ x in Vj, ENNReal.ofReal (lam_plate⁻¹) * (fj x * fj x) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x in Vj, fj x * fj x := by
          rw [setLIntegral_const, lintegral_const_mul _ hfj2_meas]
      _ ≤ ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x, fj x * fj x := by
          gcongr; exact Measure.restrict_le_self
  have hlamBj : ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Bj = ENNReal.ofReal Aj := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_plate_pos.le)]
    congr 1
    have hexp : δ ^ (-η) / δ ^ (-2 * η) = δ ^ η := by
      rw [← Real.rpow_sub hδpos]; congr 1; ring
    have hne1 : δ ^ (-2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
    have hne2 : (L : ℝ) + 1 ≠ 0 := by positivity
    dsimp [lam_plate, Aj, Bj]
    calc (76800 * ((L : ℝ) + 1) * δ ^ (-2 * η) * δ ^ 2 * (T.card : ℝ))⁻¹ *
            ((Tj.card : ℝ) * (38400 * ((L : ℝ) + 1) * δ ^ (-η) * δ ^ 4 * (T.card : ℝ)))
        = (Tj.card : ℝ) * ((δ ^ (-η) / δ ^ (-2 * η)) * δ ^ 2 / 2) := by
            field_simp [hne1, hne2, hδpos.ne', hTcard_pos.ne']; ring
      _ = (Tj.card : ℝ) * (δ ^ η * δ ^ 2 / 2) := by rw [hexp]
  have hcomb : ENNReal.ofReal Aj + ENNReal.ofReal Aj ≤
      ENNReal.ofReal lam_plate * volume Vj + ENNReal.ofReal Aj := by
    calc ENNReal.ofReal Aj + ENNReal.ofReal Aj
        = 2 * ENNReal.ofReal Aj := by rw [two_mul]
      _ ≤ 2 * ∫⁻ x in Vj, fj x := by gcongr
      _ ≤ ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ∫⁻ x, fj x * fj x := hAMGM_j
      _ ≤ ENNReal.ofReal lam_plate * volume Vj +
            ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Bj := by gcongr
      _ = ENNReal.ofReal lam_plate * volume Vj + ENNReal.ofReal Aj := by rw [hlamBj]
  have hcancel : ENNReal.ofReal Aj ≤ ENNReal.ofReal lam_plate * volume Vj :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hmul : ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Aj ≤ volume Vj := by
    have h1 : ENNReal.ofReal (lam_plate⁻¹) * ENNReal.ofReal Aj ≤
        ENNReal.ofReal (lam_plate⁻¹) * (ENNReal.ofReal lam_plate * volume Vj) := by gcongr
    have h2 : ENNReal.ofReal (lam_plate⁻¹) * (ENNReal.ofReal lam_plate * volume Vj) =
        volume Vj := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_plate_pos.le),
        inv_mul_cancel₀ hlam_plate_pos.ne', ENNReal.ofReal_one, one_mul]
    rwa [h2] at h1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam_plate_pos.le)] at hmul
  convert hmul using 2
  have hexp : δ ^ η / δ ^ (-2 * η) = δ ^ (3 * η) := by
    rw [← Real.rpow_sub hδpos]; congr 1; ring
  have hne1 : δ ^ (-2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
  have hne2 : (L : ℝ) + 1 ≠ 0 := by positivity
  dsimp [lam_plate, Aj]
  calc (Tj.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))
      = (Tj.card : ℝ) * (δ ^ η / δ ^ (-2 * η)) /
          (153600 * ((L : ℝ) + 1) * (T.card : ℝ)) := by rw [hexp]
    _ = (76800 * ((L : ℝ) + 1) * δ ^ (-2 * η) * δ ^ 2 * (T.card : ℝ))⁻¹ *
          ((Tj.card : ℝ) * (δ ^ η * δ ^ 2 / 2)) := by
        field_simp [hne1, hne2, hδpos.ne', hTcard_pos.ne']; ring

private lemma sum_slab_volume_ub {δ η θ r : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (hθ_pos : 0 < θ) (hr_eq : r = θ * δ ^ η / 64)
    {M : ℕ} (hM_pos : 0 < M) (hM_le : (M : ℝ) ≤ 5 * θ / δ)
    (p₀ : Direction 3 × Space 3) (V : Set (Space 3)) :
    ∑ j : Fin M, volume ((V \ cyl p₀ r) ∩ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ) ≤
      ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := by
  classical
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have heq : ∑ j : Fin M, volume ((V \ cyl p₀ r) ∩ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ) =
      ∫⁻ x in V \ cyl p₀ r,
        ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x := by
    rw [lintegral_finsetSum Finset.univ
      (f := fun (j : Fin M) x =>
        (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun j _ => measurable_const.indicator (measurableSet_slab p₀ _ δ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_one (measurableSet_slab p₀ _ δ),
      Measure.restrict_apply (measurableSet_slab p₀ _ δ), Set.inter_comm]
  rw [heq]
  have hpt_ov : ∀ x ∈ V \ cyl p₀ r,
      ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x ≤
        ENNReal.ofReal (3203 * δ ^ (-η)) := by
    intro x hx
    have hcard_eq :
        ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x =
        (((Finset.univ : Finset (Fin M)).filter fun (j : Fin M) =>
          x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x ∈ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ <;> simp [Set.indicator, hj]
    rw [hcard_eq, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hov := slab_overlap_outside_cyl hM_pos hr_pos hδpos p₀ hx.2
    have h1_le : (1 : ℝ) ≤ δ ^ (-η) := by
      rw [Real.rpow_neg hδpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδpos η)]
      exact Real.rpow_le_one hδpos.le hδ1 hη.le
    have hMτ : 2 * (M : ℝ) * (5 * δ / r) ≤ 3200 * δ ^ (-η) := by
      have h1 : 2 * (M : ℝ) * (5 * δ / r) ≤ 2 * (5 * θ / δ) * (5 * δ / r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
      have h2 : 2 * (5 * θ / δ) * (5 * δ / r) = 3200 * δ ^ (-η) := by
        rw [hr_eq, Real.rpow_neg hδpos.le]
        have hne : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos η).ne'
        field_simp [hδpos.ne', hθ_pos.ne', hne]; ring
      linarith
    linarith
  calc ∫⁻ x in V \ cyl p₀ r,
          ∑ j : Fin M, (slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ).indicator (1 : Space 3 → ℝ≥0∞) x
      ≤ ∫⁻ _x in V \ cyl p₀ r, ENNReal.ofReal (3203 * δ ^ (-η)) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall hpt_ov)
    _ = ENNReal.ofReal (3203 * δ ^ (-η)) * volume (V \ cyl p₀ r) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := by
        gcongr; exact Set.sdiff_subset

private lemma plate_volume_bound {δ η θ : ℝ}
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η)
    (hθ_pos : 0 < θ) (hθ_lt1 : θ < 1) (hδ_le_θ : δ ≤ θ * δ ^ η / 96)
    (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3))
    (hTne : T.Nonempty)
    (hWolff : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
        (∀ p ∈ T',
          tube δ p ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ))
    (hShade : ∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
    (p₀ : Direction 3 × Space 3) (Hθ : Finset (Direction 3 × Space 3))
    (hHθ_sub : Hθ ⊆ T)
    (hHθ_spec : ∀ p ∈ Hθ,
      (tube δ p₀ ∩ tube δ p).Nonempty ∧ θ < sPerp p₀.1 p.1 ∧ sPerp p₀.1 p.1 ≤ 2 * θ) :
    ∃ L : ℕ, 0 < L ∧ (∀ m : ℕ, m < L → (2 : ℝ) ^ m * δ ^ (1 : ℝ) < 1) ∧
      ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := by
  classical
  have hδ1 : δ ≤ 1 := by linarith
  let r : ℝ := θ * δ ^ η / 64
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hshade_out : ∀ p ∈ Hθ,
      ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) ≤ volume (tube δ p ∩ (V \ cyl p₀ r)) := by
    intro p hp
    have hspec := hHθ_spec p hp
    have hcyl_le : volume (tube δ p ∩ cyl p₀ r) ≤ ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
      refine (volume_tube_inter_cyl_le hδpos hθ_pos hθ_lt1.le hr_pos.le p₀ p hspec.2.1.le).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have h1 : (16 * r + 24 * δ) / θ ≤ δ ^ η / 2 := by
        rw [div_le_iff₀ hθ_pos]
        dsimp [r]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
      linarith
    have hsplit : volume (tube δ p ∩ V) ≤
        volume (tube δ p ∩ (V \ cyl p₀ r)) + volume (tube δ p ∩ cyl p₀ r) := by
      have hsub : tube δ p ∩ V ⊆ (tube δ p ∩ (V \ cyl p₀ r)) ∪ (tube δ p ∩ cyl p₀ r) := by
        intro x ⟨hxt, hxV⟩
        by_cases hxc : x ∈ cyl p₀ r
        · exact Or.inr ⟨hxt, hxc⟩
        · exact Or.inl ⟨hxt, hxV, hxc⟩
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hcomb : ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) ≤
        volume (tube δ p ∩ (V \ cyl p₀ r)) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by
      calc ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2)
          = ENNReal.ofReal (δ ^ η * δ ^ 2) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ volume (tube δ p ∩ V) := hShade p (hHθ_sub hp)
        _ ≤ volume (tube δ p ∩ (V \ cyl p₀ r)) + volume (tube δ p ∩ cyl p₀ r) := hsplit
        _ ≤ volume (tube δ p ∩ (V \ cyl p₀ r)) + ENNReal.ofReal (δ ^ η * δ ^ 2 / 2) := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hθ_ge_δ : δ ≤ θ := by
    have hη_le1 : δ ^ η ≤ 1 := Real.rpow_le_one hδpos.le hδ1 hη.le
    nlinarith
  let M : ℕ := Nat.ceil (4 * θ / δ)
  have hM_ge : 4 * θ / δ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M := by
    have h1 : (4 : ℝ) ≤ (M : ℝ) := by
      have : (4 : ℝ) ≤ 4 * θ / δ := (le_div_iff₀ hδpos).mpr (by linarith)
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (M : ℝ))
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_le : (M : ℝ) ≤ 5 * θ / δ := by
    have hlt : (M : ℝ) < 4 * θ / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ θ / δ := (one_le_div hδpos).mpr hθ_ge_δ
    have hadd : 4 * θ / δ + θ / δ = 5 * θ / δ := by ring
    linarith
  have hpiM_le : Real.pi / (M : ℝ) ≤ δ / θ := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h1 : Real.pi * θ ≤ 4 * θ := by nlinarith
    have h2 : Real.pi * θ ≤ δ * (M : ℝ) := by
      have := (div_le_iff₀ hδpos).mp hM_ge
      linarith
    rw [div_le_div_iff₀ hM_rpos hθ_pos]
    linarith
  have hex_j : ∀ p ∈ Hθ, ∃ j : Fin M,
      |(rot12 (Real.pi * (j.val : ℝ) / (M : ℝ)) (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ := by
    intro p hp
    have hspec := hHθ_spec p hp
    have hsp_pos : 0 < sPerp p₀.1 p.1 := lt_trans hθ_pos hspec.2.1
    let v : Space 3 := reflectToE0 p₀.1 (p.1 : Space 3)
    let s : ℝ := sPerp p₀.1 p.1
    have hs_pos : 0 < s := hsp_pos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hv_sq : (v 1) ^ 2 + (v 2) ^ 2 = s ^ 2 := (norm_perpVec_sq_eq p₀.1 (p.1 : Space 3)).symm
    let a : ℝ := v 1 / s
    let b : ℝ := v 2 / s
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]
      rw [div_pow, div_pow, ← add_div, hv_sq, div_self (pow_ne_zero 2 hs_ne)]
    obtain ⟨j, hj⟩ := exists_angle_sector hM_pos a b hab
    refine ⟨j, ?_⟩
    let φ := Real.pi * (j.val : ℝ) / (M : ℝ)
    have heq : (rot12 φ v) 2 = s * (-Real.sin φ * a + Real.cos φ * b) := by
      rw [rot12_apply_2]
      dsimp [a, b]
      field_simp [hs_ne]
    rw [heq, abs_mul, abs_of_pos hs_pos]
    calc s * |-Real.sin φ * a + Real.cos φ * b|
        ≤ (2 * θ) * (Real.pi / (M : ℝ)) :=
          mul_le_mul hspec.2.2 hj (abs_nonneg _) (by positivity)
      _ ≤ (2 * θ) * (δ / θ) := mul_le_mul_of_nonneg_left hpiM_le (by positivity)
      _ = 2 * δ := by field_simp [hθ_pos.ne']
  let assign : Direction 3 × Space 3 → Fin M := fun p =>
    if hp : p ∈ Hθ then Classical.choose (hex_j p hp) else ⟨0, hM_pos⟩
  let Tj : Fin M → Finset (Direction 3 × Space 3) := fun j => Hθ.filter (fun p => assign p = j)
  have hTj_dir : ∀ (j : Fin M) (p : Direction 3 × Space 3), p ∈ Tj j →
      |(rot12 (Real.pi * (j.val : ℝ) / (M : ℝ)) (reflectToE0 p₀.1 (p.1 : Space 3))) 2| ≤ 2 * δ := by
    intro j p hp
    have hp' := Finset.mem_filter.mp hp
    have hass : assign p = Classical.choose (hex_j p hp'.1) := dif_pos hp'.1
    rw [← hp'.2, hass]
    exact Classical.choose_spec (hex_j p hp'.1)
  have hTj_slab : ∀ (j : Fin M) (p : Direction 3 × Space 3), p ∈ Tj j →
      tube δ p ⊆ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ := by
    intro j p hp
    have hpH : p ∈ Hθ := (Finset.mem_filter.mp hp).1
    exact tube_subset_slab hδpos p₀ p _ (hHθ_spec p hpH).1 (hTj_dir j p hp)
  have hTj_sum_card : ∑ j : Fin M, (Tj j).card = Hθ.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := assign) (s := Hθ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    exact this.symm
  have hexL : ∃ n : ℕ, 1 ≤ (2 : ℝ) ^ n * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    exact ((div_lt_iff₀ hδpos).mp (hn.trans h2n)).le
  let L : ℕ := Nat.find hexL
  have hL_ge : 1 ≤ (2 : ℝ) ^ L * δ := Nat.find_spec hexL
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    rw [hL0, pow_zero, one_mul] at hL_ge
    linarith
  have hL_lt : (2 : ℝ) ^ L * δ < 2 := by
    have hprev := lt_of_not_ge (Nat.find_min hexL (Nat.sub_lt hL_pos Nat.one_pos))
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hL_pos, pow_succ']
    rw [h2]; linarith
  have hL_lt_all : ∀ m : ℕ, m < L → (2 : ℝ) ^ m * δ ^ (1 : ℝ) < 1 := by
    intro m hm
    rw [Real.rpow_one]
    exact lt_of_not_ge (Nat.find_min hexL hm)
  let Vj : Fin M → Set (Space 3) := fun j =>
    (V \ cyl p₀ r) ∩ slab p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) δ
  have hVj_lb : ∀ j : Fin M,
      ENNReal.ofReal (((Tj j).card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        volume (Vj j) := fun j =>
    single_slab_volume_bound hδpos hδ4 T (Tj j) hTne ((Finset.filter_subset _ Hθ).trans hHθ_sub)
      p₀ (Real.pi * (j.val : ℝ) / (M : ℝ)) hWolff (hTj_dir j) (hTj_slab j) L hL_ge hL_lt
      (V \ cyl p₀ r) (fun p hp => hshade_out p (Finset.mem_filter.mp hp).1)
  have hsum_Vj_lb :
      ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        ∑ j : Fin M, volume (Vj j) := by
    have hfac_nn : 0 ≤ δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)) := by
      have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
      positivity
    calc ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)))
        = ENNReal.ofReal (∑ j : Fin M,
            ((Tj j).card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) := by
            congr 1
            rw [← Finset.sum_div, ← Finset.sum_mul, ← Nat.cast_sum, hTj_sum_card]
      _ = ∑ j : Fin M,
            ENNReal.ofReal (((Tj j).card : ℝ) * δ ^ (3 * η) /
              (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            rw [mul_div_assoc]
            exact mul_nonneg (Nat.cast_nonneg _) hfac_nn
      _ ≤ ∑ j : Fin M, volume (Vj j) := Finset.sum_le_sum fun j _ => hVj_lb j
  have hsum_Vj_ub : ∑ j : Fin M, volume (Vj j) ≤
      ENNReal.ofReal (3203 * δ ^ (-η)) * volume V :=
    sum_slab_volume_ub hδpos hδ1 hη hθ_pos rfl hM_pos hM_le p₀ V
  exact ⟨L, hL_pos, hL_lt_all, hsum_Vj_lb.trans hsum_Vj_ub⟩

private lemma final_algebra_contradiction {δ α γ η cK cL θ Kr L1r Tcard Hcard : ℝ}
    (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (hη_le_g : η ≤ γ / 4)
    (hcK : 0 < cK) (hcL : 0 < cL) (hθ_ge_da : δ ^ α ≤ θ)
    (hKr_pos : 0 < Kr) (hL1r_pos : 0 < L1r) (hTcard_pos : 0 < Tcard)
    (hK_bd : Kr ≤ cK * δ ^ (-η)) (hL_bd : L1r ≤ cL * δ ^ (-η))
    (hHcard_lb :
      θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * ((1 / (1000000 * (cK + cL))) * δ ^ (1 / 2 + α / 2 + γ))) ≤ Hcard)
    (hreal_final :
      Hcard * δ ^ (3 * η) / (153600 * L1r * Tcard) ≤
        3203 * δ ^ (-η) * ((1 / (1000000 * (cK + cL))) * δ ^ (1 / 2 + α / 2 + γ))) :
    False := by
  let C : ℝ := 1 / (1000000 * (cK + cL))
  have hC : 0 < C := by dsimp [C]; positivity
  let V₀ : ℝ := C * δ ^ (1 / 2 + α / 2 + γ)
  have hV₀_pos : 0 < V₀ := by dsimp [V₀]; positivity
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos α) hθ_ge_da
  have hlb1 :
      θ * δ ^ (1 + 5 * η) / (49152000 * Kr * L1r * V₀) ≤
        Hcard * δ ^ (3 * η) / (153600 * L1r * Tcard) := by
    have h1 : (θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * V₀)) * δ ^ (3 * η) /
        (153600 * L1r * Tcard) ≤ Hcard * δ ^ (3 * η) / (153600 * L1r * Tcard) := by gcongr
    have hexp : δ ^ (2 * η) * δ * δ ^ (3 * η) = δ ^ (1 + 5 * η) := by
      calc δ ^ (2 * η) * δ * δ ^ (3 * η)
          = δ ^ (1 : ℝ) * (δ ^ (2 * η) * δ ^ (3 * η)) := by rw [Real.rpow_one]; ring
        _ = δ ^ (1 : ℝ) * δ ^ (2 * η + 3 * η) := by rw [Real.rpow_add hδpos]
        _ = δ ^ (1 + (2 * η + 3 * η)) := (Real.rpow_add hδpos _ _).symm
        _ = δ ^ (1 + 5 * η) := by congr 1; ring
    have heq : (θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * V₀)) * δ ^ (3 * η) /
        (153600 * L1r * Tcard) = θ * δ ^ (1 + 5 * η) / (49152000 * Kr * L1r * V₀) := by
      rw [show (θ * Tcard * δ ^ (2 * η) * δ / (320 * Kr * V₀)) * δ ^ (3 * η) /
            (153600 * L1r * Tcard) =
            θ * (δ ^ (2 * η) * δ * δ ^ (3 * η)) / (49152000 * Kr * L1r * V₀) by
          field_simp [hTcard_pos.ne', hKr_pos.ne', hL1r_pos.ne', hV₀_pos.ne']; ring]
      rw [hexp]
    linarith
  have hlb2 : θ * δ ^ (1 + 5 * η) ≤ 157433856000 * Kr * L1r * δ ^ (-η) * V₀ ^ 2 := by
    have h1 : θ * δ ^ (1 + 5 * η) / (49152000 * Kr * L1r * V₀) ≤ 3203 * δ ^ (-η) * V₀ :=
      hlb1.trans hreal_final
    have hden_pos : 0 < 49152000 * Kr * L1r * V₀ := by positivity
    have h2 := (div_le_iff₀ hden_pos).mp h1
    linarith
  have hKL_ub : Kr * L1r ≤ cK * cL * δ ^ (-2 * η) := by
    have h1 := mul_le_mul hK_bd hL_bd (by positivity) (by positivity)
    have hexp : δ ^ (-η) * δ ^ (-η) = δ ^ (-2 * η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    calc Kr * L1r
        ≤ (cK * δ ^ (-η)) * (cL * δ ^ (-η)) := h1
      _ = cK * cL * (δ ^ (-η) * δ ^ (-η)) := by ring
      _ = cK * cL * δ ^ (-2 * η) := by rw [hexp]
  have hV₀_sq_eq : V₀ ^ 2 = C ^ 2 * δ ^ (1 + α + 2 * γ) := by
    dsimp [V₀]
    rw [mul_pow, ← Real.rpow_natCast (δ ^ _) 2, ← Real.rpow_mul hδpos.le]
    congr 2; push_cast; ring
  have hrhs_ub :
      157433856000 * Kr * L1r * δ ^ (-η) * V₀ ^ 2 ≤
        157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) := by
    have h1 : 157433856000 * (Kr * L1r) * (δ ^ (-η) * V₀ ^ 2) ≤
        157433856000 * (cK * cL * δ ^ (-2 * η)) * (δ ^ (-η) * V₀ ^ 2) := by gcongr
    have hexp : δ ^ (-2 * η) * δ ^ (-η) * δ ^ (1 + α + 2 * γ) = δ ^ (1 + α + 2 * γ - 3 * η) := by
      rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
      congr 1; ring
    have heq1 : 157433856000 * Kr * L1r * δ ^ (-η) * V₀ ^ 2 =
        157433856000 * (Kr * L1r) * (δ ^ (-η) * V₀ ^ 2) := by ring
    have heq2 : 157433856000 * (cK * cL * δ ^ (-2 * η)) * (δ ^ (-η) * V₀ ^ 2) =
        157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) := by
      rw [hV₀_sq_eq]
      calc 157433856000 * (cK * cL * δ ^ (-2 * η)) * (δ ^ (-η) * (C ^ 2 * δ ^ (1 + α + 2 * γ)))
          = 157433856000 * cK * cL * C ^ 2 * (δ ^ (-2 * η) * δ ^ (-η) * δ ^ (1 + α + 2 * γ)) := by ring
        _ = 157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) := by rw [hexp]
    linarith
  have hlhs_lb : δ ^ (1 + α + 5 * η) ≤ θ * δ ^ (1 + 5 * η) := by
    calc δ ^ (1 + α + 5 * η)
        = δ ^ α * δ ^ (1 + 5 * η) := by rw [← Real.rpow_add hδpos]; congr 1; ring
      _ ≤ θ * δ ^ (1 + 5 * η) := mul_le_mul_of_nonneg_right hθ_ge_da (by positivity)
  have hpow_cmp : δ ^ (1 + α + 2 * γ - 3 * η) ≤ δ ^ (1 + α + 5 * η) :=
    Real.rpow_le_rpow_of_exponent_ge hδpos hδ1 (by linarith)
  have hconst_lt : 157433856000 * cK * cL * C ^ 2 < 1 := by
    have h4 : 4 * (cK * cL) ≤ (cK + cL) ^ 2 := by
      have hsq_id : (cK + cL) ^ 2 - 4 * (cK * cL) = (cK - cL) ^ 2 := by ring
      linarith [sq_nonneg (cK - cL)]
    have hden_pos : 0 < (1000000 * (cK + cL)) ^ 2 := by positivity
    have hprod_pos : 0 < cK * cL := mul_pos hcK hcL
    dsimp only [C]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one hden_pos]
    have hsq : (1000000 * (cK + cL)) ^ 2 = 1000000000000 * (cK + cL) ^ 2 := by ring
    rw [hsq]
    linarith
  have hfinal_lt :
      157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η) < δ ^ (1 + α + 5 * η) := by
    calc 157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 2 * γ - 3 * η)
        ≤ 157433856000 * cK * cL * C ^ 2 * δ ^ (1 + α + 5 * η) :=
          mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
      _ < 1 * δ ^ (1 + α + 5 * η) :=
          mul_lt_mul_of_pos_right hconst_lt (Real.rpow_pos_of_pos hδpos _)
      _ = δ ^ (1 + α + 5 * η) := one_mul _
  linarith [hlhs_lb.trans (hlb2.trans hrhs_ub)]

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  open OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1 in
  classical
  intro α hα0 hα1 γ hγ
  let η : ℝ := min ((1 - α) / 2) (γ / 4)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hη_le_a : η ≤ (1 - α) / 2 := min_le_left _ _
  have hη_le_g : η ≤ γ / 4 := min_le_right _ _
  have h1aη : 0 < 1 - α - η := by linarith
  let bK : ℝ := (2 : ℝ) ^ (η / α)
  let bL : ℝ := (2 : ℝ) ^ η
  have hbK : 1 < bK := Real.one_lt_rpow (by norm_num) (div_pos hη hα0)
  have hbL : 1 < bL := Real.one_lt_rpow (by norm_num) hη
  let cK : ℝ := 1 + 1 / (bK - 1)
  let cL : ℝ := 2 + 1 / (bL - 1)
  have hcK : 0 < cK := by
    dsimp [cK]
    have : 0 < bK - 1 := by linarith
    positivity
  have hcL : 0 < cL := by
    dsimp [cL]
    have : 0 < bL - 1 := by linarith
    positivity
  let δ₀ : ℝ := min (1 / 4 : ℝ) (min ((1 / 2 : ℝ) ^ (1 / α)) ((1 / 96 : ℝ) ^ (1 / (1 - α - η))))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · exact Real.rpow_pos_of_pos (by norm_num) _
    · exact Real.rpow_pos_of_pos (by norm_num) _
  let C : ℝ := 1 / (1000000 * (cK + cL))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨η, hη, δ₀, hδ₀, C, hC, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne _hTbd hWolff hShade hBroad
  have hδ4 : δ ≤ 1 / 4 := hδle.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := by linarith
  have hδ_a : δ ≤ (1 / 2 : ℝ) ^ (1 / α) := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_rem : δ ≤ (1 / 96 : ℝ) ^ (1 / (1 - α - η)) :=
    (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδα_le : δ ^ α ≤ 1 / 2 := by
    calc δ ^ α
        ≤ ((1 / 2 : ℝ) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hδ_a hα0.le
      _ = (1 / 2 : ℝ) ^ ((1 / α) * α) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 2 : ℝ) ^ (1 : ℝ) := by congr 1; field_simp [hα0.ne']
      _ = 1 / 2 := Real.rpow_one _
  have hδrem_le : δ ^ (1 - α - η) ≤ 1 / 96 := by
    calc δ ^ (1 - α - η)
        ≤ ((1 / 96 : ℝ) ^ (1 / (1 - α - η))) ^ (1 - α - η) :=
          Real.rpow_le_rpow hδpos.le hδ_rem h1aη.le
      _ = (1 / 96 : ℝ) ^ ((1 / (1 - α - η)) * (1 - α - η)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 96 : ℝ) ^ (1 : ℝ) := by congr 1; field_simp [h1aη.ne']
      _ = 1 / 96 := Real.rpow_one _
  by_contra hlt_vol
  push Not at hlt_vol
  let V₀ : ℝ := C * δ ^ (1 / 2 + α / 2 + γ)
  have hV₀_pos : 0 < V₀ := by dsimp [V₀]; positivity
  have hvol_le : volume V ≤ ENNReal.ofReal V₀ := hlt_vol.le
  obtain ⟨p₀, K, θ, Hθ, hK_pos, hK_lt_all, hθ_ge_da, hθ_lt1, hHθ_sub, hHθ_spec, hHθ_card_lb⟩ :=
    extract_stem_and_dyadic hδpos hα0 hδα_le hV₀_pos T V hVmeas hTne hvol_le hBroad
  have hθ_pos : 0 < θ := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos α) hθ_ge_da
  have hδ_le_θ : δ ≤ θ * δ ^ η / 96 := by
    have h1 : δ = δ ^ (1 - α - η) * (δ ^ α * δ ^ η) := by
      rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
      have : (1 - α - η) + (α + η) = 1 := by ring
      rw [this, Real.rpow_one]
    have h2 : δ ^ α * δ ^ η ≤ θ * δ ^ η :=
      mul_le_mul_of_nonneg_right hθ_ge_da (Real.rpow_pos_of_pos hδpos η).le
    calc δ = δ ^ (1 - α - η) * (δ ^ α * δ ^ η) := h1
      _ ≤ (1 / 96 : ℝ) * (θ * δ ^ η) :=
          mul_le_mul hδrem_le h2 (by positivity) (by norm_num)
      _ = θ * δ ^ η / 96 := by ring
  obtain ⟨L, _hL_pos, hL_lt_all, hplate_bound⟩ :=
    plate_volume_bound hδpos hδ4 hη hθ_pos hθ_lt1 hδ_le_θ T V hTne hWolff hShade
      p₀ Hθ hHθ_sub hHθ_spec
  have hK_bd : (K : ℝ) ≤ cK * δ ^ (-η) :=
    dyadic_count_bernoulli hδpos hδ1 hα0 hη hK_lt_all
  have hL_bd : (L : ℝ) + 1 ≤ cL * δ ^ (-η) := by
    have h1 := dyadic_count_bernoulli hδpos hδ1 one_pos hη hL_lt_all
    rw [div_one] at h1
    have h1_le : (1 : ℝ) ≤ δ ^ (-η) := by
      rw [Real.rpow_neg hδpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδpos η)]
      exact Real.rpow_le_one hδpos.le hδ1 hη.le
    dsimp [cL, bL] at h1 ⊢
    linarith
  have hchain :
      ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ))) ≤
        ENNReal.ofReal (3203 * δ ^ (-η) * V₀) := by
    calc ENNReal.ofReal ((Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)))
        ≤ ENNReal.ofReal (3203 * δ ^ (-η)) * volume V := hplate_bound
      _ ≤ ENNReal.ofReal (3203 * δ ^ (-η)) * ENNReal.ofReal V₀ := by gcongr
      _ = ENNReal.ofReal (3203 * δ ^ (-η) * V₀) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hreal_final :
      (Hθ.card : ℝ) * δ ^ (3 * η) / (153600 * ((L : ℝ) + 1) * (T.card : ℝ)) ≤
        3203 * δ ^ (-η) * V₀ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  exact final_algebra_contradiction hδpos hδ1 hη_le_g hcK hcL hθ_ge_da
    (Nat.cast_pos.mpr hK_pos) (by positivity) (Nat.cast_pos.mpr hTne.card_pos)
    hK_bd hL_bd hHθ_card_lb hreal_final
