import OMAReductions.R_mo_379489_R1_H3_R1
import Mathlib

/-!
# Proof of mo-379489.R1.H3.R1.H1 (Dyadic Hausdorff-cover pigeonholing and δ-separated tube extraction in ℝ³)

Given a compact `E ⊆ S²` with positive surface measure, `c : S² → ℝ³`, `2 < s < 3` with
`μH[s] K = 0`, and target parameters `η, δ₀, τ > 0`, we extract a single dyadic scale
`δ = 2^{-(k+1)} ≤ δ₀`, a maximal `δ`-separated finite subset `Ω ⊆ E`, and a closed-ball union
`V ⊆ ℝ³` such that:
1. `δ^η ≤ δ² * Ω.card`,
2. every `δ`-tube around `c ω + [0, 1] • ω` (`ω ∈ Ω`) meets `V` in volume `≥ δ^η * δ²`,
3. `volume V ≤ τ * δ^(3 - s)`.
-/

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 OMA.R_mo_379489_R1 OMA.R_mo_379489_R1_H3_R1 MeasureTheory Set Metric
open scoped ENNReal NNReal Real Pointwise RealInnerProductSpace

namespace OMA.P_mo_379489_R1_H3_R1_H1

private lemma ennreal_tsum_lt_tsum {f g : ℕ → ℝ≥0∞} (h0 : f 0 < g 0) (hle : ∀ k, f k ≤ g k)
    (hfin : ∑' k, g k < ∞) : ∑' k, f k < ∑' k, g k := by
  rw [← ENNReal.sum_add_tsum_compl ({0} : Finset ℕ) f,
    ← ENNReal.sum_add_tsum_compl ({0} : Finset ℕ) g]
  simp only [Finset.sum_singleton]
  have htail : (∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, f i) ≤
      ∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, g i :=
    ENNReal.tsum_le_tsum fun i => hle i
  have htail_lt : (∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, g i) < ∞ := by
    have hle_g : (∑' i : ↥(({0} : Finset ℕ) : Set ℕ)ᶜ, g i) ≤ ∑' k, g k := by
      rw [← ENNReal.sum_add_tsum_compl ({0} : Finset ℕ) g]
      exact le_add_self
    exact lt_of_le_of_lt hle_g hfin
  exact ENNReal.add_lt_add_of_lt_of_le (lt_of_le_of_lt htail htail_lt).ne h0 htail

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
      real_inner_comm (e0) (ω : Space 3), hω_norm, norm_e0]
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

private lemma volume_closedBall_space3_le (x : Space 3) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) ≤ ENNReal.ofReal (8 * r ^ 3) := by
  have hsub : closedBall x r ⊆
      {y : Space 3 | y 0 ∈ Icc (x 0 - r) (x 0 + r) ∧
        y 1 ∈ Icc (x 1 - r) (x 1 + r) ∧ y 2 ∈ Icc (x 2 - r) (x 2 + r)} := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hcoord : ∀ i : Fin 3, y i ∈ Icc (x i - r) (x i + r) := fun i => by
      have h1 : ‖(y - x) i‖ ≤ ‖y - x‖ := PiLp.norm_apply_le _ i
      have h2 : |y i - x i| ≤ r := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans hy
      have h3 := abs_le.mp h2
      exact ⟨by linarith, by linarith⟩
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  calc volume (closedBall x r)
      ≤ volume {y : Space 3 | y 0 ∈ Icc (x 0 - r) (x 0 + r) ∧
          y 1 ∈ Icc (x 1 - r) (x 1 + r) ∧ y 2 ∈ Icc (x 2 - r) (x 2 + r)} := measure_mono hsub
    _ = volume (Icc (x 0 - r) (x 0 + r)) * volume (Icc (x 1 - r) (x 1 + r)) *
          volume (Icc (x 2 - r) (x 2 + r)) := volume_pi_box _ _ _
    _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
        simp only [Real.volume_Icc]
        have h0 : x 0 + r - (x 0 - r) = 2 * r := by ring
        have h1 : x 1 + r - (x 1 - r) = 2 * r := by ring
        have h2 : x 2 + r - (x 2 - r) = 2 * r := by ring
        rw [h0, h1, h2]
    _ = ENNReal.ofReal (8 * r ^ 3) := by
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma toSphere_cap_le (ω : Direction 3) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (volume : Measure (Space 3)).toSphere
      {u : Direction 3 | dist (u : Space 3) (ω : Space 3) ≤ δ} ≤
      ENNReal.ofReal (12 * δ ^ 2) := by
  let cap : Set (Direction 3) := {u : Direction 3 | dist (u : Space 3) (ω : Space 3) ≤ δ}
  have hcap_closed : IsClosed cap :=
    isClosed_closedBall.preimage continuous_subtype_val
  rw [Measure.toSphere_apply' (volume : Measure (Space 3)) hcap_closed.measurableSet]
  have hdim : Module.finrank ℝ (Space 3) = 3 := by simp [Space]
  rw [hdim]
  let U := reflectToE0 ω
  let box : Set (Space 3) :=
    {z : Space 3 | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (-δ) δ ∧ z 2 ∈ Icc (-δ) δ}
  have hsub : Ioo (0 : ℝ) 1 • ((↑) '' cap : Set (Space 3)) ⊆ U ⁻¹' box := by
    rintro y ⟨r, ⟨hr0, hr1⟩, v, ⟨u, hu, rfl⟩, rfl⟩
    change U (r • (u : Space 3)) ∈ box
    rw [map_smul]
    let w : Space 3 := U (u : Space 3)
    have hw_norm : ‖w‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; simp
    have hw_dist : ‖w - e0‖ ≤ δ := by
      have hd : dist w e0 = dist (u : Space 3) (ω : Space 3) := by
        dsimp [w]
        rw [← reflectToE0_apply ω, LinearIsometryEquiv.dist_map]
      rw [← dist_eq_norm, hd]
      exact hu
    have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq w
      rw [hw_norm, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hwe_sq : (w 0 - 1) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 ≤ δ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (w - e0)
      rw [Fin.sum_univ_three] at h
      have hle : ‖w - e0‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_dist 2
      have hc0 : (w - e0) 0 = w 0 - 1 := by simp [e0]
      have hc1 : (w - e0) 1 = w 1 := by simp [e0]
      have hc2 : (w - e0) 2 = w 2 := by simp [e0]
      rw [hc0, hc1, hc2] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith
    have hw0_ge : 0 ≤ w 0 := by nlinarith
    have hw0_le : w 0 ≤ 1 := by nlinarith
    have hw1_abs : |w 1| ≤ δ := by
      have h1 : (w 1) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg (w 0 - 1), sq_nonneg (w 2)]
      nlinarith [sq_abs (w 1), abs_nonneg (w 1)]
    have hw2_abs : |w 2| ≤ δ := by
      have h2 : (w 2) ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg (w 0 - 1), sq_nonneg (w 1)]
      nlinarith [sq_abs (w 2), abs_nonneg (w 2)]
    have hw1_le := abs_le.mp hw1_abs
    have hw2_le := abs_le.mp hw2_abs
    simp only [box, mem_ofPred_eq, mem_Icc, PiLp.smul_apply, smul_eq_mul]
    change (0 ≤ r * w 0 ∧ r * w 0 ≤ 1) ∧ (-δ ≤ r * w 1 ∧ r * w 1 ≤ δ) ∧ (-δ ≤ r * w 2 ∧ r * w 2 ≤ δ)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hvol_box : volume box = ENNReal.ofReal (4 * δ ^ 2) := by
    rw [volume_pi_box]
    simp only [Real.volume_Icc]
    have h1 : (1 : ℝ) - 0 = 1 := by ring
    have h2 : δ - -δ = 2 * δ := by ring
    rw [h1, h2, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hvol_cone : volume (Ioo (0 : ℝ) 1 • ((↑) '' cap : Set (Space 3))) ≤ ENNReal.ofReal (4 * δ ^ 2) := by
    calc volume (Ioo (0 : ℝ) 1 • ((↑) '' cap : Set (Space 3)))
        ≤ volume (U ⁻¹' box) := measure_mono hsub
      _ = volume box := volume_preimage_linearIsometryEquiv U box
      _ = ENNReal.ofReal (4 * δ ^ 2) := hvol_box
  calc (3 : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 • ((↑) '' cap : Set (Space 3)))
      ≤ ENNReal.ofReal 3 * ENNReal.ofReal (4 * δ ^ 2) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]
        exact mul_le_mul' le_rfl hvol_cone
    _ = ENNReal.ofReal (12 * δ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

private lemma toSphere_ne_top (E : Set (Direction 3)) :
    (volume : Measure (Space 3)).toSphere E ≠ ∞ := by
  have hle : (volume : Measure (Space 3)).toSphere E ≤
      (volume : Measure (Space 3)).toSphere Set.univ := measure_mono (subset_univ _)
  have huniv : (volume : Measure (Space 3)).toSphere Set.univ < ∞ := by
    rw [Measure.toSphere_apply' (volume : Measure (Space 3)) MeasurableSet.univ]
    have hsub : Ioo (0 : ℝ) 1 • ((↑) '' (Set.univ : Set (Direction 3)) : Set (Space 3)) ⊆
        closedBall (0 : Space 3) 1 := by
      rintro y ⟨r, ⟨hr0, hr1⟩, v, ⟨u, _, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      have hu : ‖(u : Space 3)‖ = 1 := by simp
      rw [hu, mul_one]
      exact hr1.le
    have hvol_lt : volume (Ioo (0 : ℝ) 1 • ((↑) '' (Set.univ : Set (Direction 3)) : Set (Space 3))) < ∞ :=
      (measure_mono hsub).trans_lt ((volume_closedBall_space3_le 0 (by norm_num)).trans_lt ENNReal.ofReal_lt_top)
    exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top hvol_lt
  exact (hle.trans_lt huniv).ne

private lemma exists_maximal_separated (S : Set (Direction 3)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ω : Finset (Direction 3),
      (Ω : Set (Direction 3)) ⊆ S ∧
      (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) ∧
      S ⊆ ⋃ ω ∈ Ω, {u : Direction 3 | dist (u : Space 3) (ω : Space 3) ≤ δ} := by
  classical
  -- Uniform cardinality bound for any `δ`-separated `Finset (Direction 3)`
  let v0 : ℝ≥0∞ := volume (ball (0 : Space 3) (δ / 2))
  have hv0_pos : 0 < v0 := measure_ball_pos volume 0 (by positivity)
  have hv0_ne_top : v0 ≠ ∞ :=
    ((measure_mono ball_subset_closedBall).trans
      (volume_closedBall_space3_le 0 (by positivity))).trans_lt ENNReal.ofReal_lt_top |>.ne
  let vMax : ℝ≥0∞ := ENNReal.ofReal (8 * (1 + δ) ^ 3)
  let N : ℕ := Nat.ceil (vMax.toReal / v0.toReal)
  have hcard_le : ∀ Ω : Finset (Direction 3),
      (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) →
      Ω.card ≤ N := by
    intro Ω hsep
    have hdisj : Set.PairwiseDisjoint (Ω : Set (Direction 3))
        (fun ω => ball (ω : Space 3) (δ / 2)) := by
      intro ω₁ h₁ ω₂ h₂ hne
      change Disjoint (ball (ω₁ : Space 3) (δ / 2)) (ball (ω₂ : Space 3) (δ / 2))
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      rw [mem_ball] at hx₁ hx₂
      have hd := hsep ω₁ h₁ ω₂ h₂ hne
      have htri : dist (ω₁ : Space 3) (ω₂ : Space 3) ≤
          dist (ω₁ : Space 3) x + dist x (ω₂ : Space 3) := dist_triangle _ _ _
      rw [dist_comm (ω₁ : Space 3) x] at htri
      linarith
    have hsub : (⋃ ω ∈ Ω, ball (ω : Space 3) (δ / 2)) ⊆ closedBall (0 : Space 3) (1 + δ) := by
      refine iUnion₂_subset fun ω _ x hx => ?_
      rw [mem_ball] at hx
      rw [mem_closedBall_zero_iff]
      have hω : ‖(ω : Space 3)‖ = 1 := by simp
      have htri : ‖x‖ ≤ ‖x - (ω : Space 3)‖ + ‖(ω : Space 3)‖ := by
        simpa using norm_add_le (x - (ω : Space 3)) (ω : Space 3)
      rw [← dist_eq_norm, hω] at htri
      linarith
    have hvol_eq : ∀ ω ∈ Ω, volume (ball (ω : Space 3) (δ / 2)) = v0 := fun ω _ => by
      dsimp [v0]
      exact Measure.addHaar_ball_center volume (ω : Space 3) (δ / 2)
    have hbound : (Ω.card : ℝ≥0∞) * v0 ≤ vMax := by
      calc (Ω.card : ℝ≥0∞) * v0
          = ∑ _ω ∈ Ω, v0 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ ω ∈ Ω, volume (ball (ω : Space 3) (δ / 2)) :=
            Finset.sum_congr rfl fun ω hω => (hvol_eq ω hω).symm
        _ = volume (⋃ ω ∈ Ω, ball (ω : Space 3) (δ / 2)) :=
            (measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
        _ ≤ volume (closedBall (0 : Space 3) (1 + δ)) := measure_mono hsub
        _ ≤ vMax := volume_closedBall_space3_le 0 (by positivity)
    have hreal : (Ω.card : ℝ) * v0.toReal ≤ vMax.toReal := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    have hv0R_pos : 0 < v0.toReal := ENNReal.toReal_pos hv0_pos.ne' hv0_ne_top
    have hdiv : (Ω.card : ℝ) ≤ vMax.toReal / v0.toReal :=
      (le_div_iff₀ hv0R_pos).mpr hreal
    exact_mod_cast (hdiv.trans (Nat.le_ceil _))
  let P : ℕ → Prop := fun n =>
    ∃ Ω : Finset (Direction 3), Ω.card = n ∧ (Ω : Set (Direction 3)) ⊆ S ∧
      (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3))
  let m : ℕ := Nat.findGreatest P N
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨Ω, hΩcard, hΩsub, hΩsep⟩ := hPm
  refine ⟨Ω, hΩsub, hΩsep, ?_⟩
  intro u huS
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and, not_le] at hnot
  have hu_not_mem : u ∉ Ω := by
    intro huΩ
    have hlt := hnot u huΩ
    simp at hlt
    linarith
  let Ω' : Finset (Direction 3) := insert u Ω
  have hΩ'card : Ω'.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_mem, hΩcard]
  have hΩ'sub : (Ω' : Set (Direction 3)) ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwΩ
    · exact huS
    · exact hΩsub hwΩ
  have hΩ'sep : ∀ ω₁ ∈ Ω', ∀ ω₂ ∈ Ω', ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3) := by
    intro ω₁ h₁ ω₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁Ω <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂Ω
    · exact (hne rfl).elim
    · exact (hnot ω₂ h₂Ω).le
    · rw [dist_comm]; exact (hnot ω₁ h₁Ω).le
    · exact hΩsep ω₁ h₁Ω ω₂ h₂Ω hne
  have hm1_le_N : m + 1 ≤ N := hΩ'card ▸ hcard_le Ω' hΩ'sep
  have hPm1 : P (m + 1) := ⟨Ω', hΩ'card, hΩ'sub, hΩ'sep⟩
  have hle_m : m + 1 ≤ m := Nat.le_findGreatest hm1_le_N hPm1
  omega

private lemma volume_tube_inter_ge (ω : Direction 3) (a : Space 3) {δ : ℝ} (hδ : 0 < δ)
    {S : Set ℝ} {V : Set (Space 3)} (hS : S ⊆ Icc (0 : ℝ) 1)
    (hball : ∀ t ∈ S, closedBall (a + t • (ω : Space 3)) δ ⊆ V) :
    volume S * ENNReal.ofReal (δ ^ 2) ≤
      volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (a + t • (ω : Space 3)) ≤ δ} ∩ V) := by
  let U := reflectToE0 ω
  let B : Set (Space 3) :=
    {z : Space 3 | z 0 ∈ S ∧ z 1 ∈ Icc (-(δ / 2)) (δ / 2) ∧ z 2 ∈ Icc (-(δ / 2)) (δ / 2)}
  let W : Set (Space 3) := (fun x : Space 3 => x + (-a)) ⁻¹' (U ⁻¹' B)
  have hW_vol : volume W = volume S * ENNReal.ofReal (δ ^ 2) := by
    calc volume W
        = volume (U ⁻¹' B) := measure_preimage_add_right volume (-a) (U ⁻¹' B)
      _ = volume B := volume_preimage_linearIsometryEquiv U B
      _ = volume S * volume (Icc (-(δ / 2)) (δ / 2)) * volume (Icc (-(δ / 2)) (δ / 2)) :=
          volume_pi_box _ _ _
      _ = volume S * ENNReal.ofReal (δ ^ 2) := by
          simp only [Real.volume_Icc]
          have hsub : δ / 2 - -(δ / 2) = δ := by ring
          rw [hsub, mul_assoc, ← ENNReal.ofReal_mul hδ.le, sq]
  have hW_sub : W ⊆ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (a + t • (ω : Space 3)) ≤ δ} ∩ V := by
    intro x hx
    let z : Space 3 := U (x - a)
    have hz : z ∈ B := by simpa [W, z, sub_eq_add_neg] using hx
    rcases hz with ⟨htS, hz1, hz2⟩
    let t : ℝ := z 0
    have hdist : dist x (a + t • (ω : Space 3)) ≤ δ := by
      have h1 : dist x (a + t • (ω : Space 3)) = ‖z - t • e0‖ := by
        rw [dist_eq_norm, show x - (a + t • (ω : Space 3)) = (x - a) - t • (ω : Space 3) by abel,
          ← LinearIsometryEquiv.norm_map U, map_sub, map_smul, reflectToE0_apply]
      rw [h1]
      have hsq : ‖z - t • e0‖ ^ 2 ≤ δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hc0 : (z - t • e0) 0 = 0 := by simp [t, e0]
        have hc1 : (z - t • e0) 1 = z 1 := by simp [e0]
        have hc2 : (z - t • e0) 2 = z 2 := by simp [e0]
        rw [hc0, hc1, hc2]
        simp only [Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        have hsq1 : (z 1) ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [hz1.1, hz1.2]
        have hsq2 : (z 2) ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [hz2.1, hz2.2]
        nlinarith
      nlinarith [norm_nonneg (z - t • e0)]
    exact ⟨⟨t, hS htS, hdist⟩, hball t htS (mem_closedBall.mpr hdist)⟩
  rw [← hW_vol]
  exact measure_mono hW_sub

end OMA.P_mo_379489_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1.H1 := by
  open OMA.P_mo_379489_R1_H3_R1_H1 in
  intro E c _hEc hEpos _hcont s _hs2 _hs3 hμ0 η δ₀ τ hη hδ₀ hτ
  let K : Set (Space 3) :=
    {x : Space 3 | ∃ ω ∈ E, ∃ t ∈ Icc (0 : ℝ) 1, c ω + t • (ω : Space 3) = x}
  let μ0 : ℝ := ((volume : Measure (Space 3)).toSphere E).toReal
  have hμ0_pos : 0 < μ0 := ENNReal.toReal_pos hEpos.ne' (toSphere_ne_top E)
  let η' : ℝ := η / 2
  have hη' : 0 < η' := by dsimp [η']; linarith
  let q : ℝ := (2 : ℝ)⁻¹ ^ η'
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) η'
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη'
  let c0 : ℝ := (1 - q) / q
  have hc0_pos : 0 < c0 := div_pos (by linarith) hq_pos
  have hgeom_sum : ∑' k : ℕ, ENNReal.ofReal (c0 * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ η') = 1 := by
    have hpow : ∀ k : ℕ, c0 * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ η' = (1 - q) * q ^ k := by
      intro k
      have h1 : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ η' = q ^ (k + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [h1, pow_succ']
      dsimp [c0]
      field_simp [hq_pos.ne']
    simp_rw [hpow]
    have h1 : ∀ k : ℕ, ENNReal.ofReal ((1 - q) * q ^ k) =
        ENNReal.ofReal (1 - q) * (ENNReal.ofReal q) ^ k := by
      intro k
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_pow hq_pos.le]
    simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
      rw [ENNReal.ofReal_sub 1 hq_pos.le, ENNReal.ofReal_one]
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
  let C_vol : ℝ := 64 * (2 : ℝ) ^ (s : ℝ)
  have hC_vol_pos : 0 < C_vol := by positivity
  let ε : ℝ := τ / C_vol
  have hε_pos : 0 < ε := by positivity
  let δ_target : ℝ :=
    min δ₀ (min (1 / 2 : ℝ) (min (c0 ^ (1 / η')) ((c0 * μ0 / 12) ^ (1 / η'))))
  have hδ_target_pos : 0 < δ_target := by
    dsimp [δ_target]
    refine lt_min hδ₀ (lt_min (by norm_num) (lt_min ?_ ?_))
    · exact Real.rpow_pos_of_pos hc0_pos _
    · exact Real.rpow_pos_of_pos (by positivity) _
  let δ_cov : ℝ := δ_target / 2
  have hδ_cov_pos : 0 < δ_cov := by positivity
  -- Extract countable cover `B` with `ediam (B i) ≤ δ_cov` and `s`-sum `< ε`
  have hinf_lt :
      ⨅ (t : ℕ → Set (Space 3)) (_ : K ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal δ_cov),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) < ENNReal.ofReal ε := by
    have hle : (⨅ (t : ℕ → Set (Space 3)) (_ : K ⊆ ⋃ n, t n)
        (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal δ_cov),
        ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ)) ≤ μH[(s : ℝ)] K := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le (ENNReal.ofReal δ_cov) (ENNReal.ofReal_pos.mpr hδ_cov_pos) le_rfl
    rw [hμ0] at hle
    exact hle.trans_lt (ENNReal.ofReal_pos.mpr hε_pos)
  simp only [iInf_lt_iff] at hinf_lt
  rcases hinf_lt with ⟨B, hBcov, hBdiam, hBsum⟩
  -- Dyadic scales and buckets
  let δ : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ (k + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
  have hδ_le_half : ∀ k, δ k ≤ 1 / 2 := fun k => by
    dsimp [δ]
    calc (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  let idx : ℕ → Set ℕ := fun k =>
    {i : ℕ | ENNReal.ofReal (δ k / 2) < ediam (B i) ∧ ediam (B i) ≤ ENNReal.ofReal (δ k)}
  classical
  let xB : ℕ → Space 3 := fun i => if h : (B i).Nonempty then h.some else 0
  have hxB_mem : ∀ i, (B i).Nonempty → xB i ∈ B i := fun i h => by
    dsimp only [xB]; rw [dif_pos h]; exact h.some_mem
  let U : ℕ → Set (Space 3) := fun k => ⋃ i ∈ idx k, closedBall (xB i) (δ k)
  let V : ℕ → Set (Space 3) := fun k => ⋃ i ∈ idx k, closedBall (xB i) (2 * δ k)
  have hV_meas : ∀ k, MeasurableSet (V k) := fun k =>
    MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_closedBall
  -- Volume upper bound on `V k`
  have hV_vol : ∀ k, volume (V k) ≤ ENNReal.ofReal (τ * (δ k) ^ (3 - (s : ℝ))) := by
    intro k
    have h1 : volume (V k) ≤ ∑' i : ℕ, (idx k).indicator (fun _ => ENNReal.ofReal (64 * (δ k) ^ 3)) i := by
      calc volume (V k)
          = volume (⋃ i : ℕ, ⋃ (_ : i ∈ idx k), closedBall (xB i) (2 * δ k)) := rfl
        _ ≤ ∑' i : ℕ, volume (⋃ (_ : i ∈ idx k), closedBall (xB i) (2 * δ k)) := measure_iUnion_le _
        _ ≤ ∑' i : ℕ, (idx k).indicator (fun _ => ENNReal.ofReal (64 * (δ k) ^ 3)) i := by
            refine ENNReal.tsum_le_tsum fun i => ?_
            by_cases hi : i ∈ idx k
            · simp only [hi, iUnion_true, indicator_of_mem]
              calc volume (closedBall (xB i) (2 * δ k))
                  ≤ ENNReal.ofReal (8 * (2 * δ k) ^ 3) := volume_closedBall_space3_le _ (by positivity)
                _ = ENNReal.ofReal (64 * (δ k) ^ 3) := by congr 1; ring
            · simp [hi]
    have h2 : ∑' i : ℕ, (idx k).indicator (fun _ => ENNReal.ofReal (64 * (δ k) ^ 3)) i ≤
        ENNReal.ofReal (C_vol * (δ k) ^ (3 - (s : ℝ))) *
          ∑' i : ℕ, ⨆ _ : (B i).Nonempty, ediam (B i) ^ (s : ℝ) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      by_cases hi : i ∈ idx k
      · simp only [hi, indicator_of_mem]
        have hne : (B i).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have h0 : ediam (B i) = 0 := by rw [hempty, ediam_empty]
          have hpos : 0 < ediam (B i) := lt_of_le_of_lt bot_le hi.1
          exact hpos.ne' h0
        have hpow_le : ENNReal.ofReal ((δ k / 2) ^ (s : ℝ)) ≤ ediam (B i) ^ (s : ℝ) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < δ k / 2)]
          exact ENNReal.rpow_le_rpow hi.1.le s.coe_nonneg
        have hsup : ediam (B i) ^ (s : ℝ) ≤ ⨆ _ : (B i).Nonempty, ediam (B i) ^ (s : ℝ) :=
          le_iSup_of_le hne le_rfl
        have hmul_eq : ENNReal.ofReal (64 * (δ k) ^ 3) =
            ENNReal.ofReal (C_vol * (δ k) ^ (3 - (s : ℝ))) * ENNReal.ofReal ((δ k / 2) ^ (s : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [C_vol]
          rw [Real.div_rpow (hδ_pos k).le (by norm_num : (0 : ℝ) ≤ 2)]
          have hadd : (δ k) ^ (3 - (s : ℝ)) * (δ k) ^ (s : ℝ) = (δ k) ^ (3 : ℝ) := by
            rw [← Real.rpow_add (hδ_pos k)]; ring_nf
          have h3 : (δ k) ^ (3 : ℝ) = (δ k) ^ 3 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [h3] at hadd
          have h2s : (2 : ℝ) ^ (s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
          calc 64 * (δ k) ^ 3
              = 64 * ((δ k) ^ (3 - (s : ℝ)) * (δ k) ^ (s : ℝ)) := by rw [hadd]
            _ = 64 * (2 : ℝ) ^ (s : ℝ) * (δ k) ^ (3 - (s : ℝ)) *
                  ((δ k) ^ (s : ℝ) / (2 : ℝ) ^ (s : ℝ)) := by field_simp [h2s]
        rw [hmul_eq]
        exact mul_le_mul' le_rfl (hpow_le.trans hsup)
      · simp [hi]
    have hτeq : C_vol * (δ k) ^ (3 - (s : ℝ)) * ε = τ * (δ k) ^ (3 - (s : ℝ)) := by
      dsimp [ε]
      field_simp [hC_vol_pos.ne']
    calc volume (V k)
        ≤ ENNReal.ofReal (C_vol * (δ k) ^ (3 - (s : ℝ))) *
            ∑' i : ℕ, ⨆ _ : (B i).Nonempty, ediam (B i) ^ (s : ℝ) := h1.trans h2
      _ ≤ ENNReal.ofReal (C_vol * (δ k) ^ (3 - (s : ℝ))) * ENNReal.ofReal ε :=
          mul_le_mul' le_rfl hBsum.le
      _ = ENNReal.ofReal (C_vol * (δ k) ^ (3 - (s : ℝ)) * ε) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (τ * (δ k) ^ (3 - (s : ℝ))) := by rw [hτeq]
  -- Every positive-diameter `B i` falls in some `idx k`
  have hB_bucket : ∀ i, ediam (B i) ≠ 0 → ∃ k : ℕ, i ∈ idx k := by
    intro i hne
    have hlt_top : ediam (B i) < ∞ := (hBdiam i).trans_lt ENNReal.ofReal_lt_top
    let d : ℝ := (ediam (B i)).toReal
    have hd_pos : 0 < d := ENNReal.toReal_pos hne hlt_top.ne
    have hd_eq : ENNReal.ofReal d = ediam (B i) := ENNReal.ofReal_toReal hlt_top.ne
    have hd_le_cov : d ≤ δ_cov := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBdiam i)
      rwa [ENNReal.toReal_ofReal hδ_cov_pos.le] at h
    have hd_le_half : d ≤ 1 / 2 := by
      have hcov_le : δ_cov ≤ 1 / 2 := by
        have ht : δ_target ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [δ_cov]; linarith
      exact hd_le_cov.trans hcov_le
    have hex : ∃ k : ℕ, δ k / 2 < d := by
      have htend : Filter.Tendsto (fun k : ℕ => δ k / 2) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (Filter.tendsto_add_atTop_nat 1)
        simpa [δ] using h1.div_const 2
      exact (htend.eventually (gt_mem_nhds hd_pos)).exists
    let k : ℕ := Nat.find hex
    have hk_gt : δ k / 2 < d := Nat.find_spec hex
    have hk_le : d ≤ δ k := by
      cases hk : k with
      | zero => simpa [δ] using hd_le_half
      | succ m =>
        have hnot : ¬ (δ m / 2 < d) := Nat.find_min hex (by omega)
        have hdm : δ m / 2 = δ (m + 1) := by dsimp [δ]; rw [pow_succ]; ring
        linarith
    refine ⟨k, ?_, ?_⟩
    · rw [← hd_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hk_gt
    · rw [← hd_eq]
      exact ENNReal.ofReal_le_ofReal hk_le
  have hB_sub_ball : ∀ k i, i ∈ idx k → B i ⊆ closedBall (xB i) (δ k) := by
    intro k i hi y hy
    have hne : (B i).Nonempty := ⟨y, hy⟩
    have hxmem : xB i ∈ B i := hxB_mem i hne
    have hed : edist y (xB i) ≤ ENNReal.ofReal (δ k) := (edist_le_ediam_of_mem hy hxmem).trans hi.2
    rw [mem_closedBall, dist_edist]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    rwa [ENNReal.toReal_ofReal (hδ_pos k).le] at h
  let Zset : Set (Space 3) := ⋃ i ∈ {i : ℕ | ediam (B i) = 0}, B i
  have hZ_count : Zset.Countable :=
    Set.Countable.biUnion (to_countable _) fun i hi => (Metric.ediam_eq_zero_iff.mp hi).countable
  -- Segment overlap and direction bucketing
  let Sseg : Direction 3 → ℕ → Set ℝ :=
    fun ω k => {t ∈ Icc (0 : ℝ) 1 | c ω + t • (ω : Space 3) ∈ U k}
  let Ak : ℕ → Set (Direction 3) :=
    fun k => {ω ∈ E | ENNReal.ofReal (c0 * (δ k) ^ η') ≤ volume (Sseg ω k)}
  have hE_cov : E ⊆ ⋃ k : ℕ, Ak k := by
    intro ω hωE
    have hseg_cov : Icc (0 : ℝ) 1 ⊆
        {t ∈ Icc (0 : ℝ) 1 | c ω + t • (ω : Space 3) ∈ Zset} ∪ ⋃ k : ℕ, Sseg ω k := by
      intro t ht
      have hmemK : c ω + t • (ω : Space 3) ∈ K := ⟨ω, hωE, t, ht, rfl⟩
      rcases mem_iUnion.mp (hBcov hmemK) with ⟨i, hi⟩
      by_cases h0 : ediam (B i) = 0
      · exact Or.inl ⟨ht, mem_biUnion h0 hi⟩
      · rcases hB_bucket i h0 with ⟨k, hk⟩
        exact Or.inr (mem_iUnion.mpr ⟨k, ht, mem_biUnion hk (hB_sub_ball k i hk hi)⟩)
    have hZ_null : volume {t ∈ Icc (0 : ℝ) 1 | c ω + t • (ω : Space 3) ∈ Zset} = 0 := by
      have hinj : Function.Injective (fun t : ℝ => c ω + t • (ω : Space 3)) := by
        intro t₁ t₂ heq
        have h1 : t₁ • (ω : Space 3) = t₂ • (ω : Space 3) := add_left_cancel heq
        have hne : (ω : Space 3) ≠ 0 := by
          intro h0
          have hnorm : ‖(ω : Space 3)‖ = 1 := by simp
          rw [h0, norm_zero] at hnorm
          norm_num at hnorm
        exact smul_left_injective ℝ hne h1
      exact ((hZ_count.preimage hinj).mono fun _ h => h.2).measure_zero volume
    have h1_le : (1 : ℝ≥0∞) ≤ ∑' k : ℕ, volume (Sseg ω k) := by
      calc (1 : ℝ≥0∞)
          = volume (Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume ({t ∈ Icc (0 : ℝ) 1 | c ω + t • (ω : Space 3) ∈ Zset} ∪ ⋃ k : ℕ, Sseg ω k) :=
            measure_mono hseg_cov
        _ ≤ volume {t ∈ Icc (0 : ℝ) 1 | c ω + t • (ω : Space 3) ∈ Zset} + volume (⋃ k : ℕ, Sseg ω k) :=
            measure_union_le _ _
        _ = volume (⋃ k : ℕ, Sseg ω k) := by rw [hZ_null, zero_add]
        _ ≤ ∑' k : ℕ, volume (Sseg ω k) := measure_iUnion_le _
    by_contra hnot
    simp only [mem_iUnion, Ak, mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hlt_all : ∀ k, volume (Sseg ω k) < ENNReal.ofReal (c0 * (δ k) ^ η') := fun k => hnot k hωE
    have hsum_lt : ∑' k : ℕ, volume (Sseg ω k) < ∑' k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η') :=
      ennreal_tsum_lt_tsum (hlt_all 0) (fun k => (hlt_all k).le)
        (by rw [hgeom_sum]; exact ENNReal.one_lt_top)
    rw [hgeom_sum] at hsum_lt
    exact not_lt_of_ge h1_le hsum_lt
  -- Pigeonhole a single scale `k`
  have hex_k : ∃ k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η') * (volume : Measure (Space 3)).toSphere E ≤
      (volume : Measure (Space 3)).toSphere (Ak k) := by
    by_contra hnot
    push Not at hnot
    have htot : ∑' k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η') *
        (volume : Measure (Space 3)).toSphere E = (volume : Measure (Space 3)).toSphere E := by
      rw [ENNReal.tsum_mul_right, hgeom_sum, one_mul]
    have hsum_lt : ∑' k : ℕ, (volume : Measure (Space 3)).toSphere (Ak k) <
        ∑' k : ℕ, ENNReal.ofReal (c0 * (δ k) ^ η') * (volume : Measure (Space 3)).toSphere E :=
      ennreal_tsum_lt_tsum (hnot 0) (fun k => (hnot k).le)
        (by rw [htot]; exact (toSphere_ne_top E).lt_top)
    rw [htot] at hsum_lt
    exact not_lt_of_ge ((measure_mono hE_cov).trans (measure_iUnion_le Ak)) hsum_lt
  obtain ⟨k, hk⟩ := hex_k
  -- Deduce `δ k ≤ δ_target` since `idx k` is nonempty
  have hAk_pos : 0 < (volume : Measure (Space 3)).toSphere (Ak k) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hEpos.ne') hk
  have hAk_ne : (Ak k).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hAk_pos
    exact lt_irrefl _ hAk_pos
  obtain ⟨ω₀, hω₀⟩ := hAk_ne
  have hSseg_pos : 0 < volume (Sseg ω₀ k) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hω₀.2
  have hSseg_ne : (Sseg ω₀ k).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hSseg_pos
    exact lt_irrefl _ hSseg_pos
  obtain ⟨t₀, _, ht₀U⟩ := hSseg_ne
  rcases mem_iUnion₂.mp ht₀U with ⟨i₀, hi₀, _⟩
  have hδk_le_target : δ k ≤ δ_target := by
    have hlt : ENNReal.ofReal (δ k / 2) < ENNReal.ofReal δ_cov :=
      lt_of_lt_of_le hi₀.1 (hBdiam i₀)
    have hreal : δ k / 2 < δ_cov := (ENNReal.ofReal_lt_ofReal_iff hδ_cov_pos).mp hlt
    dsimp [δ_cov] at hreal
    linarith
  have hδk_le_δ₀ : δ k ≤ δ₀ := hδk_le_target.trans (min_le_left _ _)
  have hδk_le_1 : δ k ≤ 1 := (hδ_le_half k).trans (by norm_num)
  have hδk_le_c0 : (δ k) ^ η' ≤ c0 := by
    have hle : δ k ≤ c0 ^ (1 / η') :=
      ((hδk_le_target.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc (δ k) ^ η'
        ≤ (c0 ^ (1 / η')) ^ η' := Real.rpow_le_rpow (hδ_pos k).le hle hη'.le
      _ = c0 ^ ((1 / η') * η') := (Real.rpow_mul hc0_pos.le _ _).symm
      _ = c0 ^ (1 : ℝ) := by congr 1; field_simp [hη'.ne']
      _ = c0 := Real.rpow_one _
  have hδk_le_card : (δ k) ^ η' ≤ c0 * μ0 / 12 := by
    have hle : δ k ≤ (c0 * μ0 / 12) ^ (1 / η') :=
      ((hδk_le_target.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    calc (δ k) ^ η'
        ≤ ((c0 * μ0 / 12) ^ (1 / η')) ^ η' := Real.rpow_le_rpow (hδ_pos k).le hle hη'.le
      _ = (c0 * μ0 / 12) ^ ((1 / η') * η') := (Real.rpow_mul (by positivity) _ _).symm
      _ = (c0 * μ0 / 12) ^ (1 : ℝ) := by congr 1; field_simp [hη'.ne']
      _ = c0 * μ0 / 12 := Real.rpow_one _
  have hsplit : (δ k) ^ η = (δ k) ^ η' * (δ k) ^ η' := by
    rw [← Real.rpow_add (hδ_pos k)]; congr 1; dsimp [η']; ring
  -- Extract maximal `δ k`-separated `Ω ⊆ Ak k`
  obtain ⟨Ω, hΩsub, hΩsep, hAk_cov⟩ := exists_maximal_separated (Ak k) (hδ_pos k)
  -- Lower bound on `Ω.card`
  have hcard_enn : ENNReal.ofReal (c0 * (δ k) ^ η' * μ0) ≤
      (Ω.card : ℝ≥0∞) * ENNReal.ofReal (12 * (δ k) ^ 2) := by
    have hE_eq : ENNReal.ofReal μ0 = (volume : Measure (Space 3)).toSphere E :=
      ENNReal.ofReal_toReal (toSphere_ne_top E)
    calc ENNReal.ofReal (c0 * (δ k) ^ η' * μ0)
        = ENNReal.ofReal (c0 * (δ k) ^ η') * (volume : Measure (Space 3)).toSphere E := by
          rw [ENNReal.ofReal_mul (by positivity), hE_eq]
      _ ≤ (volume : Measure (Space 3)).toSphere (Ak k) := hk
      _ ≤ (volume : Measure (Space 3)).toSphere
            (⋃ ω ∈ Ω, {u : Direction 3 | dist (u : Space 3) (ω : Space 3) ≤ δ k}) :=
          measure_mono hAk_cov
      _ ≤ ∑ ω ∈ Ω, (volume : Measure (Space 3)).toSphere
            {u : Direction 3 | dist (u : Space 3) (ω : Space 3) ≤ δ k} :=
          measure_biUnion_finset_le Ω _
      _ ≤ ∑ _ω ∈ Ω, ENNReal.ofReal (12 * (δ k) ^ 2) :=
          Finset.sum_le_sum fun ω _ => toSphere_cap_le ω (hδ_pos k) hδk_le_1
      _ = (Ω.card : ℝ≥0∞) * ENNReal.ofReal (12 * (δ k) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_real : (δ k) ^ η ≤ (δ k) ^ 2 * (Ω.card : ℝ) := by
    have hr : c0 * (δ k) ^ η' * μ0 ≤ (Ω.card : ℝ) * (12 * (δ k) ^ 2) := by
      have hne_top : (Ω.card : ℝ≥0∞) * ENNReal.ofReal (12 * (δ k) ^ 2) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
      have h := ENNReal.toReal_mono hne_top hcard_enn
      rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h
    have h1 : (δ k) ^ η ≤ (c0 * μ0 / 12) * (δ k) ^ η' := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hδk_le_card (Real.rpow_nonneg (hδ_pos k).le _)
    linarith
  -- Tube intersection lower bound for every `ω ∈ Ω`
  have htube_bound : ∀ ω ∈ Ω, ENNReal.ofReal ((δ k) ^ η * (δ k) ^ 2) ≤
      volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ k} ∩ V k) := by
    intro ω hω
    have hωAk : ω ∈ Ak k := hΩsub hω
    have hball : ∀ t ∈ Sseg ω k, closedBall (c ω + t • (ω : Space 3)) (δ k) ⊆ V k := by
      intro t ht x hx
      rcases mem_iUnion₂.mp ht.2 with ⟨i, hi, hcenter⟩
      refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      rw [mem_closedBall] at hcenter hx ⊢
      calc dist x (xB i)
          ≤ dist x (c ω + t • (ω : Space 3)) + dist (c ω + t • (ω : Space 3)) (xB i) :=
            dist_triangle _ _ _
        _ ≤ δ k + δ k := add_le_add hx hcenter
        _ = 2 * δ k := by ring
    have h1 : (δ k) ^ η ≤ c0 * (δ k) ^ η' := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hδk_le_c0 (Real.rpow_nonneg (hδ_pos k).le _)
    calc ENNReal.ofReal ((δ k) ^ η * (δ k) ^ 2)
        ≤ ENNReal.ofReal ((c0 * (δ k) ^ η') * (δ k) ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      _ = ENNReal.ofReal (c0 * (δ k) ^ η') * ENNReal.ofReal ((δ k) ^ 2) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ volume (Sseg ω k) * ENNReal.ofReal ((δ k) ^ 2) :=
          mul_le_mul' hωAk.2 le_rfl
      _ ≤ volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ k} ∩ V k) :=
          volume_tube_inter_ge ω (c ω) (hδ_pos k) (fun _ h => h.1) hball
  exact ⟨δ k, Ω, V k, hδ_pos k, hδk_le_δ₀, hV_meas k, hΩsep, hcard_real, htube_bound, hV_vol k⟩
