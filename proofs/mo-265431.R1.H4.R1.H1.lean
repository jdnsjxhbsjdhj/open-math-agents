import OMAReductions.R_mo_265431_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H4_R1_H1

open OMA.S_mo_265431 MeasureTheory
open scoped ENNReal Pointwise

private def affine (c : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  c + (s : ℂ) * z

private lemma affine_injective (c : ℂ) {s : ℝ} (hs : 0 < s) :
    Function.Injective (affine c s) := by
  intro z₁ z₂ h
  dsimp [affine] at h
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmul : (s : ℂ) * z₁ = (s : ℂ) * z₂ := add_left_cancel h
  exact mul_left_cancel₀ hs0 hmul

private lemma continuous_affine (c : ℂ) (s : ℝ) : Continuous (affine c s) := by
  unfold affine
  fun_prop

private lemma continuous_rotateAbout (c : ℂ) (α : ℝ) : Continuous (rotateAbout c α) := by
  unfold rotateAbout
  fun_prop

private lemma isCompact_region {R : Set ℂ} (hK : IsCompact R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n)
  | 0 => hK
  | n + 1 => by
    have ih := isCompact_region hK θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (ih.image (continuous_rotateAbout _ _))
    · exact isCompact_empty

private lemma volume_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) (S : Set ℂ) :
    volume (affine c s '' S) = ENNReal.ofReal (s ^ 2) * volume S := by
  have himg : affine c s '' S = (fun z => c + z) '' (s • S) := by
    ext w
    simp only [affine, Set.mem_image, Set.mem_smul_set, Complex.real_smul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(s : ℂ) * z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg (μ := volume) hs.le, Complex.finrank_real_complex]

private lemma restrict_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) (S : Set ℂ) :
    volume.restrict (affine c s '' S) =
      ENNReal.ofReal (s ^ 2) • Measure.map (affine c s) (volume.restrict S) := by
  ext t ht
  have hmeas : Measurable (affine c s) := (continuous_affine c s).measurable
  rw [Measure.restrict_apply ht, Measure.smul_apply, Measure.map_apply hmeas ht,
    Measure.restrict_apply (hmeas ht), smul_eq_mul]
  have hinter : t ∩ affine c s '' S = affine c s '' (affine c s ⁻¹' t ∩ S) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨hw, z, hz, rfl⟩
      exact ⟨z, ⟨hw, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨hz1, z, hz2, rfl⟩
  rw [hinter, volume_affine_image c hs]

private lemma centroid_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) {S : Set ℂ}
    (hK : IsCompact S) (hpos : 0 < volume S) :
    centroid (affine c s '' S) = c + (s : ℂ) * centroid S := by
  have hfin : volume S < ∞ := hK.measure_lt_top
  have hint : IntegrableOn (fun z : ℂ => z) S volume :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hmeas : Measurable (affine c s) := (continuous_affine c s).measurable
  have hvol_pos_r : 0 < (volume S).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hvol_eq : (volume (affine c s '' S)).toReal = s ^ 2 * (volume S).toReal := by
    rw [volume_affine_image c hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs2_nonneg]
  have hint_eq : ∫ z in affine c s '' S, z ∂volume =
      (s ^ 2) • ((volume S).toReal • c + (s : ℂ) * ∫ z in S, z ∂volume) := by
    rw [restrict_affine_image c hs, integral_smul_measure,
      ENNReal.toReal_ofReal hs2_nonneg,
      integral_map (f := fun z : ℂ => z) hmeas.aemeasurable continuous_id.aestronglyMeasurable]
    have hadd : ∫ z in S, affine c s z ∂volume =
        (volume S).toReal • c + (s : ℂ) * ∫ z in S, z ∂volume := by
      dsimp only [affine]
      rw [integral_add (continuousOn_const.integrableOn_compact hK) (hint.const_mul (s : ℂ)),
        setIntegral_const, integral_const_mul, Measure.real_def]
    simpa only [id_eq] using congrArg ((s ^ 2) • ·) hadd
  unfold centroid
  rw [hvol_eq, hint_eq]
  simp only [Complex.real_smul]
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hv0 : ((volume S).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol_pos_r.ne'
  push_cast
  field_simp [hs0, hv0]

private lemma rotateAbout_affine (c a : ℂ) (s α : ℝ) (z : ℂ) :
    rotateAbout (affine c s a) α (affine c s z) = affine c s (rotateAbout a α z) := by
  unfold rotateAbout affine
  ring

private lemma region_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) {R : Set ℂ} (hK : IsCompact R)
    (θ : ℕ → ℝ) :
    ∀ n : ℕ, region (affine c s '' R) θ n = affine c s '' region R θ n
  | 0 => rfl
  | n + 1 => by
    have ih := region_affine_image c hs hK θ n
    have hKS : IsCompact (region R θ n) := isCompact_region hK θ n
    set S := region R θ n
    dsimp only [region]
    rw [ih]
    have hs2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (s ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)
    have hs2_lt_top : ENNReal.ofReal (s ^ 2) < ∞ := ENNReal.ofReal_lt_top
    have hvol_iff :
        (0 < volume (affine c s '' S) ∧ volume (affine c s '' S) < ∞) ↔
          (0 < volume S ∧ volume S < ∞) := by
      rw [volume_affine_image c hs]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra h0
          have hS0 : volume S = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          rw [hS0, mul_zero] at h1
          exact lt_irrefl 0 h1
        · by_contra htop
          have hStop : volume S = ∞ := top_unique (not_lt.mp htop)
          rw [hStop, ENNReal.mul_top hs2_pos.ne'] at h2
          exact lt_irrefl ∞ h2
      · rintro ⟨h1, h2⟩
        exact ⟨ENNReal.mul_pos hs2_pos.ne' h1.ne', ENNReal.mul_lt_top hs2_lt_top h2⟩
    by_cases hvol : 0 < volume S ∧ volume S < ∞
    · have hvol' : 0 < volume (affine c s '' S) ∧ volume (affine c s '' S) < ∞ :=
        hvol_iff.mpr hvol
      rw [if_pos hvol', if_pos hvol]
      rw [centroid_affine_image c hs hKS hvol.1]
      rw [Set.image_inter (affine_injective c hs)]
      congr 1
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun z _ => rotateAbout_affine c (centroid S) s (θ n) z
    · have hvol' : ¬ (0 < volume (affine c s '' S) ∧ volume (affine c s '' S) < ∞) :=
        fun h => hvol (hvol_iff.mp h)
      rw [if_neg hvol', if_neg hvol, Set.image_empty]

private lemma volume_pos_of_nonempty_interior {R : Set ℂ} (hI : (interior R).Nonempty) :
    0 < volume R := by
  rcases hI with ⟨x, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub : Metric.ball x r ⊆ R := hball.trans interior_subset
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball x r) := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
  exact lt_of_lt_of_le hpos (measure_mono hsub)

end OMA.P_mo_265431_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R1.H1 := by
  intro R c s hs hK _ hI
  refine ⟨fun θ n => OMA.P_mo_265431_R1_H4_R1_H1.region_affine_image c hs hK θ n, ?_⟩
  exact OMA.P_mo_265431_R1_H4_R1_H1.centroid_affine_image c hs hK
    (OMA.P_mo_265431_R1_H4_R1_H1.volume_pos_of_nonempty_interior hI)
