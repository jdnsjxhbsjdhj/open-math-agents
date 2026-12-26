import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

-- ============================================================================
-- Section 1: Basic ENNReal, Matrix, and 3D Loomis-Whitney helpers
-- ============================================================================

private lemma rpow_half_sq (a : ℝ≥0∞) : (a ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul]
  norm_num

private lemma rpow_half_add_le (a b : ℝ≥0∞) :
    (a + b) ^ ((1 : ℝ) / 2) ≤ a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2) := by
  have h1 : a + b ≤ (a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
    calc a + b
        = a ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) := by
          congr 1
          · rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_half_sq]
          · rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, rpow_half_sq]
      _ ≤ (a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2)) * (a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2)) := by
          have hmul :
              (a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2)) * (a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2)) =
              (a ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2)) +
              (a ^ ((1 : ℝ) / 2) * b ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2) * a ^ ((1 : ℝ) / 2)) := by
            ring
          rw [hmul]
          exact le_self_add
  have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  rw [← ENNReal.rpow_mul] at h2
  norm_num at h2
  exact h2

private lemma finset_sum_mul_sum_mul_sum {α : Type*} (s₁ s₂ s₃ : Finset α) (f g h : α → ℝ≥0∞) :
    (∑ i ∈ s₁, f i) * (∑ j ∈ s₂, g j) * (∑ k ∈ s₃, h k) =
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, f i * g j * h k := by
  rw [Finset.sum_mul]
  have h1 : ∀ i ∈ s₁, f i * (∑ j ∈ s₂, g j) = ∑ j ∈ s₂, f i * g j := fun i _ =>
    Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

private lemma rpow_half_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ ((1 : ℝ) / 2) ≤ ∑ i ∈ s, f i ^ ((1 : ℝ) / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rpow_half_add_le _ _).trans (add_le_add le_rfl ih)

private lemma lintegral_mul_half_le (μ : Measure ℝ) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x ^ ((1 : ℝ) / 2) * g x ^ ((1 : ℝ) / 2) ∂μ ≤
      (∫⁻ x, f x ∂μ) ^ ((1 : ℝ) / 2) * (∫⁻ x, g x ∂μ) ^ ((1 : ℝ) / 2) := by
  have hconj : Real.HolderConjugate (2 : ℝ) (2 : ℝ) :=
    ⟨by norm_num, by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (hf.pow_const ((1 : ℝ) / 2)).aemeasurable
    (hg.pow_const ((1 : ℝ) / 2)).aemeasurable
  simp only [Pi.mul_apply, rpow_half_sq] at h
  exact h

private def equivFin3Prod : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow))

private lemma volume_preserving_equivFin3Prod :
    MeasurePreserving equivFin3Prod volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have h3 : MeasurePreserving equivFin3Prod volume (volume.prod volume) :=
    h2.comp h1
  rwa [← Measure.volume_eq_prod] at h3

private lemma equivFin3Prod_apply (x : Fin 3 → ℝ) :
    equivFin3Prod x = (x 0, (x 1, x 2)) := rfl

/-- 3D Loomis-Whitney inequality for `lintegral` on `Fin 3 → ℝ`. -/
private lemma loomis_whitney_fin3
    (f₀ f₁ f₂ : ℝ → ℝ → ℝ≥0∞)
    (hf₀ : Measurable (Function.uncurry f₀))
    (hf₁ : Measurable (Function.uncurry f₁))
    (hf₂ : Measurable (Function.uncurry f₂)) :
    ∫⁻ x : Fin 3 → ℝ, (f₀ (x 1) (x 2) * f₁ (x 0) (x 2) * f₂ (x 0) (x 1)) ^ ((1 : ℝ) / 2) ≤
      (∫⁻ p : ℝ × ℝ, f₀ p.1 p.2) ^ ((1 : ℝ) / 2) *
      (∫⁻ p : ℝ × ℝ, f₁ p.1 p.2) ^ ((1 : ℝ) / 2) *
      (∫⁻ p : ℝ × ℝ, f₂ p.1 p.2) ^ ((1 : ℝ) / 2) := by
  let F : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    (f₀ p.2.1 p.2.2 * f₁ p.1 p.2.2 * f₂ p.1 p.2.1) ^ ((1 : ℝ) / 2)
  have hF_meas : Measurable F := by
    have h0 : Measurable fun p : ℝ × (ℝ × ℝ) => f₀ p.2.1 p.2.2 :=
      hf₀.comp measurable_snd
    have h1 : Measurable fun p : ℝ × (ℝ × ℝ) => f₁ p.1 p.2.2 :=
      hf₁.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have h2 : Measurable fun p : ℝ × (ℝ × ℝ) => f₂ p.1 p.2.1 :=
      hf₂.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact ((h0.mul h1).mul h2).pow_const _
  have hstep0 :
      ∫⁻ x : Fin 3 → ℝ, (f₀ (x 1) (x 2) * f₁ (x 0) (x 2) * f₂ (x 0) (x 1)) ^ ((1 : ℝ) / 2) =
      ∫⁻ p : ℝ × (ℝ × ℝ), F p := by
    have h1 := volume_preserving_equivFin3Prod.lintegral_comp_emb equivFin3Prod.measurableEmbedding F
    rw [← h1]
    rfl
  rw [hstep0]
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hF_meas.aemeasurable]
  have hstep1 : ∀ yz : ℝ × ℝ,
      ∫⁻ x : ℝ, F (x, yz) ≤
        f₀ yz.1 yz.2 ^ ((1 : ℝ) / 2) *
        (∫⁻ x : ℝ, f₁ x yz.2) ^ ((1 : ℝ) / 2) *
        (∫⁻ x : ℝ, f₂ x yz.1) ^ ((1 : ℝ) / 2) := by
    intro ⟨y, z⟩
    have hrew : ∀ x : ℝ, F (x, (y, z)) =
        f₀ y z ^ ((1 : ℝ) / 2) * (f₁ x z ^ ((1 : ℝ) / 2) * f₂ x y ^ ((1 : ℝ) / 2)) := by
      intro x
      dsimp [F]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
    simp_rw [hrew]
    have hm12 : Measurable fun x : ℝ => f₁ x z ^ ((1 : ℝ) / 2) * f₂ x y ^ ((1 : ℝ) / 2) :=
      ((hf₁.comp (measurable_id.prodMk measurable_const)).pow_const _).mul
        ((hf₂.comp (measurable_id.prodMk measurable_const)).pow_const _)
    rw [lintegral_const_mul _ hm12]
    rw [mul_assoc]
    gcongr
    exact lintegral_mul_half_le volume
      (hf₁.comp (measurable_id.prodMk measurable_const))
      (hf₂.comp (measurable_id.prodMk measurable_const))
  refine (lintegral_mono hstep1).trans ?_
  have hG1_meas : Measurable fun z : ℝ => ∫⁻ x : ℝ, f₁ x z :=
    Measurable.lintegral_prod_right' (hf₁.comp measurable_swap)
  have hG2_meas : Measurable fun y : ℝ => ∫⁻ x : ℝ, f₂ x y :=
    Measurable.lintegral_prod_right' (hf₂.comp measurable_swap)
  have hprod_meas : Measurable fun yz : ℝ × ℝ =>
      f₀ yz.1 yz.2 ^ ((1 : ℝ) / 2) *
      (∫⁻ x : ℝ, f₁ x yz.2) ^ ((1 : ℝ) / 2) *
      (∫⁻ x : ℝ, f₂ x yz.1) ^ ((1 : ℝ) / 2) :=
    ((hf₀.pow_const _).mul ((hG1_meas.comp measurable_snd).pow_const _)).mul
      ((hG2_meas.comp measurable_fst).pow_const _)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hprod_meas.aemeasurable]
  have hstep2 : ∀ z : ℝ,
      ∫⁻ y : ℝ, f₀ y z ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2) *
          (∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2) ≤
      ((∫⁻ y : ℝ, f₀ y z) ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2)) *
        (∫⁻ y : ℝ, ∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2) := by
    intro z
    have hrew : ∀ y : ℝ,
        f₀ y z ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2) *
          (∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2) =
        (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2) *
          (f₀ y z ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2)) := by
      intro y; ring
    simp_rw [hrew]
    have hm02 : Measurable fun y : ℝ =>
        f₀ y z ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2) :=
      ((hf₀.comp (measurable_id.prodMk measurable_const)).pow_const _).mul
        (hG2_meas.pow_const _)
    rw [lintegral_const_mul _ hm02]
    have hf0z : Measurable fun y : ℝ => f₀ y z :=
      hf₀.comp (measurable_id.prodMk (measurable_const (a := z)))
    have hcs := lintegral_mul_half_le volume hf0z hG2_meas
    calc (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2) *
            ∫⁻ y : ℝ, f₀ y z ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2)
        ≤ (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2) *
            ((∫⁻ y : ℝ, f₀ y z) ^ ((1 : ℝ) / 2) * (∫⁻ y : ℝ, ∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul' le_rfl hcs
      _ = ((∫⁻ y : ℝ, f₀ y z) ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2)) *
            (∫⁻ y : ℝ, ∫⁻ x : ℝ, f₂ x y) ^ ((1 : ℝ) / 2) := by ring
  refine (lintegral_mono hstep2).trans ?_
  have hF0_meas : Measurable fun z : ℝ => ∫⁻ y : ℝ, f₀ y z :=
    Measurable.lintegral_prod_right' (hf₀.comp measurable_swap)
  have hm01 : Measurable fun z : ℝ =>
      (∫⁻ y : ℝ, f₀ y z) ^ ((1 : ℝ) / 2) * (∫⁻ x : ℝ, f₁ x z) ^ ((1 : ℝ) / 2) :=
    (hF0_meas.pow_const _).mul (hG1_meas.pow_const _)
  rw [lintegral_mul_const _ hm01]
  have hcs2 := lintegral_mul_half_le volume hF0_meas hG1_meas
  have h_eq0 : ∫⁻ z : ℝ, ∫⁻ y : ℝ, f₀ y z = ∫⁻ p : ℝ × ℝ, f₀ p.1 p.2 ∂(volume.prod volume) :=
    (lintegral_prod_symm _ hf₀.aemeasurable).symm
  have h_eq1 : ∫⁻ z : ℝ, ∫⁻ x : ℝ, f₁ x z = ∫⁻ p : ℝ × ℝ, f₁ p.1 p.2 ∂(volume.prod volume) :=
    (lintegral_prod_symm _ hf₁.aemeasurable).symm
  have h_eq2 : ∫⁻ y : ℝ, ∫⁻ x : ℝ, f₂ x y = ∫⁻ p : ℝ × ℝ, f₂ p.1 p.2 ∂(volume.prod volume) :=
    (lintegral_prod_symm _ hf₂.aemeasurable).symm
  rw [h_eq0, h_eq1] at hcs2
  rw [h_eq2]
  exact mul_le_mul' hcs2 le_rfl

private lemma lintegral_comp_matrix_mulVec
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    {f : (Fin 3 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : Fin 3 → ℝ, f x = ENNReal.ofReal |M.det| * ∫⁻ y : Fin 3 → ℝ, f (M.mulVec y) := by
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have hmeas_M : Measurable (Matrix.toLin' M) :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hl : ∫⁻ y : Fin 3 → ℝ, f (Matrix.toLin' M y) =
      ∫⁻ x : Fin 3 → ℝ, f x ∂(Measure.map (Matrix.toLin' M) volume) :=
    (lintegral_map hf hmeas_M).symm
  rw [hmap, lintegral_smul_measure] at hl
  have hdet_pos : 0 < |M.det| := abs_pos.mpr hM
  calc ∫⁻ x : Fin 3 → ℝ, f x
      = ENNReal.ofReal |M.det| * (ENNReal.ofReal |M.det⁻¹| * ∫⁻ x : Fin 3 → ℝ, f x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hdet_pos.le, abs_inv, mul_inv_cancel₀ hdet_pos.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal |M.det| * ∫⁻ y : Fin 3 → ℝ, f (M.mulVec y) := by
        congr 1
        simpa [Matrix.toLin'_apply] using hl.symm

-- ============================================================================
-- Section 2: Axis-Aligned L_inf Multilinear Kakeya (Guth 2015 induction)
-- ============================================================================

private structure GraphLine where
  a₁ : ℝ
  a₂ : ℝ
  m₁ : ℝ
  m₂ : ℝ

private def coord1 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

private def coord2 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

private def ltube (j : Fin 3) (r : ℝ) (ℓ : GraphLine) : Set (Fin 3 → ℝ) :=
  {x | |x (coord1 j) - (ℓ.a₁ + ℓ.m₁ * x j)| ≤ r ∧
       |x (coord2 j) - (ℓ.a₂ + ℓ.m₂ * x j)| ≤ r}

private lemma measurableSet_ltube (j : Fin 3) (r : ℝ) (ℓ : GraphLine) :
    MeasurableSet (ltube j r ℓ) := by
  have hc1 : Continuous fun x : Fin 3 → ℝ => |x (coord1 j) - (ℓ.a₁ + ℓ.m₁ * x j)| :=
    ((continuous_apply (coord1 j)).sub
      (continuous_const.add (continuous_const.mul (continuous_apply j)))).abs
  have hc2 : Continuous fun x : Fin 3 → ℝ => |x (coord2 j) - (ℓ.a₂ + ℓ.m₂ * x j)| :=
    ((continuous_apply (coord2 j)).sub
      (continuous_const.add (continuous_const.mul (continuous_apply j)))).abs
  exact (isClosed_le hc1 continuous_const).measurableSet.inter
    (isClosed_le hc2 continuous_const).measurableSet

private noncomputable def tubeSum (j : Fin 3) (r : ℝ) {n : ℕ} (L : Fin n → GraphLine)
    (x : Fin 3 → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, (ltube j r (L i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x

private lemma measurable_tubeSum (j : Fin 3) (r : ℝ) {n : ℕ} (L : Fin n → GraphLine) :
    Measurable (tubeSum j r L) :=
  Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.indicator (measurableSet_ltube j r (L i))

private def subcube (L : ℝ) (a : Fin 3 → ℕ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun j : Fin 3 => Ico ((a j : ℝ) * L) (((a j : ℝ) + 1) * L)

private def bigCube (S : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 3 => Ico (0 : ℝ) S

private lemma measurableSet_subcube (L : ℝ) (a : Fin 3 → ℕ) : MeasurableSet (subcube L a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_subcube {L : ℝ} (hL : 0 ≤ L) (a : Fin 3 → ℕ) :
    volume (subcube L a) = ENNReal.ofReal (L ^ 3) := by
  dsimp [subcube]
  rw [volume_pi_pi]
  simp only [Real.volume_Ico]
  have hsub : ∀ j : Fin 3, ((a j : ℝ) + 1) * L - (a j : ℝ) * L = L := fun j => by ring
  simp_rw [hsub]
  simp [ENNReal.ofReal_pow hL]

private lemma volume_bigCube {S : ℝ} (hS : 0 ≤ S) :
    volume (bigCube S) = ENNReal.ofReal (S ^ 3) := by
  have h : bigCube S = subcube S (fun _ => 0) := by
    ext x
    simp [bigCube, subcube]
  rw [h, volume_subcube hS]

private lemma bigCube_eq_biUnion_subcube {L : ℝ} (hL : 0 < L) (N : ℕ) :
    bigCube ((N : ℝ) * L) = ⋃ a ∈ (Finset.univ : Finset (Fin 3 → Fin N)),
      subcube L (fun j => (a j : ℕ)) := by
  ext x
  simp only [bigCube, subcube, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico,
    Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have ha : ∀ j : Fin 3, ⌊x j / L⌋₊ < N := by
      intro j
      have hdiv : x j / L < (N : ℝ) := (div_lt_iff₀ hL).mpr (hx j).2
      exact (Nat.floor_lt (div_nonneg (hx j).1 hL.le)).mpr hdiv
    refine ⟨fun j => ⟨⌊x j / L⌋₊, ha j⟩, fun j => ?_⟩
    have hnn : 0 ≤ x j / L := div_nonneg (hx j).1 hL.le
    constructor
    · exact (le_div_iff₀ hL).mp (Nat.floor_le hnn)
    · exact (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (x j / L))
  · rintro ⟨a, ha⟩ j
    have h1 : (0 : ℝ) ≤ (a j : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have h2 : ((a j : ℝ) + 1) * L ≤ (N : ℝ) * L := by
      have hlt : ((a j : ℕ) + 1 : ℕ) ≤ N := Nat.succ_le_of_lt (a j).isLt
      have hltR : ((a j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
      exact mul_le_mul_of_nonneg_right hltR hL.le
    exact ⟨h1.trans (ha j).1, (ha j).2.trans_le h2⟩

private lemma pairwiseDisjoint_subcube {L : ℝ} (hL : 0 < L) (N : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3 → Fin N)) : Set (Fin 3 → Fin N))
      (fun a => subcube L (fun j => (a j : ℕ))) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  have hne : ∃ j : Fin 3, (a j : ℕ) ≠ (b j : ℕ) := by
    by_contra hall
    push Not at hall
    apply hab
    ext j
    exact hall j
  obtain ⟨j, hj⟩ := hne
  have h1 := hxa j (Set.mem_univ j)
  have h2 := hxb j (Set.mem_univ j)
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hle : ((a j : ℕ) : ℝ) + 1 ≤ ((b j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : (((a j : ℕ) : ℝ) + 1) * L ≤ ((b j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_right hle hL.le
    linarith [h1.2, h2.1]
  · have hle : ((b j : ℕ) : ℝ) + 1 ≤ ((a j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : (((b j : ℕ) : ℝ) + 1) * L ≤ ((a j : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_right hle hL.le
    linarith [h2.2, h1.1]

private lemma lintegral_indicator_box2D (b₁ b₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ p : ℝ × ℝ,
      ((Icc (b₁ - 2 * r) (b₁ + 2 * r) ×ˢ Icc (b₂ - 2 * r) (b₂ + 2 * r)).indicator
        (1 : ℝ × ℝ → ℝ≥0∞) p) = ENNReal.ofReal (16 * r ^ 2) := by
  have hm : MeasurableSet (Icc (b₁ - 2 * r) (b₁ + 2 * r) ×ˢ Icc (b₂ - 2 * r) (b₂ + 2 * r)) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [lintegral_indicator_one hm, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

private lemma subcube_scale_jump
    {M : ℕ} (hM : 2 ≤ M) {r : ℝ} (hr : 0 < r)
    {n₀ n₁ n₂ : ℕ}
    (L₀ : Fin n₀ → GraphLine) (L₁ : Fin n₁ → GraphLine) (L₂ : Fin n₂ → GraphLine)
    (h₀ : ∀ i, |(L₀ i).m₁| ≤ 1 / (M : ℝ) ∧ |(L₀ i).m₂| ≤ 1 / (M : ℝ))
    (h₁ : ∀ i, |(L₁ i).m₁| ≤ 1 / (M : ℝ) ∧ |(L₁ i).m₂| ≤ 1 / (M : ℝ))
    (h₂ : ∀ i, |(L₂ i).m₁| ≤ 1 / (M : ℝ) ∧ |(L₂ i).m₂| ≤ 1 / (M : ℝ))
    (a : Fin 3 → ℕ) :
    let L : ℝ := (M : ℝ) * r
    let r' : ℝ := (2 * M : ℕ) * r
    let Q : Set (Fin 3 → ℝ) := subcube L a
    ENNReal.ofReal (1 / r ^ 3) *
      ∫⁻ x in Q, (tubeSum 0 r L₀ x * tubeSum 1 r L₁ x * tubeSum 2 r L₂ x) ^ ((1 : ℝ) / 2) ≤
    ENNReal.ofReal 512 * (ENNReal.ofReal (1 / r' ^ 3) *
      ∫⁻ x in Q, (tubeSum 0 r' L₀ x * tubeSum 1 r' L₁ x * tubeSum 2 r' L₂ x) ^ ((1 : ℝ) / 2)) := by
  classical
  intro L r' Q
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hLpos : 0 < L := mul_pos hMpos hr
  have hr'eq : r' = 2 * L := by
    dsimp [r', L]
    push_cast
    ring
  let u : Fin 3 → ℝ := fun j => (a j : ℝ) * L
  let S₀ : Finset (Fin n₀) := Finset.univ.filter fun i => (ltube 0 r (L₀ i) ∩ Q).Nonempty
  let S₁ : Finset (Fin n₁) := Finset.univ.filter fun i => (ltube 1 r (L₁ i) ∩ Q).Nonempty
  let S₂ : Finset (Fin n₂) := Finset.univ.filter fun i => (ltube 2 r (L₂ i) ∩ Q).Nonempty
  let box (ℓ : GraphLine) (uj : ℝ) : Set (ℝ × ℝ) :=
    Icc (ℓ.a₁ + ℓ.m₁ * uj - 2 * r) (ℓ.a₁ + ℓ.m₁ * uj + 2 * r) ×ˢ
    Icc (ℓ.a₂ + ℓ.m₂ * uj - 2 * r) (ℓ.a₂ + ℓ.m₂ * uj + 2 * r)
  let f₀ : ℝ → ℝ → ℝ≥0∞ := fun y₁ y₂ => ∑ i ∈ S₀, (box (L₀ i) (u 0)).indicator 1 (y₁, y₂)
  let f₁ : ℝ → ℝ → ℝ≥0∞ := fun y₁ y₂ => ∑ i ∈ S₁, (box (L₁ i) (u 1)).indicator 1 (y₁, y₂)
  let f₂ : ℝ → ℝ → ℝ≥0∞ := fun y₁ y₂ => ∑ i ∈ S₂, (box (L₂ i) (u 2)).indicator 1 (y₁, y₂)
  have hcontain : ∀ (j : Fin 3) {n : ℕ} (Lj : Fin n → GraphLine)
      (hj : ∀ i, |(Lj i).m₁| ≤ 1 / (M : ℝ) ∧ |(Lj i).m₂| ≤ 1 / (M : ℝ))
      (x : Fin 3 → ℝ), x ∈ Q →
      tubeSum j r Lj x ≤ ∑ i ∈ Finset.univ.filter (fun i => (ltube j r (Lj i) ∩ Q).Nonempty),
        (box (Lj i) (u j)).indicator 1 (x (coord1 j), x (coord2 j)) := by
    intro j n Lj hj x hxQ
    dsimp [tubeSum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => (ltube j r (Lj i) ∩ Q).Nonempty)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬(ltube j r (Lj i) ∩ Q).Nonempty),
        (ltube j r (Lj i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : ¬(ltube j r (Lj i) ∩ Q).Nonempty := (Finset.mem_filter.mp hi).2
      have hnotmem : x ∉ ltube j r (Lj i) := fun hx => hnot ⟨x, hx, hxQ⟩
      simp [Set.indicator_of_notMem hnotmem]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hmem : x ∈ ltube j r (Lj i)
    · rw [Set.indicator_of_mem hmem]
      have hbox_mem : (x (coord1 j), x (coord2 j)) ∈ box (Lj i) (u j) := by
        have hxj : u j ≤ x j ∧ x j < u j + L := by
          have h := hxQ j (Set.mem_univ j)
          dsimp [u]
          exact ⟨h.1, by linarith [h.2]⟩
        have hdx : |x j - u j| ≤ L := by
          rw [abs_le]
          constructor <;> linarith
        have hdrift1 : |(Lj i).m₁ * (x j - u j)| ≤ r := by
          rw [abs_mul]
          calc |(Lj i).m₁| * |x j - u j|
              ≤ (1 / (M : ℝ)) * L := mul_le_mul (hj i).1 hdx (abs_nonneg _) (by positivity)
            _ = r := by dsimp [L]; field_simp [hMpos.ne']
        have hdrift2 : |(Lj i).m₂ * (x j - u j)| ≤ r := by
          rw [abs_mul]
          calc |(Lj i).m₂| * |x j - u j|
              ≤ (1 / (M : ℝ)) * L := mul_le_mul (hj i).2 hdx (abs_nonneg _) (by positivity)
            _ = r := by dsimp [L]; field_simp [hMpos.ne']
        have h1 : |x (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * u j)| ≤ 2 * r := by
          have htri : x (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * u j) =
              (x (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * x j)) + (Lj i).m₁ * (x j - u j) := by ring
          rw [htri]
          exact (abs_add_le _ _).trans (by linarith [hmem.1, hdrift1])
        have h2 : |x (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * u j)| ≤ 2 * r := by
          have htri : x (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * u j) =
              (x (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * x j)) + (Lj i).m₂ * (x j - u j) := by ring
          rw [htri]
          exact (abs_add_le _ _).trans (by linarith [hmem.2, hdrift2])
        constructor
        · rw [Set.mem_Icc]; rw [abs_le] at h1; constructor <;> linarith
        · rw [Set.mem_Icc]; rw [abs_le] at h2; constructor <;> linarith
      rw [Set.indicator_of_mem hbox_mem]
      simp
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have hf₀_meas : Measurable (Function.uncurry f₀) :=
    Finset.measurable_sum S₀ fun i _ =>
      measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hf₁_meas : Measurable (Function.uncurry f₁) :=
    Finset.measurable_sum S₁ fun i _ =>
      measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hf₂_meas : Measurable (Function.uncurry f₂) :=
    Finset.measurable_sum S₂ fun i _ =>
      measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
  have hupper :
      ∫⁻ x in Q, (tubeSum 0 r L₀ x * tubeSum 1 r L₁ x * tubeSum 2 r L₂ x) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal (64 * r ^ 3) *
        ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2) := by
    have hpt : ∀ x ∈ Q,
        (tubeSum 0 r L₀ x * tubeSum 1 r L₁ x * tubeSum 2 r L₂ x) ^ ((1 : ℝ) / 2) ≤
        (f₀ (x 1) (x 2) * f₁ (x 0) (x 2) * f₂ (x 0) (x 1)) ^ ((1 : ℝ) / 2) := by
      intro x hxQ
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      exact mul_le_mul' (mul_le_mul' (hcontain 0 L₀ h₀ x hxQ) (hcontain 1 L₁ h₁ x hxQ))
        (hcontain 2 L₂ h₂ x hxQ)
    have h1 :
        ∫⁻ x in Q, (tubeSum 0 r L₀ x * tubeSum 1 r L₁ x * tubeSum 2 r L₂ x) ^ ((1 : ℝ) / 2) ≤
        ∫⁻ x : Fin 3 → ℝ, (f₀ (x 1) (x 2) * f₁ (x 0) (x 2) * f₂ (x 0) (x 1)) ^ ((1 : ℝ) / 2) :=
      (setLIntegral_mono' (measurableSet_subcube L a) hpt).trans (setLIntegral_le_lintegral Q _)
    have hlw := loomis_whitney_fin3 f₀ f₁ f₂ hf₀_meas hf₁_meas hf₂_meas
    have hint_box : ∀ {n : ℕ} (S : Finset (Fin n)) (g : Fin n → GraphLine) (uj : ℝ),
        ∫⁻ p : ℝ × ℝ, (∑ i ∈ S, (box (g i) uj).indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, p.2)) =
          (S.card : ℝ≥0∞) * ENNReal.ofReal (16 * r ^ 2) := by
      intro n S g uj
      have hmeas : ∀ i ∈ S, Measurable fun p : ℝ × ℝ =>
          (box (g i) uj).indicator (1 : ℝ × ℝ → ℝ≥0∞) p := fun i _ =>
        measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)
      simp only [Prod.mk.eta]
      rw [lintegral_finsetSum S hmeas]
      have hterm : ∀ i ∈ S,
          ∫⁻ p : ℝ × ℝ, (box (g i) uj).indicator (1 : ℝ × ℝ → ℝ≥0∞) p =
            ENNReal.ofReal (16 * r ^ 2) := fun i _ => by
        dsimp [box]
        exact lintegral_indicator_box2D ((g i).a₁ + (g i).m₁ * uj) ((g i).a₂ + (g i).m₂ * uj) hr.le
      rw [Finset.sum_congr rfl hterm]
      simp
    have hint0 : ∫⁻ p : ℝ × ℝ, f₀ p.1 p.2 = (S₀.card : ℝ≥0∞) * ENNReal.ofReal (16 * r ^ 2) := by
      dsimp [f₀]
      exact hint_box S₀ L₀ (u 0)
    have hint1 : ∫⁻ p : ℝ × ℝ, f₁ p.1 p.2 = (S₁.card : ℝ≥0∞) * ENNReal.ofReal (16 * r ^ 2) := by
      dsimp [f₁]
      exact hint_box S₁ L₁ (u 1)
    have hint2 : ∫⁻ p : ℝ × ℝ, f₂ p.1 p.2 = (S₂.card : ℝ≥0∞) * ENNReal.ofReal (16 * r ^ 2) := by
      dsimp [f₂]
      exact hint_box S₂ L₂ (u 2)
    refine (h1.trans hlw).trans_eq ?_
    rw [hint0, hint1, hint2]
    have h16 : ENNReal.ofReal (16 * r ^ 2) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (4 * r) := by
      have h16_nn : (0 : ℝ) ≤ 16 * r ^ 2 := mul_nonneg (by norm_num) (sq_nonneg r)
      rw [ENNReal.ofReal_rpow_of_nonneg h16_nn (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)]
      congr 1
      have h4r : (16 * r ^ 2 : ℝ) = (4 * r) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h4r, ← Real.rpow_mul (mul_nonneg (by norm_num) hr.le),
        show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h16]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have h64 : ENNReal.ofReal (4 * r) * ENNReal.ofReal (4 * r) * ENNReal.ofReal (4 * r) =
        ENNReal.ofReal (64 * r ^ 3) := by
      have h4r_nn : (0 : ℝ) ≤ 4 * r := mul_nonneg (by norm_num) hr.le
      rw [← ENNReal.ofReal_mul h4r_nn, ← ENNReal.ofReal_mul (mul_nonneg h4r_nn h4r_nn)]
      congr 1; ring
    rw [← h64]
    ring
  have hcoarse : ∀ (j : Fin 3) {n : ℕ} (Lj : Fin n → GraphLine)
      (hj : ∀ i, |(Lj i).m₁| ≤ 1 / (M : ℝ) ∧ |(Lj i).m₂| ≤ 1 / (M : ℝ))
      (x : Fin 3 → ℝ), x ∈ Q →
      ((Finset.univ.filter (fun i => (ltube j r (Lj i) ∩ Q).Nonempty)).card : ℝ≥0∞) ≤
        tubeSum j r' Lj x := by
    intro j n Lj hj x hxQ
    let Sj := Finset.univ.filter (fun i => (ltube j r (Lj i) ∩ Q).Nonempty)
    calc (Sj.card : ℝ≥0∞)
        = ∑ _i ∈ Sj, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ i ∈ Sj, (ltube j r' (Lj i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨y, hyT, hyQ⟩ := (Finset.mem_filter.mp hi).2
          have hxT' : x ∈ ltube j r' (Lj i) := by
            have hdiff : ∀ k : Fin 3, |x k - y k| ≤ L := by
              intro k
              have hxk := hxQ k (Set.mem_univ k)
              have hyk := hyQ k (Set.mem_univ k)
              rw [abs_le]
              constructor <;> linarith [hxk.1, hxk.2, hyk.1, hyk.2]
            have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            have hbound : L + r + (1 / (M : ℝ)) * L ≤ r' := by
              have hML : (1 / (M : ℝ)) * L = r := by dsimp [L]; field_simp [hMpos.ne']
              rw [hML, hr'eq]
              dsimp [L]
              nlinarith
            constructor
            · have htri : x (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * x j) =
                  (x (coord1 j) - y (coord1 j)) +
                  (y (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * y j)) -
                  (Lj i).m₁ * (x j - y j) := by ring
              rw [htri]
              have h2 := abs_add_le (x (coord1 j) - y (coord1 j))
                  (y (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * y j))
              have h3 : |(Lj i).m₁ * (x j - y j)| ≤ (1 / (M : ℝ)) * L := by
                rw [abs_mul]
                exact mul_le_mul (hj i).1 (hdiff j) (abs_nonneg _) (by positivity)
              have h4 : |x (coord1 j) - y (coord1 j) +
                  (y (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * y j)) -
                  (Lj i).m₁ * (x j - y j)| ≤
                  |x (coord1 j) - y (coord1 j)| +
                  |y (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * y j)| +
                  |(Lj i).m₁ * (x j - y j)| := by
                calc _ ≤ |(x (coord1 j) - y (coord1 j)) +
                      (y (coord1 j) - ((Lj i).a₁ + (Lj i).m₁ * y j))| +
                      |(Lj i).m₁ * (x j - y j)| := abs_sub _ _
                  _ ≤ _ := add_le_add h2 le_rfl
              linarith [hdiff (coord1 j), hyT.1, h3, h4, hbound]
            · have htri : x (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * x j) =
                  (x (coord2 j) - y (coord2 j)) +
                  (y (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * y j)) -
                  (Lj i).m₂ * (x j - y j) := by ring
              rw [htri]
              have h2 := abs_add_le (x (coord2 j) - y (coord2 j))
                  (y (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * y j))
              have h3 : |(Lj i).m₂ * (x j - y j)| ≤ (1 / (M : ℝ)) * L := by
                rw [abs_mul]
                exact mul_le_mul (hj i).2 (hdiff j) (abs_nonneg _) (by positivity)
              have h4 : |x (coord2 j) - y (coord2 j) +
                  (y (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * y j)) -
                  (Lj i).m₂ * (x j - y j)| ≤
                  |x (coord2 j) - y (coord2 j)| +
                  |y (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * y j)| +
                  |(Lj i).m₂ * (x j - y j)| := by
                calc _ ≤ |(x (coord2 j) - y (coord2 j)) +
                      (y (coord2 j) - ((Lj i).a₂ + (Lj i).m₂ * y j))| +
                      |(Lj i).m₂ * (x j - y j)| := abs_sub _ _
                  _ ≤ _ := add_le_add h2 le_rfl
              linarith [hdiff (coord2 j), hyT.2, h3, h4, hbound]
          rw [Set.indicator_of_mem hxT']
          simp
      _ ≤ tubeSum j r' Lj x :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hlower :
      ENNReal.ofReal (L ^ 3) *
        ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2) ≤
      ∫⁻ x in Q, (tubeSum 0 r' L₀ x * tubeSum 1 r' L₁ x * tubeSum 2 r' L₂ x) ^ ((1 : ℝ) / 2) := by
    have hconst :
        ENNReal.ofReal (L ^ 3) *
          ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2) =
        ∫⁻ _x in Q, ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2) := by
      rw [setLIntegral_const, volume_subcube hLpos.le, mul_comm]
    rw [hconst]
    refine setLIntegral_mono' (measurableSet_subcube L a) fun x hxQ => ?_
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact mul_le_mul' (mul_le_mul' (hcoarse 0 L₀ h₀ x hxQ) (hcoarse 1 L₁ h₁ x hxQ))
      (hcoarse 2 L₂ h₂ x hxQ)
  have hc1 : ENNReal.ofReal (1 / r ^ 3) * ENNReal.ofReal (64 * r ^ 3) = ENNReal.ofReal 64 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hr.ne']
  have hc2 : ENNReal.ofReal 512 * (ENNReal.ofReal (1 / r' ^ 3) * ENNReal.ofReal (L ^ 3)) =
      ENNReal.ofReal 64 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [hr'eq]
    field_simp [hLpos.ne']
    ring
  calc ENNReal.ofReal (1 / r ^ 3) *
        ∫⁻ x in Q, (tubeSum 0 r L₀ x * tubeSum 1 r L₁ x * tubeSum 2 r L₂ x) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (1 / r ^ 3) *
          (ENNReal.ofReal (64 * r ^ 3) *
            ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul' le_rfl hupper
    _ = ENNReal.ofReal 64 *
          ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2) := by
        rw [← mul_assoc, hc1]
    _ = ENNReal.ofReal 512 * (ENNReal.ofReal (1 / r' ^ 3) *
          (ENNReal.ofReal (L ^ 3) *
            ((S₀.card : ℝ≥0∞) * (S₁.card : ℝ≥0∞) * (S₂.card : ℝ≥0∞)) ^ ((1 : ℝ) / 2))) := by
        rw [← hc2]; ring
    _ ≤ ENNReal.ofReal 512 * (ENNReal.ofReal (1 / r' ^ 3) *
          ∫⁻ x in Q, (tubeSum 0 r' L₀ x * tubeSum 1 r' L₁ x * tubeSum 2 r' L₂ x) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hlower)

private lemma axis_multilinear_kakeya
    (M : ℕ) (hM : 2 ≤ M) (m : ℕ)
    {n₀ n₁ n₂ : ℕ}
    (L₀ : Fin n₀ → GraphLine) (L₁ : Fin n₁ → GraphLine) (L₂ : Fin n₂ → GraphLine)
    (h₀ : ∀ i, |(L₀ i).m₁| ≤ 1 / (M : ℝ) ∧ |(L₀ i).m₂| ≤ 1 / (M : ℝ))
    (h₁ : ∀ i, |(L₁ i).m₁| ≤ 1 / (M : ℝ) ∧ |(L₁ i).m₂| ≤ 1 / (M : ℝ))
    (h₂ : ∀ i, |(L₂ i).m₁| ≤ 1 / (M : ℝ) ∧ |(L₂ i).m₂| ≤ 1 / (M : ℝ)) :
    ∫⁻ x in bigCube (((2 * M : ℕ) ^ m : ℕ) : ℝ),
      (tubeSum 0 1 L₀ x * tubeSum 1 1 L₁ x * tubeSum 2 1 L₂ x) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal ((512 : ℝ) ^ m * ((n₀ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) ^ ((1 : ℝ) / 2)) := by
  let K : ℕ := 2 * M
  have hKpos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  let B : Set (Fin 3 → ℝ) := bigCube ((K ^ m : ℕ) : ℝ)
  let I : ℕ → ℝ≥0∞ := fun k =>
    let r : ℝ := (K : ℝ) ^ k
    ENNReal.ofReal (1 / r ^ 3) *
      ∫⁻ x in B, (tubeSum 0 r L₀ x * tubeSum 1 r L₁ x * tubeSum 2 r L₂ x) ^ ((1 : ℝ) / 2)
  have hstep : ∀ k < m, I k ≤ ENNReal.ofReal 512 * I (k + 1) := by
    intro k hk
    let r : ℝ := (K : ℝ) ^ k
    have hr : 0 < r := pow_pos hKpos k
    let L : ℝ := (M : ℝ) * r
    have hL : 0 < L := mul_pos (by positivity) hr
    let N : ℕ := 2 * K ^ (m - k - 1)
    have hNL : ((N : ℝ) * L) = ((K ^ m : ℕ) : ℝ) := by
      dsimp [N, L, r]
      have hexp : m - k - 1 + 1 + k = m := by omega
      calc ((2 * K ^ (m - k - 1) : ℕ) : ℝ) * ((M : ℝ) * (K : ℝ) ^ k)
          = (K : ℝ) ^ (m - k - 1) * (2 * (M : ℝ)) * (K : ℝ) ^ k := by push_cast; ring
        _ = (K : ℝ) ^ (m - k - 1) * (K : ℝ) ^ 1 * (K : ℝ) ^ k := by dsimp [K]; push_cast; ring
        _ = (K : ℝ) ^ (m - k - 1 + 1 + k) := by rw [← pow_add, ← pow_add]
        _ = ((K ^ m : ℕ) : ℝ) := by rw [hexp]; push_cast; rfl
    have hB : B = ⋃ a ∈ (Finset.univ : Finset (Fin 3 → Fin N)),
        subcube L (fun j => (a j : ℕ)) := by
      dsimp [B]
      rw [← hNL]
      exact bigCube_eq_biUnion_subcube hL N
    have hr' : (K : ℝ) ^ (k + 1) = (2 * M : ℕ) * r := by
      dsimp [r, K]
      rw [pow_succ']
    dsimp [I]
    rw [hB]
    rw [lintegral_biUnion_finset (pairwiseDisjoint_subcube hL N)
        (fun a _ => measurableSet_subcube L (fun j => (a j : ℕ)))]
    rw [lintegral_biUnion_finset (pairwiseDisjoint_subcube hL N)
        (fun a _ => measurableSet_subcube L (fun j => (a j : ℕ)))]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hj := subcube_scale_jump hM hr L₀ L₁ L₂ h₀ h₁ h₂ (fun j => (a j : ℕ))
    simpa [L, r, hr'] using hj
  have hind : ∀ d ≤ m, I (m - d) ≤ ENNReal.ofReal ((512 : ℝ) ^ d) * I m := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hd
      have hlt : m - (d + 1) < m := by omega
      have hsucc : m - (d + 1) + 1 = m - d := by omega
      calc I (m - (d + 1))
          ≤ ENNReal.ofReal 512 * I (m - (d + 1) + 1) := hstep _ hlt
        _ = ENNReal.ofReal 512 * I (m - d) := by rw [hsucc]
        _ ≤ ENNReal.ofReal 512 * (ENNReal.ofReal ((512 : ℝ) ^ d) * I m) :=
            mul_le_mul' le_rfl (ih (by omega))
        _ = ENNReal.ofReal ((512 : ℝ) ^ (d + 1)) * I m := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), pow_succ']
  have hI0 : I 0 ≤ ENNReal.ofReal ((512 : ℝ) ^ m) * I m := by
    simpa using hind m le_rfl
  have hIm : I m ≤ ENNReal.ofReal (((n₀ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) ^ ((1 : ℝ) / 2)) := by
    dsimp [I]
    let rm : ℝ := (K : ℝ) ^ m
    have hrm : 0 < rm := pow_pos hKpos m
    have hpt : ∀ x ∈ B,
        (tubeSum 0 rm L₀ x * tubeSum 1 rm L₁ x * tubeSum 2 rm L₂ x) ^ ((1 : ℝ) / 2) ≤
        ((n₀ : ℝ≥0∞) * (n₁ : ℝ≥0∞) * (n₂ : ℝ≥0∞)) ^ ((1 : ℝ) / 2) := by
      intro x _
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hle : ∀ (j : Fin 3) {n : ℕ} (Lj : Fin n → GraphLine),
          tubeSum j rm Lj x ≤ (n : ℝ≥0∞) := by
        intro j n Lj
        dsimp [tubeSum]
        calc ∑ i : Fin n, (ltube j rm (Lj i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x
            ≤ ∑ _i : Fin n, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ => by
              by_cases h : x ∈ ltube j rm (Lj i) <;> simp [h]
          _ = (n : ℝ≥0∞) := by simp
      exact mul_le_mul' (mul_le_mul' (hle 0 L₀) (hle 1 L₁)) (hle 2 L₂)
    have hvolB : volume B = ENNReal.ofReal (rm ^ 3) := by
      dsimp [B, rm]
      have hcast : ((K ^ m : ℕ) : ℝ) = (K : ℝ) ^ m := by push_cast; rfl
      rw [hcast]
      exact volume_bigCube (pow_nonneg hKpos.le m)
    have hint_le :
        ∫⁻ x in B, (tubeSum 0 rm L₀ x * tubeSum 1 rm L₁ x * tubeSum 2 rm L₂ x) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (rm ^ 3) *
          ((n₀ : ℝ≥0∞) * (n₁ : ℝ≥0∞) * (n₂ : ℝ≥0∞)) ^ ((1 : ℝ) / 2) := by
      have hBmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Ico
      calc _ ≤ ∫⁻ _x in B, ((n₀ : ℝ≥0∞) * (n₁ : ℝ≥0∞) * (n₂ : ℝ≥0∞)) ^ ((1 : ℝ) / 2) :=
            setLIntegral_mono' hBmeas hpt
        _ = ENNReal.ofReal (rm ^ 3) *
              ((n₀ : ℝ≥0∞) * (n₁ : ℝ≥0∞) * (n₂ : ℝ≥0∞)) ^ ((1 : ℝ) / 2) := by
            rw [setLIntegral_const, hvolB, mul_comm]
    have hcancel : ENNReal.ofReal (1 / rm ^ 3) * ENNReal.ofReal (rm ^ 3) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (pow_pos hrm 3).ne',
        ENNReal.ofReal_one]
    have hcastN :
        ((n₀ : ℝ≥0∞) * (n₁ : ℝ≥0∞) * (n₂ : ℝ≥0∞)) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal (((n₀ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) ^ ((1 : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n₀) (Nat.cast_nonneg n₁)) (Nat.cast_nonneg n₂))
        (by norm_num)]
      congr 1
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n₀) (Nat.cast_nonneg n₁)),
          ENNReal.ofReal_mul (Nat.cast_nonneg n₀)]
      simp
    calc ENNReal.ofReal (1 / rm ^ 3) *
          ∫⁻ x in B, (tubeSum 0 rm L₀ x * tubeSum 1 rm L₁ x * tubeSum 2 rm L₂ x) ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal (1 / rm ^ 3) *
            (ENNReal.ofReal (rm ^ 3) *
              ((n₀ : ℝ≥0∞) * (n₁ : ℝ≥0∞) * (n₂ : ℝ≥0∞)) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul' le_rfl hint_le
      _ = ENNReal.ofReal (((n₀ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ)) ^ ((1 : ℝ) / 2)) := by
          rw [← mul_assoc, hcancel, one_mul, hcastN]
  have h0eq : I 0 = ∫⁻ x in B,
      (tubeSum 0 1 L₀ x * tubeSum 1 1 L₁ x * tubeSum 2 1 L₂ x) ^ ((1 : ℝ) / 2) := by
    dsimp [I]
    simp
  rw [← h0eq]
  refine hI0.trans ((mul_le_mul' le_rfl hIm).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]

-- ============================================================================
-- Section 3: General Transverse 3D Multilinear Kakeya on [-R, R]^3
-- ============================================================================

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_det_fin3_le {A : Matrix (Fin 3) (Fin 3) ℝ}
    {b₀ b₁ b₂ : ℝ} (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (_hb₂ : 0 ≤ b₂)
    (h0 : ∀ j, |A 0 j| ≤ b₀) (h1 : ∀ j, |A 1 j| ≤ b₁) (h2 : ∀ j, |A 2 j| ≤ b₂) :
    |A.det| ≤ 6 * (b₀ * b₁ * b₂) := by
  rw [Matrix.det_fin_three]
  have term : ∀ i j k, |A 0 i * A 1 j * A 2 k| ≤ b₀ * b₁ * b₂ := by
    intro i j k
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (h0 i) (h1 j) (abs_nonneg _) hb₀) (h2 k)
      (abs_nonneg _) (mul_nonneg hb₀ hb₁)
  have h1 := term 0 1 2
  have h2 := term 0 2 1
  have h3 := term 1 0 2
  have h4 := term 1 2 0
  have h5 := term 2 0 1
  have h6 := term 2 1 0
  have habs :
      |A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0| ≤
      |A 0 0 * A 1 1 * A 2 2| + |A 0 0 * A 1 2 * A 2 1| + |A 0 1 * A 1 0 * A 2 2| +
        |A 0 1 * A 1 2 * A 2 0| + |A 0 2 * A 1 0 * A 2 1| + |A 0 2 * A 1 1 * A 2 0| := by
    have s1 := abs_sub (A 0 0 * A 1 1 * A 2 2) (A 0 0 * A 1 2 * A 2 1)
    have s2 := abs_sub (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1) (A 0 1 * A 1 0 * A 2 2)
    have s3 := abs_add_le (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2)
      (A 0 1 * A 1 2 * A 2 0)
    have s4 := abs_add_le (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0) (A 0 2 * A 1 0 * A 2 1)
    have s5 := abs_sub (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1) (A 0 2 * A 1 1 * A 2 0)
    linarith only [s1, s2, s3, s4, s5]
  linarith only [habs, h1, h2, h3, h4, h5, h6]

private lemma abs_det_sub_le
    {u₀ u₁ u₂ w₀ w₁ w₂ : Fin 3 → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (_hu₀ : ∀ j, |u₀ j| ≤ 1) (hu₁ : ∀ j, |u₁ j| ≤ 1) (hu₂ : ∀ j, |u₂ j| ≤ 1)
    (hw₀ : ∀ j, |w₀ j| ≤ 1) (hw₁ : ∀ j, |w₁ j| ≤ 1) (_hw₂ : ∀ j, |w₂ j| ≤ 1)
    (hd₀ : ∀ j, |u₀ j - w₀ j| ≤ ε) (hd₁ : ∀ j, |u₁ j - w₁ j| ≤ ε)
    (hd₂ : ∀ j, |u₂ j - w₂ j| ≤ ε) :
    |(Matrix.of ![u₀, u₁, u₂]).det - (Matrix.of ![w₀, w₁, w₂]).det| ≤ 18 * ε := by
  have htel :
      (Matrix.of ![u₀, u₁, u₂]).det - (Matrix.of ![w₀, w₁, w₂]).det =
      (Matrix.of ![u₀ - w₀, u₁, u₂]).det +
      (Matrix.of ![w₀, u₁ - w₁, u₂]).det +
      (Matrix.of ![w₀, w₁, u₂ - w₂]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]
    ring
  rw [htel]
  have h1 : |(Matrix.of ![u₀ - w₀, u₁, u₂]).det| ≤ 6 * (ε * 1 * 1) :=
    abs_det_fin3_le hε zero_le_one zero_le_one
      (fun j => by simpa using hd₀ j) (fun j => by simpa using hu₁ j)
      (fun j => by simpa using hu₂ j)
  have h2 : |(Matrix.of ![w₀, u₁ - w₁, u₂]).det| ≤ 6 * (1 * ε * 1) :=
    abs_det_fin3_le zero_le_one hε zero_le_one
      (fun j => by simpa using hw₀ j) (fun j => by simpa using hd₁ j)
      (fun j => by simpa using hu₂ j)
  have h3 : |(Matrix.of ![w₀, w₁, u₂ - w₂]).det| ≤ 6 * (1 * 1 * ε) :=
    abs_det_fin3_le zero_le_one zero_le_one hε
      (fun j => by simpa using hw₀ j) (fun j => by simpa using hw₁ j)
      (fun j => by simpa using hd₂ j)
  have htri := abs_add3_le (Matrix.of ![u₀ - w₀, u₁, u₂]).det
    (Matrix.of ![w₀, u₁ - w₁, u₂]).det (Matrix.of ![w₀, w₁, u₂ - w₂]).det
  linarith only [htri, h1, h2, h3]

private lemma abs_adjugate_fin3_le {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : ∀ i j, |B i j| ≤ 1) (i j : Fin 3) :
    |B.adjugate i j| ≤ 2 := by
  have hmul : ∀ a b c d : Fin 3, |B a b * B c d| ≤ 1 := fun a b c d => by
    rw [abs_mul]
    simpa using mul_le_mul (hB a b) (hB c d) (abs_nonneg _) zero_le_one
  fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_three, Matrix.of_apply]
  · exact (abs_sub _ _).trans (by linarith [hmul 1 1 2 2, hmul 1 2 2 1])
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hmul 0 1 2 2, hmul 0 2 2 1])
  · exact (abs_sub _ _).trans (by linarith [hmul 0 1 1 2, hmul 0 2 1 1])
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hmul 1 0 2 2, hmul 1 2 2 0])
  · exact (abs_sub _ _).trans (by linarith [hmul 0 0 2 2, hmul 0 2 2 0])
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hmul 0 0 1 2, hmul 0 2 1 0])
  · exact (abs_sub _ _).trans (by linarith [hmul 1 0 2 1, hmul 1 1 2 0])
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hmul 0 0 2 1, hmul 0 1 2 0])
  · exact (abs_sub _ _).trans (by linarith [hmul 0 0 1 1, hmul 0 1 1 0])

private noncomputable def gridIdx (N : ℕ) (hN : 1 ≤ N) (u : Fin 3 → ℝ) : Fin 3 → Fin N :=
  fun r => ⟨min (N - 1) ⌊(u r + 1) * (N : ℝ) / 2⌋₊, by omega⟩

private noncomputable def gridCenter (N : ℕ) (g : Fin 3 → Fin N) : Fin 3 → ℝ :=
  fun r => -1 + (2 * ((g r : ℕ) : ℝ) + 1) / (N : ℝ)

private lemma gridCenter_abs_le_one {N : ℕ} (hN : 1 ≤ N) (g : Fin 3 → Fin N) (r : Fin 3) :
    |gridCenter N g r| ≤ 1 := by
  dsimp [gridCenter]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlt : ((g r : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (g r).isLt
  have hnn : (0 : ℝ) ≤ ((g r : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · have hpos : 0 ≤ (2 * ((g r : ℕ) : ℝ) + 1) / (N : ℝ) := by positivity
    linarith
  · have hle : (2 * ((g r : ℕ) : ℝ) + 1) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNpos]
      linarith
    linarith

private lemma grid_approx {N : ℕ} (hN : 1 ≤ N) {u : Fin 3 → ℝ} (hu : ∀ r, |u r| ≤ 1)
    (r : Fin 3) :
    |u r - gridCenter N (gridIdx N hN u) r| ≤ 1 / (N : ℝ) := by
  dsimp [gridCenter, gridIdx]
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hur : -1 ≤ u r ∧ u r ≤ 1 := abs_le.mp (hu r)
  let t : ℝ := (u r + 1) * (N : ℝ) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; nlinarith
  have htN : t ≤ (N : ℝ) := by dsimp [t]; nlinarith
  have hu_eq : u r = -1 + 2 * t / (N : ℝ) := by
    dsimp [t]; field_simp [hNpos.ne']; ring
  by_cases hlt : t < (N : ℝ)
  · have hfl : ⌊t⌋₊ < N := (Nat.floor_lt ht0).mpr hlt
    have hmin : min (N - 1) ⌊t⌋₊ = ⌊t⌋₊ := min_eq_right (by omega)
    rw [hmin, hu_eq]
    have hfl1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hsub : -1 + 2 * t / (N : ℝ) - (-1 + (2 * (⌊t⌋₊ : ℝ) + 1) / (N : ℝ)) =
        (2 * (t - (⌊t⌋₊ : ℝ)) - 1) / (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    rw [hsub, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    rw [abs_le]
    constructor <;> linarith
  · have ht_eq : t = (N : ℝ) := le_antisymm htN (not_lt.mp hlt)
    have hfl : ⌊t⌋₊ = N := by rw [ht_eq, Nat.floor_natCast]
    have hmin : min (N - 1) ⌊t⌋₊ = N - 1 := by rw [hfl]; omega
    rw [hmin, hu_eq, ht_eq]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub hN
    rw [hcast]
    have hsub : -1 + 2 * (N : ℝ) / (N : ℝ) - (-1 + (2 * ((N : ℝ) - 1) + 1) / (N : ℝ)) =
        1 / (N : ℝ) := by
      field_simp [hNpos.ne']; ring
    rw [hsub, abs_of_pos (one_div_pos.mpr hNpos)]

private def itube (u a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | ∃ t : ℝ, ∀ r : Fin 3, |x r - (a r + t * u r)| ≤ 1}

private lemma good_triple_bound
    {M N m : ℕ} (hM2 : 2 ≤ M) (hN1 : 1 ≤ N)
    {c₁ R : ℝ} (hc₁ : 0 < c₁) (hR1 : 1 ≤ R)
    (hN_slope : (12 / c₁) * (1 / (N : ℝ)) ≤ 1 / (4 * (M : ℝ)))
    (hm_ge : R + 1 ≤ ((2 * M : ℕ) : ℝ) ^ m)
    {ι : Type*} [Fintype ι] (u a : ι → Fin 3 → ℝ)
    (hu : ∀ i r, |u i r| ≤ 1)
    (g₀ g₁ g₂ : Fin 3 → Fin N)
    (hg : c₁ / 2 ≤ |(Matrix.of ![gridCenter N g₀, gridCenter N g₁, gridCenter N g₂]).det|)
    (c₀ c₁_s c₂ : Finset ι)
    (hc₀ : ∀ i ∈ c₀, gridIdx N hN1 (u i) = g₀)
    (hc₁_s : ∀ i ∈ c₁_s, gridIdx N hN1 (u i) = g₁)
    (hc₂ : ∀ i ∈ c₂, gridIdx N hN1 (u i) = g₂) :
    ∃ Fg : (Fin 3 → ℝ) → ℝ≥0∞, Measurable Fg ∧
      (∀ x ∈ Set.pi Set.univ (fun _ : Fin 3 => Icc (-R) R),
        ((∑ i ∈ c₀, (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
         (∑ j ∈ c₁_s, (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
         (∑ k ∈ c₂, (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x)) ^ ((1 : ℝ) / 2) ≤
        Fg x) ∧
      ∫⁻ x : Fin 3 → ℝ, Fg x ≤
        ENNReal.ofReal (6 * (2 * (12 / c₁)) ^ 3 * (512 : ℝ) ^ m *
          (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let S_P : ℝ := 12 / c₁
  have hSP_pos : 0 < S_P := div_pos (by norm_num) hc₁
  let K : ℕ := 2 * M
  let w₀ := gridCenter N g₀
  let w₁ := gridCenter N g₁
  let w₂ := gridCenter N g₂
  let B : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![w₀, w₁, w₂]).transpose
  have hB_entry : ∀ r c : Fin 3, |B r c| ≤ 1 := by
    intro r c
    fin_cases c
    · simpa [B, w₀] using gridCenter_abs_le_one hN1 g₀ r
    · simpa [B, w₁] using gridCenter_abs_le_one hN1 g₁ r
    · simpa [B, w₂] using gridCenter_abs_le_one hN1 g₂ r
  have hB_det_ge : c₁ / 2 ≤ |B.det| := by
    rw [Matrix.det_transpose]
    exact hg
  have hB_det_ne : B.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hB_det_ge; linarith
  have hB_det_le : |B.det| ≤ 6 := by
    simpa using abs_det_fin3_le zero_le_one zero_le_one zero_le_one
      (hB_entry 0) (hB_entry 1) (hB_entry 2)
  let P : Matrix (Fin 3) (Fin 3) ℝ := B⁻¹
  have hPB : P * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_det_ne)
  have hP_entry : ∀ r c : Fin 3, |P r c| ≤ 4 / c₁ := by
    intro r c
    have hinv : P = B.det⁻¹ • B.adjugate := by
      dsimp [P]
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    have hadj := abs_adjugate_fin3_le hB_entry r c
    have hinv_le : |B.det|⁻¹ ≤ 2 / c₁ := by
      rw [inv_le_comm₀ (abs_pos.mpr hB_det_ne) (by positivity)]
      simpa [one_div, inv_div] using hB_det_ge
    calc |B.det|⁻¹ * |B.adjugate r c|
        ≤ (2 / c₁) * 2 := mul_le_mul hinv_le hadj (abs_nonneg _) (by positivity)
      _ = 4 / c₁ := by ring
  have hP_mulVec : ∀ (v : Fin 3 → ℝ) (b : ℝ), 0 ≤ b → (∀ r, |v r| ≤ b) →
      ∀ r, |(P.mulVec v) r| ≤ S_P * b := by
    intro v b hb hv r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hterm : ∀ c : Fin 3, |P r c * v c| ≤ (4 / c₁) * b := fun c => by
      rw [abs_mul]
      exact mul_le_mul (hP_entry r c) (hv c) (abs_nonneg _) (by positivity)
    have htri := abs_add3_le (P r 0 * v 0) (P r 1 * v 1) (P r 2 * v 2)
    have h12 : 4 / c₁ * b + 4 / c₁ * b + 4 / c₁ * b = 12 / c₁ * b := by ring
    dsimp [S_P]
    linarith only [htri, hterm 0, hterm 1, hterm 2, h12]
  have hP_basis : ∀ (j : Fin 3),
      P.mulVec (match j with | 0 => w₀ | 1 => w₁ | 2 => w₂) = Pi.single j 1 := by
    intro j
    have hcol : (match j with | 0 => w₀ | 1 => w₁ | 2 => w₂) = B.mulVec (Pi.single j 1) := by
      ext r
      rw [Matrix.mulVec_single]
      fin_cases j <;> simp [B, Matrix.col]
    rw [hcol, Matrix.mulVec_mulVec, hPB, Matrix.one_mulVec]
  let shift : Fin 3 → ℝ := fun _ => R / 2
  let zOf : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => (1 / (2 * S_P)) • P.mulVec x + shift
  let A : Matrix (Fin 3) (Fin 3) ℝ := (2 * S_P) • B
  have hA_det_eq : A.det = (2 * S_P) ^ 3 * B.det := by
    dsimp [A]
    rw [Matrix.det_smul, Fintype.card_fin]
  have hA_det_ne : A.det ≠ 0 := by
    rw [hA_det_eq]
    exact mul_ne_zero (pow_ne_zero 3 (by positivity)) hB_det_ne
  have hz_inv : ∀ z : Fin 3 → ℝ, zOf (A.mulVec (z - shift)) = z := by
    intro z
    dsimp [zOf, A]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPB, Matrix.one_mulVec,
      smul_smul, one_div_mul_cancel (by positivity), one_smul, sub_add_cancel]
  let mkLine (j : Fin 3) (i : ι) : GraphLine :=
    let v := P.mulVec (u i)
    let z0 := zOf (a i)
    let m1 := v (coord1 j) / v j
    let m2 := v (coord2 j) / v j
    ⟨z0 (coord1 j) - m1 * z0 j, z0 (coord2 j) - m2 * z0 j, m1, m2⟩
  have hline_prop : ∀ (j : Fin 3) (i : ι),
      gridIdx N hN1 (u i) = (match j with | 0 => g₀ | 1 => g₁ | 2 => g₂) →
      (|(mkLine j i).m₁| ≤ 1 / (M : ℝ) ∧ |(mkLine j i).m₂| ≤ 1 / (M : ℝ)) ∧
      (∀ x : Fin 3 → ℝ, x ∈ itube (u i) (a i) → zOf x ∈ ltube j 1 (mkLine j i)) := by
    intro j i hgi
    let wj := match j with | 0 => w₀ | 1 => w₁ | 2 => w₂
    have hdiff_u : ∀ r, |u i r - wj r| ≤ 1 / (N : ℝ) := by
      intro r
      have hgr : gridCenter N (gridIdx N hN1 (u i)) r = wj r := by
        rw [hgi]; fin_cases j <;> rfl
      rw [← hgr]
      exact grid_approx hN1 (hu i) r
    let v := P.mulVec (u i)
    have hv_diff : ∀ r, |v r - (Pi.single j (1 : ℝ) : Fin 3 → ℝ) r| ≤ 1 / (4 * (M : ℝ)) := by
      intro r
      have hsub : v - Pi.single j 1 = P.mulVec (u i - wj) := by
        dsimp [v]
        rw [Matrix.mulVec_sub, hP_basis j]
      have h1 : |v r - (Pi.single j (1 : ℝ) : Fin 3 → ℝ) r| = |(P.mulVec (u i - wj)) r| := by
        simpa [Pi.sub_apply] using congrArg (fun f : Fin 3 → ℝ => |f r|) hsub
      rw [h1]
      exact (hP_mulVec (u i - wj) (1 / (N : ℝ)) (by positivity) hdiff_u r).trans hN_slope
    have hvj_ge : (1 : ℝ) / 2 ≤ v j := by
      have h := hv_diff j
      simp only [Pi.single_eq_same] at h
      have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hq : 1 / (4 * (M : ℝ)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith [(abs_le.mp h).1]
    have hvj_pos : 0 < v j := by linarith
    have hvr_le : ∀ r, r ≠ j → |v r| ≤ 1 / (4 * (M : ℝ)) := by
      intro r hrj
      have h := hv_diff r
      simp only [Pi.single_eq_of_ne hrj, sub_zero] at h
      exact h
    have hc1_ne : coord1 j ≠ j := by fin_cases j <;> decide
    have hc2_ne : coord2 j ≠ j := by fin_cases j <;> decide
    have hm1 : |(mkLine j i).m₁| ≤ 1 / (M : ℝ) := by
      dsimp [mkLine]
      rw [abs_div, abs_of_pos hvj_pos]
      calc |v (coord1 j)| / v j
          ≤ (1 / (4 * (M : ℝ))) / ((1 : ℝ) / 2) :=
            div_le_div₀ (by positivity) (hvr_le _ hc1_ne) (by norm_num) hvj_ge
        _ = 1 / (2 * (M : ℝ)) := by field_simp [hMpos.ne']; ring
        _ ≤ 1 / (M : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hMpos]; linarith
    have hm2 : |(mkLine j i).m₂| ≤ 1 / (M : ℝ) := by
      dsimp [mkLine]
      rw [abs_div, abs_of_pos hvj_pos]
      calc |v (coord2 j)| / v j
          ≤ (1 / (4 * (M : ℝ))) / ((1 : ℝ) / 2) :=
            div_le_div₀ (by positivity) (hvr_le _ hc2_ne) (by norm_num) hvj_ge
        _ = 1 / (2 * (M : ℝ)) := by field_simp [hMpos.ne']; ring
        _ ≤ 1 / (M : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hMpos]; linarith
    refine ⟨⟨hm1, hm2⟩, ?_⟩
    rintro x ⟨t, ht⟩
    let e : Fin 3 → ℝ := fun r => x r - (a i r + t * u i r)
    have he : ∀ r, |e r| ≤ 1 := ht
    let e' : Fin 3 → ℝ := (1 / (2 * S_P)) • P.mulVec e
    have he' : ∀ r, |e' r| ≤ 1 / 2 := by
      intro r
      dsimp [e']
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 1 / (2 * S_P) * |(P.mulVec e) r|
          ≤ 1 / (2 * S_P) * (S_P * 1) :=
            mul_le_mul_of_nonneg_left (hP_mulVec e 1 zero_le_one he r) (by positivity)
        _ = 1 / 2 := by field_simp [hSP_pos.ne']
    have hz_eq : ∀ r, zOf x r = zOf (a i) r + (t / (2 * S_P)) * v r + e' r := by
      intro r
      have hx_decomp : x = a i + t • u i + e := by
        ext s; dsimp [e]; ring
      have hP_decomp : P.mulVec x = P.mulVec (a i) + t • v + P.mulVec e := by
        rw [hx_decomp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul]
      have happly := congrArg (fun f : Fin 3 → ℝ => (1 / (2 * S_P)) * f r + shift r) hP_decomp
      dsimp [zOf, e']
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at happly ⊢
      rw [happly]
      ring
    have hM_le1 : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMpos]; exact_mod_cast (by omega : 1 ≤ M)
    have hvj_ne : P.mulVec (u i) j ≠ 0 := hvj_pos.ne'
    constructor
    · have hident : zOf x (coord1 j) - ((mkLine j i).a₁ + (mkLine j i).m₁ * zOf x j) =
          e' (coord1 j) - (mkLine j i).m₁ * e' j := by
        rw [hz_eq (coord1 j), hz_eq j]
        dsimp [mkLine, v]
        field_simp [hvj_ne]
        ring
      rw [hident]
      calc |e' (coord1 j) - (mkLine j i).m₁ * e' j|
          ≤ |e' (coord1 j)| + |(mkLine j i).m₁ * e' j| := abs_sub _ _
        _ = |e' (coord1 j)| + |(mkLine j i).m₁| * |e' j| := by rw [abs_mul]
        _ ≤ 1 / 2 + 1 * (1 / 2) :=
            add_le_add (he' (coord1 j))
              (mul_le_mul (hm1.trans hM_le1) (he' j) (abs_nonneg _) zero_le_one)
        _ = 1 := by norm_num
    · have hident : zOf x (coord2 j) - ((mkLine j i).a₂ + (mkLine j i).m₂ * zOf x j) =
          e' (coord2 j) - (mkLine j i).m₂ * e' j := by
        rw [hz_eq (coord2 j), hz_eq j]
        dsimp [mkLine, v]
        field_simp [hvj_ne]
        ring
      rw [hident]
      calc |e' (coord2 j) - (mkLine j i).m₂ * e' j|
          ≤ |e' (coord2 j)| + |(mkLine j i).m₂ * e' j| := abs_sub _ _
        _ = |e' (coord2 j)| + |(mkLine j i).m₂| * |e' j| := by rw [abs_mul]
        _ ≤ 1 / 2 + 1 * (1 / 2) :=
            add_le_add (he' (coord2 j))
              (mul_le_mul (hm2.trans hM_le1) (he' j) (abs_nonneg _) zero_le_one)
        _ = 1 := by norm_num
  let e₀ := c₀.equivFin
  let e₁ := c₁_s.equivFin
  let e₂ := c₂.equivFin
  let L₀ : Fin c₀.card → GraphLine := fun k => mkLine 0 (e₀.symm k).1
  let L₁ : Fin c₁_s.card → GraphLine := fun k => mkLine 1 (e₁.symm k).1
  let L₂ : Fin c₂.card → GraphLine := fun k => mkLine 2 (e₂.symm k).1
  have hL₀ : ∀ k, |(L₀ k).m₁| ≤ 1 / (M : ℝ) ∧ |(L₀ k).m₂| ≤ 1 / (M : ℝ) := fun k =>
    (hline_prop 0 (e₀.symm k).1 (hc₀ _ (e₀.symm k).2)).1
  have hL₁ : ∀ k, |(L₁ k).m₁| ≤ 1 / (M : ℝ) ∧ |(L₁ k).m₂| ≤ 1 / (M : ℝ) := fun k =>
    (hline_prop 1 (e₁.symm k).1 (hc₁_s _ (e₁.symm k).2)).1
  have hL₂ : ∀ k, |(L₂ k).m₁| ≤ 1 / (M : ℝ) ∧ |(L₂ k).m₂| ≤ 1 / (M : ℝ) := fun k =>
    (hline_prop 2 (e₂.symm k).1 (hc₂ _ (e₂.symm k).2)).1
  let BigK : Set (Fin 3 → ℝ) := bigCube ((K ^ m : ℕ) : ℝ)
  have hBigK_meas : MeasurableSet BigK := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hz_in_BigK : ∀ x ∈ Set.pi Set.univ (fun _ : Fin 3 => Icc (-R) R), zOf x ∈ BigK := by
    intro x hx r _
    have hxr : ∀ s, |x s| ≤ R := fun s => abs_le.mpr (hx s (Set.mem_univ s))
    have hPx := hP_mulVec x R (by linarith) hxr r
    have hdiv : |((1 / (2 * S_P)) • P.mulVec x) r| ≤ R / 2 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
      calc 1 / (2 * S_P) * |(P.mulVec x) r|
          ≤ 1 / (2 * S_P) * (S_P * R) := mul_le_mul_of_nonneg_left hPx (by positivity)
        _ = R / 2 := by field_simp [hSP_pos.ne']
    have habs := abs_le.mp hdiv
    simp only [Pi.smul_apply, smul_eq_mul] at habs
    have hcast : ((K ^ m : ℕ) : ℝ) = (K : ℝ) ^ m := by push_cast; rfl
    dsimp [zOf, shift]
    rw [Set.mem_Ico, hcast]
    constructor
    · linarith only [habs.1]
    · have hm_ge' : R + 1 ≤ (K : ℝ) ^ m := hm_ge
      linarith only [habs.2, hm_ge']
  let Gz : (Fin 3 → ℝ) → ℝ≥0∞ := fun z =>
    BigK.indicator
      (fun z => (tubeSum 0 1 L₀ z * tubeSum 1 1 L₁ z * tubeSum 2 1 L₂ z) ^ ((1 : ℝ) / 2)) z
  have hGz_meas : Measurable Gz :=
    (((measurable_tubeSum 0 1 L₀).mul (measurable_tubeSum 1 1 L₁)).mul
      (measurable_tubeSum 2 1 L₂)).pow_const _ |>.indicator hBigK_meas
  have hcell_le : ∀ (j : Fin 3) (c : Finset ι)
      (hc : ∀ i ∈ c, gridIdx N hN1 (u i) = (match j with | 0 => g₀ | 1 => g₁ | 2 => g₂))
      (x : Fin 3 → ℝ),
      ∑ i ∈ c, (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x ≤
      tubeSum j 1 (fun k : Fin c.card => mkLine j (c.equivFin.symm k).1) (zOf x) := by
    intro j c hc x
    dsimp [tubeSum]
    rw [← Finset.sum_coe_sort c (fun i => (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x)]
    rw [← Equiv.sum_comp c.equivFin.symm]
    refine Finset.sum_le_sum fun k _ => ?_
    let i := (c.equivFin.symm k).1
    have hi : i ∈ c := (c.equivFin.symm k).2
    by_cases hmem : x ∈ itube (u i) (a i)
    · rw [Set.indicator_of_mem hmem,
        Set.indicator_of_mem ((hline_prop j i (hc i hi)).2 x hmem)]
      rfl
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have hGz_zOf_meas : Measurable (fun x => Gz (zOf x)) := by
    have hlin : Continuous (fun x : Fin 3 → ℝ => P.mulVec x) :=
      (Matrix.toLin' P).continuous_of_finiteDimensional
    have hz_cont : Continuous zOf :=
      Continuous.add (f := fun x : Fin 3 → ℝ => (1 / (2 * S_P)) • P.mulVec x)
        (g := fun _ => shift) (hlin.const_smul (1 / (2 * S_P))) continuous_const
    exact hGz_meas.comp hz_cont.measurable
  refine ⟨fun x => Gz (zOf x), hGz_zOf_meas, ?_, ?_⟩
  · intro x hx
    dsimp [Gz]
    rw [Set.indicator_of_mem (hz_in_BigK x hx)]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    exact mul_le_mul'
      (mul_le_mul' (hcell_le 0 c₀ hc₀ x) (hcell_le 1 c₁_s hc₁_s x))
      (hcell_le 2 c₂ hc₂ x)
  · have hchg : ∫⁻ x : Fin 3 → ℝ, Gz (zOf x) =
        ENNReal.ofReal |A.det| * ∫⁻ z in BigK,
          (tubeSum 0 1 L₀ z * tubeSum 1 1 L₁ z * tubeSum 2 1 L₂ z) ^ ((1 : ℝ) / 2) := by
      rw [lintegral_comp_matrix_mulVec hA_det_ne hGz_zOf_meas]
      congr 1
      have hshift : ∫⁻ y : Fin 3 → ℝ, Gz (zOf (A.mulVec y)) =
          ∫⁻ z : Fin 3 → ℝ, Gz (zOf (A.mulVec (z - shift))) :=
        (lintegral_sub_right_eq_self (fun y : Fin 3 → ℝ => Gz (zOf (A.mulVec y))) shift).symm
      rw [hshift]
      simp_rw [hz_inv]
      dsimp [Gz]
      exact lintegral_indicator hBigK_meas _
    have haxis := axis_multilinear_kakeya M hM2 m L₀ L₁ L₂ hL₀ hL₁ hL₂
    have hcard_rpow :
        ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2) ≤
        (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (c₀.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_le_univ c₀
      have h2 : (c₁_s.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_le_univ c₁_s
      have h3 : (c₂.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Finset.card_le_univ c₂
      have hnn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
      have hprod : (c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 3 := by
        have hp := mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) hnn) h3 (Nat.cast_nonneg _)
          (mul_nonneg hnn hnn)
        calc (c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)
            ≤ (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) := hp
          _ = (Fintype.card ι : ℝ) ^ 3 := by ring
      have hnn_prod : 0 ≤ (c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      calc ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2)
          ≤ ((Fintype.card ι : ℝ) ^ 3) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow hnn_prod hprod (by norm_num)
        _ = (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
            norm_num
    have hAdet_le : |A.det| ≤ 6 * (2 * S_P) ^ 3 := by
      rw [hA_det_eq, abs_mul, abs_of_pos (pow_pos (mul_pos two_pos hSP_pos) 3)]
      have hpow_nn : 0 ≤ (2 * S_P) ^ 3 := pow_nonneg (mul_pos two_pos hSP_pos).le 3
      calc (2 * S_P) ^ 3 * |B.det|
          ≤ (2 * S_P) ^ 3 * 6 := mul_le_mul_of_nonneg_left hB_det_le hpow_nn
        _ = 6 * (2 * S_P) ^ 3 := by ring
    rw [hchg]
    have hnn_c : 0 ≤ (512 : ℝ) ^ m *
        ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2) :=
      mul_nonneg (pow_nonneg (by norm_num) m) (Real.rpow_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _)
    calc ENNReal.ofReal |A.det| * ∫⁻ z in BigK,
            (tubeSum 0 1 L₀ z * tubeSum 1 1 L₁ z * tubeSum 2 1 L₂ z) ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal |A.det| *
            ENNReal.ofReal ((512 : ℝ) ^ m *
              ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul' le_rfl haxis
      _ = ENNReal.ofReal (|A.det| * ((512 : ℝ) ^ m *
            ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2))) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ ENNReal.ofReal (6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m *
            (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmul1 : (512 : ℝ) ^ m *
              ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2) ≤
              (512 : ℝ) ^ m * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hcard_rpow (pow_nonneg (by norm_num) m)
          have hmul2 := mul_le_mul hAdet_le hmul1 hnn_c
            (mul_nonneg (by norm_num) (pow_nonneg (mul_pos two_pos hSP_pos).le 3))
          calc |A.det| * ((512 : ℝ) ^ m *
                ((c₀.card : ℝ) * (c₁_s.card : ℝ) * (c₂.card : ℝ)) ^ ((1 : ℝ) / 2))
              ≤ (6 * (2 * S_P) ^ 3) * ((512 : ℝ) ^ m * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := hmul2
            _ = 6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by ring

private lemma general_multilinear_kakeya
    {ζ c₁ : ℝ} (hζ : 0 < ζ) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ), 1 ≤ R →
        ∀ {ι : Type*} [Fintype ι] (u a : ι → Fin 3 → ℝ),
          (∀ i r, |u i r| ≤ 1) →
          ∫⁻ x in Set.pi Set.univ (fun _ : Fin 3 => Icc (-R) R),
            (∑ i : ι, ∑ j : ι, ∑ k : ι,
              if c₁ ≤ |(Matrix.of ![u i, u j, u k]).det|
              then (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
                   (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
                   (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x
              else 0) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (C * R ^ ζ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  let M : ℕ := max 2 ⌈(512 : ℝ) ^ (1 / ζ)⌉₊
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let K : ℕ := 2 * M
  have hKpos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have h512_le : (512 : ℝ) ≤ (K : ℝ) ^ ζ := by
    have h1 : (512 : ℝ) ^ (1 / ζ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈(512 : ℝ) ^ (1 / ζ)⌉₊)
    have h2 : (512 : ℝ) ^ (1 / ζ) ≤ (K : ℝ) := by
      dsimp [K]; push_cast; linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 hζ.le
    rw [← Real.rpow_mul (by norm_num)] at h3
    have hcancel : 1 / ζ * ζ = 1 := one_div_mul_cancel hζ.ne'
    rw [hcancel, Real.rpow_one] at h3
    exact h3
  let N : ℕ := max 1 (max ⌈36 / c₁⌉₊ ⌈48 * (M : ℝ) / c₁⌉₊)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_det : 18 / (N : ℝ) ≤ c₁ / 2 := by
    have h1 : 36 / c₁ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
    rw [div_le_iff₀ hNpos]
    have h2 : 36 ≤ c₁ * (N : ℝ) := by
      have := (div_le_iff₀ hc₁).mp h1
      linarith
    linarith
  have hN_slope : (12 / c₁) * (1 / (N : ℝ)) ≤ 1 / (4 * (M : ℝ)) := by
    have h1 : 48 * (M : ℝ) / c₁ ≤ (N : ℝ) := by
      have hle : ⌈48 * (M : ℝ) / c₁⌉₊ ≤ N :=
        (le_max_right _ _).trans (le_max_right 1 _)
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
    have h2 : 48 * (M : ℝ) ≤ c₁ * (N : ℝ) := by
      have := (div_le_iff₀ hc₁).mp h1
      linarith
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hc₁ hNpos) (by positivity)]
    linarith
  let S_P : ℝ := 12 / c₁
  have hSP_pos : 0 < S_P := div_pos (by norm_num) hc₁
  let C : ℝ := ((N ^ 3 : ℕ) : ℝ) ^ 3 * (6 * (2 * S_P) ^ 3 * (2 * (K : ℝ)) ^ ζ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro R hR1 ι _ u a hu
  let BoxR : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Icc (-R) R)
  have hBoxR_meas : MeasurableSet BoxR := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hKgt1 : 1 < K := by dsimp [K]; omega
  obtain ⟨m, hm_ge, hm_min⟩ : ∃ m : ℕ, R + 1 ≤ (K : ℝ) ^ m ∧ (K : ℝ) ^ m ≤ 2 * (K : ℝ) * R := by
    have hex : ∃ n : ℕ, R + 1 ≤ (K : ℝ) ^ n := by
      refine ⟨⌈R + 1⌉₊, ?_⟩
      have h1 : R + 1 ≤ (⌈R + 1⌉₊ : ℝ) := Nat.le_ceil (R + 1)
      have h2 : (⌈R + 1⌉₊ : ℝ) ≤ ((2 : ℕ) : ℝ) ^ ⌈R + 1⌉₊ := by
        exact_mod_cast (Nat.lt_two_pow_self (n := ⌈R + 1⌉₊)).le
      have h3 : ((2 : ℕ) : ℝ) ^ ⌈R + 1⌉₊ ≤ (K : ℝ) ^ ⌈R + 1⌉₊ :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by dsimp [K]; omega : 2 ≤ K)) _
      exact h1.trans (h2.trans h3)
    let m := Nat.find hex
    have hm1 : R + 1 ≤ (K : ℝ) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm1
      linarith
    have hm_prev : (K : ℝ) ^ (m - 1) < R + 1 :=
      not_le.mp (Nat.find_min hex (by omega : m - 1 < m))
    have hm2 : (K : ℝ) ^ m ≤ 2 * (K : ℝ) * R := by
      have heq : (K : ℝ) ^ m = (K : ℝ) * (K : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
      rw [heq]
      nlinarith
    exact ⟨m, hm1, hm2⟩
  have h512m : (512 : ℝ) ^ m ≤ (2 * (K : ℝ)) ^ ζ * R ^ ζ := by
    calc (512 : ℝ) ^ m
        ≤ ((K : ℝ) ^ ζ) ^ m := pow_le_pow_left₀ (by norm_num) h512_le m
      _ = ((K : ℝ) ^ m) ^ ζ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le,
            ← Real.rpow_mul hKpos.le, mul_comm]
      _ ≤ (2 * (K : ℝ) * R) ^ ζ := Real.rpow_le_rpow (pow_nonneg hKpos.le m) hm_min hζ.le
      _ = (2 * (K : ℝ)) ^ ζ * R ^ ζ := Real.mul_rpow (by positivity) (by linarith)
  let G := Fin 3 → Fin N
  let Good : Finset (G × G × G) := Finset.univ.filter fun g =>
    c₁ / 2 ≤ |(Matrix.of ![gridCenter N g.1, gridCenter N g.2.1, gridCenter N g.2.2]).det|
  let cell (g : G) : Finset ι := Finset.univ.filter fun i => gridIdx N hN1 (u i) = g
  have hpt_cover : ∀ x : Fin 3 → ℝ,
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if c₁ ≤ |(Matrix.of ![u i, u j, u k]).det|
        then (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
             (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
             (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x
        else 0) ^ ((1 : ℝ) / 2) ≤
      ∑ g ∈ Good,
        ((∑ i ∈ cell g.1, (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
         (∑ j ∈ cell g.2.1, (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
         (∑ k ∈ cell g.2.2, (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x)) ^ ((1 : ℝ) / 2) := by
    intro x
    refine (ENNReal.rpow_le_rpow ?_ (by norm_num)).trans (rpow_half_sum_le Good _)
    have hpart : ∀ (f : ι → ι → ι → ℝ≥0∞),
        (∑ i : ι, ∑ j : ι, ∑ k : ι, f i j k) =
        ∑ g : G × G × G, ∑ i ∈ cell g.1, ∑ j ∈ cell g.2.1, ∑ k ∈ cell g.2.2, f i j k := by
      intro f
      have hfib : ∀ (h : ι → ℝ≥0∞), ∑ i : ι, h i = ∑ g : G, ∑ i ∈ cell g, h i := fun h => by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) h
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [hfib]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      have hswap : ∀ i ∈ cell g₁,
          (∑ j ∈ cell g₂, ∑ g₃ : G, ∑ k ∈ cell g₃, f i j k) =
          ∑ g₃ : G, ∑ j ∈ cell g₂, ∑ k ∈ cell g₃, f i j k := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    rw [hpart]
    have hsub : ∀ g ∈ (Finset.univ : Finset (G × G × G)),
        (∑ i ∈ cell g.1, ∑ j ∈ cell g.2.1, ∑ k ∈ cell g.2.2,
          if c₁ ≤ |(Matrix.of ![u i, u j, u k]).det|
          then (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
               (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
               (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x
          else 0) ≤
        if g ∈ Good then
          (∑ i ∈ cell g.1, (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
          (∑ j ∈ cell g.2.1, (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
          (∑ k ∈ cell g.2.2, (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x)
        else 0 := by
      intro g _
      by_cases hg : g ∈ Good
      · rw [if_pos hg, finset_sum_mul_sum_mul_sum]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact le_rfl
        · exact zero_le
      · rw [if_neg hg]
        refine le_of_eq (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
          Finset.sum_eq_zero fun k hk => ?_)
        have hgi : gridIdx N hN1 (u i) = g.1 := (Finset.mem_filter.mp hi).2
        have hgj : gridIdx N hN1 (u j) = g.2.1 := (Finset.mem_filter.mp hj).2
        have hgk : gridIdx N hN1 (u k) = g.2.2 := (Finset.mem_filter.mp hk).2
        have hnot : ¬ (c₁ ≤ |(Matrix.of ![u i, u j, u k]).det|) := by
          intro hge
          apply hg
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdiff := abs_det_sub_le (one_div_nonneg.mpr hNpos.le)
            (hu i) (hu j) (hu k)
            (gridCenter_abs_le_one hN1 g.1)
            (gridCenter_abs_le_one hN1 g.2.1)
            (gridCenter_abs_le_one hN1 g.2.2)
            (fun r => by rw [← hgi]; exact grid_approx hN1 (hu i) r)
            (fun r => by rw [← hgj]; exact grid_approx hN1 (hu j) r)
            (fun r => by rw [← hgk]; exact grid_approx hN1 (hu k) r)
          have htri := abs_sub_abs_le_abs_sub (Matrix.of ![u i, u j, u k]).det
            (Matrix.of ![gridCenter N g.1, gridCenter N g.2.1, gridCenter N g.2.2]).det
          have h18 : 18 * (1 / (N : ℝ)) = 18 / (N : ℝ) := by ring
          linarith
        rw [if_neg hnot]
    calc _ ≤ ∑ g ∈ (Finset.univ : Finset (G × G × G)),
            if g ∈ Good then
              (∑ i ∈ cell g.1, (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
              (∑ j ∈ cell g.2.1, (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
              (∑ k ∈ cell g.2.2, (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x)
            else 0 := Finset.sum_le_sum hsub
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have htriple_meas : ∀ g ∈ Good,
      ∃ Fg : (Fin 3 → ℝ) → ℝ≥0∞, Measurable Fg ∧
        (∀ x ∈ BoxR,
          ((∑ i ∈ cell g.1, (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
           (∑ j ∈ cell g.2.1, (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x) *
           (∑ k ∈ cell g.2.2, (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x)) ^ ((1 : ℝ) / 2) ≤
          Fg x) ∧
        ∫⁻ x : Fin 3 → ℝ, Fg x ≤
          ENNReal.ofReal (6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m *
            (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := by
    intro g hg
    exact good_triple_bound hM2 hN1 hc₁ hR1 hN_slope hm_ge u a hu g.1 g.2.1 g.2.2
      (Finset.mem_filter.mp hg).2 (cell g.1) (cell g.2.1) (cell g.2.2)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
      (fun _ hj => (Finset.mem_filter.mp hj).2)
      (fun _ hk => (Finset.mem_filter.mp hk).2)
  choose Fg hFg_meas hFg_pt hFg_int using htriple_meas
  let Ftot : (Fin 3 → ℝ) → ℝ≥0∞ := fun x =>
    ∑ g ∈ Good.attach, Fg g.1 g.2 x
  have hGood_card : (Good.card : ℝ) ≤ ((N ^ 3 : ℕ) : ℝ) ^ 3 := by
    have h1 : Good.card ≤ Fintype.card (G × G × G) := Finset.card_le_univ Good
    have h2 : Fintype.card (G × G × G) = (N ^ 3) ^ 3 := by
      simp [G, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      ring
    rw [h2] at h1
    exact_mod_cast h1
  calc ∫⁻ x in BoxR,
        (∑ i : ι, ∑ j : ι, ∑ k : ι,
          if c₁ ≤ |(Matrix.of ![u i, u j, u k]).det|
          then (itube (u i) (a i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
               (itube (u j) (a j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
               (itube (u k) (a k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x
          else 0) ^ ((1 : ℝ) / 2)
      ≤ ∫⁻ x in BoxR, Ftot x := by
        refine setLIntegral_mono' hBoxR_meas fun x hx => ?_
        refine (hpt_cover x).trans ?_
        dsimp [Ftot]
        rw [← Finset.sum_attach Good]
        exact Finset.sum_le_sum fun g _ => hFg_pt g.1 g.2 x hx
    _ ≤ ∫⁻ x : Fin 3 → ℝ, Ftot x := setLIntegral_le_lintegral BoxR _
    _ = ∑ g ∈ Good.attach, ∫⁻ x : Fin 3 → ℝ, Fg g.1 g.2 x :=
        lintegral_finsetSum Good.attach fun g _ => hFg_meas g.1 g.2
    _ ≤ ∑ _g ∈ Good.attach, ENNReal.ofReal (6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m *
          (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) :=
        Finset.sum_le_sum fun g _ => hFg_int g.1 g.2
    _ = (Good.card : ℝ≥0∞) * ENNReal.ofReal (6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m *
          (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := by
        simp [Finset.card_attach]
    _ = ENNReal.ofReal ((Good.card : ℝ) * (6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m *
          (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * R ^ ζ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h6SP_nn : 0 ≤ 6 * (2 * S_P) ^ 3 :=
          mul_nonneg (by norm_num) (pow_nonneg (mul_pos two_pos hSP_pos).le 3)
        have hstep1 : 6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) ≤
            6 * (2 * S_P) ^ 3 * ((2 * (K : ℝ)) ^ ζ * R ^ ζ) *
            (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h512m h6SP_nn)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hnn1 : 0 ≤ 6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_nonneg (mul_nonneg h6SP_nn (pow_nonneg (by norm_num) m))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hnn2 : 0 ≤ ((N ^ 3 : ℕ) : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
        have hmul := mul_le_mul hGood_card hstep1 hnn1 hnn2
        calc (Good.card : ℝ) * (6 * (2 * S_P) ^ 3 * (512 : ℝ) ^ m *
              (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2))
            ≤ ((N ^ 3 : ℕ) : ℝ) ^ 3 * (6 * (2 * S_P) ^ 3 * ((2 * (K : ℝ)) ^ ζ * R ^ ζ) *
              (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) := hmul
          _ = C * R ^ ζ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2) := by dsimp [C]; ring

-- ============================================================================
-- Section 4: Linear Isometry Det Invariance, Anisotropic Rescaling, and H1
-- ============================================================================

private lemma abs_det_linearIsometryEquiv (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (v₁ v₂ v₃ : Space 3) :
    |Matrix.det ![(U v₁).ofLp, (U v₂).ofLp, (U v₃).ofLp]| =
    |Matrix.det ![v₁.ofLp, v₂.ofLp, v₃.ofLp]| := by
  let e : Fin 3 → Space 3 := fun j => PiLp.single 2 j (1 : ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => (U (e j)).ofLp i
  have hUv : ∀ v : Space 3, (U v).ofLp = M.mulVec v.ofLp := by
    intro v
    have hv : v = ∑ j : Fin 3, v.ofLp j • e j := by
      ext k
      simp [e, Pi.single_apply]
    have hmap : U v = ∑ j : Fin 3, v.ofLp j • U (e j) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
    ext i
    rw [hmap]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hMtM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hinner :
        ∑ k : Fin 3, M.transpose i k * M k j =
        ⟪U (e i), U (e j)⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [M, Matrix.transpose_apply, mul_comm]
    rw [hinner, U.inner_map_map, PiLp.inner_apply]
    simp [e, Matrix.one_apply, eq_comm]
  have hdetM : |M.det| = 1 := by
    have hsq : M.det ^ 2 = 1 := by
      calc M.det ^ 2 = M.transpose.det * M.det := by rw [Matrix.det_transpose, sq]
        _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
        _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hMtM]
        _ = 1 := Matrix.det_one
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have hmat :
      Matrix.of ![(U v₁).ofLp, (U v₂).ofLp, (U v₃).ofLp] =
      Matrix.of ![v₁.ofLp, v₂.ofLp, v₃.ofLp] * M.transpose := by
    ext a i
    rw [Matrix.mul_apply]
    fin_cases a <;>
      simp [hUv, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  change |(Matrix.of ![(U v₁).ofLp, (U v₂).ofLp, (U v₃).ofLp]).det| =
    |(Matrix.of ![v₁.ofLp, v₂.ofLp, v₃.ofLp]).det|
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, abs_mul, hdetM, mul_one]

private lemma isClosed_tube_fin3 (δ : ℝ) (c v : Space 3) :
    IsClosed {x : Fin 3 → ℝ | ∃ t ∈ Icc (0 : ℝ) 1,
      dist (WithLp.toLp 2 x : Space 3) (c + t • v) ≤ δ} := by
  rw [← isSeqClosed_iff_isClosed]
  intro xn x hxn hlim
  choose tn htn_mem htn_dist using hxn
  obtain ⟨t, ht_mem, φ, hφ_mono, ht_lim⟩ := isCompact_Icc.tendsto_subseq htn_mem
  refine ⟨t, ht_mem, ?_⟩
  have hcont_toLp : Continuous (fun y : Fin 3 → ℝ => (WithLp.toLp 2 y : Space 3)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)
  have hx_lim : Filter.Tendsto (fun k => (WithLp.toLp 2 (xn (φ k)) : Space 3)) Filter.atTop
      (nhds (WithLp.toLp 2 x : Space 3)) :=
    (hcont_toLp.tendsto x).comp (hlim.comp hφ_mono.tendsto_atTop)
  have hseg_lim : Filter.Tendsto (fun k => c + tn (φ k) • v) Filter.atTop (nhds (c + t • v)) :=
    tendsto_const_nhds.add (ht_lim.smul tendsto_const_nhds)
  have hd_lim : Filter.Tendsto (fun k => dist (WithLp.toLp 2 (xn (φ k)) : Space 3)
      (c + tn (φ k) • v)) Filter.atTop (nhds (dist (WithLp.toLp 2 x : Space 3) (c + t • v))) :=
    hx_lim.dist hseg_lim
  exact le_of_tendsto hd_lim (Filter.Eventually.of_forall fun k => htn_dist (φ k))

private lemma interval_cover_unit {a : ℝ} (ha : 1 ≤ a) {y : ℝ} (hy : |y| ≤ a / 2) :
    ∃ j : Fin ⌈a⌉₊, |y - (-a / 2 + (j : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  have hK1 : 1 ≤ ⌈a⌉₊ := by
    have : 0 < ⌈a⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega
  have haK : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hyb := abs_le.mp hy
  let t : ℝ := y + a / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have htK : t ≤ (⌈a⌉₊ : ℝ) := by dsimp [t]; linarith
  by_cases hlt : t < (⌈a⌉₊ : ℝ)
  · have hfl : ⌊t⌋₊ < ⌈a⌉₊ := (Nat.floor_lt ht0).mpr hlt
    refine ⟨⟨⌊t⌋₊, hfl⟩, ?_⟩
    have hfl1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    dsimp [t] at hfl1 hfl2
    rw [abs_le]
    constructor <;> linarith
  · have ht_eq : t = (⌈a⌉₊ : ℝ) := le_antisymm htK (not_lt.mp hlt)
    refine ⟨⟨⌈a⌉₊ - 1, by omega⟩, ?_⟩
    have hcast : ((⌈a⌉₊ - 1 : ℕ) : ℝ) = (⌈a⌉₊ : ℝ) - 1 := by simpa using Nat.cast_sub hK1
    rw [hcast]
    dsimp [t] at ht_eq
    rw [abs_le]
    constructor <;> linarith

private lemma ceil_inv_le_two_div {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (⌈1 / a⌉₊ : ℝ) ≤ 2 / a := by
  have h1 : 1 ≤ 1 / a := (one_le_div ha0).mpr ha1
  have h2 : (⌈1 / a⌉₊ : ℝ) < 1 / a + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 2 / a = 1 / a + 1 / a := by ring
  linarith only [h1, h2, h3]

private lemma aniso_nrm_bounds {v0 v1 v2 s r : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hsq : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1)
    (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ s) (hv2 : |v2| ≤ r) :
    1 ≤ Real.sqrt (v0 ^ 2 + (v1 / s) ^ 2 + (v2 / r) ^ 2) ∧
    Real.sqrt (v0 ^ 2 + (v1 / s) ^ 2 + (v2 / r) ^ 2) ≤ Real.sqrt 3 := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
  have h1 : v1 ^ 2 ≤ (v1 / s) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs0)]
    exact mul_le_of_le_one_right (sq_nonneg v1) hs2
  have h2 : v2 ^ 2 ≤ (v2 / r) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hr0)]
    exact mul_le_of_le_one_right (sq_nonneg v2) hr2
  have hge1 : 1 ≤ v0 ^ 2 + (v1 / s) ^ 2 + (v2 / r) ^ 2 := by linarith only [hsq, h1, h2]
  have hw1 : |v1 / s| ≤ 1 := by rw [abs_div, abs_of_pos hs0, div_le_one hs0]; exact hv1
  have hw2 : |v2 / r| ≤ 1 := by rw [abs_div, abs_of_pos hr0, div_le_one hr0]; exact hv2
  have h0sq : v0 ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hv0]
  have h1sq : (v1 / s) ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hw1]
  have h2sq : (v2 / r) ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hw2]
  have hle3 : v0 ^ 2 + (v1 / s) ^ 2 + (v2 / r) ^ 2 ≤ 3 := by linarith only [h0sq, h1sq, h2sq]
  exact ⟨by simpa using Real.sqrt_le_sqrt hge1, Real.sqrt_le_sqrt hle3⟩

private lemma sum_mul_sum_mul_sum {α : Type*} [Fintype α] (f g h : α → ℝ≥0∞) :
    (∑ i : α, f i) * (∑ j : α, g j) * (∑ k : α, h k) =
    ∑ i : α, ∑ j : α, ∑ k : α, f i * g j * h k :=
  finset_sum_mul_sum_mul_sum Finset.univ Finset.univ Finset.univ f g h

private lemma final_aniso_algebra {ζ δ s r C₃ M N : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hr : 0 < r) (hC₃ : 0 < C₃)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hMN : M ≤ 4 * N / (s * r)) :
    (8 * δ ^ 3 * s * r) * (C₃ * (2 / (δ * r)) ^ ζ * M ^ ((3 : ℝ) / 2)) ≤
    64 * (2 : ℝ) ^ ζ * C₃ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) *
      δ ^ 3 * N ^ ((3 : ℝ) / 2) := by
  have hM_rpow : M ^ ((3 : ℝ) / 2) ≤ 8 * (s * r) ^ (-(3 : ℝ) / 2) * N ^ ((3 : ℝ) / 2) := by
    calc M ^ ((3 : ℝ) / 2)
        ≤ (4 * N / (s * r)) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow hM hMN (by norm_num)
      _ = ((4 : ℝ) * ((s * r)⁻¹ * N)) ^ ((3 : ℝ) / 2) := by congr 1; ring
      _ = (4 : ℝ) ^ ((3 : ℝ) / 2) * ((s * r)⁻¹ ^ ((3 : ℝ) / 2) * N ^ ((3 : ℝ) / 2)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) hN]
      _ = 8 * (s * r) ^ (-(3 : ℝ) / 2) * N ^ ((3 : ℝ) / 2) := by
          have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
            have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h22, ← Real.rpow_mul (by norm_num)]
            norm_num
          have hsr : (s * r)⁻¹ ^ ((3 : ℝ) / 2) = (s * r) ^ (-(3 : ℝ) / 2) := by
            rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 1; ring
          rw [h4, hsr]; ring
  have hR_pow : (2 / (δ * r)) ^ ζ = (2 : ℝ) ^ ζ * (1 / (δ * r)) ^ ζ := by
    rw [show 2 / (δ * r) = 2 * (1 / (δ * r)) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  have hsr_comb : (s * r) * (s * r) ^ (-(3 : ℝ) / 2) = (s * r) ^ (-(1 : ℝ) / 2) := by
    have hpos : 0 < s * r := mul_pos hs hr
    calc (s * r) * (s * r) ^ (-(3 : ℝ) / 2)
        = (s * r) ^ (1 : ℝ) * (s * r) ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
      _ = (s * r) ^ ((1 : ℝ) + (-(3 : ℝ) / 2)) := (Real.rpow_add hpos _ _).symm
      _ = (s * r) ^ (-(1 : ℝ) / 2) := by congr 1; norm_num
  rw [hR_pow]
  have h1 : (8 * δ ^ 3 * s * r) * (C₃ * ((2 : ℝ) ^ ζ * (1 / (δ * r)) ^ ζ) * M ^ ((3 : ℝ) / 2)) ≤
      (8 * δ ^ 3 * s * r) * (C₃ * ((2 : ℝ) ^ ζ * (1 / (δ * r)) ^ ζ) *
        (8 * (s * r) ^ (-(3 : ℝ) / 2) * N ^ ((3 : ℝ) / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_rpow (by positivity)) (by positivity)
  have h2 : (8 * δ ^ 3 * s * r) * (C₃ * ((2 : ℝ) ^ ζ * (1 / (δ * r)) ^ ζ) *
      (8 * (s * r) ^ (-(3 : ℝ) / 2) * N ^ ((3 : ℝ) / 2))) =
      64 * (2 : ℝ) ^ ζ * C₃ * (1 / (δ * r)) ^ ζ *
      ((s * r) * (s * r) ^ (-(3 : ℝ) / 2)) * δ ^ 3 * N ^ ((3 : ℝ) / 2) := by ring
  rw [h2, hsr_comb] at h1
  exact h1

theorem solution_H1 : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ζ hζ c₀ hc₀
  have hc₁ : 0 < c₀ / 6 := by linarith
  obtain ⟨C₃, hC₃, hMK⟩ := general_multilinear_kakeya hζ hc₁
  refine ⟨64 * (2 : ℝ) ^ ζ * C₃, by positivity, ?_⟩
  intro δ s r hδpos hδle1 hrpos hrles hsle1 U T hTbd hTdir
  have hspos : 0 < s := lt_of_lt_of_le hrpos hrles
  have hrle1 : r ≤ 1 := hrles.trans hsle1
  let tb (p : Direction 3 × Space 3) : Set (Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let tbU (p : Direction 3 × Space 3) : Set (Fin 3 → ℝ) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1,
      dist (WithLp.toLp 2 x : Space 3) (U p.2 + t • U (p.1 : Space 3)) ≤ δ}
  let eU : Space 3 ≃ᵐ (Fin 3 → ℝ) :=
    U.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp_eU : MeasurePreserving eU volume volume := by
    change MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ∘ U) volume volume
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).comp
      U.measurePreserving
  have htb_iff : ∀ (p : Direction 3 × Space 3) (y : Space 3), y ∈ tb p ↔ eU y ∈ tbU p := by
    intro p y
    dsimp [tb, tbU, eU]
    constructor <;> rintro ⟨t, ht, hdist⟩ <;> refine ⟨t, ht, ?_⟩
    · have h := U.isometry.dist_eq y (p.2 + t • (p.1 : Space 3))
      rw [map_add, map_smul] at h
      simpa [h, WithLp.toLp_ofLp] using hdist
    · have h := U.isometry.dist_eq y (p.2 + t • (p.1 : Space 3))
      rw [map_add, map_smul] at h
      simpa [h, WithLp.toLp_ofLp] using hdist
  let F_fin3 : (Fin 3 → ℝ) → ℝ≥0∞ := fun x =>
    (∑ p ∈ T, ∑ q ∈ T, ∑ w ∈ T,
      if c₀ * s * r ≤ |Matrix.det ![(U (p.1 : Space 3)).ofLp, (U (q.1 : Space 3)).ofLp,
        (U (w.1 : Space 3)).ofLp]|
      then (tbU p).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
           (tbU q).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x *
           (tbU w).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) x
      else 0) ^ ((1 : ℝ) / 2)
  have hF_meas : Measurable F_fin3 := by
    dsimp [F_fin3]
    refine (Finset.measurable_sum T fun p _ => Finset.measurable_sum T fun q _ =>
      Finset.measurable_sum T fun w _ => ?_).pow_const _
    split_ifs
    · exact ((measurable_const.indicator (isClosed_tube_fin3 δ (U p.2) (U p.1)).measurableSet).mul
        (measurable_const.indicator (isClosed_tube_fin3 δ (U q.2) (U q.1)).measurableSet)).mul
        (measurable_const.indicator (isClosed_tube_fin3 δ (U w.2) (U w.1)).measurableSet)
    · exact measurable_const
  have hstep_iso :
      ∫⁻ x : Space 3, (∑ p ∈ T, ∑ q ∈ T, ∑ w ∈ T,
        if c₀ * s * r ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
        then (tb p).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tb q).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tb w).indicator (1 : Space 3 → ℝ≥0∞) x
        else 0) ^ ((1 : ℝ) / 2) =
      ∫⁻ x : Fin 3 → ℝ, F_fin3 x := by
    have h1 := hmp_eU.lintegral_comp_emb eU.measurableEmbedding F_fin3
    rw [← h1]
    congr 1
    ext y
    dsimp [F_fin3]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun w _ => ?_
    have hdet := abs_det_linearIsometryEquiv U (p.1 : Space 3) (q.1 : Space 3) (w.1 : Space 3)
    rw [hdet]
    split_ifs
    · have hind : ∀ p : Direction 3 × Space 3,
          (tb p).indicator (1 : Space 3 → ℝ≥0∞) y =
          (tbU p).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (eU y) := fun p => by
        by_cases h : y ∈ tb p
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((htb_iff p y).mp h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (htb_iff p y).mpr h)]
      rw [hind p, hind q, hind w]
    · rfl
  rw [hstep_iso]
  -- Anisotropic diagonal matrix D = diag(2*δ, 2*δ*s, 2*δ*r)
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2 * δ, 2 * δ * s, 2 * δ * r]
  have hD_det : D.det = 8 * δ ^ 3 * s * r := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    ring
  have hD_det_pos : 0 < D.det := by rw [hD_det]; positivity
  rw [lintegral_comp_matrix_mulVec hD_det_pos.ne' hF_meas, abs_of_pos hD_det_pos, hD_det]
  -- Set up plank slicing parameters
  let R : ℝ := 2 / (δ * r)
  have hR1 : 1 ≤ R := by
    dsimp [R]
    rw [one_le_div (mul_pos hδpos hrpos)]
    nlinarith
  let BoxR : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 => Icc (-R) R)
  have hBoxR_meas : MeasurableSet BoxR := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  -- Support of F_fin3 (D.mulVec z) lies in BoxR
  have hD_mulVec : ∀ z : Fin 3 → ℝ,
      D.mulVec z 0 = 2 * δ * z 0 ∧
      D.mulVec z 1 = 2 * δ * s * z 1 ∧
      D.mulVec z 2 = 2 * δ * r * z 2 := by
    intro z
    simp [D, Matrix.mulVec_diagonal]
  have hsupp_tbU : ∀ (p : Direction 3 × Space 3), p ∈ T → ∀ z : Fin 3 → ℝ,
      D.mulVec z ∈ tbU p → z ∈ BoxR := by
    intro p hp z ⟨t, ht, hdist⟩
    have hv1 : ‖U (p.1 : Space 3)‖ = 1 := by
      rw [U.norm_map]
      exact mem_sphere_zero_iff_norm.mp p.1.2
    have hc2 : ‖U p.2‖ ≤ 2 := by
      rw [U.norm_map]
      exact hTbd p hp
    have hnorm : ‖(WithLp.toLp 2 (D.mulVec z) : Space 3)‖ ≤ 4 := by
      have h1 : ‖(WithLp.toLp 2 (D.mulVec z) : Space 3)‖ ≤
          dist (WithLp.toLp 2 (D.mulVec z) : Space 3) (U p.2 + t • U (p.1 : Space 3)) +
          ‖U p.2 + t • U (p.1 : Space 3)‖ := by
        simpa [dist_eq_norm] using norm_le_norm_sub_add
          (WithLp.toLp 2 (D.mulVec z) : Space 3) (U p.2 + t • U (p.1 : Space 3))
      have h2 : ‖U p.2 + t • U (p.1 : Space 3)‖ ≤ 3 := by
        calc ‖U p.2 + t • U (p.1 : Space 3)‖
            ≤ ‖U p.2‖ + ‖t • U (p.1 : Space 3)‖ := norm_add_le _ _
          _ = ‖U p.2‖ + |t| * ‖U (p.1 : Space 3)‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 2 + 1 * 1 := by
              have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
              rw [hv1]; linarith
          _ = 3 := by norm_num
      linarith
    have hcoord : ∀ j : Fin 3, |D.mulVec z j| ≤ 4 := fun j => by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp 2 (D.mulVec z) : Space 3) j).trans hnorm
    intro j _
    rw [Set.mem_Icc, ← abs_le]
    have hDz := hD_mulVec z
    fin_cases j
    · change |z 0| ≤ R
      have h0 := hcoord 0
      rw [hDz.1, abs_mul, abs_of_pos (by positivity)] at h0
      have hle : |z 0| ≤ 2 / δ := by rw [le_div_iff₀ hδpos]; linarith
      have hdiv : 2 / δ ≤ 2 / (δ * r) := by
        rw [div_le_div_iff₀ hδpos (mul_pos hδpos hrpos)]
        nlinarith
      exact hle.trans hdiv
    · change |z 1| ≤ R
      have h1 := hcoord 1
      rw [hDz.2.1, abs_mul, abs_of_pos (by positivity)] at h1
      have hle : |z 1| ≤ 2 / (δ * s) := by rw [le_div_iff₀ (mul_pos hδpos hspos)]; linarith
      have hdiv : 2 / (δ * s) ≤ 2 / (δ * r) := by
        rw [div_le_div_iff₀ (mul_pos hδpos hspos) (mul_pos hδpos hrpos)]
        nlinarith
      exact hle.trans hdiv
    · change |z 2| ≤ R
      have h2 := hcoord 2
      rw [hDz.2.2, abs_mul, abs_of_pos (by positivity)] at h2
      rw [le_div_iff₀ (mul_pos hδpos hrpos)]
      linarith
  have hsupp_F : ∫⁻ z : Fin 3 → ℝ, F_fin3 (D.mulVec z) =
      ∫⁻ z in BoxR, F_fin3 (D.mulVec z) := by
    rw [← lintegral_indicator hBoxR_meas]
    congr 1
    ext z
    by_cases hz : z ∈ BoxR
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      dsimp [F_fin3]
      have hsum0 : (∑ p ∈ T, ∑ q ∈ T, ∑ w ∈ T,
          if c₀ * s * r ≤ |Matrix.det ![(U (p.1 : Space 3)).ofLp, (U (q.1 : Space 3)).ofLp,
            (U (w.1 : Space 3)).ofLp]|
          then (tbU p).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z) *
               (tbU q).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z) *
               (tbU w).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ =>
          Finset.sum_eq_zero fun w _ => ?_
        split_ifs
        · have hnot : D.mulVec z ∉ tbU p := fun hm => hz (hsupp_tbU p hp z hm)
          simp [Set.indicator_of_notMem hnot]
        · rfl
      rw [hsum0]
      simp
  rw [hsupp_F]
  -- Define plank-sliced infinite tubes indexed by ι = {p // p ∈ T} × Fin K₁ × Fin K₂
  let K₁ : ℕ := ⌈1 / s⌉₊
  let K₂ : ℕ := ⌈1 / r⌉₊
  have h1s : 1 ≤ 1 / s := (one_le_div hspos).mpr hsle1
  have h1r : 1 ≤ 1 / r := (one_le_div hrpos).mpr hrle1
  have hK₁_le : (K₁ : ℝ) ≤ 2 / s := ceil_inv_le_two_div hspos hsle1
  have hK₂_le : (K₂ : ℝ) ≤ 2 / r := ceil_inv_le_two_div hrpos hrle1
  let wVec (p : Direction 3 × Space 3) : Fin 3 → ℝ :=
    ![(U (p.1 : Space 3)).ofLp 0, (U (p.1 : Space 3)).ofLp 1 / s, (U (p.1 : Space 3)).ofLp 2 / r]
  let nrm (p : Direction 3 × Space 3) : ℝ :=
    Real.sqrt ((wVec p 0) ^ 2 + (wVec p 1) ^ 2 + (wVec p 2) ^ 2)
  have hnrm_bounds : ∀ p ∈ T, 1 ≤ nrm p ∧ nrm p ≤ Real.sqrt 3 := by
    intro p hp
    have hU1 : ‖U (p.1 : Space 3)‖ = 1 := by
      rw [U.norm_map]
      exact mem_sphere_zero_iff_norm.mp p.1.2
    have hsq_sum : (U (p.1 : Space 3)).ofLp 0 ^ 2 + (U (p.1 : Space 3)).ofLp 1 ^ 2 +
        (U (p.1 : Space 3)).ofLp 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (U (p.1 : Space 3))
      rw [hU1, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hdir := hTdir p hp
    have h0 : |(U (p.1 : Space 3)).ofLp 0| ≤ 1 := by
      simpa [hU1, Real.norm_eq_abs] using PiLp.norm_apply_le (U (p.1 : Space 3)) 0
    have hb := aniso_nrm_bounds hspos hsle1 hrpos hrle1 hsq_sum h0 hdir.1 hdir.2
    simpa [nrm, wVec] using hb
  let ι := {p // p ∈ T} × Fin K₁ × Fin K₂
  let uDir : ι → Fin 3 → ℝ := fun idx => (1 / nrm idx.1.1) • wVec idx.1.1
  let aPos : ι → Fin 3 → ℝ := fun idx =>
    ![(U idx.1.1.2).ofLp 0 / (2 * δ),
      (U idx.1.1.2).ofLp 1 / (2 * δ * s) + (-(1 / s) / 2 + (idx.2.1 : ℝ) + 1 / 2),
      (U idx.1.1.2).ofLp 2 / (2 * δ * r) + (-(1 / r) / 2 + (idx.2.2 : ℝ) + 1 / 2)]
  have huDir_le1 : ∀ idx : ι, ∀ j : Fin 3, |uDir idx j| ≤ 1 := by
    intro idx j
    have hn := (hnrm_bounds idx.1.1 idx.1.2).1
    have hn_pos : 0 < nrm idx.1.1 := by linarith only [hn]
    have hw_le : |wVec idx.1.1 j| ≤ 1 := by
      have hdir := hTdir idx.1.1 idx.1.2
      have hU1 : ‖U (idx.1.1.1 : Space 3)‖ = 1 := by
        rw [U.norm_map]
        exact mem_sphere_zero_iff_norm.mp idx.1.1.1.2
      fin_cases j
      · change |wVec idx.1.1 0| ≤ 1
        simpa [wVec, hU1, Real.norm_eq_abs] using PiLp.norm_apply_le (U (idx.1.1.1 : Space 3)) 0
      · change |wVec idx.1.1 1| ≤ 1
        simp only [wVec, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_div, abs_of_pos hspos, div_le_one hspos]; exact hdir.1
      · change |wVec idx.1.1 2| ≤ 1
        simp only [wVec, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [abs_div, abs_of_pos hrpos, div_le_one hrpos]; exact hdir.2
    dsimp [uDir]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc 1 / nrm idx.1.1 * |wVec idx.1.1 j|
        ≤ 1 / 1 * 1 := mul_le_mul (one_div_le_one_div_of_le one_pos hn) hw_le (abs_nonneg _)
          (by norm_num)
      _ = 1 := by norm_num
  have hdet_uDir : ∀ (p q w : {x // x ∈ T}) (j₁ j₂ j₃ : Fin K₁ × Fin K₂),
      c₀ * s * r ≤ |Matrix.det ![(U (p.1.1 : Space 3)).ofLp, (U (q.1.1 : Space 3)).ofLp,
        (U (w.1.1 : Space 3)).ofLp]| →
      c₀ / 6 ≤ |(Matrix.of ![uDir (p, j₁), uDir (q, j₂), uDir (w, j₃)]).det| := by
    intro p q w j₁ j₂ j₃ hge
    have hnp := hnrm_bounds p.1 p.2
    have hnq := hnrm_bounds q.1 q.2
    have hnw := hnrm_bounds w.1 w.2
    have hnp_pos : 0 < nrm p.1 := by linarith only [hnp.1]
    have hnq_pos : 0 < nrm q.1 := by linarith only [hnq.1]
    have hnw_pos : 0 < nrm w.1 := by linarith only [hnw.1]
    have hdet_eq :
        (Matrix.of ![uDir (p, j₁), uDir (q, j₂), uDir (w, j₃)]).det =
        Matrix.det ![(U (p.1.1 : Space 3)).ofLp, (U (q.1.1 : Space 3)).ofLp,
          (U (w.1.1 : Space 3)).ofLp] / (nrm p.1 * nrm q.1 * nrm w.1 * s * r) := by
      rw [Matrix.det_fin_three (Matrix.of ![uDir (p, j₁), uDir (q, j₂), uDir (w, j₃)]),
          Matrix.det_fin_three (A := ![(U (p.1.1 : Space 3)).ofLp, (U (q.1.1 : Space 3)).ofLp,
            (U (w.1.1 : Space 3)).ofLp])]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, uDir, wVec, Pi.smul_apply, smul_eq_mul]
      field_simp [hnp_pos.ne', hnq_pos.ne', hnw_pos.ne', hspos.ne', hrpos.ne']
    have hdenom_pos : 0 < nrm p.1 * nrm q.1 * nrm w.1 * s * r :=
      mul_pos (mul_pos (mul_pos (mul_pos hnp_pos hnq_pos) hnw_pos) hspos) hrpos
    rw [hdet_eq, abs_div, abs_of_pos hdenom_pos]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hnprod : nrm p.1 * nrm q.1 * nrm w.1 ≤ 6 := by
      have h1 : nrm p.1 * nrm q.1 * nrm w.1 ≤ Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 3 :=
        mul_le_mul (mul_le_mul hnp.2 hnq.2 hnq_pos.le (Real.sqrt_nonneg 3)) hnw.2 hnw_pos.le
          (mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 3))
      have h2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      rw [h2] at h1
      linarith only [h1, hsqrt3]
    rw [div_le_div_iff₀ (by norm_num) hdenom_pos]
    have hcsr_nn : 0 ≤ c₀ * s * r := mul_nonneg (mul_nonneg hc₀.le hspos.le) hrpos.le
    have h1 : nrm p.1 * nrm q.1 * nrm w.1 * (c₀ * s * r) ≤ 6 * (c₀ * s * r) :=
      mul_le_mul_of_nonneg_right hnprod hcsr_nn
    have h2 : c₀ * (nrm p.1 * nrm q.1 * nrm w.1 * s * r) =
        nrm p.1 * nrm q.1 * nrm w.1 * (c₀ * s * r) := by ring
    linarith only [h1, h2, hge]
  have hcover_tbU : ∀ (p : {x // x ∈ T}) (z : Fin 3 → ℝ),
      (tbU p.1).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z) ≤
      ∑ j : Fin K₁ × Fin K₂, (itube (uDir (p, j)) (aPos (p, j))).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z := by
    intro p z
    by_cases hmem : D.mulVec z ∈ tbU p.1
    · rw [Set.indicator_of_mem hmem]
      rcases hmem with ⟨t, _, hdist⟩
      have hcoord : ∀ k : Fin 3, |D.mulVec z k - ((U p.1.2).ofLp k + t * (U (p.1.1 : Space 3)).ofLp k)| ≤ δ := by
        intro k
        have h := PiLp.norm_apply_le ((WithLp.toLp 2 (D.mulVec z) : Space 3) - (U p.1.2 + t • U (p.1.1 : Space 3))) k
        rw [← dist_eq_norm] at h
        simpa [Real.norm_eq_abs] using h.trans hdist
      have hDz := hD_mulVec z
      have h2ds : 0 < 2 * δ * s := mul_pos (mul_pos two_pos hδpos) hspos
      have h2dr : 0 < 2 * δ * r := mul_pos (mul_pos two_pos hδpos) hrpos
      have hy1 : |(D.mulVec z 1 - ((U p.1.2).ofLp 1 + t * (U (p.1.1 : Space 3)).ofLp 1)) / (2 * δ * s)| ≤
          (1 / s) / 2 := by
        rw [abs_div, abs_of_pos h2ds, div_le_iff₀ h2ds]
        have h1 := hcoord 1
        have heq : (1 / s) / 2 * (2 * δ * s) = δ := by field_simp [hspos.ne']
        linarith only [h1, heq]
      have hy2 : |(D.mulVec z 2 - ((U p.1.2).ofLp 2 + t * (U (p.1.1 : Space 3)).ofLp 2)) / (2 * δ * r)| ≤
          (1 / r) / 2 := by
        rw [abs_div, abs_of_pos h2dr, div_le_iff₀ h2dr]
        have h2 := hcoord 2
        have heq : (1 / r) / 2 * (2 * δ * r) = δ := by field_simp [hrpos.ne']
        linarith only [h2, heq]
      obtain ⟨j₁, hj₁⟩ := interval_cover_unit h1s hy1
      obtain ⟨j₂, hj₂⟩ := interval_cover_unit h1r hy2
      have hzin : z ∈ itube (uDir (p, (j₁, j₂))) (aPos (p, (j₁, j₂))) := by
        have hnp_pos : 0 < nrm p.1 := by linarith only [(hnrm_bounds p.1 p.2).1]
        refine ⟨t * nrm p.1 / (2 * δ), fun k => ?_⟩
        fin_cases k
        · change |z 0 - (aPos (p, (j₁, j₂)) 0 + t * nrm p.1 / (2 * δ) * uDir (p, (j₁, j₂)) 0)| ≤ 1
          have hsub : z 0 - (aPos (p, (j₁, j₂)) 0 + t * nrm p.1 / (2 * δ) * uDir (p, (j₁, j₂)) 0) =
              (D.mulVec z 0 - ((U p.1.2).ofLp 0 + t * (U (p.1.1 : Space 3)).ofLp 0)) / (2 * δ) := by
            simp only [aPos, uDir, wVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
            rw [hDz.1]
            field_simp [hδpos.ne', hnp_pos.ne']
          rw [hsub, abs_div, abs_of_pos (mul_pos two_pos hδpos), div_le_one (mul_pos two_pos hδpos)]
          linarith only [hcoord 0, hδpos]
        · change |z 1 - (aPos (p, (j₁, j₂)) 1 + t * nrm p.1 / (2 * δ) * uDir (p, (j₁, j₂)) 1)| ≤ 1
          have hsub : z 1 - (aPos (p, (j₁, j₂)) 1 + t * nrm p.1 / (2 * δ) * uDir (p, (j₁, j₂)) 1) =
              (D.mulVec z 1 - ((U p.1.2).ofLp 1 + t * (U (p.1.1 : Space 3)).ofLp 1)) / (2 * δ * s) -
              (-(1 / s) / 2 + (j₁ : ℝ) + 1 / 2) := by
            simp only [aPos, uDir, wVec, Pi.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [hDz.2.1]
            field_simp [hδpos.ne', hspos.ne', hnp_pos.ne']
            ring
          rw [hsub]
          linarith only [hj₁]
        · change |z 2 - (aPos (p, (j₁, j₂)) 2 + t * nrm p.1 / (2 * δ) * uDir (p, (j₁, j₂)) 2)| ≤ 1
          have hsub : z 2 - (aPos (p, (j₁, j₂)) 2 + t * nrm p.1 / (2 * δ) * uDir (p, (j₁, j₂)) 2) =
              (D.mulVec z 2 - ((U p.1.2).ofLp 2 + t * (U (p.1.1 : Space 3)).ofLp 2)) / (2 * δ * r) -
              (-(1 / r) / 2 + (j₂ : ℝ) + 1 / 2) := by
            simp only [aPos, uDir, wVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
            rw [hDz.2.2]
            field_simp [hδpos.ne', hrpos.ne', hnp_pos.ne']
            ring
          rw [hsub]
          linarith only [hj₂]
      change (1 : ℝ≥0∞) ≤ _
      calc (1 : ℝ≥0∞)
          = (itube (uDir (p, (j₁, j₂))) (aPos (p, (j₁, j₂)))).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z := by
            rw [Set.indicator_of_mem hzin]; rfl
        _ ≤ ∑ j : Fin K₁ × Fin K₂,
              (itube (uDir (p, j)) (aPos (p, j))).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z :=
            Finset.single_le_sum
              (f := fun j : Fin K₁ × Fin K₂ =>
                (itube (uDir (p, j)) (aPos (p, j))).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z)
              (fun _ _ => zero_le) (Finset.mem_univ (j₁, j₂))
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  have hpt_plank : ∀ z : Fin 3 → ℝ,
      F_fin3 (D.mulVec z) ≤
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if c₀ / 6 ≤ |(Matrix.of ![uDir i, uDir j, uDir k]).det|
        then (itube (uDir i) (aPos i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z *
             (itube (uDir j) (aPos j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z *
             (itube (uDir k) (aPos k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z
        else 0) ^ ((1 : ℝ) / 2) := by
    intro z
    dsimp [F_fin3]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← Finset.sum_coe_sort T]
    simp_rw [← Finset.sum_coe_sort T]
    have hsplit : ∀ (f : ι → ι → ι → ℝ≥0∞),
        (∑ i : ι, ∑ j : ι, ∑ k : ι, f i j k) =
        ∑ p : {x // x ∈ T}, ∑ q : {x // x ∈ T}, ∑ w : {x // x ∈ T},
          ∑ j₁ : Fin K₁ × Fin K₂, ∑ j₂ : Fin K₁ × Fin K₂, ∑ j₃ : Fin K₁ × Fin K₂,
            f (p, j₁) (q, j₂) (w, j₃) := by
      intro f
      have h1 : ∀ (g : ι → ℝ≥0∞), (∑ i : ι, g i) =
          ∑ p : {x // x ∈ T}, ∑ j : Fin K₁ × Fin K₂, g (p, j) := fun g =>
        Fintype.sum_prod_type g
      rw [h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hswap : ∀ j₁ : Fin K₁ × Fin K₂,
          (∑ j₂ : Fin K₁ × Fin K₂, ∑ w : {x // x ∈ T}, ∑ j₃ : Fin K₁ × Fin K₂,
            f (p, j₁) (q, j₂) (w, j₃)) =
          ∑ w : {x // x ∈ T}, ∑ j₂ : Fin K₁ × Fin K₂, ∑ j₃ : Fin K₁ × Fin K₂,
            f (p, j₁) (q, j₂) (w, j₃) := fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
    rw [hsplit]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      Finset.sum_le_sum fun w _ => ?_
    split_ifs with hdet
    · calc (tbU p.1).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z) *
            (tbU q.1).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z) *
            (tbU w.1).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (D.mulVec z)
          ≤ (∑ j₁ : Fin K₁ × Fin K₂, (itube (uDir (p, j₁)) (aPos (p, j₁))).indicator 1 z) *
            (∑ j₂ : Fin K₁ × Fin K₂, (itube (uDir (q, j₂)) (aPos (q, j₂))).indicator 1 z) *
            (∑ j₃ : Fin K₁ × Fin K₂, (itube (uDir (w, j₃)) (aPos (w, j₃))).indicator 1 z) :=
            mul_le_mul' (mul_le_mul' (hcover_tbU p z) (hcover_tbU q z)) (hcover_tbU w z)
        _ = ∑ j₁ : Fin K₁ × Fin K₂, ∑ j₂ : Fin K₁ × Fin K₂, ∑ j₃ : Fin K₁ × Fin K₂,
              (itube (uDir (p, j₁)) (aPos (p, j₁))).indicator 1 z *
              (itube (uDir (q, j₂)) (aPos (q, j₂))).indicator 1 z *
              (itube (uDir (w, j₃)) (aPos (w, j₃))).indicator 1 z :=
            sum_mul_sum_mul_sum _ _ _
        _ ≤ _ := by
            refine Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
              Finset.sum_le_sum fun j₃ _ => ?_
            rw [if_pos (hdet_uDir p q w j₁ j₂ j₃ hdet)]
    · exact zero_le
  have hbound_MK := hMK R hR1 uDir aPos huDir_le1
  have hcard_ι : (Fintype.card ι : ℝ) ≤ 4 * (T.card : ℝ) / (s * r) := by
    have hcard_eq : (Fintype.card ι : ℝ) = (T.card : ℝ) * ((K₁ : ℝ) * (K₂ : ℝ)) := by
      simp only [ι, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
    rw [hcard_eq]
    have h1 := mul_le_mul hK₁_le hK₂_le (Nat.cast_nonneg _) (div_nonneg (by norm_num) hspos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T.card)
    refine h2.trans_eq ?_
    rw [div_mul_div_comm, mul_div_assoc', show (2 : ℝ) * 2 = 4 by norm_num, mul_comm (T.card : ℝ) 4]
  have h8_nn : 0 ≤ 8 * δ ^ 3 * s * r :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hδpos.le 3)) hspos.le) hrpos.le
  calc ENNReal.ofReal (8 * δ ^ 3 * s * r) * ∫⁻ z in BoxR, F_fin3 (D.mulVec z)
      ≤ ENNReal.ofReal (8 * δ ^ 3 * s * r) *
          ∫⁻ z in BoxR, (∑ i : ι, ∑ j : ι, ∑ k : ι,
            if c₀ / 6 ≤ |(Matrix.of ![uDir i, uDir j, uDir k]).det|
            then (itube (uDir i) (aPos i)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z *
                 (itube (uDir j) (aPos j)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z *
                 (itube (uDir k) (aPos k)).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) z
            else 0) ^ ((1 : ℝ) / 2) :=
        mul_le_mul' le_rfl (setLIntegral_mono' hBoxR_meas fun z _ => hpt_plank z)
    _ ≤ ENNReal.ofReal (8 * δ ^ 3 * s * r) *
          ENNReal.ofReal (C₃ * R ^ ζ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul' le_rfl hbound_MK
    _ = ENNReal.ofReal ((8 * δ ^ 3 * s * r) * (C₃ * R ^ ζ * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 2))) := by
        rw [← ENNReal.ofReal_mul h8_nn]
    _ ≤ ENNReal.ofReal (64 * (2 : ℝ) ^ ζ * C₃ * (1 / (δ * r)) ^ ζ *
          (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3 * (T.card : ℝ) ^ ((3 : ℝ) / 2)) :=
        ENNReal.ofReal_le_ofReal (final_aniso_algebra hδpos hspos hrpos hC₃
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcard_ι)

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.solution_H1
