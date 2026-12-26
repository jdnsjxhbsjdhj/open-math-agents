import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private abbrev tube (d : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}

private abbrev prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) : Set (Space 3) :=
  (fun z : Space 3 => U z + x₀) ''
    {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}

private lemma image_add_right_eq_preimage (v : Space 3) (S : Set (Space 3)) :
    (fun x : Space 3 => x + v) '' S = (fun x : Space 3 => x + (-v)) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_assoc] using hy
  · intro hx
    refine ⟨x + (-v), hx, ?_⟩
    simp [add_assoc]

private lemma measurableSet_image_add_right (v : Space 3) {S : Set (Space 3)}
    (hS : MeasurableSet S) : MeasurableSet ((fun x : Space 3 => x + v) '' S) := by
  rw [image_add_right_eq_preimage]
  exact hS.preimage (measurable_id.add_const (-v))

private lemma volume_image_add_right (v : Space 3) (S : Set (Space 3)) :
    volume ((fun x : Space 3 => x + v) '' S) = volume S := by
  rw [image_add_right_eq_preimage]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (-v)) volume volume :=
    measurePreserving_add_right volume (-v)
  exact hmp.measure_preimage_equiv S

private lemma volume_image_linearIsometryEquiv (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (S : Set (Space 3)) :
    volume (U '' S) = volume S := by
  have heq : U '' S = U.symm.toHomeomorph.toMeasurableEquiv ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨U.symm x, hx, U.apply_symm_apply x⟩
  rw [heq]
  have hmp : MeasurePreserving U.symm.toHomeomorph.toMeasurableEquiv volume volume :=
    U.symm.measurePreserving
  exact hmp.measure_preimage_equiv S

private lemma volume_box_Icc (a₀ a₁ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    volume ({z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
      ENNReal.ofReal (a₀ * a₁ * a₂) := by
  let a : Fin 3 → ℝ := fun i => match i with | 0 => a₀ | 1 => a₁ | 2 => a₂
  have hset :
      ({z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (Icc (0 : Fin 3 → ℝ) a) := by
    ext z
    constructor
    · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      constructor
      · intro i; fin_cases i <;> assumption
      · intro i; fin_cases i <;> assumption
    · rintro ⟨hl, hu⟩
      exact ⟨⟨hl 0, hu 0⟩, ⟨hl 1, hu 1⟩, ⟨hl 2, hu 2⟩⟩
  rw [hset]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmp.measure_preimage_equiv, Real.volume_Icc_pi, Fin.prod_univ_three]
  simp only [Pi.zero_apply, sub_zero, a]
  rw [← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_mul (mul_nonneg ha₀ ha₁)]

private lemma volume_prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    (a₀ a₁ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    volume (prism U x₀ a₀ a₁ a₂) = ENNReal.ofReal (a₀ * a₁ * a₂) := by
  have heq : prism U x₀ a₀ a₁ a₂ =
      (fun y : Space 3 => y + x₀) '' (U '' {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨U z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [heq, volume_image_add_right, volume_image_linearIsometryEquiv,
    volume_box_Icc a₀ a₁ a₂ ha₀ ha₁ ha₂]

private lemma volume_cube_Ico (c : Space 3) (r : ℝ) (hr : 0 ≤ r) :
    volume {x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)} =
      ENNReal.ofReal ((2 * r) ^ 3) := by
  have hset :
      ({x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)}) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin 3 => Ico (c i - r) (c i + r)) := by
    ext x
    simp [Set.mem_pi]
  rw [hset]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [hmp.measure_preimage_equiv, Real.volume_pi_Ico, Fin.prod_univ_three]
  have hsub : ∀ i : Fin 3, c i + r - (c i - r) = 2 * r := fun i => by ring
  simp only [hsub]
  have h2r : 0 ≤ 2 * r := by linarith
  rw [← ENNReal.ofReal_mul h2r, ← ENNReal.ofReal_mul (mul_nonneg h2r h2r)]
  congr 1
  ring

private lemma measurableSet_cube_Ico (c : Space 3) (r : ℝ) :
    MeasurableSet {x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)} := by
  have hset :
      ({x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (c i - r) (c i + r)}) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin 3 => Ico (c i - r) (c i + r)) := by
    ext x
    simp [Set.mem_pi]
  rw [hset]
  refine (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage ?_
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

private lemma tube_translate (δ : ℝ) (p : Direction 3 × Space 3) (v : Space 3) :
    tube δ (p.1, p.2 + v) = (fun x : Space 3 => x + v) '' tube δ p := by
  ext x
  constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨x - v, ⟨t, ht, ?_⟩, sub_add_cancel x v⟩
    have h1 : x - v - (p.2 + t • (p.1 : Space 3)) = x - (p.2 + v + t • (p.1 : Space 3)) := by abel
    simpa [dist_eq_norm, h1] using hdist
  · rintro ⟨y, ⟨t, ht, hdist⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    have h1 : y + v - (p.2 + v + t • (p.1 : Space 3)) = y - (p.2 + t • (p.1 : Space 3)) := by abel
    simpa [dist_eq_norm, h1] using hdist

private lemma tube_translate_subset_prism_iff (δ : ℝ) (p : Direction 3 × Space 3) (v : Space 3)
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) :
    tube δ (p.1, p.2 + v) ⊆ prism U x₀ a₀ a₁ a₂ ↔
      tube δ p ⊆ prism U (x₀ - v) a₀ a₁ a₂ := by
  rw [tube_translate]
  constructor
  · intro h y hy
    have hy' : y + v ∈ prism U x₀ a₀ a₁ a₂ := h ⟨y, hy, rfl⟩
    rcases hy' with ⟨z, hz, hzeq⟩
    refine ⟨z, hz, ?_⟩
    have := congrArg (fun w : Space 3 => w - v) hzeq
    simpa [sub_eq_add_neg, add_assoc] using this
  · rintro h _ ⟨y, hy, rfl⟩
    rcases h hy with ⟨z, hz, hzeq⟩
    refine ⟨z, hz, ?_⟩
    have := congrArg (fun w : Space 3 => w + v) hzeq
    simpa [sub_eq_add_neg, add_assoc] using this

private lemma mem_prism_iff (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    (a₀ a₁ a₂ : ℝ) (x : Space 3) :
    x ∈ prism U x₀ a₀ a₁ a₂ ↔
      U.symm (x - x₀) 0 ∈ Icc 0 a₀ ∧
      U.symm (x - x₀) 1 ∈ Icc 0 a₁ ∧
      U.symm (x - x₀) 2 ∈ Icc 0 a₂ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : U.symm (U z + x₀ - x₀) = z := by simp
    rwa [h]
  · intro h
    refine ⟨U.symm (x - x₀), h, ?_⟩
    simp

private lemma norm_sq_space3 (x : Space 3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : Space 3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private noncomputable def gridPt (N : ℕ) (k : Fin 3 → Fin N) : Space 3 :=
  WithLp.toLp 2 fun i : Fin 3 => -(1 / 2 : ℝ) + ((k i : ℝ) + 1 / 2) / (N : ℝ)

private lemma gridPt_apply (N : ℕ) (k : Fin 3 → Fin N) (i : Fin 3) :
    gridPt N k i = -(1 / 2 : ℝ) + ((k i : ℝ) + 1 / 2) / (N : ℝ) := rfl

private lemma norm_gridPt_le_one {N : ℕ} (hN : 0 < N) (k : Fin 3 → Fin N) :
    ‖gridPt N k‖ ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord : ∀ i : Fin 3, (gridPt N k i) ^ 2 ≤ 1 / 4 := by
    intro i
    have hk_lt : (k i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (k i).isLt
    have hk_ge : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
    have hlow : -(1 / 2 : ℝ) ≤ gridPt N k i := by
      rw [gridPt_apply]
      have : (0 : ℝ) ≤ ((k i : ℝ) + 1 / 2) / (N : ℝ) := by positivity
      linarith
    have hhigh : gridPt N k i ≤ 1 / 2 := by
      rw [gridPt_apply]
      have : ((k i : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        linarith
      linarith
    nlinarith
  have hsq : ‖gridPt N k‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_sq_space3]
    linarith [hcoord 0, hcoord 1, hcoord 2]
  nlinarith [norm_nonneg (gridPt N k)]

private lemma gridPt_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (gridPt N) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  intro k₁ k₂ heq
  funext i
  have hi := congrArg (fun x : Space 3 => x i) heq
  simp only [gridPt_apply] at hi
  have hcast : (k₁ i : ℝ) = (k₂ i : ℝ) := by
    have h1 : ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) = ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) := by linarith
    have h2 : (k₁ i : ℝ) + 1 / 2 = (k₂ i : ℝ) + 1 / 2 := (div_left_inj' hNne).mp h1
    linarith
  exact Fin.ext (Nat.cast_injective hcast)

private lemma grid_count_in_prism {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hNδ : 2 / (N : ℝ) ≤ δ)
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ p₀ : Space 3) (a₀ a₁ a₂ : ℝ)
    (ha₀ : 2 * δ ≤ a₀) (ha₁ : 2 * δ ≤ a₁) (ha₂ : 2 * δ ≤ a₂) :
    ((open Classical in Finset.univ.filter fun k : Fin 3 → Fin N =>
        gridPt N k + p₀ ∈ prism U x₀ a₀ a₁ a₂).card : ℝ) / (N : ℝ) ^ 3 ≤
      4 * (a₀ * a₁ * a₂) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := 1 / (2 * (N : ℝ))
  have hr : 0 ≤ r := by positivity
  let S : Finset (Fin 3 → Fin N) :=
    Finset.univ.filter fun k : Fin 3 → Fin N => gridPt N k + p₀ ∈ prism U x₀ a₀ a₁ a₂
  let C : (Fin 3 → Fin N) → Set (Space 3) := fun k =>
    {x : Space 3 | ∀ i : Fin 3, x i ∈ Ico (gridPt N k i - r) (gridPt N k i + r)}
  have hdisj : (S : Set (Fin 3 → Fin N)).PairwiseDisjoint C := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := hx₁ i
    have h2 := hx₂ i
    simp only [mem_Ico, gridPt_apply, r] at h1 h2
    by_contra hki
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
    · have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast hlt
      have : -(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
          -(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
        have hrewrite :
            (-(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ))) -
            (-(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ))) =
            ((k₂ i : ℝ) - (k₁ i : ℝ) - 1) / (N : ℝ) := by
          field_simp [hNpos.ne']
          ring
        have hnn : 0 ≤ ((k₂ i : ℝ) - (k₁ i : ℝ) - 1) / (N : ℝ) := by
          apply div_nonneg _ hNpos.le
          linarith
        linarith
      linarith [h1.2, h2.1]
    · have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast hgt
      have : -(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤
          -(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ)) := by
        have hrewrite :
            (-(1 / 2 : ℝ) + ((k₁ i : ℝ) + 1 / 2) / (N : ℝ) - 1 / (2 * (N : ℝ))) -
            (-(1 / 2 : ℝ) + ((k₂ i : ℝ) + 1 / 2) / (N : ℝ) + 1 / (2 * (N : ℝ))) =
            ((k₁ i : ℝ) - (k₂ i : ℝ) - 1) / (N : ℝ) := by
          field_simp [hNpos.ne']
          ring
        have hnn : 0 ≤ ((k₁ i : ℝ) - (k₂ i : ℝ) - 1) / (N : ℝ) := by
          apply div_nonneg _ hNpos.le
          linarith
        linarith
      linarith [h2.2, h1.1]
  let ones : Space 3 := WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)
  let x_ext : Space 3 := x₀ - p₀ - (1 / (N : ℝ)) • U ones
  let R_ext : Set (Space 3) :=
    prism U x_ext (a₀ + 2 / (N : ℝ)) (a₁ + 2 / (N : ℝ)) (a₂ + 2 / (N : ℝ))
  have hsub : (⋃ k ∈ S, C k) ⊆ R_ext := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨k, hkS, hxk⟩
    have hgk : gridPt N k + p₀ ∈ prism U x₀ a₀ a₁ a₂ := (Finset.mem_filter.mp hkS).2
    rw [mem_prism_iff] at hgk
    rw [mem_prism_iff]
    have hnorm : ‖x - gridPt N k‖ ≤ 1 / (N : ℝ) := by
      have hc : ∀ i : Fin 3, (x i - gridPt N k i) ^ 2 ≤ r ^ 2 := by
        intro i
        have hi := hxk i
        simp only [mem_Ico] at hi
        nlinarith [hi.1, hi.2]
      have hsq : ‖x - gridPt N k‖ ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
        rw [norm_sq_space3]
        have hr4 : 4 * r ^ 2 = (1 / (N : ℝ)) ^ 2 := by
          dsimp [r]
          field_simp [hNpos.ne']
          ring
        have h3 : 3 * r ^ 2 ≤ 4 * r ^ 2 := by nlinarith [sq_nonneg r]
        have hsum : (x 0 - gridPt N k 0) ^ 2 + (x 1 - gridPt N k 1) ^ 2 +
            (x 2 - gridPt N k 2) ^ 2 ≤ 3 * r ^ 2 := by
          linarith [hc 0, hc 1, hc 2]
        simpa [PiLp.sub_apply] using hsum.trans (h3.trans hr4.le)
      nlinarith [norm_nonneg (x - gridPt N k), show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    have hdiff : ∀ i : Fin 3, |U.symm (x - gridPt N k) i| ≤ 1 / (N : ℝ) := by
      intro i
      calc |U.symm (x - gridPt N k) i|
          ≤ ‖U.symm (x - gridPt N k)‖ := abs_coord_le_norm _ i
        _ = ‖x - gridPt N k‖ := U.symm.norm_map _
        _ ≤ 1 / (N : ℝ) := hnorm
    have hdecomp : U.symm (x - x_ext) =
        U.symm (gridPt N k + p₀ - x₀) + U.symm (x - gridPt N k) + (1 / (N : ℝ)) • ones := by
      have hvec : x - x_ext = (gridPt N k + p₀ - x₀) + (x - gridPt N k) + (1 / (N : ℝ)) • U ones := by
        dsimp [x_ext]
        abel
      rw [hvec, map_add, map_add, map_smul, U.symm_apply_apply]
    have hcoord_ok : ∀ i : Fin 3, ∀ a : ℝ,
        U.symm (gridPt N k + p₀ - x₀) i ∈ Icc 0 a →
        U.symm (x - x_ext) i ∈ Icc 0 (a + 2 / (N : ℝ)) := by
      intro i a ha
      rw [hdecomp]
      have hval : (U.symm (gridPt N k + p₀ - x₀) + U.symm (x - gridPt N k) +
          (1 / (N : ℝ)) • ones) i =
          U.symm (gridPt N k + p₀ - x₀) i + U.symm (x - gridPt N k) i + 1 / (N : ℝ) := by
        simp [ones]
      rw [hval]
      have hd := abs_le.mp (hdiff i)
      have h2N : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
      constructor <;> linarith [ha.1, ha.2, hd.1, hd.2, h2N]
    exact ⟨hcoord_ok 0 a₀ hgk.1, hcoord_ok 1 a₁ hgk.2.1, hcoord_ok 2 a₂ hgk.2.2⟩
  have hvol_lhs : volume (⋃ k ∈ S, C k) =
      ENNReal.ofReal ((S.card : ℝ) * (1 / (N : ℝ)) ^ 3) := by
    rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_cube_Ico _ _)]
    have hterm : ∀ k ∈ S, volume (C k) = ENNReal.ofReal ((1 / (N : ℝ)) ^ 3) := by
      intro k _
      rw [volume_cube_Ico _ r hr]
      congr 2
      dsimp [r]
      field_simp [hNpos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h2N_nn : 0 ≤ 2 / (N : ℝ) := by positivity
  have hvol_rhs : volume R_ext =
      ENNReal.ofReal ((a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ))) :=
    volume_prism U x_ext _ _ _ (by linarith) (by linarith) (by linarith)
  have hle_enn : ENNReal.ofReal ((S.card : ℝ) * (1 / (N : ℝ)) ^ 3) ≤
      ENNReal.ofReal ((a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ))) := by
    rw [← hvol_lhs, ← hvol_rhs]
    exact measure_mono hsub
  have hle_real : (S.card : ℝ) * (1 / (N : ℝ)) ^ 3 ≤
      (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) := by
    have hnn : 0 ≤ (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) := by
      have ha₀' : 0 ≤ a₀ + 2 / (N : ℝ) := by linarith
      have ha₁' : 0 ≤ a₁ + 2 / (N : ℝ) := by linarith
      have ha₂' : 0 ≤ a₂ + 2 / (N : ℝ) := by linarith
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle_enn
  have hb0 : a₀ + 2 / (N : ℝ) ≤ (3 / 2 : ℝ) * a₀ := by linarith
  have hb1 : a₁ + 2 / (N : ℝ) ≤ (3 / 2 : ℝ) * a₁ := by linarith
  have hb2 : a₂ + 2 / (N : ℝ) ≤ (3 / 2 : ℝ) * a₂ := by linarith
  have hprod : (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) ≤
      4 * (a₀ * a₁ * a₂) := by
    have h3 : (a₀ + 2 / (N : ℝ)) * (a₁ + 2 / (N : ℝ)) * (a₂ + 2 / (N : ℝ)) ≤
        ((3 / 2 : ℝ) * a₀) * ((3 / 2 : ℝ) * a₁) * ((3 / 2 : ℝ) * a₂) := by
      have h0nn : 0 ≤ a₀ + 2 / (N : ℝ) := by linarith
      have h1nn : 0 ≤ a₁ + 2 / (N : ℝ) := by linarith
      have h2nn : 0 ≤ a₂ + 2 / (N : ℝ) := by linarith
      have ha0nn : 0 ≤ (3 / 2 : ℝ) * a₀ := by linarith
      have ha1nn : 0 ≤ (3 / 2 : ℝ) * a₁ := by linarith
      exact mul_le_mul (mul_le_mul hb0 hb1 h1nn ha0nn) hb2 h2nn (mul_nonneg ha0nn ha1nn)
    have hvolnn : 0 ≤ a₀ * a₁ * a₂ := by
      have : 0 ≤ a₀ := by linarith
      have : 0 ≤ a₁ := by linarith
      have : 0 ≤ a₂ := by linarith
      positivity
    linarith
  have hdiv : (S.card : ℝ) / (N : ℝ) ^ 3 = (S.card : ℝ) * (1 / (N : ℝ)) ^ 3 := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hdiv]
  exact hle_real.trans hprod

private noncomputable def qIdx (lo hi : ℝ) (L : ℕ) (hL : 0 < L) (y : ℝ) : Fin L :=
  ⟨min (L - 1) (Nat.floor ((y - lo) / (hi - lo) * (L : ℝ))), by omega⟩

private lemma qIdx_bounds {lo hi : ℝ} (hlh : lo < hi) {L : ℕ} (hL : 0 < L)
    {y : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    lo + (hi - lo) * ((qIdx lo hi L hL y : ℕ) : ℝ) / (L : ℝ) ≤ y ∧
      y ≤ lo + (hi - lo) * (((qIdx lo hi L hL y : ℕ) : ℝ) + 1) / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlen : 0 < hi - lo := sub_pos.mpr hlh
  set u : ℝ := (y - lo) / (hi - lo) * (L : ℝ)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have huL : u ≤ (L : ℝ) := by
    dsimp [u]
    have : (y - lo) / (hi - lo) ≤ 1 := (div_le_one hlen).mpr (by linarith)
    nlinarith
  have hq_val : (qIdx lo hi L hL y : ℕ) = min (L - 1) (Nat.floor u) := rfl
  rw [hq_val]
  by_cases hcase : Nat.floor u ≤ L - 1
  · rw [min_eq_right hcase]
    have hf1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
    have hf2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
    constructor
    · have : (hi - lo) * (Nat.floor u : ℝ) / (L : ℝ) ≤ y - lo := by
        rw [div_le_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hf1 hlen.le
        have hmul : (hi - lo) * u = (y - lo) * (L : ℝ) := by
          dsimp [u]; field_simp [hlen.ne']
        linarith
      linarith
    · have : y - lo ≤ (hi - lo) * ((Nat.floor u : ℝ) + 1) / (L : ℝ) := by
        rw [le_div_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hf2.le hlen.le
        have hmul : (hi - lo) * u = (y - lo) * (L : ℝ) := by
          dsimp [u]; field_simp [hlen.ne']
        linarith
      linarith
  · have hge : L - 1 ≤ Nat.floor u := by omega
    rw [min_eq_left hge]
    have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub hL, Nat.cast_one]
    rw [hL1]
    have hfge : (L : ℝ) - 1 ≤ u := by
      have h1 : (L - 1 : ℕ) ≤ Nat.floor u := hge
      have h2 : ((L - 1 : ℕ) : ℝ) ≤ (Nat.floor u : ℝ) := Nat.cast_le.mpr h1
      rw [hL1] at h2
      exact h2.trans (Nat.floor_le hu0)
    constructor
    · have : (hi - lo) * ((L : ℝ) - 1) / (L : ℝ) ≤ y - lo := by
        rw [div_le_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hfge hlen.le
        have hmul : (hi - lo) * u = (y - lo) * (L : ℝ) := by
          dsimp [u]; field_simp [hlen.ne']
        linarith
      linarith
    · have htop : lo + (hi - lo) * ((L : ℝ) - 1 + 1) / (L : ℝ) = hi := by
        field_simp [hLpos.ne']
        ring
      linarith

private lemma qIdx_dist_le {lo hi : ℝ} (hlh : lo < hi) {L : ℕ} (hL : 0 < L)
    {y₁ y₂ : ℝ} (h1l : lo ≤ y₁) (h1h : y₁ ≤ hi) (h2l : lo ≤ y₂) (h2h : y₂ ≤ hi)
    (heq : qIdx lo hi L hL y₁ = qIdx lo hi L hL y₂) :
    |y₁ - y₂| ≤ (hi - lo) / (L : ℝ) := by
  have hb1 := qIdx_bounds hlh hL h1l h1h
  have hb2 := qIdx_bounds hlh hL h2l h2h
  rw [heq] at hb1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hstep : lo + (hi - lo) * (((qIdx lo hi L hL y₂ : ℕ) : ℝ) + 1) / (L : ℝ) -
      (lo + (hi - lo) * ((qIdx lo hi L hL y₂ : ℕ) : ℝ) / (L : ℝ)) = (hi - lo) / (L : ℝ) := by
    field_simp [hLpos.ne']
    ring
  rw [abs_le]
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hstep]

private lemma space3_eq_sum_single (v : Space 3) :
    v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma linearIsometryEquiv_symm_diff_le
    (U₁ U₂ : Space 3 ≃ₗᵢ[ℝ] Space 3) {ε : ℝ} (hε : 0 ≤ ε)
    (hmat : ∀ i j : Fin 3,
      |U₁ (EuclideanSpace.single j (1 : ℝ)) i - U₂ (EuclideanSpace.single j (1 : ℝ)) i| ≤ ε)
    (v : Space 3) :
    ‖U₁.symm v - U₂.symm v‖ ≤ 6 * ε * ‖v‖ := by
  have hfwd : ∀ w : Space 3, ‖U₁ w - U₂ w‖ ≤ 6 * ε * ‖w‖ := by
    intro w
    have hcoord : ∀ i : Fin 3, |(U₁ w - U₂ w) i| ≤ 3 * ε * ‖w‖ := by
      intro i
      have hw := space3_eq_sum_single w
      have hlin : (U₁ w - U₂ w) i =
          w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i) +
          w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i) +
          w 2 * (U₁ (EuclideanSpace.single 2 1) i - U₂ (EuclideanSpace.single 2 1) i) := by
        conv_lhs => rw [hw]
        simp only [map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hlin]
      have h0 : |w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i)| ≤
          ‖w‖ * ε := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_norm w 0) (hmat i 0) (abs_nonneg _) (norm_nonneg w)
      have h1 : |w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i)| ≤
          ‖w‖ * ε := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_norm w 1) (hmat i 1) (abs_nonneg _) (norm_nonneg w)
      have h2 : |w 2 * (U₁ (EuclideanSpace.single 2 1) i - U₂ (EuclideanSpace.single 2 1) i)| ≤
          ‖w‖ * ε := by
        rw [abs_mul]
        exact mul_le_mul (abs_coord_le_norm w 2) (hmat i 2) (abs_nonneg _) (norm_nonneg w)
      have htri := abs_add_le
        (w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i) +
         w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i))
        (w 2 * (U₁ (EuclideanSpace.single 2 1) i - U₂ (EuclideanSpace.single 2 1) i))
      have htri2 := abs_add_le
        (w 0 * (U₁ (EuclideanSpace.single 0 1) i - U₂ (EuclideanSpace.single 0 1) i))
        (w 1 * (U₁ (EuclideanSpace.single 1 1) i - U₂ (EuclideanSpace.single 1 1) i))
      linarith
    have hsq : ‖U₁ w - U₂ w‖ ^ 2 ≤ (6 * ε * ‖w‖) ^ 2 := by
      rw [norm_sq_space3]
      have hc0 : ((U₁ w - U₂ w) 0) ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
        have := hcoord 0; rw [← sq_abs]; nlinarith [abs_nonneg ((U₁ w - U₂ w) 0)]
      have hc1 : ((U₁ w - U₂ w) 1) ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
        have := hcoord 1; rw [← sq_abs]; nlinarith [abs_nonneg ((U₁ w - U₂ w) 1)]
      have hc2 : ((U₁ w - U₂ w) 2) ^ 2 ≤ (3 * ε * ‖w‖) ^ 2 := by
        have := hcoord 2; rw [← sq_abs]; nlinarith [abs_nonneg ((U₁ w - U₂ w) 2)]
      nlinarith [sq_nonneg (ε * ‖w‖)]
    nlinarith [norm_nonneg (U₁ w - U₂ w), mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hε) (norm_nonneg w)]
  calc ‖U₁.symm v - U₂.symm v‖
      = ‖U₁ (U₁.symm v - U₂.symm v)‖ := (U₁.norm_map _).symm
    _ = ‖U₂ (U₂.symm v) - U₁ (U₂.symm v)‖ := by
        rw [map_sub, U₁.apply_symm_apply, U₂.apply_symm_apply]
    _ = ‖U₁ (U₂.symm v) - U₂ (U₂.symm v)‖ := norm_sub_rev _ _
    _ ≤ 6 * ε * ‖U₂.symm v‖ := hfwd (U₂.symm v)
    _ = 6 * ε * ‖v‖ := by rw [U₂.symm.norm_map]

private lemma exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + 2 * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - y) hy0 (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  nlinarith

private lemma exp_neg_four_le_inv_five : Real.exp (-4) ≤ 1 / 5 := by
  rw [Real.exp_neg, one_div]
  have h4 : (5 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  exact inv_anti₀ (by norm_num : (0 : ℝ) < 5) h4

private lemma exists_delta0_for_eta {η' : ℝ} (hη' : 0 < η') :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        8 * (20 + 15 * Real.log (2001 / δ)) ≤ δ ^ (-η') := by
  let α : ℝ := η' / 2
  have hα : 0 < α := by dsimp [α]; linarith
  let Cη : ℝ := 160 + (120 / α) * (2001 : ℝ) ^ α
  have hCη : 0 < Cη := by dsimp [Cη]; positivity
  let δ₀ : ℝ := min 1 ((1 / Cη) ^ (1 / α))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, ?_⟩
  intro δ hδpos hδle
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδC : δ ≤ (1 / Cη) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hlog : Real.log (2001 / δ) ≤ (2001 / δ) ^ α / α := by
    have hpos : 0 < (2001 / δ) ^ α := Real.rpow_pos_of_pos (by positivity) α
    have h1 : Real.log ((2001 / δ) ^ α) ≤ (2001 / δ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos hpos
    have h2 : Real.log ((2001 / δ) ^ α) = α * Real.log (2001 / δ) :=
      Real.log_rpow (by positivity) α
    rw [le_div_iff₀ hα]
    linarith
  have hpow_split : (2001 / δ) ^ α = (2001 : ℝ) ^ α * δ ^ (-α) := by
    rw [Real.div_rpow (by norm_num) hδpos.le, Real.rpow_neg hδpos.le, div_eq_mul_inv]
  have h1_le : (1 : ℝ) ≤ δ ^ (-α) := by
    rw [Real.rpow_neg hδpos.le]
    have hda : δ ^ α ≤ 1 := Real.rpow_le_one hδpos.le hδ1 hα.le
    exact one_le_inv₀ (Real.rpow_pos_of_pos hδpos α) |>.mpr hda
  have hstep1 : 8 * (20 + 15 * Real.log (2001 / δ)) ≤ Cη * δ ^ (-α) := by
    have hmul : 120 * Real.log (2001 / δ) ≤ (120 / α) * (2001 : ℝ) ^ α * δ ^ (-α) := by
      calc 120 * Real.log (2001 / δ)
          ≤ 120 * ((2001 / δ) ^ α / α) := by gcongr
        _ = (120 / α) * (2001 / δ) ^ α := by ring
        _ = (120 / α) * (2001 : ℝ) ^ α * δ ^ (-α) := by rw [hpow_split]; ring
    dsimp [Cη]
    nlinarith
  have hC_le : Cη ≤ δ ^ (-α) := by
    have hda : δ ^ α ≤ 1 / Cη := by
      calc δ ^ α
          ≤ ((1 / Cη) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hδC hα.le
        _ = (1 / Cη) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
        _ = (1 / Cη) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
        _ = 1 / Cη := Real.rpow_one _
    rw [Real.rpow_neg hδpos.le, le_inv_comm₀ hCη (Real.rpow_pos_of_pos hδpos α)]
    simpa [one_div] using hda
  calc 8 * (20 + 15 * Real.log (2001 / δ))
      ≤ Cη * δ ^ (-α) := hstep1
    _ ≤ δ ^ (-α) * δ ^ (-α) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hδpos.le _)
    _ = δ ^ (-α + -α) := (Real.rpow_add hδpos (-α) (-α)).symm
    _ = δ ^ (-η') := by congr 1; dsimp [α]; ring

private lemma card_collision_pair_mul_le {M N : ℕ} (hN : 0 < N)
    {j₁ j₂ : Fin M} (hjne : j₁ ≠ j₂) (p₁ p₂ : Direction 3 × Space 3) :
    ((Finset.univ.filter fun v : Fin M → (Fin 3 → Fin N) =>
        p₁.2 + gridPt N (v j₁) = p₂.2 + gridPt N (v j₂)).card : ℝ) *
      (Fintype.card (Fin 3 → Fin N) : ℝ) ≤
    (Fintype.card (Fin M → (Fin 3 → Fin N)) : ℝ) := by
  classical
  let G := Fin 3 → Fin N
  let g₀ : G := fun _ => ⟨0, hN⟩
  let S : Finset (Fin M → G) :=
    Finset.univ.filter fun v : Fin M → G => p₁.2 + gridPt N (v j₁) = p₂.2 + gridPt N (v j₂)
  let ψ : (Fin M → G) → (Fin M → G) := fun v => Function.update v j₁ g₀
  have hψ_inj : Set.InjOn ψ (S : Set (Fin M → G)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : p₁.2 + gridPt N (v₁ j₁) = p₂.2 + gridPt N (v₁ j₂) :=
      (Finset.mem_filter.mp hv₁).2
    have h2 : p₁.2 + gridPt N (v₂ j₁) = p₂.2 + gridPt N (v₂ j₂) :=
      (Finset.mem_filter.mp hv₂).2
    have hne_eq : ∀ j : Fin M, j ≠ j₁ → v₁ j = v₂ j := by
      intro j hj
      have := congrFun heq j
      simpa [ψ, Function.update_of_ne hj] using this
    have hj2_eq : v₁ j₂ = v₂ j₂ := hne_eq j₂ hjne.symm
    have hgrid : gridPt N (v₁ j₁) = gridPt N (v₂ j₁) := by
      have : p₁.2 + gridPt N (v₁ j₁) = p₁.2 + gridPt N (v₂ j₁) := by rw [h1, hj2_eq, h2]
      exact add_left_cancel this
    have hj1_eq : v₁ j₁ = v₂ j₁ := gridPt_injective hN hgrid
    funext j
    by_cases hj : j = j₁
    · subst hj; exact hj1_eq
    · exact hne_eq j hj
  let φ : (Fin M → G) × G → (Fin M → G) := fun wg => Function.update wg.1 j₁ wg.2
  have hφ_inj : Set.InjOn φ ((((S.image ψ) ×ˢ (Finset.univ : Finset G) :
      Finset ((Fin M → G) × G)) : Set ((Fin M → G) × G))) := by
    intro a ha b hb heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ha) with ⟨ha1, _⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hb) with ⟨hb1, _⟩
    rcases Finset.mem_image.mp ha1 with ⟨va, _, hva⟩
    rcases Finset.mem_image.mp hb1 with ⟨vb, _, hvb⟩
    have hg : a.2 = b.2 := by
      have := congrFun heq j₁
      simpa [φ] using this
    have hw : a.1 = b.1 := by
      funext j
      by_cases hj : j = j₁
      · subst hj
        rw [← hva, ← hvb]
        simp [ψ]
      · have := congrFun heq j
        simpa [φ, Function.update_of_ne hj] using this
    exact Prod.ext hw hg
  have hcard_nat : S.card * Fintype.card G ≤ Fintype.card (Fin M → G) := by
    calc S.card * Fintype.card G
        = (S.image ψ).card * (Finset.univ : Finset G).card := by
            rw [Finset.card_image_of_injOn hψ_inj, Finset.card_univ]
      _ = ((S.image ψ) ×ˢ (Finset.univ : Finset G)).card := (Finset.card_product _ _).symm
      _ = (((S.image ψ) ×ˢ (Finset.univ : Finset G)).image φ).card :=
            (Finset.card_image_of_injOn hφ_inj).symm
      _ ≤ (Finset.univ : Finset (Fin M → G)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin M → G) := Finset.card_univ
  exact_mod_cast hcard_nat

private lemma exists_good_shifts
    {Idx : Type*} [Fintype Idx]
    {δ K : ℝ} (hδpos : 0 < δ) (hK : 1 ≤ K)
    {M N : ℕ} (_hM_pos : 0 < M) (hM_le_2K : (M : ℝ) ≤ 2 * K)
    (hN_pos : 0 < N) (hNδ : 2 / (N : ℝ) ≤ δ)
    (T : Finset (Direction 3 × Space 3)) (hTne : T.Nonempty)
    (hN_coll : ((M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) / (N : ℝ) ^ 3 ≤ 1 / 4)
    (hIdx_card : (Fintype.card Idx : ℝ) ≤ (2001 / δ) ^ 15)
    (netU : Idx → (Space 3 ≃ₗᵢ[ℝ] Space 3))
    (netX : Idx → Space 3)
    (netA : Idx → Fin 3 → ℝ)
    (hnetA_ge : ∀ idx i, 2 * δ ≤ netA idx i)
    (hCWA : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)) :
    ∃ v : Fin M → (Fin 3 → Fin N),
      (∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → ∀ p₁ ∈ T, ∀ p₂ ∈ T,
        p₁.2 + gridPt N (v j₁) ≠ p₂.2 + gridPt N (v j₂)) ∧
      (∀ idx : Idx,
        (∑ j : Fin M, ((open Classical in T.filter fun p : Direction 3 × Space 3 =>
          tube δ (p.1, p.2 + gridPt N (v j)) ⊆
            prism (netU idx) (netX idx) (netA idx 0) (netA idx 1) (netA idx 2)).card : ℝ)) ≤
          (20 + 15 * Real.log (2001 / δ)) *
            (K * (netA idx 0 * netA idx 1 * netA idx 2) * (T.card : ℝ))) := by
  classical
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  have hTcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let netPrism : Idx → Set (Space 3) :=
    fun idx => prism (netU idx) (netX idx) (netA idx 0) (netA idx 1) (netA idx 2)
  let netVol : Idx → ℝ :=
    fun idx => netA idx 0 * netA idx 1 * netA idx 2
  have hnetVol_pos : ∀ idx : Idx, 0 < netVol idx := by
    intro idx
    dsimp [netVol]
    have h0 : 0 < netA idx 0 := by linarith [hnetA_ge idx 0]
    have h1 : 0 < netA idx 1 := by linarith [hnetA_ge idx 1]
    have h2 : 0 < netA idx 2 := by linarith [hnetA_ge idx 2]
    positivity
  let G := Fin 3 → Fin N
  have hG_card : (Fintype.card G : ℝ) = (N : ℝ) ^ 3 := by
    dsimp [G]
    simp [Fintype.card_pi, Fintype.card_fin]
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by rw [hG_card]; positivity
  let Ωp := Fin M → G
  have hΩp_card : (Fintype.card Ωp : ℝ) = (Fintype.card G : ℝ) ^ M := by
    dsimp [Ωp]
    simp [Fintype.card_pi]
  have hΩp_pos : (0 : ℝ) < (Fintype.card Ωp : ℝ) := by rw [hΩp_card]; positivity
  let X : Idx → G → ℝ := fun idx g =>
    ((T.filter fun p => tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ)
  let Y : Idx → G → ℝ := fun idx g =>
    X idx g / (K * netVol idx * (T.card : ℝ))
  have hY_nonneg : ∀ idx g, 0 ≤ Y idx g := by
    intro idx g
    dsimp [Y, X]
    have := hnetVol_pos idx
    positivity
  have hY_le_one : ∀ idx g, Y idx g ≤ 1 := by
    intro idx g
    dsimp [Y, X]
    have hden : 0 < K * netVol idx * (T.card : ℝ) := by
      have := hnetVol_pos idx
      positivity
    rw [div_le_one hden]
    let T' : Finset (Direction 3 × Space 3) :=
      T.filter fun p => tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx
    have hT'sub : T' ⊆ T := Finset.filter_subset _ _
    have hT'in : ∀ p ∈ T', tube δ p ⊆
        prism (netU idx) (netX idx - gridPt N g)
          (netA idx 0) (netA idx 1) (netA idx 2) := by
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact (tube_translate_subset_prism_iff δ p (gridPt N g) _ _ _ _ _).mp hp'
    exact hCWA (netU idx) (netX idx - gridPt N g)
      (netA idx 0) (netA idx 1) (netA idx 2)
      (by linarith [hnetA_ge idx 0])
      (by linarith [hnetA_ge idx 1])
      (by linarith [hnetA_ge idx 2])
      T' hT'sub hT'in
  have hY_sum_le : ∀ idx : Idx,
      ∑ g : G, Y idx g ≤ (Fintype.card G : ℝ) * (4 / K) := by
    intro idx
    have hden : 0 < K * netVol idx * (T.card : ℝ) := by
      have := hnetVol_pos idx
      positivity
    have hXsum : ∑ g : G, X idx g ≤ (Fintype.card G : ℝ) * (4 * netVol idx * (T.card : ℝ)) := by
      have hswap : ∑ g : G, X idx g =
          ∑ p ∈ T, ((Finset.univ.filter fun g : G =>
            tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ) := by
        dsimp [X]
        trans ∑ g : G, ∑ p ∈ T,
            if tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          simp
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          simp
      rw [hswap]
      have hterm : ∀ p ∈ T,
          ((Finset.univ.filter fun g : G =>
              tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ) ≤
            (Fintype.card G : ℝ) * (4 * netVol idx) := by
        intro p _
        have hfilt : (Finset.univ.filter fun g : G =>
              tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx) ⊆
            (Finset.univ.filter fun g : G => gridPt N g + p.2 ∈ netPrism idx) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have hmem : p.2 + gridPt N g ∈ tube δ (p.1, p.2 + gridPt N g) := by
            refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
            simp [hδpos.le]
          simpa [add_comm] using hg hmem
        have hcard_le :
            ((Finset.univ.filter fun g : G =>
                tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ) ≤
            ((Finset.univ.filter fun g : G =>
                gridPt N g + p.2 ∈ netPrism idx).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hfilt)
        have hgrid := grid_count_in_prism hN_pos hδpos hNδ (netU idx)
          (netX idx) p.2 (netA idx 0) (netA idx 1) (netA idx 2)
          (hnetA_ge idx 0) (hnetA_ge idx 1) (hnetA_ge idx 2)
        rw [hG_card]
        have hmul := (div_le_iff₀ (pow_pos hNpos_real 3)).mp hgrid
        calc ((Finset.univ.filter fun g : G =>
                tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ)
            ≤ ((Finset.univ.filter fun g : G =>
                gridPt N g + p.2 ∈ netPrism idx).card : ℝ) := hcard_le
          _ ≤ 4 * netVol idx * (N : ℝ) ^ 3 := hmul
          _ = (N : ℝ) ^ 3 * (4 * netVol idx) := by ring
      calc ∑ p ∈ T, ((Finset.univ.filter fun g : G =>
              tube δ (p.1, p.2 + gridPt N g) ⊆ netPrism idx).card : ℝ)
          ≤ ∑ _p ∈ T, ((Fintype.card G : ℝ) * (4 * netVol idx)) := Finset.sum_le_sum hterm
        _ = (T.card : ℝ) * ((Fintype.card G : ℝ) * (4 * netVol idx)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Fintype.card G : ℝ) * (4 * netVol idx * (T.card : ℝ)) := by ring
    dsimp [Y]
    rw [← Finset.sum_div, div_le_iff₀ hden]
    calc ∑ g : G, X idx g
        ≤ (Fintype.card G : ℝ) * (4 * netVol idx * (T.card : ℝ)) := hXsum
      _ = (Fintype.card G : ℝ) * (4 / K) * (K * netVol idx * (T.card : ℝ)) := by
            field_simp [hKpos.ne']
  let thresh : ℝ := 20 + 15 * Real.log (2001 / δ)
  let collPairs : Finset (Fin M × Fin M) :=
    Finset.univ.filter fun jj : Fin M × Fin M => jj.1 ≠ jj.2
  let collCount : Ωp → ℕ := fun v =>
    collPairs.sum fun jj =>
      (T ×ˢ T).sum fun pp =>
        if pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2) then 1 else 0
  let Phi : Ωp → ℝ := fun v =>
    (collCount v : ℝ) + ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh)
  have hcoll_sum : ∑ v : Ωp, (collCount v : ℝ) ≤ (Fintype.card Ωp : ℝ) * (1 / 4) := by
    have hswap1 : ∑ v : Ωp, (collCount v : ℝ) =
        ∑ jj ∈ collPairs, ∑ pp ∈ T ×ˢ T,
          ((Finset.univ.filter fun v : Ωp =>
              pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ) := by
      dsimp [collCount]
      simp_rw [Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pp _ => ?_
      rw [Finset.card_filter, Nat.cast_sum]
    have hterm : ∀ jj ∈ collPairs, ∀ pp ∈ T ×ˢ T,
        ((Finset.univ.filter fun v : Ωp =>
            pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ) ≤
          (Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3 := by
      intro jj hjj pp _
      have hjne : jj.1 ≠ jj.2 := (Finset.mem_filter.mp hjj).2
      have hmul := card_collision_pair_mul_le hN_pos hjne pp.1 pp.2
      rw [hG_card] at hmul
      exact (le_div_iff₀ (pow_pos hNpos_real 3)).mpr hmul
    have hle1 : ∑ jj ∈ collPairs, ∑ pp ∈ T ×ˢ T,
          ((Finset.univ.filter fun v : Ωp =>
              pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ) ≤
        (collPairs.card : ℝ) * ((T ×ˢ T).card : ℝ) * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
      calc ∑ jj ∈ collPairs, ∑ pp ∈ T ×ˢ T,
              ((Finset.univ.filter fun v : Ωp =>
                  pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2)).card : ℝ)
          ≤ ∑ jj ∈ collPairs, ∑ _pp ∈ T ×ˢ T, ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) :=
              Finset.sum_le_sum fun jj hjj => Finset.sum_le_sum fun pp hpp => hterm jj hjj pp hpp
        _ = (collPairs.card : ℝ) * ((T ×ˢ T).card : ℝ) * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcp_le : (collPairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hsub : collPairs.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have hcast : (collPairs.card : ℝ) ≤ ((Finset.univ : Finset (Fin M × Fin M)).card : ℝ) :=
        Nat.cast_le.mpr hsub
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using hcast
    have hTT_eq : ((T ×ˢ T).card : ℝ) = (T.card : ℝ) ^ 2 := by
      rw [Finset.card_product]
      push_cast
      ring
    calc ∑ v : Ωp, (collCount v : ℝ)
        ≤ (collPairs.card : ℝ) * ((T ×ˢ T).card : ℝ) * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
            rw [hswap1]; exact hle1
      _ ≤ (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 * ((Fintype.card Ωp : ℝ) / (N : ℝ) ^ 3) := by
            rw [hTT_eq]
            gcongr
      _ = (Fintype.card Ωp : ℝ) * (((M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) / (N : ℝ) ^ 3) := by ring
      _ ≤ (Fintype.card Ωp : ℝ) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hN_coll hΩp_pos.le
  have hmgf_sum : ∑ v : Ωp, ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) ≤
      (Fintype.card Ωp : ℝ) * (1 / 5) := by
    rw [Finset.sum_comm]
    have hidx_term : ∀ idx : Idx,
        ∑ v : Ωp, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) ≤
          (Fintype.card Ωp : ℝ) * Real.exp (16 - thresh) := by
      intro idx
      have hfactor : ∑ v : Ωp, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) =
          Real.exp (-thresh) * ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g) := by
        have hstep : ∀ v : Ωp,
            Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) =
              Real.exp (-thresh) * ∏ j : Fin M, Real.exp (Y idx (v j)) := by
          intro v
          rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.exp_sum]
        simp_rw [hstep, ← Finset.mul_sum]
        congr 1
        exact (Fintype.prod_sum (fun (_ : Fin M) (g : G) => Real.exp (Y idx g))).symm
      rw [hfactor]
      have hsingle : ∑ g : G, Real.exp (Y idx g) ≤ (Fintype.card G : ℝ) * Real.exp (8 / K) := by
        calc ∑ g : G, Real.exp (Y idx g)
            ≤ ∑ g : G, (1 + 2 * Y idx g) :=
                Finset.sum_le_sum fun g _ => exp_le_one_add_two_mul (hY_nonneg idx g) (hY_le_one idx g)
          _ = (Fintype.card G : ℝ) + 2 * ∑ g : G, Y idx g := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  mul_one, ← Finset.mul_sum]
          _ ≤ (Fintype.card G : ℝ) + 2 * ((Fintype.card G : ℝ) * (4 / K)) := by
                linarith [hY_sum_le idx]
          _ = (Fintype.card G : ℝ) * (8 / K + 1) := by ring
          _ ≤ (Fintype.card G : ℝ) * Real.exp (8 / K) :=
                mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8 / K)) hG_pos.le
      have hprod_le : ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g) ≤
          (Fintype.card Ωp : ℝ) * Real.exp 16 := by
        have hsum_nn : 0 ≤ ∑ g : G, Real.exp (Y idx g) :=
          Finset.sum_nonneg fun g _ => (Real.exp_pos _).le
        calc ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g)
            = (∑ g : G, Real.exp (Y idx g)) ^ M := by simp
          _ ≤ ((Fintype.card G : ℝ) * Real.exp (8 / K)) ^ M :=
                pow_le_pow_left₀ hsum_nn hsingle M
          _ = (Fintype.card G : ℝ) ^ M * (Real.exp (8 / K)) ^ M := mul_pow _ _ _
          _ = (Fintype.card Ωp : ℝ) * Real.exp ((M : ℝ) * (8 / K)) := by
                rw [hΩp_card, ← Real.exp_nat_mul]
          _ ≤ (Fintype.card Ωp : ℝ) * Real.exp 16 := by
                apply mul_le_mul_of_nonneg_left _ hΩp_pos.le
                apply Real.exp_le_exp.mpr
                have : (M : ℝ) * (8 / K) ≤ (2 * K) * (8 / K) :=
                  mul_le_mul_of_nonneg_right hM_le_2K (by positivity)
                have h2K : (2 * K) * (8 / K) = 16 := by field_simp [hKpos.ne']; ring
                linarith
      calc Real.exp (-thresh) * ∏ _j : Fin M, ∑ g : G, Real.exp (Y idx g)
          ≤ Real.exp (-thresh) * ((Fintype.card Ωp : ℝ) * Real.exp 16) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
        _ = (Fintype.card Ωp : ℝ) * (Real.exp 16 * Real.exp (-thresh)) := by ring
        _ = (Fintype.card Ωp : ℝ) * Real.exp (16 - thresh) := by
              rw [← Real.exp_add, sub_eq_add_neg]
    have hexp_thresh : Real.exp (16 - thresh) = Real.exp (-4) * ((2001 / δ) ^ 15)⁻¹ := by
      have hpos : 0 < 2001 / δ := by positivity
      have h1 : 16 - thresh = -4 + -(15 * Real.log (2001 / δ)) := by dsimp [thresh]; ring
      rw [h1, Real.exp_add]
      congr 1
      rw [Real.exp_neg]
      congr 1
      have hnat : (15 : ℝ) * Real.log (2001 / δ) = ((15 : ℕ) : ℝ) * Real.log (2001 / δ) := by
        norm_num
      rw [hnat, Real.exp_nat_mul, Real.exp_log hpos]
    have hexp_mul_card : (Fintype.card Idx : ℝ) * Real.exp (16 - thresh) ≤ 1 / 5 := by
      rw [hexp_thresh]
      have hpos : 0 < 2001 / δ := by positivity
      have hcancel : (Fintype.card Idx : ℝ) * ((2001 / δ) ^ 15)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos hpos 15)]
        exact hIdx_card
      calc (Fintype.card Idx : ℝ) * (Real.exp (-4) * ((2001 / δ) ^ 15)⁻¹)
          = Real.exp (-4) * ((Fintype.card Idx : ℝ) * ((2001 / δ) ^ 15)⁻¹) := by ring
        _ ≤ Real.exp (-4) * 1 := mul_le_mul_of_nonneg_left hcancel (Real.exp_pos _).le
        _ = Real.exp (-4) := mul_one _
        _ ≤ 1 / 5 := exp_neg_four_le_inv_five
    calc ∑ idx : Idx, ∑ v : Ωp, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh)
        ≤ ∑ _idx : Idx, ((Fintype.card Ωp : ℝ) * Real.exp (16 - thresh)) :=
            Finset.sum_le_sum fun idx _ => hidx_term idx
      _ = (Fintype.card Ωp : ℝ) * ((Fintype.card Idx : ℝ) * Real.exp (16 - thresh)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card Ωp : ℝ) * (1 / 5) :=
            mul_le_mul_of_nonneg_left hexp_mul_card hΩp_pos.le
  have hPhi_sum : ∑ v : Ωp, Phi v < ∑ _v : Ωp, (1 : ℝ) := by
    have hsum_eq : ∑ v : Ωp, Phi v =
        (∑ v : Ωp, (collCount v : ℝ)) +
        (∑ v : Ωp, ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh)) :=
      Finset.sum_add_distrib
    have hrhs : ∑ _v : Ωp, (1 : ℝ) = (Fintype.card Ωp : ℝ) := by simp
    rw [hsum_eq, hrhs]
    linarith
  obtain ⟨v, _, hv_lt⟩ := Finset.exists_lt_of_sum_lt hPhi_sum
  have hv_coll : collCount v = 0 := by
    have hsum_nn : 0 ≤ ∑ idx : Idx, Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) :=
      Finset.sum_nonneg fun idx _ => (Real.exp_pos _).le
    have hlt1 : (collCount v : ℝ) < 1 := by dsimp [Phi] at hv_lt; linarith
    have hnat : collCount v < 1 := by exact_mod_cast hlt1
    omega
  refine ⟨v, ?_, ?_⟩
  · intro j₁ j₂ hjne p₁ hp₁ p₂ hp₂ heq
    have hmem_cp : (j₁, j₂) ∈ collPairs := by simp [collPairs, hjne]
    have hmem_TT : (p₁, p₂) ∈ T ×ˢ T := Finset.mem_product.mpr ⟨hp₁, hp₂⟩
    have hpos1 : 1 ≤
        (T ×ˢ T).sum fun pp =>
          if pp.1.2 + gridPt N (v j₁) = pp.2.2 + gridPt N (v j₂) then 1 else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun pp : (Direction 3 × Space 3) × (Direction 3 × Space 3) =>
          if pp.1.2 + gridPt N (v j₁) = pp.2.2 + gridPt N (v j₂) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hmem_TT
      simpa [heq] using hsingle
    have hpos2 : 1 ≤ collCount v := by
      have hsingle := Finset.single_le_sum
        (f := fun jj : Fin M × Fin M =>
          (T ×ˢ T).sum fun pp =>
            if pp.1.2 + gridPt N (v jj.1) = pp.2.2 + gridPt N (v jj.2) then 1 else 0)
        (fun _ _ => Nat.zero_le _) hmem_cp
      exact hpos1.trans hsingle
    omega
  · intro idx
    have hterm_le : Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) ≤
        ∑ idx' : Idx, Real.exp ((∑ j : Fin M, Y idx' (v j)) - thresh) :=
      Finset.single_le_sum
        (f := fun idx' : Idx => Real.exp ((∑ j : Fin M, Y idx' (v j)) - thresh))
        (fun idx' _ => (Real.exp_pos _).le) (Finset.mem_univ idx)
    have hlt1 : Real.exp ((∑ j : Fin M, Y idx (v j)) - thresh) < 1 := by
      have hc_nn : (0 : ℝ) ≤ (collCount v : ℝ) := Nat.cast_nonneg _
      dsimp [Phi] at hv_lt
      linarith
    have hneg : (∑ j : Fin M, Y idx (v j)) - thresh < 0 := Real.exp_lt_one_iff.mp hlt1
    have hYle : ∑ j : Fin M, Y idx (v j) ≤ thresh := by linarith
    have hden : 0 < K * netVol idx * (T.card : ℝ) := by
      have := hnetVol_pos idx; positivity
    have hsum_eq : ∑ j : Fin M, Y idx (v j) =
        (∑ j : Fin M, X idx (v j)) / (K * netVol idx * (T.card : ℝ)) := by
      dsimp [Y]
      rw [Finset.sum_div]
    rw [hsum_eq, div_le_iff₀ hden] at hYle
    exact hYle

private abbrev NetIdx (LU Lx La : ℕ) :=
  (Fin 3 → Fin 3 → Fin LU) × (Fin 3 → Fin Lx) × (Fin 3 → Fin La)

private noncomputable def matBox (LU : ℕ) (hLU : 0 < LU) (U : Space 3 ≃ₗᵢ[ℝ] Space 3) :
    Fin 3 → Fin 3 → Fin LU :=
  fun i j => qIdx (-1) 1 LU hLU (U (EuclideanSpace.single j (1 : ℝ)) i)

private noncomputable def netUOf (LU : ℕ) (hLU : 0 < LU)
    (b : Fin 3 → Fin 3 → Fin LU) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  open Classical in
  if h : ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3, matBox LU hLU U = b
  then Classical.choose h else LinearIsometryEquiv.refl ℝ (Space 3)

private noncomputable def netXOf (δ : ℝ) (LU Lx : ℕ) (hLU : 0 < LU)
    (b : Fin 3 → Fin 3 → Fin LU) (qx : Fin 3 → Fin Lx) : Space 3 :=
  (WithLp.toLp 2 fun i : Fin 3 => -7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ)) -
    (δ / 2) • (netUOf LU hLU b (WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)))

private noncomputable def netAOf (δ : ℝ) (La : ℕ) (qa : Fin 3 → Fin La) (i : Fin 3) : ℝ :=
  (((qa i : ℕ) : ℝ) + 2) * δ

private lemma exists_covering_net_prism
    {δ : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    {LU Lx La : ℕ} (hLU_pos : 0 < LU) (hLx_pos : 0 < Lx)
    (hLU_ge : 2000 / δ ≤ (LU : ℝ)) (hLx_ge : 140 / δ ≤ (Lx : ℝ)) (hLa_ge : 9 / δ ≤ (La : ℝ))
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂)
    (T' : Finset (Direction 3 × Space 3)) (hT'ne : T'.Nonempty)
    (hT'bd : ∀ p ∈ T', ‖p.2‖ ≤ 2)
    (hT'in : ∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) :
    ∃ idx : NetIdx LU Lx La,
      (∀ p ∈ T', tube δ p ⊆
        prism (netUOf LU hLU_pos idx.1) (netXOf δ LU Lx hLU_pos idx.1 idx.2.1)
          (netAOf δ La idx.2.2 0) (netAOf δ La idx.2.2 1) (netAOf δ La idx.2.2 2)) ∧
      netAOf δ La idx.2.2 0 * netAOf δ La idx.2.2 1 * netAOf δ La idx.2.2 2 ≤
        8 * (a₀ * a₁ * a₂) := by
  classical
  obtain ⟨p₀, hp₀T'⟩ := hT'ne
  have htube_ball : ∀ p ∈ T', ∀ x ∈ tube δ p, ‖x‖ ≤ 4 := by
    intro p hp x ⟨t, ht, hdist⟩
    have hp2 : ‖p.2‖ ≤ 2 := hT'bd p hp
    have hp1 : ‖(p.1 : Space 3)‖ = 1 := by
      have h := p.1.2
      simp only [Metric.mem_sphere, dist_zero_right] at h
      exact h
    have htri : ‖x‖ ≤ ‖x - (p.2 + t • (p.1 : Space 3))‖ + ‖p.2 + t • (p.1 : Space 3)‖ := by
      have := norm_add_le (x - (p.2 + t • (p.1 : Space 3))) (p.2 + t • (p.1 : Space 3))
      simp at this
      exact this
    have htri2 : ‖p.2 + t • (p.1 : Space 3)‖ ≤ ‖p.2‖ + ‖t • (p.1 : Space 3)‖ := norm_add_le _ _
    have hsmul : ‖t • (p.1 : Space 3)‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.1, hp1, mul_one]
    rw [dist_eq_norm] at hdist
    linarith [ht.2, hδ1]
  let aVec : Fin 3 → ℝ := ![a₀, a₁, a₂]
  let l : Fin 3 → ℝ := fun i => max (U.symm x₀ i) (-4)
  let u : Fin 3 → ℝ := fun i => min (U.symm x₀ i + aVec i) 4
  let a' : Fin 3 → ℝ := fun i => u i - l i
  let x'₀ : Space 3 := U (WithLp.toLp 2 l)
  have hcoord_in_lu : ∀ p ∈ T', ∀ x ∈ tube δ p, ∀ i : Fin 3,
      l i ≤ U.symm x i ∧ U.symm x i ≤ u i := by
    intro p hp x hx i
    have hball : |U.symm x i| ≤ 4 := by
      calc |U.symm x i|
          ≤ ‖U.symm x‖ := abs_coord_le_norm _ i
        _ = ‖x‖ := U.symm.norm_map x
        _ ≤ 4 := htube_ball p hp x hx
    have hpr := (mem_prism_iff U x₀ a₀ a₁ a₂ x).mp (hT'in p hp hx)
    have hsub_eq : U.symm (x - x₀) i = U.symm x i - U.symm x₀ i := by
      rw [map_sub, PiLp.sub_apply]
    have hIcc : U.symm x i - U.symm x₀ i ∈ Icc 0 (aVec i) := by
      fin_cases i
      · simpa [aVec, hsub_eq] using hpr.1
      · simpa [aVec, hsub_eq] using hpr.2.1
      · simpa [aVec, hsub_eq] using hpr.2.2
    have hb := abs_le.mp hball
    constructor
    · exact max_le (by linarith [hIcc.1]) hb.1
    · exact le_min (by linarith [hIcc.2]) hb.2
  have ha'_ge : ∀ i : Fin 3, 2 * δ ≤ a' i := by
    intro i
    let ei : Space 3 := EuclideanSpace.single i (1 : ℝ)
    have hei_norm : ‖ei‖ = 1 := by simp [ei]
    let xplus : Space 3 := p₀.2 + δ • U ei
    let xminus : Space 3 := p₀.2 - δ • U ei
    have hxplus : xplus ∈ tube δ p₀ := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [xplus, dist_eq_norm, norm_smul, Real.norm_of_nonneg hδpos.le, hei_norm]
    have hxminus : xminus ∈ tube δ p₀ := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have : xminus - (p₀.2 + (0 : ℝ) • (p₀.1 : Space 3)) = -(δ • U ei) := by
        dsimp [xminus]; simp
      rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_of_nonneg hδpos.le,
        U.norm_map, hei_norm, mul_one]
    have h1 := (hcoord_in_lu p₀ hp₀T' xminus hxminus i).1
    have h2 := (hcoord_in_lu p₀ hp₀T' xplus hxplus i).2
    have hdiff : U.symm xplus i - U.symm xminus i = 2 * δ := by
      have : U.symm xplus - U.symm xminus = (2 * δ) • ei := by
        rw [← map_sub]
        have hsub : xplus - xminus = (2 * δ) • U ei := by
          dsimp [xplus, xminus]
          rw [two_mul, add_smul]
          abel
        rw [hsub, map_smul, U.symm_apply_apply]
      have hval := congrArg (fun w : Space 3 => w i) this
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ei,
        PiLp.single_apply, ↓reduceIte, mul_one] at hval
      exact hval
    dsimp [a']
    linarith
  have ha'_le_a : ∀ i : Fin 3, a' i ≤ aVec i := by
    intro i
    dsimp [a', u, l]
    have h1 : min (U.symm x₀ i + aVec i) 4 ≤ U.symm x₀ i + aVec i := min_le_left _ _
    have h2 : U.symm x₀ i ≤ max (U.symm x₀ i) (-4) := le_max_left _ _
    linarith
  have ha'_le_8 : ∀ i : Fin 3, a' i ≤ 8 := by
    intro i
    dsimp [a', u, l]
    have h1 : min (U.symm x₀ i + aVec i) 4 ≤ 4 := min_le_right _ _
    have h2 : (-4 : ℝ) ≤ max (U.symm x₀ i) (-4) := le_max_right _ _
    linarith
  have hx'₀_norm : ‖x'₀‖ ≤ 7 := by
    have hl_abs : ∀ i : Fin 3, (l i) ^ 2 ≤ 16 := by
      intro i
      have hlow : -4 ≤ l i := le_max_right _ _
      have hhigh : l i ≤ 4 := by
        have := ha'_ge i
        have hu : u i ≤ 4 := min_le_right _ _
        dsimp [a'] at this
        linarith
      nlinarith
    have hsq : ‖x'₀‖ ^ 2 ≤ 7 ^ 2 := by
      dsimp [x'₀]
      rw [U.norm_map, norm_sq_space3]
      linarith [hl_abs 0, hl_abs 1, hl_abs 2]
    nlinarith [norm_nonneg x'₀]
  let b : Fin 3 → Fin 3 → Fin LU := matBox LU hLU_pos U
  let qx : Fin 3 → Fin Lx := fun i => qIdx (-7) 7 Lx hLx_pos (x'₀ i)
  let qa : Fin 3 → Fin La := fun i =>
    ⟨Nat.floor (a' i / δ), by
      have h1 : (Nat.floor (a' i / δ) : ℝ) ≤ a' i / δ :=
        Nat.floor_le (div_nonneg (by linarith [ha'_ge i]) hδpos.le)
      have h2 : a' i / δ ≤ 8 / δ := div_le_div_of_nonneg_right (ha'_le_8 i) hδpos.le
      have h3 : 8 / δ < 9 / δ := div_lt_div_of_pos_right (by norm_num) hδpos
      exact_mod_cast (lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le h3 hLa_ge))⟩
  let idx : NetIdx LU Lx La := (b, qx, qa)
  have hU_match : matBox LU hLU_pos (netUOf LU hLU_pos b) = b := by
    have hex : ∃ U' : Space 3 ≃ₗᵢ[ℝ] Space 3, matBox LU hLU_pos U' = b := ⟨U, rfl⟩
    dsimp [netUOf]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hU_diff : ∀ w : Space 3, ‖(netUOf LU hLU_pos b).symm w - U.symm w‖ ≤ (δ / 100) * ‖w‖ := by
    intro w
    have hmat : ∀ i j : Fin 3,
        |(netUOf LU hLU_pos b) (EuclideanSpace.single j (1 : ℝ)) i -
          U (EuclideanSpace.single j (1 : ℝ)) i| ≤ 2 / (LU : ℝ) := by
      intro i j
      have hqeq : qIdx (-1) 1 LU hLU_pos ((netUOf LU hLU_pos b) (EuclideanSpace.single j 1) i) =
          qIdx (-1) 1 LU hLU_pos (U (EuclideanSpace.single j 1) i) :=
        congrFun (congrFun hU_match i) j
      have hbd : ∀ (W : Space 3 ≃ₗᵢ[ℝ] Space 3),
          -1 ≤ W (EuclideanSpace.single j 1) i ∧ W (EuclideanSpace.single j 1) i ≤ 1 := by
        intro W
        have h1 : |W (EuclideanSpace.single j 1) i| ≤ 1 := by
          calc |W (EuclideanSpace.single j 1) i|
              ≤ ‖W (EuclideanSpace.single j 1)‖ := abs_coord_le_norm _ i
            _ = ‖EuclideanSpace.single j (1 : ℝ)‖ := W.norm_map _
            _ = 1 := by simp
        exact abs_le.mp h1
      have := qIdx_dist_le (by norm_num : (-1 : ℝ) < 1) hLU_pos
        (hbd (netUOf LU hLU_pos b)).1 (hbd (netUOf LU hLU_pos b)).2 (hbd U).1 (hbd U).2 hqeq
      simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using this
    have hbase := linearIsometryEquiv_symm_diff_le (netUOf LU hLU_pos b) U (by positivity) hmat w
    have h6 : 6 * (2 / (LU : ℝ)) ≤ δ / 100 := by
      have hLUpos : (0 : ℝ) < (LU : ℝ) := Nat.cast_pos.mpr hLU_pos
      have h1 : 2000 ≤ (LU : ℝ) * δ := (div_le_iff₀ hδpos).mp hLU_ge
      rw [show 6 * (2 / (LU : ℝ)) = 12 / (LU : ℝ) by ring, div_le_div_iff₀ hLUpos (by norm_num)]
      linarith
    exact hbase.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg w))
  let xtilde : Space 3 :=
    WithLp.toLp 2 fun i : Fin 3 => -7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ)
  have hx_diff : ‖x'₀ - xtilde‖ ≤ δ / 4 := by
    have hLxpos : (0 : ℝ) < (Lx : ℝ) := Nat.cast_pos.mpr hLx_pos
    have hstep : 14 / (Lx : ℝ) ≤ δ / 10 := by
      have h1 : 140 ≤ (Lx : ℝ) * δ := (div_le_iff₀ hδpos).mp hLx_ge
      rw [div_le_div_iff₀ hLxpos (by norm_num)]
      linarith
    have hcoord : ∀ i : Fin 3, (x'₀ i - xtilde i) ^ 2 ≤ (δ / 10) ^ 2 := by
      intro i
      have hxi : -7 ≤ x'₀ i ∧ x'₀ i ≤ 7 := abs_le.mp ((abs_coord_le_norm x'₀ i).trans hx'₀_norm)
      have hb := qIdx_bounds (by norm_num : (-7 : ℝ) < 7) hLx_pos hxi.1 hxi.2
      have hxt : xtilde i = -7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ) := rfl
      have h1 : 0 ≤ x'₀ i - xtilde i := by
        rw [hxt]
        have := hb.1
        norm_num at this
        linarith
      have h2 : x'₀ i - xtilde i ≤ 14 / (Lx : ℝ) := by
        rw [hxt]
        have := hb.2
        have htop : (-7 : ℝ) + (7 - -7) * (((qx i : ℕ) : ℝ) + 1) / (Lx : ℝ) =
            (-7 + 14 * ((qx i : ℕ) : ℝ) / (Lx : ℝ)) + 14 / (Lx : ℝ) := by
          field_simp [hLxpos.ne']
          ring
        linarith
      have h3 : x'₀ i - xtilde i ≤ δ / 10 := h2.trans hstep
      nlinarith
    have hsq : ‖x'₀ - xtilde‖ ^ 2 ≤ (δ / 4) ^ 2 := by
      rw [norm_sq_space3]
      simp only [PiLp.sub_apply]
      nlinarith [hcoord 0, hcoord 1, hcoord 2, sq_nonneg δ]
    nlinarith [norm_nonneg (x'₀ - xtilde)]
  refine ⟨idx, ?_, ?_⟩
  · intro p hp x hx
    rw [mem_prism_iff]
    have hzx : ∀ i : Fin 3, 0 ≤ U.symm (x - x'₀) i ∧ U.symm (x - x'₀) i ≤ a' i := by
      intro i
      have hlu := hcoord_in_lu p hp x hx i
      have hval : U.symm (x - x'₀) i = U.symm x i - l i := by
        dsimp [x'₀]
        rw [map_sub, U.symm_apply_apply, PiLp.sub_apply, WithLp.ofLp_toLp]
      rw [hval]
      dsimp [a']
      exact ⟨by linarith [hlu.1], by linarith [hlu.2]⟩
    have hnorm_zx : ‖x - x'₀‖ ≤ 14 := by
      have hsq : ‖U.symm (x - x'₀)‖ ^ 2 ≤ 14 ^ 2 := by
        rw [norm_sq_space3]
        have h0 : (U.symm (x - x'₀) 0) ^ 2 ≤ 64 := by
          have := hzx 0; have := ha'_le_8 0; nlinarith
        have h1 : (U.symm (x - x'₀) 1) ^ 2 ≤ 64 := by
          have := hzx 1; have := ha'_le_8 1; nlinarith
        have h2 : (U.symm (x - x'₀) 2) ^ 2 ≤ 64 := by
          have := hzx 2; have := ha'_le_8 2; nlinarith
        linarith
      have hnorm_eq : ‖x - x'₀‖ = ‖U.symm (x - x'₀)‖ := (U.symm.norm_map _).symm
      rw [hnorm_eq]
      nlinarith [norm_nonneg (U.symm (x - x'₀))]
    have herr : ‖(netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀)‖ ≤ δ / 2 := by
      have hsplit : (netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀) =
          ((netUOf LU hLU_pos b).symm (x - x'₀) - U.symm (x - x'₀)) +
            (netUOf LU hLU_pos b).symm (x'₀ - xtilde) := by
        have : x - xtilde = (x - x'₀) + (x'₀ - xtilde) := by abel
        rw [this, map_add]
        abel
      rw [hsplit]
      calc ‖((netUOf LU hLU_pos b).symm (x - x'₀) - U.symm (x - x'₀)) +
              (netUOf LU hLU_pos b).symm (x'₀ - xtilde)‖
          ≤ ‖(netUOf LU hLU_pos b).symm (x - x'₀) - U.symm (x - x'₀)‖ +
              ‖(netUOf LU hLU_pos b).symm (x'₀ - xtilde)‖ := norm_add_le _ _
        _ ≤ (δ / 100) * ‖x - x'₀‖ + ‖x'₀ - xtilde‖ := by
              rw [(netUOf LU hLU_pos b).symm.norm_map]
              linarith [hU_diff (x - x'₀)]
        _ ≤ (δ / 100) * 14 + δ / 4 := by
              linarith [mul_le_mul_of_nonneg_left hnorm_zx (show (0 : ℝ) ≤ δ / 100 by positivity)]
        _ ≤ δ / 2 := by linarith
    have hcoord_ok : ∀ i : Fin 3,
        (netUOf LU hLU_pos b).symm (x - netXOf δ LU Lx hLU_pos b qx) i ∈ Icc 0 (netAOf δ La qa i) := by
      intro i
      let ones : Space 3 := WithLp.toLp 2 fun _ : Fin 3 => (1 : ℝ)
      have hshift : (netUOf LU hLU_pos b).symm (x - netXOf δ LU Lx hLU_pos b qx) =
          (netUOf LU hLU_pos b).symm (x - xtilde) + (δ / 2) • ones := by
        have : x - netXOf δ LU Lx hLU_pos b qx =
            (x - xtilde) + (δ / 2) • (netUOf LU hLU_pos b ones) := by
          dsimp [netXOf, xtilde, ones]; abel
        rw [this, map_add, map_smul, (netUOf LU hLU_pos b).symm_apply_apply]
      rw [hshift]
      have hval : ((netUOf LU hLU_pos b).symm (x - xtilde) + (δ / 2) • ones) i =
          (netUOf LU hLU_pos b).symm (x - xtilde) i + δ / 2 := by simp [ones]
      rw [hval]
      have hd : |(netUOf LU hLU_pos b).symm (x - xtilde) i - U.symm (x - x'₀) i| ≤ δ / 2 := by
        have h1 : |(netUOf LU hLU_pos b).symm (x - xtilde) i - U.symm (x - x'₀) i| ≤
            ‖(netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀)‖ := by
          simpa [PiLp.sub_apply] using
            abs_coord_le_norm ((netUOf LU hLU_pos b).symm (x - xtilde) - U.symm (x - x'₀)) i
        exact h1.trans herr
      have hdb := abs_le.mp hd
      have ha_up : a' i + δ ≤ netAOf δ La qa i := by
        dsimp [netAOf, qa]
        have hlt : a' i / δ < (Nat.floor (a' i / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hδpos).mp hlt
        linarith
      constructor
      · linarith [(hzx i).1, hdb.1]
      · linarith [(hzx i).2, hdb.2, ha_up]
    exact ⟨hcoord_ok 0, hcoord_ok 1, hcoord_ok 2⟩
  · have ha_2 : ∀ i : Fin 3, netAOf δ La qa i ≤ 2 * aVec i := by
      intro i
      dsimp [netAOf, qa]
      have hfl : (Nat.floor (a' i / δ) : ℝ) ≤ a' i / δ :=
        Nat.floor_le (div_nonneg (by linarith [ha'_ge i]) hδpos.le)
      have hmul : (Nat.floor (a' i / δ) : ℝ) * δ ≤ a' i := (le_div_iff₀ hδpos).mp hfl
      have hle1 : (((Nat.floor (a' i / δ) : ℝ) + 2) * δ) ≤ 2 * a' i := by
        linarith [ha'_ge i]
      linarith [ha'_le_a i]
    have h0 := ha_2 0
    have h1 := ha_2 1
    have h2 := ha_2 2
    simp only [aVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    have hnn0 : 0 ≤ netAOf δ La qa 0 := by dsimp [netAOf]; positivity
    have hnn1 : 0 ≤ netAOf δ La qa 1 := by dsimp [netAOf]; positivity
    have hnn2 : 0 ≤ netAOf δ La qa 2 := by dsimp [netAOf]; positivity
    dsimp [idx]
    calc netAOf δ La qa 0 * netAOf δ La qa 1 * netAOf δ La qa 2
        ≤ (2 * a₀) * (2 * a₁) * (2 * a₂) :=
          mul_le_mul (mul_le_mul h0 h1 hnn1 (by positivity)) h2 hnn2 (by positivity)
      _ = 8 * (a₀ * a₁ * a₂) := by ring

private lemma h2_proof : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro η' hη'
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_asymp⟩ := exists_delta0_for_eta hη'
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro δ hδpos hδle K hK T V hVmeas hTne hTbd hCWA hShade
  have hδ1 : δ ≤ 1 := hδle.trans hδ₀_le1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK
  let M : ℕ := Nat.ceil K
  have hM_ge_K : K ≤ (M : ℝ) := Nat.le_ceil K
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hKpos
  have hM_le_2K : (M : ℝ) ≤ 2 * K := by
    have hlt : (M : ℝ) < K + 1 := Nat.ceil_lt_add_one hKpos.le
    linarith
  let N : ℕ := max (Nat.ceil (2 / δ)) (4 * M * T.card + 1)
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNδ : 2 / (N : ℝ) ≤ δ := by
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil (2 / δ)
    have h2 : (Nat.ceil (2 / δ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    rw [div_le_iff₀ hNpos_real]
    have := (div_le_iff₀ hδpos).mp (h1.trans h2)
    linarith
  have hN_coll : ((M : ℝ) ^ 2 * (T.card : ℝ) ^ 2) / (N : ℝ) ^ 3 ≤ 1 / 4 := by
    have hge : (4 * (M : ℝ) * (T.card : ℝ) : ℝ) ≤ (N : ℝ) := by
      have : 4 * M * T.card ≤ N := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have hT1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hTne.card_pos
    rw [div_le_iff₀ (pow_pos hNpos_real 3)]
    have hcube : (4 * (M : ℝ) * (T.card : ℝ)) ^ 3 ≤ (N : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    have hMT1 : (1 : ℝ) ≤ (M : ℝ) * (T.card : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hT1
    have hMT3 : (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 * (T.card : ℝ) ^ 3 := by
      have h1 : ((M : ℝ) * (T.card : ℝ)) ^ 2 ≤
          ((M : ℝ) * (T.card : ℝ)) ^ 2 * ((M : ℝ) * (T.card : ℝ)) :=
        le_mul_of_one_le_right (sq_nonneg _) hMT1
      linarith [show ((M : ℝ) * (T.card : ℝ)) ^ 2 = (M : ℝ) ^ 2 * (T.card : ℝ) ^ 2 by ring,
        show ((M : ℝ) * (T.card : ℝ)) ^ 2 * ((M : ℝ) * (T.card : ℝ)) =
          (M : ℝ) ^ 3 * (T.card : ℝ) ^ 3 by ring]
    have h64 : (4 * (M : ℝ) * (T.card : ℝ)) ^ 3 = 64 * ((M : ℝ) ^ 3 * (T.card : ℝ) ^ 3) := by ring
    have hMT3_nn : (0 : ℝ) ≤ (M : ℝ) ^ 3 * (T.card : ℝ) ^ 3 := by positivity
    linarith
  let LU : ℕ := Nat.ceil (2000 / δ)
  let Lx : ℕ := Nat.ceil (140 / δ)
  let La : ℕ := Nat.ceil (9 / δ)
  have hLU_pos : 0 < LU := Nat.ceil_pos.mpr (by positivity)
  have hLx_pos : 0 < Lx := Nat.ceil_pos.mpr (by positivity)
  have hLU_ge : 2000 / δ ≤ (LU : ℝ) := Nat.le_ceil (2000 / δ)
  have hLx_ge : 140 / δ ≤ (Lx : ℝ) := Nat.le_ceil (140 / δ)
  have hLa_ge : 9 / δ ≤ (La : ℝ) := Nat.le_ceil (9 / δ)
  have hLU_le : (LU : ℝ) ≤ 2001 / δ := by
    have hlt : (LU : ℝ) < 2000 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδ1
    linarith [show 2000 / δ + 1 / δ = 2001 / δ by ring]
  have hLx_le : (Lx : ℝ) ≤ 2001 / δ := by
    have hlt : (Lx : ℝ) < 140 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδ1
    have h2 : 140 / δ ≤ 2000 / δ := by gcongr; norm_num
    linarith [show 2000 / δ + 1 / δ = 2001 / δ by ring]
  have hLa_le : (La : ℝ) ≤ 2001 / δ := by
    have hlt : (La : ℝ) < 9 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδ1
    have h2 : 9 / δ ≤ 2000 / δ := by gcongr; norm_num
    linarith [show 2000 / δ + 1 / δ = 2001 / δ by ring]
  have hIdx_card : (Fintype.card (NetIdx LU Lx La) : ℝ) ≤ (2001 / δ) ^ 15 := by
    have hc : Fintype.card (NetIdx LU Lx La) = LU ^ 9 * Lx ^ 3 * La ^ 3 := by
      dsimp [NetIdx]
      simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      ring
    rw [hc]
    push_cast
    have h1 : (LU : ℝ) ^ 9 ≤ (2001 / δ) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLU_le 9
    have h2 : (Lx : ℝ) ^ 3 ≤ (2001 / δ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLx_le 3
    have h3 : (La : ℝ) ^ 3 ≤ (2001 / δ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLa_le 3
    calc (LU : ℝ) ^ 9 * (Lx : ℝ) ^ 3 * (La : ℝ) ^ 3
        ≤ (2001 / δ) ^ 9 * (2001 / δ) ^ 3 * (2001 / δ) ^ 3 := by gcongr
      _ = (2001 / δ) ^ 15 := by ring
  obtain ⟨v, hv_inj, hv_net⟩ := exists_good_shifts (Idx := NetIdx LU Lx La)
    hδpos hK hM_pos hM_le_2K hN_pos hNδ T hTne hN_coll hIdx_card
    (fun idx => netUOf LU hLU_pos idx.1)
    (fun idx => netXOf δ LU Lx hLU_pos idx.1 idx.2.1)
    (fun idx => netAOf δ La idx.2.2)
    (fun idx i => by dsimp [netAOf]; nlinarith [Nat.cast_nonneg (α := ℝ) (idx.2.2 i : ℕ)])
    hCWA
  let shiftMap : Fin M × (Direction 3 × Space 3) → Direction 3 × Space 3 :=
    fun jp => (jp.2.1, jp.2.2 + gridPt N (v jp.1))
  have hshift_inj : Set.InjOn shiftMap ((((Finset.univ : Finset (Fin M)) ×ˢ T :
      Finset (Fin M × (Direction 3 × Space 3))) : Set (Fin M × (Direction 3 × Space 3)))) := by
    intro a ha b hb heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp ha) with ⟨_, haT⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hb) with ⟨_, hbT⟩
    have hfst : a.2.1 = b.2.1 := (Prod.mk.inj heq).1
    have hsnd : a.2.2 + gridPt N (v a.1) = b.2.2 + gridPt N (v b.1) := (Prod.mk.inj heq).2
    by_cases hj : a.1 = b.1
    · have hp2 : a.2.2 = b.2.2 := by rw [hj] at hsnd; exact add_right_cancel hsnd
      exact Prod.ext hj (Prod.ext hfst hp2)
    · exact absurd hsnd (hv_inj a.1 b.1 hj a.2 haT b.2 hbT)
  let Tb : Finset (Direction 3 × Space 3) := ((Finset.univ : Finset (Fin M)) ×ˢ T).image shiftMap
  let Vb : Set (Space 3) := ⋃ j : Fin M, (fun x : Space 3 => x + gridPt N (v j)) '' V
  have hTb_card : Tb.card = M * T.card := by
    rw [Finset.card_image_of_injOn hshift_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
  have hTb_ne : Tb.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hTne
    exact ⟨shiftMap (⟨0, hM_pos⟩, p₀),
      Finset.mem_image.mpr ⟨(⟨0, hM_pos⟩, p₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hp₀⟩, rfl⟩⟩
  have hVb_meas : MeasurableSet Vb :=
    MeasurableSet.iUnion fun j => measurableSet_image_add_right _ hVmeas
  have hTb_bd : ∀ p ∈ Tb, ‖p.2‖ ≤ 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, hmem, rfl⟩
    have hqT : q ∈ T := (Finset.mem_product.mp hmem).2
    calc ‖q.2 + gridPt N (v j)‖
        ≤ ‖q.2‖ + ‖gridPt N (v j)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hTbd q hqT) (norm_gridPt_le_one hN_pos _)
      _ = 2 := by norm_num
  have hTb_shade : ∀ p ∈ Tb, ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ Vb) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨j, q⟩, hmem, rfl⟩
    have hqT : q ∈ T := (Finset.mem_product.mp hmem).2
    have hsub : (fun x : Space 3 => x + gridPt N (v j)) '' (tube δ q ∩ V) ⊆
        tube δ (q.1, q.2 + gridPt N (v j)) ∩ Vb := by
      rintro _ ⟨x, ⟨hxt, hxV⟩, rfl⟩
      refine ⟨?_, Set.mem_iUnion.mpr ⟨j, ⟨x, hxV, rfl⟩⟩⟩
      rw [tube_translate]
      exact ⟨x, hxt, rfl⟩
    calc ENNReal.ofReal (δ ^ η' * δ ^ 2)
        ≤ volume (tube δ q ∩ V) := hShade q hqT
      _ = volume ((fun x : Space 3 => x + gridPt N (v j)) '' (tube δ q ∩ V)) :=
            (volume_image_add_right _ _).symm
      _ ≤ volume (tube δ (q.1, q.2 + gridPt N (v j)) ∩ Vb) := measure_mono hsub
  have hVb_vol : volume Vb ≤ ENNReal.ofReal (2 * K) * volume V := by
    calc volume Vb
        ≤ ∑' j : Fin M, volume ((fun x : Space 3 => x + gridPt N (v j)) '' V) :=
            measure_iUnion_le _
      _ = ∑ j : Fin M, volume ((fun x : Space 3 => x + gridPt N (v j)) '' V) := tsum_fintype _
      _ = ∑ _j : Fin M, volume V :=
            Finset.sum_congr rfl fun j _ => volume_image_add_right _ V
      _ = (M : ℝ≥0∞) * volume V := by simp
      _ ≤ ENNReal.ofReal (2 * K) * volume V := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hM_le_2K
  have hTb_cwa : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ Tb, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ δ ^ (-η') * (a₀ * a₁ * a₂) * (Tb.card : ℝ) := by
    intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
    by_cases hT'empty : T' = ∅
    · subst hT'empty
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT'empty
      obtain ⟨idx, hT'_in_net, hvol_ratio⟩ :=
        exists_covering_net_prism hδpos hδ1 hLU_pos hLx_pos hLU_ge hLx_ge hLa_ge
          U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'ne (fun p hp => hTb_bd p (hT'sub hp)) hT'in
      let Rnet : Set (Space 3) :=
        prism (netUOf LU hLU_pos idx.1) (netXOf δ LU Lx hLU_pos idx.1 idx.2.1)
          (netAOf δ La idx.2.2 0) (netAOf δ La idx.2.2 1) (netAOf δ La idx.2.2 2)
      let Vnet : ℝ := netAOf δ La idx.2.2 0 * netAOf δ La idx.2.2 1 * netAOf δ La idx.2.2 2
      have hVnet_nn : 0 ≤ Vnet := by
        dsimp [Vnet, netAOf]; positivity
      have hT'_card_le : (T'.card : ℝ) ≤
          ∑ j : Fin M, ((T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card : ℝ) := by
        have hsub_img : T' ⊆
            (Finset.univ : Finset (Fin M)).biUnion fun j =>
              (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).image
                (fun q => (q.1, q.2 + gridPt N (v j))) := by
          intro p hp
          rcases Finset.mem_image.mp (hT'sub hp) with ⟨⟨j, q⟩, hmem, rfl⟩
          have hqT : q ∈ T := (Finset.mem_product.mp hmem).2
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
          exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqT, hT'_in_net _ hp⟩, rfl⟩
        have hnat : T'.card ≤
            ∑ j : Fin M, (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card := by
          calc T'.card
              ≤ ((Finset.univ : Finset (Fin M)).biUnion fun j =>
                  (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).image
                    (fun q => (q.1, q.2 + gridPt N (v j)))).card := Finset.card_le_card hsub_img
            _ ≤ ∑ j : Fin M,
                  ((T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).image
                    (fun q => (q.1, q.2 + gridPt N (v j)))).card := Finset.card_biUnion_le
            _ ≤ ∑ j : Fin M,
                  (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card :=
                  Finset.sum_le_sum fun j _ => Finset.card_image_le
        have hcast : (T'.card : ℝ) ≤
            ((∑ j : Fin M, (T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        rwa [Nat.cast_sum] at hcast
      let thresh : ℝ := 20 + 15 * Real.log (2001 / δ)
      have hthresh_nn : 0 ≤ thresh := by
        dsimp [thresh]
        have hlog_nn : 0 ≤ Real.log (2001 / δ) :=
          Real.log_nonneg (by rw [one_le_div hδpos]; linarith)
        linarith
      have hTb_real : (Tb.card : ℝ) = (M : ℝ) * (T.card : ℝ) := by
        rw [hTb_card]; push_cast; rfl
      calc (T'.card : ℝ)
          ≤ ∑ j : Fin M, ((T.filter fun q => tube δ (q.1, q.2 + gridPt N (v j)) ⊆ Rnet).card : ℝ) :=
              hT'_card_le
        _ ≤ thresh * (K * Vnet * (T.card : ℝ)) := hv_net idx
        _ ≤ thresh * ((M : ℝ) * Vnet * (T.card : ℝ)) := by gcongr
        _ = thresh * Vnet * (Tb.card : ℝ) := by rw [hTb_real]; ring
        _ ≤ thresh * (8 * (a₀ * a₁ * a₂)) * (Tb.card : ℝ) := by gcongr
        _ = (8 * thresh) * (a₀ * a₁ * a₂) * (Tb.card : ℝ) := by ring
        _ ≤ δ ^ (-η') * (a₀ * a₁ * a₂) * (Tb.card : ℝ) := by
              have h8t : 8 * thresh ≤ δ ^ (-η') := hδ₀_asymp δ hδpos hδle
              have hvol_nn : 0 ≤ a₀ * a₁ * a₂ := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h8t hvol_nn) (Nat.cast_nonneg _)
  exact ⟨Tb, Vb, hVb_meas, hTb_ne, hTb_bd, hTb_cwa, hTb_shade, hVb_vol⟩

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2.h2_proof
