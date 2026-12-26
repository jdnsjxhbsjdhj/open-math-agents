import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H2_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped ENNReal BigOperators

private def box (r : ℝ) : Fin 2 → ℝ := fun d => if d = 0 then 1 else r

private def leftRegion (m : ℕ) (r ε : ℝ) : Set (Config m) :=
  {x | Admissible (box r) ε x ∧ ∀ i, x (i, 0) ≤ -ε}

private noncomputable def directions (m : ℕ) : Measure (Config m) :=
  normalize ((Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict
    (Metric.sphere (0 : Config m) (Real.sqrt (2 * (m : ℝ)))))

private def arrivals {m : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) (B : Set (Config m)) :
    Set (Config m × Config m) :=
  {z | ∃ y, Reaches R ε T z.1 z.2 y ∧ y ∈ B}

/-- The unconditioned billiard transports at most the available position volume
to each measurable target on a fixed velocity sphere. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
      cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
      0 < T → ∀ B : Set (Config (n + 2)), MeasurableSet B →
      ((volume : Measure (Config (n + 2))).prod (directions (n + 2)))
        (arrivals (box r) ε T B) ≤ volume B

/-- A lower volume bound for admissible configurations on the left. -/
def H2 : Prop :=
  ∀ (r cMax : ℝ), 0 < r → 0 < cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε : ℝ), N ≤ n → 0 < ε →
      ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
      ENNReal.ofReal (r / 4) ^ (n + 2) ≤ volume (leftRegion (n + 2) r ε)

section Helpers

private lemma normalize_isFiniteMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteMeasure (normalize μ) := by
  refine ⟨?_⟩
  change (μ univ)⁻¹ * μ univ < ⊤
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  · rcases eq_or_ne (μ univ) ⊤ with ht | ht
    · simp [ht]
    · rw [ENNReal.inv_mul_cancel h0 ht]
      exact ENNReal.one_lt_top

private def width {m : ℕ} (r a : ℝ) (s : Finset (Fin m)) (p : Fin m × Fin 2) : ℝ :=
  if p.2 = 0 then if p.1 ∈ s then a else 1 else r

private def cylinder {m : ℕ} (r a : ℝ) (s : Finset (Fin m)) : Set (Config m) :=
  {y | ∀ p, y p ∈ Icc (-width r a s p) (width r a s p)}

private lemma cylinder_meas {m : ℕ} (r a : ℝ) (s : Finset (Fin m)) :
    MeasurableSet (cylinder r a s) := by
  have h : cylinder r a s = ⋂ p, (fun y : Config m => y p) ⁻¹'
      Icc (-width r a s p) (width r a s p) := by
    ext y
    simp [cylinder]
  rw [h]
  exact MeasurableSet.iInter fun p => measurableSet_Icc.preimage
    (EuclideanSpace.proj p).continuous.measurable

private lemma cylinder_vol {m : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (s : Finset (Fin m)) :
    volume (cylinder r a s) = ENNReal.ofReal (4 * r) ^ m * ENNReal.ofReal a ^ s.card := by
  classical
  let e := (MeasurableEquiv.toLp 2 ((Fin m × Fin 2) → ℝ)).symm
  let I := fun p => Icc (-width r a s p) (width r a s p)
  have h : cylinder r a s = e ⁻¹' pi univ I := by
    ext x
    change (∀ p, x p ∈ I p) ↔ e x ∈ pi univ I
    rw [Set.mem_pi]
    simp only [Set.mem_univ, true_implies]
    rfl
  rw [h, ← e.map_apply, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin m × Fin 2)).map_eq, volume_pi_pi, Fintype.prod_prod_type]
  have hfactor (i : Fin m) : (∏ d, volume (I (i, d))) =
      ENNReal.ofReal (4 * r) * (if i ∈ s then ENNReal.ofReal a else 1) := by
    rw [Fin.prod_univ_two, show I (i, 1) = Icc (-r) r by simp [I, width]]
    by_cases hi : i ∈ s
    · rw [show I (i, 0) = Icc (-a) a by simp [I, width, hi], if_pos hi,
        Real.volume_Icc, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring
    · rw [show I (i, 0) = Icc (-1 : ℝ) 1 by simp [I, width, hi], if_neg hi, mul_one,
        Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_const, Finset.univ_inter]

private lemma reached_admissible {m : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} {x v y : Config m}
    (h : Reaches R ε T x v y) : Admissible R ε y := by
  obtain ⟨k, t, q, w, ht, _, _, _, hy, _, hseg, _⟩ := h
  let j := Fin.last k
  obtain ⟨hstep, hvalid⟩ := hseg j
  have ha := hvalid (t j.succ) ⟨ht.monotone j.castSucc_le_succ, le_rfl⟩
  rw [← hstep] at ha
  simpa [j, Fin.succ_last, hy] using ha

end Helpers

theorem main : H1 → H2 → OMA.R_mo_463063_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 r cMin cMax hr hc hcc
  obtain ⟨N₁, h₁⟩ := h1 r cMin cMax hr hc hcc
  obtain ⟨N₂, h₂⟩ := h2 r cMax hr (hc.trans_le hcc)
  refine ⟨16, by norm_num, max N₁ N₂, ?_⟩
  intro n ε T a hn hmin hmax ht ha ha1 s
  have he : 0 < ε := by
    by_contra! hnε
    have hnonpos : ((n + 2 : ℕ) : ℝ) * ε ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hnε
    linarith
  let L := leftRegion (n + 2) r ε
  let ν := directions (n + 2)
  let B := cylinder r a s
  let E := arrivals (box r) ε T B
  have hL : ENNReal.ofReal (r / 4) ^ (n + 2) ≤ volume L :=
    h₂ n ε (le_of_max_le_right hn) he hmax
  have hE : ((volume : Measure (Config (n + 2))).prod ν) E ≤ volume B :=
    h₁ n ε T (le_of_max_le_left hn) hmin hmax ht B (cylinder_meas _ _ _)
  let _ : IsFiniteMeasure ν := normalize_isFiniteMeasure _
  have hsub : {z : Config (n + 2) × Config (n + 2) |
        ∃ y, Reaches (box r) ε T z.1 z.2 y ∧ ∀ i ∈ s, |y (i, 0)| ≤ a} ⊆ E := by
    intro z hz
    obtain ⟨y, hy, hs⟩ := hz
    refine ⟨y, hy, ?_⟩
    rintro ⟨i, d⟩
    have hw : |y (i, d)| ≤ box r d := (reached_admissible hy).1 i d |>.trans (by linarith)
    apply abs_le.mp
    by_cases hd : d = 0
    · subst d
      by_cases hi : i ∈ s
      · simpa [width, hi] using hs i hi
      · simpa [width, hi, box] using hw
    · simpa [width, hd, box] using hw
  change initialLaw (n + 2) (box r) ε 1 _ ≤ _
  apply (measure_mono hsub).trans
  have hLaw : initialLaw (n + 2) (box r) ε 1 =
      (volume L)⁻¹ • ((volume.restrict L).prod ν) := by
    unfold initialLaw
    simp only [mul_one]
    change (normalize (volume.restrict L)).prod ν = _
    rw [OMA.S_mo_463063.normalize, Measure.restrict_apply_univ, Measure.prod_smul_left]
  rw [hLaw, Measure.smul_apply, smul_eq_mul]
  have hdom : ((volume.restrict L).prod ν) E ≤ volume B :=
    ((Measure.prod_mono Measure.restrict_le_self le_rfl) E).trans hE
  refine (mul_le_mul' (ENNReal.inv_le_inv.mpr hL) hdom).trans_eq ?_
  rw [cylinder_vol hr ha s, ENNReal.inv_pow, ← mul_assoc, ← mul_pow,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 3
  field_simp
  norm_num

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H2_R1
