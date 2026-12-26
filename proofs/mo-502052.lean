import OMAStatements.S_mo_502052
import Mathlib

open OMA.S_mo_502052

namespace O262M502052

lemma exp_half_log {s : ℝ} (hs : 0 < s) : Real.exp (Real.log s / 2) = Real.sqrt s := by
  have h : Real.exp (Real.log s / 2) ^ 2 = s := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hs]
  conv_rhs => rw [← h]
  rw [Real.sqrt_sq (Real.exp_pos _).le]

lemma HG (p : (Fin 6 → ℝ) × (Fin 2 → ℝ)) (hp : p.2 ∈ circ) : G p ∈ W ∧ H (G p) = p := by
  have hc : p.2 0 ^ 2 + p.2 1 ^ 2 = 1 := hp
  have he := Real.exp_pos (p.1 5)
  have hs : (Real.exp (p.1 5) * p.2 0) ^ 2 + (Real.exp (p.1 5) * p.2 1) ^ 2 =
      Real.exp (p.1 5) ^ 2 := by
    linear_combination Real.exp (p.1 5) ^ 2 * hc
  have hq : Real.sqrt (Real.exp (p.1 5) ^ 2) = Real.exp (p.1 5) := Real.sqrt_sq he.le
  have hl : Real.log (Real.exp (p.1 5) ^ 2) / 2 = p.1 5 := by
    rw [Real.log_pow, Real.log_exp]; push_cast; ring
  refine ⟨?_, ?_⟩
  · show (G p 5) ^ 2 + (G p 6) ^ 2 ≠ 0
    simp only [G]
    simp only [Matrix.cons_val, hs]
    positivity
  · apply Prod.ext
    · funext i
      fin_cases i <;> simp [G, H, hs, hl]
    · funext i
      fin_cases i <;> simp [G, H, hs, hq, he.ne']

lemma GH (y : Fin 7 → ℝ) (hy : y ∈ W) : (H y).2 ∈ circ ∧ G (H y) = y := by
  have hy' : y 5 ^ 2 + y 6 ^ 2 ≠ 0 := hy
  have hpos : 0 < y 5 ^ 2 + y 6 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hy')
  have hr : Real.sqrt (y 5 ^ 2 + y 6 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hr2 : Real.sqrt (y 5 ^ 2 + y 6 ^ 2) ^ 2 = y 5 ^ 2 + y 6 ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨?_, ?_⟩
  · show (H y).2 0 ^ 2 + (H y).2 1 ^ 2 = 1
    simp only [H, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, div_pow, hr2, ← add_div, div_self hy']
  · funext i
    fin_cases i <;> simp [G, H, exp_half_log hpos, hr] <;> field_simp

lemma sumS (y : Fin 7 → ℝ) : ∑ i, S y i ^ 2 = 1 := by
  have hr : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [Fin.sum_univ_castSucc]
  simp only [S, Fin.snoc_castSucc, Fin.snoc_last]
  have e : ∑ i : Fin 7, (2 * y i / (1 + ∑ j, y j ^ 2)) ^ 2 =
      4 * (∑ j, y j ^ 2) / (1 + ∑ j, y j ^ 2) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow]; ring
  rw [e]
  have h1 : (1 + ∑ j, y j ^ 2) ≠ 0 := by positivity
  have h2 : (∑ j, y j ^ 2 + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma TS (y : Fin 7 → ℝ) : S y (Fin.last 7) ≠ 1 ∧ T (S y) = y := by
  have hr : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : (∑ j, y j ^ 2 + 1) ≠ 0 := by positivity
  have h1 : (1 + ∑ j, y j ^ 2) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · simp only [S, Fin.snoc_last]
    intro h
    rw [div_eq_one_iff_eq h2] at h
    linarith
  · funext i
    simp only [T, S, Fin.snoc_castSucc, Fin.snoc_last]
    have h3 : 1 - (∑ j, y j ^ 2 - 1) / (∑ j, y j ^ 2 + 1) = 2 / (1 + ∑ j, y j ^ 2) := by
      field_simp
      ring
    rw [h3]
    field_simp

lemma ST (x : Fin 8 → ℝ) (hx : x ∈ sph) (hl : x (Fin.last 7) ≠ 1) : S (T x) = x := by
  have hs : ∑ i, x i ^ 2 = 1 := hx
  rw [Fin.sum_univ_castSucc] at hs
  obtain ⟨c, hcd⟩ : ∃ c, c = x (Fin.last 7) := ⟨_, rfl⟩
  rw [← hcd] at hs hl
  have hc : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  have hr : ∑ j, T x j ^ 2 = (1 + c) / (1 - c) := by
    simp only [T, div_pow, ← hcd]
    rw [← Finset.sum_div]
    have : ∑ i : Fin 7, x (Fin.castSucc i) ^ 2 = 1 - c ^ 2 := by linarith
    rw [this]
    field_simp
    ring
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [S, Fin.snoc_last]
    rw [hr, ← hcd]
    have h4 : (1 + c) / (1 - c) + 1 ≠ 0 := by
      rw [div_add_one hc]
      exact div_ne_zero (by ring_nf; norm_num) hc
    field_simp
    ring
  · simp only [S, Fin.snoc_castSucc]
    rw [hr]
    simp only [T, ← hcd]
    have h4 : 1 + (1 + c) / (1 - c) ≠ 0 := by
      rw [one_add_div hc]
      exact div_ne_zero (by ring_nf; norm_num) hc
    field_simp
    ring

lemma sG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [G] <;> fun_prop

lemma sH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H W := by
  have hpos : ∀ y ∈ W, Real.sqrt (y 5 ^ 2 + y 6 ^ 2) ≠ 0 := fun y hy =>
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hy))).ne'
  have hsq : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin 7 → ℝ => Real.sqrt (y 5 ^ 2 + y 6 ^ 2)) W :=
    ContDiffOn.sqrt (by fun_prop) (fun y hy => hy)
  refine ContDiffOn.prodMk (contDiffOn_pi.2 fun i => ?_) (contDiffOn_pi.2 fun i => ?_)
  · fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 7)).contDiffOn
    · exact (contDiff_apply ℝ ℝ (1 : Fin 7)).contDiffOn
    · exact (contDiff_apply ℝ ℝ (2 : Fin 7)).contDiffOn
    · exact (contDiff_apply ℝ ℝ (3 : Fin 7)).contDiffOn
    · exact (contDiff_apply ℝ ℝ (4 : Fin 7)).contDiffOn
    · simp only [H]
      exact (ContDiffOn.log (by fun_prop) (fun y hy => hy)).div_const 2
  · fin_cases i
    · simp only [H]
      exact ContDiffOn.div (by fun_prop) hsq hpos
    · simp only [H]
      exact ContDiffOn.div (by fun_prop) hsq hpos

lemma sS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [S, Fin.snoc_last]
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun y => by positivity)
  · simp only [S, Fin.snoc_castSucc]
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun y => by positivity)

lemma sT : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T {x | x (Fin.last 7) ≠ 1} := by
  refine contDiffOn_pi.2 fun i => ?_
  exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => sub_ne_zero.mpr (Ne.symm hx))

lemma openW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const

lemma image (U : Set (Fin 6 → ℝ)) (hU : IsOpen U) : ∃ O : Set (Fin 8 → ℝ), IsOpen O ∧
      ∀ x, (x ∈ O ∧ x ∈ sph) ↔
        ∃ p : (Fin 6 → ℝ) × (Fin 2 → ℝ), p.1 ∈ U ∧ p.2 ∈ circ ∧ S (G p) = x := by
  refine ⟨{x | x (Fin.last 7) ≠ 1} ∩ T ⁻¹' (W ∩ H ⁻¹' (Prod.fst ⁻¹' U)), ?_, ?_⟩
  · have hA : IsOpen {x : Fin 8 → ℝ | x (Fin.last 7) ≠ 1} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have hB : IsOpen (W ∩ H ⁻¹' (Prod.fst ⁻¹' U)) :=
      sH.continuousOn.isOpen_inter_preimage openW (hU.preimage continuous_fst)
    exact sT.continuousOn.isOpen_inter_preimage hA hB
  · intro x
    constructor
    · rintro ⟨⟨hl, hTW, hHU⟩, hsph⟩
      refine ⟨H (T x), hHU, (GH _ hTW).1, ?_⟩
      rw [(GH _ hTW).2, ST x hsph hl]
    · rintro ⟨p, hpU, hpc, rfl⟩
      obtain ⟨hGW, hHG⟩ := HG p hpc
      obtain ⟨hl, hts⟩ := TS (G p)
      refine ⟨⟨hl, ?_, ?_⟩, sumS _⟩
      · show T (S (G p)) ∈ W
        rw [hts]; exact hGW
      · show (H (T (S (G p)))).1 ∈ U
        rw [hts, hHG]; exact hpU

end O262M502052

theorem OMA.solution : type_of% @OMA.S_mo_502052.main :=
  ⟨O262M502052.HG, O262M502052.GH, O262M502052.openW, O262M502052.sG, O262M502052.sH,
    fun y => ⟨O262M502052.sumS y, O262M502052.TS y⟩, O262M502052.ST, O262M502052.sS,
    O262M502052.sT, O262M502052.image⟩
