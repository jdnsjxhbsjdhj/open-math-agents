import OMAStatements.S_mo_82303
import Mathlib

open Matrix OMA.S_mo_82303

namespace OMA_Helpers

lemma scale (M : Mat) (w : Vec) (j : Fin 4) :
    columnSum (M * diagonal w) j = columnSum M j * ‖w j‖ := by
  simp only [columnSum, mul_diagonal, norm_mul, Finset.sum_mul]

lemma bound (M : Mat) (j : Fin 4) : columnSum M j ≤ normOne M :=
  Finset.le_sup' (columnSum M) (Finset.mem_univ j)

lemma optimal (B C : Mat) (w : Vec) (hb : B.det ≠ 0) (hc : C.det ≠ 0)
    (hu : ∀ j, columnSum B j = 1) (he : B * diagonal w = C) :
    condition B ≤ condition C := by
  have hn : normOne B = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => (hu j).le
    · exact (hu 0).symm.le.trans (bound B 0)
  have hw (i : Fin 4) : ‖w i‖ ≤ normOne C := by
    have h := bound C i
    rwa [← he, scale, hu, one_mul, he] at h
  have hi : B⁻¹ = diagonal w * C⁻¹ := by
    calc
      B⁻¹ = B⁻¹ * (C * C⁻¹) := by
        rw [mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hc), mul_one]
      _ = diagonal w * C⁻¹ := by
        rw [← mul_assoc, ← he, ← mul_assoc,
          nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb), one_mul]
  unfold condition
  rw [hn, one_mul, hi]
  apply Finset.sup'_le
  intro j _
  calc
    _ ≤ normOne C * columnSum C⁻¹ j := by
      unfold columnSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [diagonal_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound C⁻¹ j)
      ((norm_nonneg _).trans (hw 0))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy v A B d
  have hs : A.det = 0 ↔ T.det = 0 ∨ ∃ j, v j = 0 := by
    simp [A, det_mul, det_diagonal, Finset.prod_eq_zero_iff]
  refine ⟨hs, fun h u => by rw [det_mul, h, zero_mul], ?_⟩
  intro ha
  have ht : T.det ≠ 0 := fun h => ha (hs.mpr (.inl h))
  have hv (j) : v j ≠ 0 := fun h => ha (hs.mpr (.inr ⟨j, h⟩))
  have hp (j) : 0 < columnSum T j := by
    have h : ¬ ∀ i, T i j = 0 := fun e => ht (det_eq_zero_of_column_eq_zero j e)
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _)
      ⟨i, Finset.mem_univ _, norm_pos_iff.mpr hi⟩
  have hn (j) : (columnSum T j : ℂ) ≠ 0 := by
    exact_mod_cast (hp j).ne'
  have hd (j) : d j ≠ 0 := mul_ne_zero (hn j) (hv j)
  have hu (j) : columnSum B j = 1 := by
    unfold B balanced
    rw [scale, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp j),
      mul_inv_cancel₀ (hp j).ne']
  have he : B * diagonal d = A := by
    unfold B balanced A
    rw [mul_assoc, diagonal_mul_diagonal]
    simp only [d, factors, inv_mul_cancel_left₀ (hn _)]
  have hb : B.det ≠ 0 := by
    intro h
    apply ha
    rw [← he, det_mul, h, zero_mul]
  refine ⟨hd, hu, hb, ?_, ?_, ?_⟩
  · intro a b
    rw [mulVec_mulVec, he]
  · intro z b
    rw [mulVec_mulVec, ← he, mul_assoc, diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hd _), diagonal_one, mul_one]
  · intro u h
    apply optimal B (A * diagonal u) (fun j => d j * u j) hb _ hu
    · rw [← diagonal_mul_diagonal, ← mul_assoc, he]
    · rw [det_mul, det_diagonal]
      exact mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr fun i _ => h i)
