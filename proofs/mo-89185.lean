import OMAStatements.S_mo_89185
import Mathlib

section

open OMA.S_mo_89185 Polynomial

lemma tg_coeff (d k : ℕ) : (truncGeom d).coeff k = if k < d - 1 then 1 else 0 := by
  simp [truncGeom]

lemma tg_nonneg (d : ℕ) : ∀ m k, 0 ≤ (truncGeom d ^ m).coeff k
  | 0, k => by rw [pow_zero, coeff_one]; positivity
  | m + 1, k => by
    rw [pow_succ, coeff_mul]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (tg_nonneg d m _) (by rw [tg_coeff]; positivity)

lemma tg_deg (d : ℕ) : (truncGeom d).natDegree ≤ d - 2 :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ by rw [tg_coeff, if_neg (by omega)]

lemma tg_refl (d : ℕ) : reflect (d - 2) (truncGeom d) = truncGeom d := by
  ext k
  simp only [coeff_reflect, ← revAtFun_eq, revAtFun, tg_coeff]
  split_ifs <;> omega

lemma tg_reflpow (d : ℕ) : ∀ m, reflect (m * (d - 2)) (truncGeom d ^ m) = truncGeom d ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, add_one_mul, reflect_mul _ _ (natDegree_pow_le_of_le m (tg_deg d)) (tg_deg d),
      tg_reflpow d m, tg_refl]

lemma tg_sym (d m k j : ℕ) (h : k + j = m * (d - 2)) :
    (truncGeom d ^ m).coeff k = (truncGeom d ^ m).coeff j := by
  rw [show j = revAt (m * (d - 2)) k by rw [revAt_le (by omega)]; omega, ← coeff_reflect,
    tg_reflpow]

lemma tg_zero (d m k : ℕ) (h : m * (d - 2) < k) : (truncGeom d ^ m).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le m (tg_deg d)).trans_lt h)

lemma tg_choose (d : ℕ) :
    ∀ m k, k + 2 ≤ d → (truncGeom d ^ (m + 1)).coeff k = ((k + m).choose m : ℤ)
  | 0, k, _ => by simp [tg_coeff]; omega
  | m + 1, k, _ => by
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← add_assoc,
      ← Nat.sum_range_add_choose, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj ⊢
    rw [tg_choose d m j (by omega), tg_coeff, if_pos (by omega), mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_89185.main := by
  refine ⟨fun n d p ↦ ?_, fun n d p _ _ _ ↦ ?_, fun n d _ _ ↦ ?_, ?_⟩
  · unfold primHodge
    split_ifs <;> simp [tg_nonneg]
  · have h := add_mul (p + 1) (n - 1 - p + 1) d
    have h' := mul_add (n + 1) (d - 2) 2
    rw [show p + 1 + (n - 1 - p + 1) = n + 1 by omega] at h
    rw [show d - 2 + 2 = d by omega] at h'
    unfold primHodge
    split_ifs
    · exact tg_sym _ _ _ _ (by omega)
    · exact tg_zero _ _ _ (by omega)
    · exact (tg_zero _ _ _ (by omega)).symm
    · rfl
  · unfold primHodge
    refine ⟨fun _ ↦ if_neg (by omega), fun _ ↦ ?_⟩
    rw [if_pos (by omega), tg_choose d n _ (by omega)]
    congr 2
    omega
  · simp [primHodge, truncGeom, Finset.sum_range_succ]
    ring_nf
    simp [coeff_X, coeff_one]

end
