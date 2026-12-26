import OMAStatements.S_mo_116105

/-!
# Proof for mo-116105
-/

open OMA.S_mo_116105 Matrix

private lemma monodromy_pow_apply {K : Type} [Field K] (r : ℕ) :
    ∀ k : ℕ, ∀ i j : Fin r,
      ((monodromyMat (K := K) r) ^ k) i j = if i.val + k = j.val then 1 else 0
  | 0, i, j => by
    simp [Matrix.one_apply, Fin.ext_iff]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    trans ∑ m : Fin r, (if i.val + k = m.val then (1 : K) else 0) *
        (if m.val + 1 = j.val then (1 : K) else 0)
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [monodromy_pow_apply r k i m]
      rfl
    · by_cases h : i.val + (k + 1) = j.val
      · rw [if_pos h]
        have hm_lt : i.val + k < r := by omega
        let m0 : Fin r := ⟨i.val + k, hm_lt⟩
        rw [Finset.sum_eq_single m0]
        · simp [m0]; omega
        · intro m _ hne
          have : i.val + k ≠ m.val := by
            intro heq
            exact hne (Fin.ext heq.symm)
          simp [this]
        · intro hm0; exact False.elim (hm0 (Finset.mem_univ m0))
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h1 : i.val + k = m.val
        · have h2 : m.val + 1 ≠ j.val := by omega
          simp [h1, h2]
        · simp [h1]

theorem OMA.solution : type_of% @OMA.S_mo_116105.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Weil-Deligne relation and nilpotency
    intro K _ r α q hq
    constructor
    · ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, monodromyMat, frobDiag,
        Matrix.of_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · by_cases h : i.val + 1 = j.val
          · simp only [if_pos h, ↓reduceIte, one_mul, mul_one]
            rw [← h, pow_succ]
            ring
          · simp [h]
        · intro m _ hne; simp [hne.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro m _ hne; simp [hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · ext i j
      rw [monodromy_pow_apply r r i j]
      have : i.val + r ≠ j.val := by omega
      simp [this]
  · -- (2) Exact monodromy kernel and F-action on ker(N)
    intro K _ r α q v
    constructor
    · constructor
      · intro hv j hj
        let i : Fin r := ⟨j.val - 1, by omega⟩
        have hi := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, monodromyMat, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single j] at hi
        · have : i.val + 1 = j.val := by simp [i]; omega
          simpa [this] using hi
        · intro m _ hne
          have : i.val + 1 ≠ m.val := by
            intro heq
            exact hne (Fin.ext (by simp [i] at heq; omega))
          simp [this]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      · intro hv
        ext i
        simp only [Matrix.mulVec, dotProduct, monodromyMat, Matrix.of_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h : i.val + 1 = j.val
        · rw [if_pos h, hv j (by omega), mul_zero]
        · simp [h]
    · intro hr hv
      have hker : ∀ j : Fin r, 1 ≤ j.val → v j = 0 := by
        intro j hj
        let i : Fin r := ⟨j.val - 1, by omega⟩
        have hi := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, monodromyMat, Matrix.of_apply, Pi.zero_apply] at hi
        rw [Finset.sum_eq_single j] at hi
        · have : i.val + 1 = j.val := by simp [i]; omega
          simpa [this] using hi
        · intro m _ hne
          have : i.val + 1 ≠ m.val := by
            intro heq
            exact hne (Fin.ext (by simp [i] at heq; omega))
          simp [this]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      ext j
      simp only [Matrix.mulVec, dotProduct, frobDiag, Matrix.diagonal_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · rw [hker j (by omega), mul_zero, mul_zero]
      · intro m _ hne; simp [hne.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  · -- (3) Exact inverse L-factor factorization
    intro K _ r α q T hr
    have hdiag : (1 : Matrix (Fin r) (Fin r) K) - T • frobDiag r α q =
        diagonal (fun j : Fin r => 1 - T * α * (q⁻¹) ^ (j : ℕ)) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [frobDiag, mul_assoc]
      · simp [frobDiag, h]
    have hdet : (1 - T • frobDiag r α q).det =
        ∏ j : Fin r, (1 - T * α * (q⁻¹) ^ (j : ℕ)) := by
      rw [hdiag, Matrix.det_diagonal]
    refine ⟨hdet, ?_⟩
    rw [hdet, Fin.prod_univ_eq_prod_range (fun j : ℕ => 1 - T * α * (q⁻¹) ^ j)]
    have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.prod_insert (by simp)]
    simp
  · -- (4) Inert quadratic base change (F ↦ F^2)
    intro K _ r α q T hq
    have hF2 : (frobDiag r α q) ^ 2 =
        diagonal (fun j : Fin r => α ^ 2 * (q⁻¹) ^ (2 * (j : ℕ))) := by
      rw [pow_two, frobDiag, Matrix.diagonal_mul_diagonal]
      congr 1
      ext j
      rw [two_mul, pow_add]
      ring
    constructor
    · ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, monodromyMat, hF2,
        Matrix.of_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · by_cases h : i.val + 1 = j.val
          · simp only [if_pos h, ↓reduceIte, one_mul, mul_one]
            rw [← h, show 2 * (i.val + 1) = 2 * i.val + 2 by ring, pow_add]
            ring
          · simp [h]
        · intro m _ hne; simp [hne.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · intro m _ hne; simp [hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · have hdiag : (1 : Matrix (Fin r) (Fin r) K) - T • (frobDiag r α q) ^ 2 =
          diagonal (fun j : Fin r => 1 - T * α ^ 2 * (q⁻¹) ^ (2 * (j : ℕ))) := by
        ext i j
        by_cases h : i = j
        · subst h
          simp [hF2, mul_assoc]
        · simp [hF2, h]
      rw [hdiag, Matrix.det_diagonal]
