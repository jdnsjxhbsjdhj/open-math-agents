import OMAStatements.S_mo_365261

open OMA.S_mo_365261 Matrix

namespace OMA.P_mo_365261

theorem J_mul_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    (Jalt N * A) i j = (-1) ^ (i : ℕ) * A i.rev j := by
  rw [Matrix.mul_apply]
  simp [Jalt, ite_mul]

theorem mul_Jt_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    (A * (Jalt N).transpose) i j = A i j.rev * (-1) ^ (j : ℕ) := by
  rw [Matrix.mul_apply]
  simp [Jalt, mul_ite]

theorem s_apply {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    s X i j = -((-1) ^ (i : ℕ) * X j.rev i.rev * (-1) ^ (j : ℕ)) := by
  simp only [s, Matrix.neg_apply, mul_Jt_apply, J_mul_apply, Matrix.transpose_apply]

theorem JtJ (N : ℕ) : (Jalt N).transpose * Jalt N = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Jalt, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp only [Fin.rev_rev, if_true, Matrix.one_apply]
    by_cases h : j = i
    · subst h
      simp [← mul_pow]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  · intro b _ hb
    have : i ≠ b.rev := fun h => hb (by rw [h, Fin.rev_rev])
    rw [if_neg this, zero_mul]
  · simp

theorem s_mul {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℚ) : s (X * Y) = -(s Y * s X) := by
  have h : Jalt N * (X * Y).transpose * (Jalt N).transpose =
      (Jalt N * Y.transpose * (Jalt N).transpose) * (Jalt N * X.transpose * (Jalt N).transpose) := by
    have key : (Jalt N).transpose * (Jalt N * (X.transpose * (Jalt N).transpose)) = X.transpose * (Jalt N).transpose := by
      rw [← Matrix.mul_assoc, JtJ, Matrix.one_mul]
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [key]
  simp only [s, neg_mul_neg]
  rw [h]

end OMA.P_mo_365261

theorem OMA.solution : type_of% @OMA.S_mo_365261.main := by
  intro N hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    have sub : ∀ A B : Matrix (Fin N) (Fin N) ℚ, s (A - B) = s A - s B := by
      intro A B
      simp only [s, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [sub, OMA.P_mo_365261.s_mul, OMA.P_mo_365261.s_mul]
    abel
  · intro X
    ext i j
    rw [OMA.P_mo_365261.s_apply, OMA.P_mo_365261.s_apply]
    simp only [Fin.rev_rev]
    have key : ∀ k : Fin N, ((-1 : ℚ)) ^ (k : ℕ) * (-1) ^ (k.rev : ℕ) = (-1) ^ (N - 1) := by
      intro k
      rw [← pow_add]
      congr 1
      have := k.isLt
      rw [Fin.val_rev]
      omega
    have sq : ((-1 : ℚ)) ^ (N - 1) * (-1) ^ (N - 1) = 1 := by
      rw [← mul_pow]; simp
    have e : (-1 : ℚ) ^ (i : ℕ) * (-1) ^ (i.rev : ℕ) * ((-1) ^ (j : ℕ) * (-1) ^ (j.rev : ℕ)) = 1 := by
      rw [key, key, sq]
    linear_combination X i j * e
  · intro i hi
    ext a b
    rw [OMA.P_mo_365261.s_apply, Matrix.smul_apply]
    by_cases h : a = i ∧ b = i.rev
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Fin.rev_rev, Matrix.single_apply_same, smul_eq_mul, mul_one]
      have hlt := a.isLt
      have e : (-1 : ℚ) ^ (a : ℕ) * (-1) ^ (a.rev : ℕ) = (-1) ^ (N - 1) := by
        rw [← pow_add]; congr 1; rw [Fin.val_rev]; omega
      rw [e]
      have : N = (N - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    · have h1 : ¬ (i = b.rev ∧ i.rev = a.rev) := by
        rintro ⟨x, y⟩
        exact h ⟨(Fin.rev_injective y).symm, by rw [x, Fin.rev_rev]⟩
      have h2 : ¬ (i = a ∧ i.rev = b) := fun x => h ⟨x.1.symm, x.2.symm⟩
      rw [Matrix.single_apply_of_ne _ _ _ _ _ h1, Matrix.single_apply_of_ne _ _ _ _ _ h2]
      simp
  · constructor
    · rintro ⟨i, j, -, hj, -⟩
      have := congrArg Fin.val hj
      rw [Fin.val_rev] at this
      have := j.isLt
      exact ⟨j.val, by omega⟩
    · rintro ⟨n, hn⟩
      refine ⟨⟨0, by omega⟩, ⟨n, by omega⟩, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · apply Fin.ext; rw [Fin.val_rev]; simp; omega
      · intro h; have := congrArg Fin.val h; rw [Fin.val_rev] at this; simp at this; omega
  · intro i m hm hne h
    have himr : i ≠ i.rev := by
      intro x
      apply hne
      apply Fin.ext
      have a := congrArg Fin.val x
      have b := congrArg Fin.val hm
      rw [Fin.val_rev] at a b
      omega
    have h0 := congrFun (congrFun h i) i.rev
    rw [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply] at h0
    rw [Finset.sum_eq_single m, Finset.sum_eq_zero] at h0
    · rw [sub_zero, Matrix.single_apply_same, one_mul, OMA.P_mo_365261.s_apply, Fin.rev_rev, ← hm,
        Matrix.single_apply_same, mul_one, neg_eq_zero] at h0
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) h0
    · intro x _
      have : ¬ (i = x ∧ m = i.rev) := by
        rintro ⟨-, y⟩
        apply hne
        rw [hm] at y
        exact (Fin.rev_injective y).symm
      rw [Matrix.single_apply_of_ne _ _ _ _ _ this, mul_zero]
    · intro x _ hx
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun y => hx y.2.symm), zero_mul]
    · simp
