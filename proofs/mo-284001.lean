import OMAStatements.S_mo_284001

open OMA.S_mo_284001

theorem OMA.solution : type_of% @OMA.S_mo_284001.main := by
  have inverse (q : ℝ) : sgnSqrt q * |sgnSqrt q| = q := by
    by_cases h : 0 ≤ q
    · rw [sgnSqrt, if_pos h, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.mul_self_sqrt h
    · have hn : 0 ≤ -q := by linarith
      rw [sgnSqrt, if_neg h, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
        neg_mul, Real.mul_self_sqrt hn, neg_neg]
  have mono : StrictMono sgnSqrt := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab.le
      simpa only [sgnSqrt, if_pos ha, if_pos hb] using Real.sqrt_lt_sqrt ha hab
    · by_cases hb : 0 ≤ b
      · rw [sgnSqrt, if_neg ha, sgnSqrt, if_pos hb]
        have hp : 0 < Real.sqrt (-a) := Real.sqrt_pos.2 (by linarith)
        linarith [Real.sqrt_nonneg b]
      · rw [sgnSqrt, if_neg ha, sgnSqrt, if_neg hb]
        have hs : Real.sqrt (-b) < Real.sqrt (-a) :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
        linarith
  have recover (a : ℝ) : sgnSqrt (a * |a|) = a := by
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h, sgnSqrt, if_pos (mul_nonneg h h), ← pow_two,
        Real.sqrt_sq h]
    · have hn : a < 0 := lt_of_not_ge h
      rw [abs_of_neg hn, sgnSqrt, if_neg (not_le.mpr (mul_neg_of_neg_of_pos hn
        (neg_pos.mpr hn))), mul_neg, neg_neg, ← pow_two, Real.sqrt_sq_eq_abs,
        abs_of_neg hn, neg_neg]
  refine ⟨fun a q => ⟨fun h => h ▸ (recover a).symm, fun h => h ▸ inverse q⟩,
    ?_, mono, ?_, ?_⟩
  · intro q
    rcases lt_trichotomy q 0 with h | h | h
    · rw [sgnSqrt, if_pos (by linarith : 0 ≤ -q), sgnSqrt, if_neg (not_le.mpr h),
        neg_neg]
    · subst q
      simp [sgnSqrt]
    · rw [sgnSqrt, if_neg (by linarith : ¬ 0 ≤ -q), neg_neg, sgnSqrt, if_pos h.le]
  · intro m d hd
    dsimp only
    have ht : d.transpose * d.transpose = 0 := by
      simpa using congrArg Matrix.transpose hd
    have hcross₁ : (d * d.transpose) * (d.transpose * d) = 0 := by
      rw [mul_assoc, ← mul_assoc d.transpose d.transpose d, ht, zero_mul, mul_zero]
    have hcross₂ : (d.transpose * d) * (d * d.transpose) = 0 := by
      rw [mul_assoc, ← mul_assoc d d d.transpose, hd, zero_mul, mul_zero]
    have gram (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
        v ⬝ᵥ (A.transpose * A).mulVec v = A.mulVec v ⬝ᵥ A.mulVec v := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have gram' (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
        v ⬝ᵥ (A * A.transpose).mulVec v = A.transpose.mulVec v ⬝ᵥ A.transpose.mulVec v := by
      simpa using gram A.transpose v
    have sq (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ v := by
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hh : (d + d.transpose) * (d + d.transpose) =
        d * d.transpose + d.transpose * d := by
      rw [add_mul, mul_add, mul_add, hd, ht, zero_add, add_zero]
    refine ⟨by simp, ?_, ?_, ?_, by simp [add_comm], hh, ?_⟩
    · rw [sub_mul, mul_sub, mul_sub, hcross₁, hcross₂, sub_zero, zero_sub, sub_neg_eq_add]
    · intro v hv
      rw [Matrix.sub_mulVec, dotProduct_sub, gram, gram', hv]
      simpa using sq (d.transpose.mulVec v)
    · intro v hv
      rw [Matrix.sub_mulVec, dotProduct_sub, gram, gram', hv]
      simpa using neg_nonpos.mpr (sq (d.mulVec v))
    · intro v
      rw [hh, Matrix.add_mulVec, dotProduct_add, gram, gram']
      exact add_nonneg (sq _) (sq _)
  · intro n
    cases n with
    | zero => decide
    | succ k =>
      change (k + 1) ^ 2 - (k + 1) * k / 2 = (k + 1) * (k + 1 + 1) / 2
      have hs : (k + 1) * k + (k + 1) * (k + 1 + 1) = 2 * (k + 1) ^ 2 := by
        ring
      have he : ((k + 1) * k) % 2 = 0 := by
        rw [Nat.mul_mod, Nat.add_mod]
        have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hk with h | h <;> simp [h]
      omega
