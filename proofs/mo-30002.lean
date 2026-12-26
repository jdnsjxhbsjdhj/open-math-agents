import OMAStatements.S_mo_30002

open OMA.S_mo_30002

theorem OMA.solution : type_of% @OMA.S_mo_30002.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A _ _ _ tau hsym hnd z
    constructor
    · intro hz b
      have hsub : z * b - b * z = 0 := by
        apply hnd
        intro a
        have hmem : b * a - a * b ∈ commSpan (k := k) :=
          Submodule.subset_span ⟨b, a, rfl⟩
        have h0 := hz (b * a - a * b) hmem
        have heq : tau ((z * b - b * z) * a) = tau (z * (b * a - a * b)) := by
          rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, hsym (b * z) a]
          have : tau (a * (b * z)) = tau (z * (a * b)) := by
            rw [← mul_assoc, hsym (a * b) z]
          rw [this]
        rw [heq, h0]
      exact sub_eq_zero.mp hsub
    · intro hz c hc
      induction hc using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, b, rfl⟩ := hx
        rw [mul_sub, map_sub]
        have : tau (z * (a * b)) = tau (z * (b * a)) := by
          rw [← mul_assoc, hsym (z * a) b, ← mul_assoc, ← hz b, mul_assoc]
        rw [this, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]
  · intro k _ n hn
    refine ⟨?_, ?_, ?_⟩
    · intro z
      constructor
      · intro hz
        let i0 : Fin n := ⟨0, hn⟩
        refine ⟨z i0 i0, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
          have h := congrFun (congrFun (hz (Matrix.single i i0 1)) i) i0
          simp [Matrix.mul_apply, Matrix.single_apply] at h
          exact h
        · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
          have h := congrFun (congrFun (hz (Matrix.single j j 1)) i) j
          simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hij] at h
          exact h
      · rintro ⟨c, rfl⟩ b
        ext i j
        simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        ring
    · intro a b
      exact Matrix.trace_mul_comm a b
    · intro c hc
      induction hc using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, b, rfl⟩ := hx
        rw [map_sub]
        exact sub_eq_zero.mpr (Matrix.trace_mul_comm a b)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [map_smul, hx, smul_zero]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp; ring
    · intro a ha
      have h1 := ha (1, 0)
      have h2 := ha (0, 1)
      simp at h1 h2
      ext <;> simp [h1, h2]
    · intro a b; simp; ring
    · intro a ha
      have h1 := ha (1, 0)
      have h2 := ha (0, 1)
      simp at h1 h2
      ext <;> simp [h1, h2]
    · norm_num
