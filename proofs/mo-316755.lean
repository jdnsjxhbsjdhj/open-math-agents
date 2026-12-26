import OMAStatements.S_mo_316755

open OMA.S_mo_316755

theorem OMA.solution : type_of% @OMA.S_mo_316755.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A
    constructor
    · intro h
      have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e
      rw [Matrix.det_fin_two]
      linear_combination e
    · intro h
      rw [Matrix.det_fin_two] at h
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | (ring_nf; done) | linear_combination h | linear_combination -h
  · intro F _ n c hn J
    have e : (c • 1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F).transpose *
        J * (c • 1) = (c * c) • J := by
      simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e]
    let i : Fin n := ⟨0, hn⟩
    have hi : J (Sum.inl i) (Sum.inr i) = 1 := by simp [J]
    constructor
    · intro h
      have hc := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F =>
        M (Sum.inl i) (Sum.inr i)) h
      have hs : c * c = 1 := by simpa [hi] using hc
      have hz : (c - 1) * (c + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hz with h | h
      · left
        exact sub_eq_zero.mp h
      · right
        linear_combination h
    · rintro (rfl | rfl) <;> simp
  · intro F _ n h
    have hd : (-(1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) F)).det = -1 := by
      rw [Matrix.det_neg]
      simp [pow_add, pow_mul]
    refine ⟨hd, ?_⟩
    rw [hd]
    intro he
    apply h
    linear_combination -he
