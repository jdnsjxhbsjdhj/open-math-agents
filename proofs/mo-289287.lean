import OMAStatements.S_mo_289287

open OMA.S_mo_289287

private lemma pow_inv (n : ℕ) :
    (n : ℤ) + 1 ≤ ((A * B) ^ n) 0 0 ∧
    1 ≤ ((A * B) ^ n) 0 0 + 5 * ((A * B) ^ n) 1 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : ((A * B) ^ (n + 1)) 0 0 =
        35 * ((A * B) ^ n) 0 0 + 6 * ((A * B) ^ n) 1 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : ((A * B) ^ (n + 1)) 1 0 =
        -6 * ((A * B) ^ n) 0 0 - ((A * B) ^ n) 1 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; ring
    push_cast; omega

theorem OMA.solution : type_of% @OMA.S_mo_289287.main := by
  refine ⟨by decide, by decide, fun n => ⟨(pow_inv n).1, fun hn h => ?_⟩⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp at h00; have := (pow_inv n).1; omega
