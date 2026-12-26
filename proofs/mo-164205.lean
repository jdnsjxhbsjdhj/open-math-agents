import OMAStatements.S_mo_164205

open OMA.S_mo_164205

namespace OMA.P164205

theorem pow_even (p k : ℕ) : M p ^ (2 * k) = !![(p : ℤ) ^ k, 0; 0, (p : ℤ) ^ k] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ, pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_fin_two] <;> ring

theorem pow_odd (p k : ℕ) : M p ^ (2 * k + 1) = !![0, (p : ℤ) ^ (k + 1); (p : ℤ) ^ k, 0] := by
  rw [pow_succ, pow_even]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_fin_two] <;> ring

theorem det_M (p : ℕ) : (M p).det = -(p : ℤ) := by
  simp [M, Matrix.det_fin_two]

theorem part1 (p : ℕ) (hp : p.Prime) (l : ℕ) (hl : l.Prime) (hlp : l ≠ p) :
    ¬ ((l : ℤ) ∣ (M p).det) := by
  rw [det_M, dvd_neg, Int.natCast_dvd_natCast]
  intro h
  rcases (Nat.dvd_prime hp).1 h with h1 | h1
  · exact hl.one_lt.ne' h1
  · exact hlp h1

theorem part2 (p m : ℕ) :
    (M p ^ m).trace = if Even m then 2 * (p : ℤ) ^ (m / 2) else 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [pow_even, Matrix.trace_fin_two, if_pos (even_two_mul k),
      Nat.mul_div_cancel_left k (by norm_num)]
    simp
    ring
  · rw [pow_odd, Matrix.trace_fin_two, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
    simp

theorem sq_of_det (p m : ℕ) (z : ℂ)
    (h : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (M p ^ m).map (Int.cast : ℤ → ℂ)).det = 0) :
    z ^ 2 = (p : ℂ) ^ m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [pow_even, Matrix.det_fin_two] at h
    simp [Matrix.one_apply] at h
    have hz : z = (p : ℂ) ^ k := by
      first
      | exact sub_eq_zero.1 h
      | (have h' : (z - (p : ℂ) ^ k) ^ 2 = 0 := by linear_combination h
         exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h'))
    rw [hz, ← pow_mul, mul_comm]
  · rw [pow_odd, Matrix.det_fin_two] at h
    simp [Matrix.one_apply] at h
    linear_combination h

theorem part3 (p : ℕ) (m : ℕ) (z : ℂ)
    (h : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (M p ^ m).map (Int.cast : ℤ → ℂ)).det = 0) :
    ‖z‖ = Real.sqrt p ^ m := by
  have h2 := sq_of_det p m z h
  have hn : ‖z‖ ^ 2 = (Real.sqrt p ^ m) ^ 2 := by
    rw [← norm_pow, h2, norm_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hn

theorem part4 (p m : ℕ) : (M p ^ m).det = (-(p : ℤ)) ^ m := by
  rw [Matrix.det_pow, det_M]

theorem part5 (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : Odd m) : (M p ^ m).det ≠ (p : ℤ) ^ m := by
  rw [part4, hm.neg_pow]
  have : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  intro h
  linarith

end OMA.P164205

open OMA.P164205 in
theorem OMA.solution : type_of% @OMA.S_mo_164205.main :=
  fun p hp => ⟨part1 p hp, part2 p, part3 p, part4 p, part5 p hp⟩
