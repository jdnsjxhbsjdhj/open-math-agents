import OMAStatements.S_oeis_a206716

open Nat List Polynomial
open OMA.S_oeis_a206716 Polynomial

lemma OMAb.eval_fold (L : List ℕ) :
    (L.foldr (fun (d : ℕ) p => Polynomial.C (d : ℤ) + Polynomial.X * p) 0).eval 2
      = ((ofDigits 2 L : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons d t ih =>
    simp only [foldr_cons]
    rw [eval_add, eval_C, eval_mul, eval_X, ih,
      ofDigits_cons]
    push_cast
    ring

lemma OMAb.eval_binPoly (n : ℕ) : (binPoly n).eval 2 = (n : ℤ) := by
  unfold binPoly
  rw [OMAb.eval_fold, ofDigits_digits]

lemma OMAb.five_dvd (p : Polynomial ℤ) (h : aeval Complex.I p = 0) :
    (5 : ℤ) ∣ p.eval 2 := by
  have hq : (X ^ 2 + C (1 : ℤ) : Polynomial ℤ).Monic :=
    monic_X_pow_add_C 1 (by norm_num)
  have hq1 : (X ^ 2 + C (1 : ℤ) : Polynomial ℤ) ≠ 1 := by
    intro h1
    have h2 := congrArg natDegree h1
    rw [natDegree_X_pow_add_C] at h2
    simp at h2
  have hdeg := natDegree_modByMonic_lt p hq hq1
  rw [natDegree_X_pow_add_C] at hdeg
  obtain ⟨a, b, hr⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show (p %ₘ (X ^ 2 + C (1 : ℤ))).natDegree ≤ 1 by omega)
  have hd := modByMonic_add_div p (X ^ 2 + C (1 : ℤ))
  have hI := congrArg (aeval Complex.I) hd
  rw [h, hr] at hI
  simp only [map_add, map_mul, aeval_X, aeval_C, map_pow, map_one,
    Complex.I_sq] at hI
  have hre := congrArg Complex.re hI
  have him := congrArg Complex.im hI
  simp at hre him
  have ha : a = 0 := by exact_mod_cast him
  have hb : b = 0 := by exact_mod_cast hre
  have e2 := congrArg (eval 2) hd
  rw [hr, ha, hb] at e2
  simp only [eval_add, eval_mul, eval_pow, eval_X,
    eval_C, C_0, zero_mul, zero_add, eval_zero] at e2
  norm_num at e2
  exact ⟨(p /ₘ (X ^ 2 + C (1 : ℤ))).eval 2, e2.symm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a206716.main := by
  intro n hn
  obtain ⟨m, hm⟩ := OMAb.five_dvd (binPoly n) hn.2
  rw [OMAb.eval_binPoly] at hm
  refine ⟨m, ?_⟩
  have h : (n : ℚ) = 5 * (m : ℚ) := by exact_mod_cast hm
  rw [h]
  ring
