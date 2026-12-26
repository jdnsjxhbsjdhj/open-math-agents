import OMAStatements.S_mo_206818

open OMA.S_mo_206818
open PowerSeries

lemma constS : constantCoeff (R := ℚ) S = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [S]

lemma TS : T * S = 1 := by
  rw [mul_comm]
  exact PowerSeries.mul_inv_cancel S (by rw [constS]; exact one_ne_zero)

lemma XS : (X : ℚ⟦X⟧) * S = 1 - rescale (-1 : ℚ) (exp ℚ) := by
  ext k
  rcases k with _ | k
  · rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_exp]
    simp
  · rw [coeff_succ_X_mul, map_sub, coeff_rescale, coeff_exp, coeff_one, if_neg (Nat.succ_ne_zero k)]
    simp only [S, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
    rw [pow_succ]
    ring

lemma XdS : (X : ℚ⟦X⟧) * derivative ℚ S = 1 - X * S - S := by
  have key : ∀ k, coeff k ((X : ℚ⟦X⟧) * derivative ℚ S) + coeff k S = coeff k (1 - X * S) := by
    intro k
    rcases k with _ | k
    · simp [S]
    · rw [coeff_succ_X_mul, coeff_derivative, map_sub, coeff_succ_X_mul, coeff_one,
        if_neg (Nat.succ_ne_zero k)]
      simp only [S, coeff_mk]
      have hf : (Nat.factorial (k + 1 + 1) : ℚ) = (k + 2) * Nat.factorial (k + 1) := by
        rw [Nat.factorial_succ (k + 1)]
        push_cast
        ring
      have hne : (Nat.factorial (k + 1) : ℚ) ≠ 0 := by positivity
      have hk : (k : ℚ) + 2 ≠ 0 := by positivity
      rw [hf, pow_succ]
      field_simp
      ring
  ext k
  have h := key k
  rw [map_sub (coeff k) (1 - X * S) S]
  linarith

lemma XdT : (X : ℚ⟦X⟧) * derivative ℚ T = T + X * T - T ^ 2 := by
  have h := congrArg (derivative ℚ) TS
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  linear_combination (T * X) * h - (X * derivative ℚ T) * TS - T ^ 2 * XdS
    + (T * X + T) * TS

lemma coeff_X_mul_derivative (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * derivative ℚ F) = n * coeff n F := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma step (m : ℕ) : coeff (m + 1) (T ^ (m + 2)) = coeff m (T ^ (m + 1)) := by
  have h : (X : ℚ⟦X⟧) * derivative ℚ (T ^ (m + 1))
      = C ((m + 1 : ℕ) : ℚ) * (T ^ (m + 1) + X * T ^ (m + 1) - T ^ (m + 2)) := by
    rw [derivative_pow]
    have hc : C ((m + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ⟦X⟧) := map_natCast _ _
    rw [hc, Nat.add_sub_cancel]
    linear_combination (((m + 1 : ℕ) : ℚ⟦X⟧) * T ^ m) * XdT
  have h2 := congrArg (coeff (m + 1)) h
  rw [coeff_X_mul_derivative, coeff_C_mul, map_sub, map_add, coeff_succ_X_mul] at h2
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h3 := mul_left_cancel₀ hm h2
  linarith

lemma todd_std (n : ℕ) : coeff n (T ^ (n + 1)) = 1 := by
  induction n with
  | zero =>
    have : constantCoeff (R := ℚ) T = 1 := by
      have h := congrArg (constantCoeff (R := ℚ)) TS
      rwa [map_mul, constS, mul_one, map_one] at h
    rw [zero_add, pow_one, coeff_zero_eq_constantCoeff_apply, this]
  | succ m ih => rw [step, ih]

lemma rescaleT : rescale (-1 : ℚ) T = T - X := by
  set E := rescale (-1 : ℚ) (exp ℚ) with hE
  set N := rescale (-1 : ℚ) S with hN
  have hNT : N * rescale (-1 : ℚ) T = 1 := by
    rw [hN, ← map_mul, mul_comm, TS, map_one]
  have hexp : exp ℚ * E = 1 := by
    have := exp_mul_exp_neg_eq_one (A := ℚ)
    simpa [hE, evalNegHom] using this
  have hXN : (X : ℚ⟦X⟧) * N = exp ℚ - 1 := by
    have h := congrArg (rescale (-1 : ℚ)) XS
    rw [map_mul, map_sub, map_one, rescale_rescale, rescale_X] at h
    have h1 : ((-1 : ℚ) * -1) = 1 := by norm_num
    rw [h1, rescale_one, RingHom.id_apply, map_neg, map_one, neg_mul, neg_mul, one_mul] at h
    rw [← hN] at h
    linear_combination -h
  have hNE : N * E = S := by
    have : (X : ℚ⟦X⟧) * (N * E) = X * S := by
      rw [← mul_assoc, hXN, XS, ← hE]
      linear_combination hexp
    exact mul_left_cancel₀ X_ne_zero this
  have hEX : E = 1 - X * S := by
    rw [XS, ← hE]
    ring
  have hN2 : N * (T - X) = 1 := by
    have : N * (T - X) = (N * E) * T := by
      rw [hEX]
      linear_combination (N * X) * TS
    rw [this, hNE, mul_comm, TS]
  linear_combination (T - X) * hNT - rescale (-1 : ℚ) T * hN2

lemma todd_mixed (n : ℕ) (hn : 1 ≤ n) : toddTop n 1 n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold toddTop
  rw [pow_one, rescaleT]
  have : T ^ (m + 1) * (T - X) = T ^ (m + 2) - X * T ^ (m + 1) := by ring
  rw [this, map_sub, coeff_succ_X_mul, step, sub_self]

lemma coeff_one_sub (b k : ℕ) :
    coeff k ((1 - X : ℚ⟦X⟧) ^ b) = (-1) ^ k * (b.choose k : ℚ) := by
  have h : (1 - X : ℚ⟦X⟧) ^ b = rescale (-1 : ℚ) (((1 + Polynomial.X) ^ b : Polynomial ℚ) : ℚ⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, map_pow,
      map_add, map_one, rescale_X, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  rw [h, coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma coeff_one_add (a k : ℕ) : coeff k ((1 + X : ℚ⟦X⟧) ^ a) = (a.choose k : ℚ) := by
  have h : (1 + X : ℚ⟦X⟧) ^ a = (((1 + Polynomial.X) ^ a : Polynomial ℚ) : ℚ⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma chern_std (n : ℕ) : chernTop (n + 1) 0 n = (n : ℚ) + 1 := by
  unfold chernTop
  rw [pow_zero, mul_one, coeff_one_add, Nat.choose_succ_self_right]
  push_cast
  ring

lemma chern_mixed (n : ℕ) (hn : 1 ≤ n) : chernTop n 1 n = 1 - (n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold chernTop
  have : ((1 : ℚ⟦X⟧) + X) ^ (m + 1) * (1 - X) ^ 1
      = (1 + X) ^ (m + 1) - X * (1 + X) ^ (m + 1) := by ring
  rw [this, map_sub, coeff_succ_X_mul, coeff_one_add, coeff_one_add, Nat.choose_self,
    Nat.choose_succ_self_right]
  push_cast
  ring

lemma swap_even (F G : ℚ⟦X⟧) (n : ℕ) (hn : Even n) (h : rescale (-1 : ℚ) F = G) :
    coeff n G = coeff n F := by
  rw [← h, coeff_rescale, hn.neg_one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_206818.main := by
  refine ⟨XS, TS, fun n hn => ?_⟩
  have htodd : toddTop (n + 1) 0 n = 1 := by
    unfold toddTop
    rw [pow_zero, mul_one, todd_std]
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [chern_std, htodd]
    rcases he with rfl | rfl
    · constructor
      · intro h; linarith
      · norm_num
    · constructor
      · intro h; linarith
      · norm_num
  · rw [chern_mixed n hn, todd_mixed n hn]
    constructor <;> ring
  · intro hev
    have hc : chernTop 1 n n = chernTop n 1 n := by
      refine swap_even _ _ n hev ?_
      rw [map_mul, map_pow, map_pow, map_add, map_sub, map_one, rescale_X, map_neg, map_one,
        neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    have ht : toddTop 1 n n = toddTop n 1 n := by
      refine swap_even _ _ n hev ?_
      have hinv : rescale (-1 : ℚ) (rescale (-1 : ℚ) T) = T := by
        rw [rescale_rescale]
        have h1 : ((-1 : ℚ) * -1) = 1 := by norm_num
        rw [h1, rescale_one, RingHom.id_apply]
      rw [map_mul, map_pow, map_pow, hinv, mul_comm]
    rw [hc, ht, chern_mixed n hn, todd_mixed n hn]
    constructor <;> ring
