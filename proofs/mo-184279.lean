import OMAStatements.S_mo_184279

open OMA.S_mo_184279 Polynomial

namespace O266P184279

theorem rel1 (p : Polynomial ℚ) : R (P p) - P (R p) = 4 * P p := by
  simp only [R, P, derivative_mul, derivative_X_sq, derivative_X, derivative_ofNat, map_ofNat]
  ring

theorem rel2 (p : Polynomial ℚ) : R (Q p) - Q (R p) = -(4 * Q p) := by
  simp only [R, Q, derivative_mul, derivative_add, derivative_X, derivative_ofNat,
    derivative_one, derivative_zero]
  ring

theorem rel3 (p : Polynomial ℚ) : Q (P p) - P (Q p) = 2 * R p := by
  simp only [R, Q, P, derivative_mul, derivative_add, derivative_X_sq, derivative_X,
    derivative_ofNat, map_ofNat, derivative_C]
  ring

theorem rel4 (p : Polynomial ℚ) : R (R p) - 2 * (P (Q p) + Q (P p)) = -(3 * p) := by
  simp only [R, Q, P, derivative_mul, derivative_add, derivative_X_sq, derivative_X,
    derivative_ofNat, map_ofNat, derivative_C]
  ring

theorem weight (n : ℕ) : R (X ^ n) = C (2 * (n : ℚ) + 1) * X ^ n := by
  simp only [R, derivative_X_pow]
  rcases n with _ | n
  · simp
  · simp only [map_add, map_mul, map_ofNat, map_one, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, map_natCast]
    ring

theorem lower (n : ℕ) : Q (X ^ (n + 2)) = C (((n : ℚ) + 2) * ((n : ℚ) + 1)) * X ^ n := by
  simp only [Q, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_ofNat,
    show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, Nat.cast_one]
  ring

theorem iter_mem (W : Submodule ℚ (Polynomial ℚ)) (hQ : ∀ p ∈ W, Q p ∈ W) (p : Polynomial ℚ)
    (hp : p ∈ W) (m : ℕ) : derivative^[2 * m] p ∈ W := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact hQ _ ih

theorem irred (W : Submodule ℚ (Polynomial ℚ))
    (hP : ∀ p ∈ W, P p ∈ W) (hQ : ∀ p ∈ W, Q p ∈ W) (hR : ∀ p ∈ W, R p ∈ W) (hW : W ≠ ⊥) :
    (∀ k : ℕ, X ^ (2 * k) ∈ W) ∨ (∀ k : ℕ, X ^ (2 * k + 1) ∈ W) := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff W).1 hW
  have hlc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hp0
  set d := p.natDegree with hd
  set m := d / 2 with hm
  have hq := iter_mem W hQ p hp m
  set q := derivative^[2 * m] p with hqdef
  have hqdeg : q.natDegree ≤ d - 2 * m := natDegree_iterate_derivative p (2 * m)
  rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
  · left
    have h2m : 2 * m = d := by omega
    have hq0 : q = C (q.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
    have hc : q.coeff 0 ≠ 0 := by
      rw [hqdef, coeff_iterate_derivative, zero_add, h2m, nsmul_eq_mul]
      refine mul_ne_zero ?_ hlc
      exact_mod_cast (Nat.descFactorial_self d ▸ Nat.factorial_ne_zero d)
    obtain ⟨a, ha, haq⟩ : ∃ a : ℚ, a ≠ 0 ∧ q = C a := ⟨_, hc, hq0⟩
    have h1 : (1 : Polynomial ℚ) ∈ W := by
      have := W.smul_mem a⁻¹ hq
      rw [smul_eq_C_mul, haq, ← C_mul, inv_mul_cancel₀ ha, map_one] at this
      exact this
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have := hP _ ih
      rw [P, ← pow_add] at this
      rw [show 2 * (k + 1) = 2 + 2 * k by ring]
      exact this
  · right
    have h2m : 2 * m + 1 = d := by omega
    have hdq : (derivative q).natDegree ≤ 0 := by
      have := natDegree_derivative_le q
      omega
    have hq1 : derivative q = C ((derivative q).coeff 0) := eq_C_of_natDegree_le_zero hdq
    have hc : (derivative q).coeff 0 ≠ 0 := by
      rw [coeff_derivative, hqdef, coeff_iterate_derivative, zero_add,
        show 1 + 2 * m = d by omega, nsmul_eq_mul]
      refine mul_ne_zero (mul_ne_zero ?_ hlc) (by norm_num)
      have : d.descFactorial (2 * m) ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
        omega
      exact_mod_cast this
    have hr' : R q - q ∈ W := W.sub_mem (hR q hq) hq
    obtain ⟨a, ha, haq⟩ : ∃ a : ℚ, a ≠ 0 ∧ derivative q = C a := ⟨_, hc, hq1⟩
    have hx : (X : Polynomial ℚ) ∈ W := by
      have := W.smul_mem (2 * a)⁻¹ hr'
      have e : R q - q = C (2 * a) * X := by
        rw [R, haq, map_mul, map_ofNat]
        ring
      rw [e, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero ha),
        map_one, one_mul] at this
      exact this
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have := hP _ ih
      rw [P, ← pow_add] at this
      rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring]
      exact this

end O266P184279

theorem OMA.solution : type_of% @OMA.S_mo_184279.main := by
  refine ⟨O266P184279.rel1, O266P184279.rel2, O266P184279.rel3, O266P184279.rel4,
    O266P184279.weight, fun n => ?_, O266P184279.lower, ?_, ?_, O266P184279.irred⟩
  · simp only [P, ← pow_add, add_comm]
  · simp [Q]
  · simp [Q]
