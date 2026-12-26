import OMAStatements.S_mo_277010

open OMA.S_mo_277010
open MvPolynomial

namespace OMA.P_mo_277010

theorem point_eq_zero (p : Fin 2 → ℂ) : p = 0 ↔ p 0 = 0 ∧ p 1 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    funext i
    fin_cases i
    · exact hx
    · exact hy

end OMA.P_mo_277010

open OMA.P_mo_277010

theorem OMA.solution : type_of% @OMA.S_mo_277010.main := by
  intro t p
  rw [point_eq_zero]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  cases t <;>
    simp only [adePoly, isSingularAt, map_add, pderiv_mul, pderiv_pow,
      pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h10, eval_mul,
      eval_pow, eval_X, map_zero, map_one, map_natCast, mul_zero,
      zero_mul, mul_one, one_mul, add_zero, zero_add] <;> norm_num1 <;> try simp only [pow_one]
  case A n hn =>
    have hn' : n ≠ 0 := by omega
    have hn1 : n + 1 ≠ 0 := by omega
    have hcast : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn1
    constructor
    · rintro ⟨_, hx, hy⟩
      refine ⟨?_, ?_⟩
      · exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
      · exact (pow_eq_zero_iff hn').mp ((mul_eq_zero.mp hy).resolve_left (by simpa using hcast))
    · rintro ⟨hx, hy⟩
      simp [hx, hy, zero_pow hn', zero_pow hn1]
  case D n hn =>
    have h1 : n - 1 ≠ 0 := by omega
    have h2 : n - 1 - 1 ≠ 0 := by omega
    have hcast : ((n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h1
    constructor
    · rintro ⟨_, hx, hy⟩
      by_cases h : p 1 = 0
      · have hx2 : p 0 ^ 2 = 0 := by simpa [h, zero_pow h2] using hy
        exact ⟨(pow_eq_zero_iff (by decide)).mp hx2, h⟩
      · have hx0 : p 0 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right h)).resolve_left (by norm_num)
        have hy' : ((n - 1 : ℕ) : ℂ) * p 1 ^ (n - 1 - 1) = 0 := by
          simpa [hx0] using hy
        exact ⟨hx0, (pow_eq_zero_iff h2).mp ((mul_eq_zero.mp hy').resolve_left hcast)⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy, zero_pow h1, zero_pow h2]
  case E6 =>
    constructor
    · rintro ⟨_, hx, hy⟩
      exact ⟨(pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hx).resolve_left (by norm_num)),
        (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hy).resolve_left (by norm_num))⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
  case E7 =>
    constructor
    · rintro ⟨_, hx, hy⟩
      rcases mul_eq_zero.mp hy with h | h
      · have hy3 : p 1 ^ 3 = 0 := by simpa [h] using hx
        exact ⟨h, (pow_eq_zero_iff (by decide)).mp hy3⟩
      · have hy0 : p 1 = 0 :=
          (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
        have hx2 : 3 * p 0 ^ 2 = 0 := by simpa [hy0] using hx
        exact ⟨(pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hx2).resolve_left (by norm_num)), hy0⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
  case E8 =>
    constructor
    · rintro ⟨_, hx, hy⟩
      exact ⟨(pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hx).resolve_left (by norm_num)),
        (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hy).resolve_left (by norm_num))⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
