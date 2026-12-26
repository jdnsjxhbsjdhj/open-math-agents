import OMAStatements.S_mo_453124

/-!
Source: https://mathoverflow.net/questions/453124
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Bernstein-Sato functional equation for f = x^m in one variable: the m-th
derivative of x^(m(s+1)) equals b(s) x^(ms) with b(s) = prod_{k<m} (m(s+1) -
k), and every root of b is the rational number (k-m)/m in [-1,0). Monomial
case only, not general isolated singularities.
-/

open Real
open OMA.S_mo_453124

theorem OMA.solution : type_of% @OMA.S_mo_453124.main := by
  intro m hm
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro s x
    rw [iteratedDeriv_eq_iterate, iter_deriv_pow]
    have : m*(s+1) - m = m*s := by rw [Nat.mul_succ]; omega
    rw [this]; push_cast; rfl
  · intro s
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨k, hk, h⟩
      refine ⟨k, Finset.mem_range.mp hk, ?_⟩
      field_simp; linarith
    · rintro ⟨k, hk, h⟩
      refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
      rw [h]; field_simp; ring
