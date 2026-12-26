import OMAStatements.S_mo_225625
import Mathlib

namespace OMA.P_mo_225625

open OMA.S_mo_225625

end OMA.P_mo_225625

open OMA.P_mo_225625 OMA.S_mo_225625 in
theorem OMA.solution : type_of% @OMA.S_mo_225625.main := by
  intro x₀ x₁ x₂ t ρ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpos
    unfold defPsum
    have h1 : (ρ.map (fun r => (1 : ℚ) - (0 : ℚ) ^ r)).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
      rw [zero_pow (by have := hpos r hr; omega), sub_zero]
    rw [h1, mul_one]
  · intro hne hpos
    unfold defPsum
    cases ρ with
    | nil => exact (hne rfl).elim
    | cons r rs =>
      simp only [List.map_cons, List.prod_cons, one_pow, sub_self, zero_mul, mul_zero]
  · intro lam mu
    fin_cases lam <;> fin_cases mu <;> (rw [Fin.sum_univ_three]; norm_num [chi3, z3])
  · simp [S3, chi3, z3, defPsum, psum]; ring
  · simp [S3, chi3, z3, defPsum, psum]; ring
  · simp [S3, chi3, z3, defPsum, psum]; ring
  · intro lam mu; fin_cases lam <;> fin_cases mu <;> norm_num [K3]
  · intro lam mu; fin_cases lam <;> fin_cases mu <;> norm_num [K2]
  · simp [K3]; ring
  · simp [K3]; ring
  · simp [K3]
  · simp [K2]; ring
  · simp [K2]
  · simp [K3]; ring
