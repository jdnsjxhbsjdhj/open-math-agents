import OMAStatements.S_mo_80275
import Mathlib

open OMA.S_mo_80275 in
theorem OMA.solution : type_of% @OMA.S_mo_80275.main := by
  intro R _ v
  have h : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := v.mul_inv
  have key : mulCs v (Cts v) = fun i => Csts v i + Cs v i := by
    funext i
    fin_cases i <;>
      simp [mulCs, mulCt, mulTs, mulTt, Cs, Cts, Csts, e1, qParam] <;>
      grind
  refine ⟨?_, ?_, ?_, ?_, ?_, key, ?_, ?_, ?_⟩
  · intro x
    funext i
    fin_cases i <;> simp [mulTs] <;> ring
  · intro x
    funext i
    fin_cases i <;> simp [mulTt] <;> ring
  · intro x
    funext i
    fin_cases i <;> simp [mulTs, mulTt] <;> ring
  · funext i
    fin_cases i <;> simp [mulCs, mulTs, Cs, e1, qParam] <;> grind
  · funext i
    fin_cases i <;> simp [mulCt, mulTt, Ct, e1, qParam] <;> grind
  · funext i
    fin_cases i <;>
      simp [mulCs, mulCt, mulTs, mulTt, Ct, Cst, Csts, e1, qParam] <;>
      grind
  · funext i
    fin_cases i <;> simp [mulCs, mulTs, Csts, qParam] <;> grind
  · intro _ hne
    rw [key] at hne
    have h1 := congrFun hne 1
    simp [Cs, mulCs, mulTs, e1] at h1
