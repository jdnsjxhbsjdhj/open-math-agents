import OMAStatements.S_mo_452188

/-!
Source: https://mathoverflow.net/questions/452188
Credit: @Kay0k1

Cyclic order-two stabilizer at odd coefficients. The periodic cochain model with trivial rational coefficients is exact in positive degrees, while the rational representation ring has a nonzero dimension-zero idempotent. This isolates a rank obstruction for BC₂, conditional on geometric comparisons and convergence.
-/

-- Shorter proof by KoaOkano.
open OMA.S_mo_452188

theorem OMA.solution : type_of% @OMA.S_mo_452188.main := by
  constructor
  · intro n x
    by_cases h : Even n
    · simp [differential,Nat.even_add_one,h,eq_comm]
    · simp only [differential,Nat.even_add_one,h,not_false_eq_true,if_true,if_false,true_iff]
      exact ⟨x/2,by ring⟩
  · refine ⟨(1/2,-1/2), by norm_num, by norm_num [tensorRep], ?_⟩
    rintro ⟨a,b⟩
    simp only [tensorRep, Prod.mk.injEq]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h,_⟩
      linarith
