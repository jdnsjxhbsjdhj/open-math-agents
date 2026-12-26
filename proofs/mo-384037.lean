import OMAStatements.S_mo_384037

/-!
Source: https://mathoverflow.net/questions/384037
Credit: @Kay0k1

Small quantum cohomology of the projective line in coordinates 1,H with H squared equal to q. Strict commutative associative unital multiplication for every parameter, including specialization. Algebraic model only, not geometric chain operations.
-/

open OMA.S_mo_384037

theorem OMA.solution : type_of% @OMA.S_mo_384037.main := by
  intro R _ q m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> apply Prod.ext <;>
    simp [m] <;> ring
