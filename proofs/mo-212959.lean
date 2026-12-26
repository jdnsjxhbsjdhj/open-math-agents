import OMAStatements.S_mo_212959

/-!
Source: https://mathoverflow.net/questions/212959
Credit: @Kay0k1

Finite discrete zero-manifold with n points. Sections of the compactified
zero bundle are binary assignments. In the unnormalized singular model
(one constant simplex per assignment in each degree), compute the entire
mod-two ring: every positive cocycle is a boundary and degree zero has
2^(2^n) elements with pointwise product and orthogonal point idempotents.
The identification of singular simplices with constant maps is external.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212959.main := by
  intro n
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.card_fun, ZMod.card]
  · intro f
    simp
  · intro k f
    by_cases h : k % 2 = 0
    · have h' : (k+1) % 2 ≠ 0 := by omega
      simp [h, h', eq_comm]
    · have h' : (k+1) % 2 = 0 := by omega
      simp [h, h']
  · intro a b
    funext x
    simp only [Pi.mul_apply]
    split_ifs <;> simp_all
  · intro f
    funext x
    simp [Finset.sum_apply]
