import OMAStatements.S_mo_89380

/-!
Source: https://mathoverflow.net/questions/89380
Credit: @Kay0k1

Degree two disconnected simple Hurwitz sector: the transposition squared is the identity. Verify associativity, invariant nonzero scaled trace pairing and nondegeneracy of the resulting constant Frobenius algebra of S2. No all-degree generating series.
-/

open OMA.S_mo_89380

theorem OMA.solution : type_of% @OMA.S_mo_89380.main := by
  intro w hw mul B
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    ext <;> simp [mul] <;> ring
  · intro x y z
    dsimp [B, mul]; ring
  · intro x h
    have a := h (1,0)
    have b := h (0,1)
    simp [B, mul, hw] at a b
    exact Prod.ext a b
