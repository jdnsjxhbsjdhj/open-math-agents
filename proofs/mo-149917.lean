import OMAStatements.S_mo_149917

/-!
Source: https://mathoverflow.net/questions/149917
Credit: @Kay0k1

Explicit two-slot join model for the additive real group on a trivial bundle over the line. For bounded coefficient A, weights (1+A)/2 and (1-A)/2 and lifts t+x,t-x are equivariant and their weighted differential is dt+A dx. This verifies the pullback formula on tangent lines, not general BG topology.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149917.main := by
  intro A h x t u v g
  have hx := abs_le.mp (h x)
  have ht := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add t
  have hs := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add x
  dsimp only
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · congr 1 <;> ring
  · have hp : deriv (fun s : ℝ => (t+s*v)+(x+s*u)) 0 = 1*v+1*u := (ht.add hs).deriv
    have hm : deriv (fun s : ℝ => (t+s*v)-(x+s*u)) 0 = 1*v-1*u := (ht.sub hs).deriv
    rw [hp, hm]
    ring
