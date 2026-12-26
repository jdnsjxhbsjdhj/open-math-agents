import OMAStatements.S_mo_181191

/-!
Source: https://mathoverflow.net/questions/181191
Credit: @Kay0k1

Principal-parts proof reduced to finite-dimensional obstruction theory. If every unobstructed principal part of order ≤ g+1 lifts to a meromorphic function and constants have zero principal part, some lift is nonconstant. The analytic exactness and genus dimension are hypotheses.
-/

open OMA.S_mo_181191

theorem OMA.solution : type_of% @OMA.S_mo_181191.main := by
  intro g H M _ _ _ dim δ pp constant zero lift
  by_contra fail
  have trivialKer (p) (hp : δ p = 0) : p = 0 := by
    obtain ⟨m, hm⟩ := lift p hp
    by_contra ne
    exact fail ⟨m, fun h => ne (hm.symm.trans (zero m h)), fun h => ne (hm.symm.trans h)⟩
  have inj : Function.Injective δ := by
    intro x y he
    exact sub_eq_zero.mp (trivialKer (x-y) (by rw [map_sub, he, sub_self]))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simp [dim] at h
