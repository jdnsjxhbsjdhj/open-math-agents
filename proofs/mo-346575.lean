import OMAStatements.S_mo_346575

open OMA.S_mo_346575

theorem OMA.solution : type_of% @OMA.S_mo_346575.main := by
  intro G A grp fin ringA st α φ x y hm hi
  unfold conv
  rw [map_sum]
  simp only [adj, mul_one, ← hm, hi]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => φ (star (x g) * y g))
