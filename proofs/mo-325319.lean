import OMAStatements.S_mo_325319

open OMA.S_mo_325319

theorem OMA.solution : type_of% @OMA.S_mo_325319.main := by
  intro A B _ _ tr d e u v cyc hd he x y z w
  have formula (a b : A) : tr (curv d e a b) = u (tr b) - v (tr a) := by
    simp [curv, hd, he, cyc a b]
  constructor
  · rw [formula, formula]
    simp only [map_sub]
    abel
  · intro h k
    have p := formula z w
    have q := formula x y
    rw [h, map_zero] at p
    rw [k, map_zero] at q
    simp only [map_sub, sub_eq_zero.mp p.symm, sub_eq_zero.mp q.symm]
