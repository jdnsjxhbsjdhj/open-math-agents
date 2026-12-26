import OMAStatements.S_mo_64513

open OMA.S_mo_64513

theorem OMA.solution : type_of% @OMA.S_mo_64513.main := by
  intro u v
  constructor
  · intro h
    have e := congrArg (det v) (h u)
    simp only [det, twist] at e
    have hz : (u.1 * v.2 - u.2 * v.1)^3 = 0 := by
      linear_combination e
    by_contra hn
    exact pow_ne_zero 3 hn hz
  · intro h w
    unfold det at h
    apply Prod.ext <;> simp only [twist, det]
    · linear_combination (u.1 * (v.1*w.2-v.2*w.1) + v.1 * (u.1*w.2-u.2*w.1)) * h
    · linear_combination (u.2 * (v.1*w.2-v.2*w.1) + v.2 * (u.1*w.2-u.2*w.1)) * h
