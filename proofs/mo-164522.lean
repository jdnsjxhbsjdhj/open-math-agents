import OMAStatements.S_mo_164522

open OMA.S_mo_164522

theorem OMA.solution : type_of% @OMA.S_mo_164522.main := by
  intro A _ d t hd ht hdt x u v
  simp [OMA.S_mo_164522.gauge, OMA.S_mo_164522.curvature, hd, ht, hdt] <;>
    (repeat' apply And.intro) <;> abel
