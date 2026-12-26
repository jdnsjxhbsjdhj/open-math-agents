import OMAStatements.S_mo_244758
open OMA.S_mo_244758
-- The sign of the parent position is inherited along every path (induction k); the moments are then finite computations.
theorem OMA.solution : type_of% @OMA.S_mo_244758.main := by
  suffices k : _ from ⟨k, fun d => by induction d <;> grind [slotPaths], by norm_num [pairMean, k, sign, incr, increment]⟩
  intro p
  induction p <;> grind [descendant, childPosition, increment, sign]
