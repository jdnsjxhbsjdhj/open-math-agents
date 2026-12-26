import OMAStatements.S_mo_515454

open OMA.S_mo_515454

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_515454.main := by
  change
    (∀ a ∈ J2, (J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a))).card ≤ 29) ∧
    (∃ a ∈ J2, (J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a))).card = 29)
  decide +kernel
