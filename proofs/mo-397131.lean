import OMAStatements.S_mo_397131
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397131.main) := by
  rintro ⟨_, α, _, h⟩
  exact not_strictAnti_of_wellFoundedLT (fun n => Cardinal.mk (α n))
    (strictAnti_nat_of_succ_lt fun n => lt_of_not_ge fun ⟨f⟩ => h n ⟨f, f.2⟩)
