import OMAStatements.S_mo_419638

-- Idea: a class of sets is small iff its cardinality is below univ; the fibres of rank are small
-- (contained in a stage of the von Neumann hierarchy), so there are at most univ * univ = univ sets,
-- while a proper class has at least univ elements.
open Cardinal ZFSet Order

theorem OMA.solution : type_of% @OMA.S_mo_419638.main := by
  intro W w ⟨V, h⟩
  have k (s : Set ZFSet.{0}) : Small.{0} s ↔ #s < univ.{0, 1} := by
    simpa using small_iff_lift_mk_lt_univ.{1, 0}
  have a := mk_le_mk_mul_of_mk_preimage_le rank.{0} fun o =>
    ((k _).1 (@small_subset _ _ _ (fun | x, rfl => x.mem_vonNeumann_succ) (small_coe (V_ (succ o))))).le
  rw [mk_ordinal, mul_eq_self aleph0_lt_univ.le] at a
  exact h.not_ge ((mk_subtype_le V).trans (a.trans (not_lt.1 ((k W).not.1 fun _ =>
    w ⟨range ((↑) : W → ZFSet), by simp⟩))))
