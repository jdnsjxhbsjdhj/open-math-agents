import OMAStatements.S_mo_476350

-- Source: https://mathoverflow.net/questions/476350
-- Credit: @Kay0k1

theorem OMA.solution : type_of% @OMA.S_mo_476350.main := by
  intro u a x f b ha h da df
  exact (df.div da ha).congr_of_eventuallyEq ((da.continuousAt.eventually_ne ha).mono (by simp +contextual))
