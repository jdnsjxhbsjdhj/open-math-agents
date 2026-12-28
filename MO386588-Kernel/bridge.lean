import OMAStatements.S_mo_386588_two_colour
import Conclusion

theorem OMA.solution : type_of% @OMA.S_mo_386588_two_colour.main := by
  refine ⟨MO386588.Binary.toBool (MO386588.upperBound (n := 11) (by decide) (by decide)),
    MO386588.Binary.one_color_fails _ rfl,
    fun _ hn c => MO386588.Binary.hit_excludes (MO386588.Binary.upper hn c), ?_⟩
  intro n lo hi
  exact MO386588.table lo hi
#print axioms OMA.solution
