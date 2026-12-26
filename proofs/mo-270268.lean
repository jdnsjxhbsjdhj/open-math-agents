import OMAStatements.S_mo_270268
/- References:
coudy, Ergodicity and dense orbits, MathOverflow, 2017. https://mathoverflow.net/questions/270268
-/

-- The empty space with the zero measure satisfies every hypothesis, but has no point at all.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270268.main) :=
  (nomatch · Empty 0 id nofun ⟨by simp⟩ (.zero_measure fun _ => id))
