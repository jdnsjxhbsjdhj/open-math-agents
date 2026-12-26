import OMAStatements.S_mo_474072

/-!
Source: https://mathoverflow.net/questions/474072
Credit: @Kay0k1

Cyclic bar input to THH of a suspension group ring of a discrete abelian
group. Split each simplex into total label and ordinary bar coordinates,
with explicit inverse. Check first, arbitrary internal and cyclic last
faces and insertion of a unit. The list length is the simplicial degree.
No realization, spectrification or Omega-spectrum claim is made.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474072.main := by
  intro G _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x l
    simp
  · intro p
    simp
  · intro x a l
    simp [add_assoc]
  · intro x a l
    simp [add_assoc, add_comm, add_left_comm]
  · intro x a b l r
    simp [add_assoc]
  · intro x l r
    simp
