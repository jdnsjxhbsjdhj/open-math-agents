import OMAStatements.S_mo_480813

open OMA.S_mo_480813


theorem OMA.solution : type_of% @OMA.S_mo_480813.main := by
  intro E T D a b c u v w z tri faces spine
  choose t ht using fun x y => (tri x y).exists
  let m := fun x y => c (t x y)
  have val (s : T) (x y : E) (hx : a s = x) (hy : b s = y) : m x y = c s :=
    congrArg c ((tri x y).unique (ht x y) ⟨hx, hy⟩)
  refine ⟨m, fun s => val s _ _ rfl rfl, ?_⟩
  intro x y r
  obtain ⟨d, h1, h2, h3, h4⟩ := spine x y r
  obtain ⟨wa, wb, za, zb, eq⟩ := faces d
  rw [val _ _ _ h1 h2, val _ _ _ h3 h4, val _ _ _ wa (wb.trans h4),
    val _ _ _ (za.trans h1) zb, eq]
