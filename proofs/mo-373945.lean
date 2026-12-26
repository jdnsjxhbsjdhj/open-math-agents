import OMAStatements.S_mo_373945

theorem OMA.solution : type_of% @OMA.S_mo_373945.main := by
  intro V inst C f ι hc hs he
  constructor
  · intro hfin
    classical
    let _ := Fintype.ofFinite C
    choose i x hx using hs
    let n := Finset.univ.sup i
    have hi (c : C) : i c ≤ n := Finset.le_sup (f := i) (Finset.mem_univ c)
    refine ⟨n, fun j _ y => ?_⟩
    let c := ι j y
    refine ⟨f (i c) n (hi c) (x c), he _ _ _ _ ?_⟩
    rw [hc, hx]
  · rintro ⟨n, hn⟩
    apply Finite.of_surjective (ι n)
    intro c
    obtain ⟨i, x, rfl⟩ := hs c
    obtain ⟨y, k, h, l, e⟩ := hn (max n i) (le_max_left _ _) (f i _ (le_max_right _ _) x)
    refine ⟨y, ?_⟩
    rw [← hc n k h y, e, hc, hc]
