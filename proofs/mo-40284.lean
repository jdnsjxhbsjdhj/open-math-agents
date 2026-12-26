import OMAStatements.S_mo_40284

open OMA.S_mo_40284

theorem OMA.solution : type_of% @OMA.S_mo_40284.main := by
  classical
  intro k _ _
  constructor
  · refine ⟨{MvPolynomial.X 0 - MvPolynomial.X 1}, ?_⟩
    ext q
    simp [sub_eq_zero]
  · intro h
    obtain ⟨U, V, hU, hV, hq, hd⟩ := h (0, 1) (by simp)
    have fin (W : Set k) (a : k) (ha : a ∈ W) (hw : IsZariskiClosed1 Wᶜ) :
        Wᶜ.Finite := by
      obtain ⟨I, hi⟩ := hw
      have hn : a ∉ Wᶜ := by simpa using ha
      rw [hi, Set.mem_ofPred_eq] at hn
      push Not at hn
      obtain ⟨p, hp, hpa⟩ := hn
      have hp0 : p ≠ 0 := by
        intro he
        simp [he] at hpa
      refine p.roots.toFinset.finite_toSet.subset ?_
      intro x hx
      rw [hi] at hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hx p hp))
    obtain ⟨x, hx⟩ := ((fin U 0 hq.1 hU).union (fin V 1 hq.2 hV)).exists_notMem
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx
    exact Set.disjoint_left.mp hd (show (x, x) ∈ U ×ˢ V from hx) rfl
