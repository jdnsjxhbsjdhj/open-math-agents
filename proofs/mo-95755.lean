import OMAStatements.S_mo_95755

open OMA.S_mo_95755

theorem OMA.solution : type_of% @OMA.S_mo_95755.main := by
  classical
  intro K I _ _ F
  constructor
  · intro h
    let S : Set I := {i | ∃ x ∈ F, x i ≠ 0}
    refine ⟨S, fun x => ⟨fun hx i hi => by
      by_contra hn
      exact hi ⟨x, hx, hn⟩, ?_⟩⟩
    intro hx
    let v : I → I → K := fun i j => if i = j then x i else 0
    have hv : ∀ i, v i ∈ F := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨y, hy, hn⟩ := hi
        have hm := h (fun j => if i = j then x i / y i else 0) y hy
        convert hm using 1
        funext j
        by_cases he : i = j
        · subst j
          simp [v, hn]
        · simp [v, he]
      · have hz : v i = 0 := by ext j; simp [v, hx i hi]
        rw [hz]
        exact F.zero_mem
    have he : x = ∑ i, v i := by
      ext j
      simp [Finset.sum_apply, v]
    rw [he]
    exact F.sum_mem fun i _ => hv i
  · rintro ⟨S, hs⟩ a x hx
    apply (hs _).2
    intro i hi
    simp [(hs x).1 hx i hi]
