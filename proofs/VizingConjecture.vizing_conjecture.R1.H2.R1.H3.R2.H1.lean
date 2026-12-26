import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R2

/-!
# Identifying true twins

Credit: @MonMothma1ABY. Step VizingConjecture.vizing_conjecture.R1.H2.R1.H3.R2.H1.
This proves the quotient step of @realNgandiLover (#329445), following the
reductions of @marcusbuffett and @mht77. The vertices of the new graph are
the distinct closed neighborhoods. Pull adjacency back along any choice of
representatives. Equality of neighborhoods preserves closed adjacency in
either argument, by symmetry, so this choice does not affect the result.
-/

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H3_R2.H1 := by
  classical
  intro α _ G
  let R (x y : α) := x = y ∨ G.Adj x y
  have sym (x y : α) : R x y ↔ R y x := or_congr eq_comm (G.adj_comm x y)
  let F (y : α) : Set α := {x | R x y}
  let β := Set.range F
  let f (x : α) : β := ⟨F x,x,rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨g,right⟩ := onto.hasRightInverse
  have inj : Function.Injective g := Function.RightInverse.injective right
  have swap (x y : α) : R x y ↔ R x (g (f y)) := by
    have e : F (g (f y)) = F y := congrArg Subtype.val (right (f y))
    change x ∈ F y ↔ x ∈ F (g (f y))
    rw [e]
  let K := G.comap g
  have project (x y : α) : R x y ↔ (f x = f y ∨ K.Adj (f x) (f y)) := by
    calc
      R x y ↔ R y x := sym x y
      _ ↔ R y (g (f x)) := swap y x
      _ ↔ R (g (f x)) y := sym _ _
      _ ↔ R (g (f x)) (g (f y)) := swap _ _
      _ ↔ _ := or_congr inj.eq_iff Iff.rfl
  refine ⟨β, inferInstance, K, f, onto, project, ?_⟩
  intro u v he
  obtain ⟨x,rfl⟩ := onto u
  obtain ⟨y,rfl⟩ := onto v
  apply Subtype.ext
  change F x = F y
  exact Set.ext fun z => (project z x).trans ((he (f z)).trans (project z y).symm)
