import OMAReductions.R_mo_99144_R1_H2_R1

-- Credit: @nobody519

open AlgebraicGeometry CategoryTheory Limits

theorem OMA.solution : OMA.R_mo_99144_R1_H2_R1.H1 := by
  unfold OMA.R_mo_99144_R1_H2_R1.H1
  intro S X Y f g ι hι hg hf charts x hx
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  have hy : ι x ∈ closedPoints Y := by
    change x ∈ ι ⁻¹' closedPoints Y
    rwa [ι.isOpenEmbedding.preimage_closedPoints]
  obtain ⟨U, i, j, hi, hj, ⟨u, hu⟩, hcomm⟩ := charts (ι x) hy
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := ι) u x hu
  refine ⟨pullback i ι, pullback.snd i ι, pullback.fst i ι ≫ j,
    inferInstance, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [← hf, ← Category.assoc, ← pullback.condition, Category.assoc, hcomm, Category.assoc]
