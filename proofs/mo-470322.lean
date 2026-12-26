-- Credit: @zhibuzhibu
import OMAStatements.S_mo_470322

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470322.main) := by
  intro h
  let x : FreeAlgebra ℚ Unit := FreeAlgebra.ι ℚ ()
  have hx1 : x ∈ OMA.S_mo_470322.words ℚ Unit (· = 1) := by
    refine Submodule.subset_span ?_
    exact ⟨[()], rfl, by simp [x]⟩
  have h02 : (0 : FreeAlgebra ℚ Unit) ∈ OMA.S_mo_470322.words ℚ Unit (· = 2) :=
    Submodule.zero_mem _
  have heq := h ℚ Unit Unit (fun _ => x) (fun _ => 0) (fun _ => hx1) (fun _ => h02)
  have hx_mem : x ∈ OMA.S_mo_470322.gradedRelations ℚ Unit
      (TwoSidedIdeal.span (Set.range fun _ : Unit => (0 : FreeAlgebra ℚ Unit) + x)) := by
    refine TwoSidedIdeal.subset_span ?_
    refine ⟨1, hx1, 0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero]
    exact TwoSidedIdeal.subset_span ⟨(), zero_add x⟩
  rw [heq] at hx_mem
  have hbot : TwoSidedIdeal.span (Set.range fun _ : Unit => (0 : FreeAlgebra ℚ Unit)) ≤ ⊥ := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨_, rfl⟩
    exact TwoSidedIdeal.zero_mem _
  have hx0 : x = 0 := by
    have hmem : x ∈ (⊥ : TwoSidedIdeal (FreeAlgebra ℚ Unit)) := hbot hx_mem
    rwa [TwoSidedIdeal.mem_bot] at hmem
  have h10 := congrArg (FreeAlgebra.lift ℚ (fun _ : Unit => (1 : ℚ))) hx0
  simp [x] at h10
