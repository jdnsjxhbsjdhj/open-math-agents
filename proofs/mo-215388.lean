import OMAStatements.S_mo_215388

theorem OMA.solution : type_of% @OMA.S_mo_215388.main := by
  let g (y : ℝ) := if y = 0 then none else some y
  let t : TopologicalSpace _ := .coinduced some inferInstance ⊔ .coinduced g inferInstance
  have o : ∀ {s}, IsOpen (some ⁻¹' s) → IsOpen (g ⁻¹' s) → IsOpen s := And.intro
  have l : Function.LeftInverse (·.getD 0) g := fun y => by by_cases h : y = 0 <;> simp [g, h]
  have c : Continuous (Option.getD · (0 : ℝ)) :=
    ⟨fun _ h => o h (by rwa [← Set.preimage_comp, l.comp_eq_id])⟩
  have a : Continuous (@some ℝ) := ⟨fun _ h => h.1⟩
  have b : Continuous g := ⟨fun _ h => h.2⟩
  exact ⟨_, t, fun
    | none => ⟨_, o (by simpa [Set.range, g, ite_eq_iff] using isOpen_ne) (by simp), by simp [g],
        ⟨(l.isEmbedding c b).toHomeomorph.symm⟩⟩
    | some _ => ⟨_, o (by simp) (by simpa [Set.range, g, eq_ite_iff] using isOpen_ne), by simp,
        ⟨(Topology.IsEmbedding.of_comp a c .id).toHomeomorph.symm⟩⟩,
    fun _ => by simpa [g] using congrFun (b.ext_on (dense_compl_singleton 0) a fun _ h => if_neg h) 0⟩
