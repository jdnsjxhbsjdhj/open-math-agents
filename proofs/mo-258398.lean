import OMAStatements.S_mo_258398

open Topology Filter

/-- The printed condition holds in every space (take `V = ∅`, `W = univ`), but the Sierpiński space `Prop` is not regular. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  intro h
  have hreg : RegularSpace Prop := (h Prop).2
    (fun x U _ _ => ⟨∅, Set.univ, isOpen_empty, isOpen_univ, trivial, by simp, by simp⟩)
  have hc : IsClosed ({False} : Set Prop) := by
    rw [← isOpen_compl_iff]
    have he : ({False} : Set Prop)ᶜ = {True} := by
      ext p
      by_cases hp : p <;> simp [hp]
    rw [he]
    exact isOpen_singleton_true
  have hd := RegularSpace.regular hc (a := True) (by simp)
  rw [nhdsSet_singleton, nhds_false, top_disjoint] at hd
  exact (nhds_neBot (x := True)).ne hd
