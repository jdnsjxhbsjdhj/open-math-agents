import OMAStatements.S_mo_290832

open OMA.S_mo_290832
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290832.main := by
  let X : TopCat.{0} := TopCat.of Empty
  let F : TopCat.Presheaf (Type) X := (Functor.const _).obj Unit
  let G : TopCat.Presheaf (Type) X := (Functor.const _).obj Empty
  have hJ : Opens.grothendieckTopology X = ⊤ := by
    apply (GrothendieckTopology.eq_top_iff _).2
    intro U
    rw [Opens.mem_grothendieckTopology]
    intro x
    exact Empty.elim (show Empty from x)
  refine ⟨X, F, G, ⟨?_⟩, ⟨?_⟩⟩
  · exact (Sheaf.isTerminalOfEqTop hJ _).uniqueUpToIso (Sheaf.isTerminalOfEqTop hJ _)
  · intro e
    exact Empty.elim (e ())
