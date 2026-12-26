import OMAReductions.R_mo_424953_R1
import Mathlib

-- Credit: @tanaeem-moosa

-- Credit: @bigdegenenergy
open Set Topology OMA.S_mo_424953

universe u

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem OMA.solution : OMA.R_mo_424953_R1.H2 := by
  intro M _ _
  let : Subsingleton (E 0) :=
    ⟨fun a b => PiLp.ext (fun i => Fin.elim0 i)⟩
  refine ⟨fun _ => 0, fun x => ?_⟩
  let e := chartAt (E 0) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : e.source = {x} := by
    apply subset_antisymm
    · intro y hy
      exact e.injOn hy hx (Subsingleton.elim _ _)
    · simpa using hx
  have hopen : IsOpen ({x} : Set M) := he ▸ e.open_source
  refine ⟨{x}, hopen, rfl, IsEmbedding.of_subsingleton _, fun z => ?_⟩
  refine ⟨⊤, Homeomorph.Set.univ _, trivial, fun y => ?_⟩
  constructor
  · rintro ⟨s, hs⟩ i hi
    change y.val i = 0
    rw [← hs]
    rfl
  · intro hy
    refine ⟨z, ?_⟩
    exact PiLp.ext (fun i => (hy i (Nat.zero_le _)).symm)

