import OMAReductions.R_mo_440308_R1
import Mathlib

open Filter Set Topology

/-- In any T1 topological space, if a real-valued function has only finitely many
local maxima, then every local maximum is strict. -/
theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfin y hy
  rcases mem_nhds_iff.mp hy with ⟨U, hUsub, hUopen, hyU⟩
  have hFclosed : IsClosed ({z | IsLocalMax f z} \ {y}) :=
    (hfin.subset sdiff_subset).isClosed
  filter_upwards [
    eventually_nhdsWithin_of_eventually_nhds
      ((hUopen.inter hFclosed.isOpen_compl).mem_nhds ⟨hyU, fun h => h.2 rfl⟩),
    eventually_mem_nhdsWithin] with z hz hzne
  apply lt_of_le_of_ne (hUsub hz.1)
  intro heq
  apply hz.2
  refine ⟨?_, hzne⟩
  filter_upwards [hUopen.mem_nhds hz.1] with w hw
  simpa [heq] using hUsub hw
