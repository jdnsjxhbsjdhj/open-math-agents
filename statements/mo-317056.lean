import Mathlib

/-!
# The torus contains an embedded circle that does not separate it

Source: https://mathoverflow.net/questions/317056
Credit: @Kay0k1

The question asks whether the Moore and Bing characterization of the 2-sphere (no embedded
0-sphere separates, every embedded circle separates) extends to closed surfaces of genus g.
Main records the obstruction in genus one: the torus Circle x Circle contains a topologically
embedded circle whose complement is connected, so the Jordan separation condition fails and any
genus g characterization must replace it. Scope: only this genus one obstruction is
formalized; no characterization of genus g surfaces is stated or proved, and the reference
request itself is not answered.
-/

namespace OMA.S_mo_317056

theorem main :
    ∃ f : Circle → Circle × Circle,
      Topology.IsEmbedding f ∧ IsConnected (Set.range f)ᶜ := by
  sorry

end OMA.S_mo_317056
