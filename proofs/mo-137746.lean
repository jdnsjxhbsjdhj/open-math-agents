import OMAStatements.S_mo_137746
import Mathlib

namespace OMA.P_mo_137746

open OMA.S_mo_137746

end OMA.P_mo_137746

open OMA.P_mo_137746 OMA.S_mo_137746 in
theorem OMA.solution : type_of% @OMA.S_mo_137746.main := by
  intro T₁ T₂ W₁ W₂ k vs es fs
  refine ⟨⟨?_, ?_⟩, ⟨rfl, Iff.rfl⟩, ⟨?_, ?_⟩, ?_,
    ⟨by unfold valid2; norm_num, by unfold chi2; norm_num,
     by unfold valid2; norm_num, by unfold chi2; norm_num⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold chi2 move13; ring
  · simp only [valid2, move13]; omega
  · unfold chi2 glue2; ring
  · intro h1 h2; simp only [valid2, glue2] at *; omega
  · intro hb hv; simp only [valid2, chi2] at *; omega
  · unfold chi3 move23; ring
  · simp only [valid3, move23]; omega
  · unfold chi3 move14; ring
  · simp only [valid3, move14]; omega
  · unfold chi3 glue3; ring
  · intro h1 h2; simp only [valid3, glue3] at *; omega
