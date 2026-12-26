import OMAStatements.S_mo_56281
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_56281

namespace OMA.P_mo_56281

theorem yesCase : Has3DM witnessYes3DM := by
  refine ⟨fun t => decide (t.val < 2), ?_, ?_, ?_⟩ <;>
    intro i <;> fin_cases i <;> decide

theorem noCase : ¬ Has3DM witnessNo3DM := by
  unfold Has3DM
  decide +kernel

noncomputable def red (inst : Instance3DM) : NiceDomInstance := by
  classical
  exact ⟨1, [], fun _ => if Has3DM inst then 0 else 1⟩

theorem equivalence (inst : Instance3DM) :
    Has3DM inst ↔ HasDominator (red inst).gens (red inst).target := by
  classical
  constructor
  · intro h
    refine ⟨fun _ => 0, ⟨fun _ => 0, ?_⟩, ?_⟩
    · intro r
      rfl
    · intro r
      simp [red, h]
  · rintro ⟨y, ⟨coeff, hy⟩, hx⟩
    by_contra h
    let r : Fin (red inst).n := ⟨0, by change 0 < 1; decide⟩
    have hzero : y r = 0 := hy r
    have hle := hx r
    simp [red, h, hzero] at hle

end OMA.P_mo_56281

open OMA.P_mo_56281

theorem OMA.solution : type_of% @OMA.S_mo_56281.main := by
  classical
  refine ⟨⟨red, ?_, ?_, ?_, ?_, ?_, equivalence, ?_, ?_⟩, ?_, ?_⟩
  · intro inst v hv
    change v ∈ ([] : List (Fin (red inst).n → Int)) at hv
    simp at hv
  · intro inst v hv
    change v ∈ ([] : List (Fin (red inst).n → Int)) at hv
    simp at hv
  · intro inst
    change 1 ≤ inst.m + 2
    omega
  · intro inst
    change 0 ≤ 3 * inst.m + 1
    omega
  · intro inst r
    by_cases h : Has3DM inst <;> simp [red, h]
  · exact ⟨yesCase, (equivalence _).mp yesCase⟩
  · exact ⟨noCase, fun h => noCase ((equivalence _).mpr h)⟩
  · refine ⟨2, 4, 3, by decide, by decide, by decide, by decide, ?_⟩
    intro r hr hs
    fin_cases r <;> simp_all [promptExampleVec1]
  · refine ⟨2, 0, 1, by decide, by decide, by decide, by decide, ?_⟩
    intro r hr hs
    fin_cases r <;> simp_all [promptExampleVec2]
