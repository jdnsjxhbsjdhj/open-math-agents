import OMAReductions.R_oeis_a235709_R1_H2_R1_H4_R1

/-!
Explicit finite quadratic-residue certificates for the nested interval 700 < p ≤ 1000.
Source: https://oeis.org/A235709 (Zhi-Wei Sun). Reduction by @walterreade.
Only this bounded hypothesis is proved here.
-/

open OMA.S_oeis_a235709

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R1_H4_R1.H1 := by
  intro p hlo hhi hp h12 h7 h31
  have hc : p = 715 ∨ p = 751 ∨ p = 761 ∨ p = 773 ∨ p = 797 ∨ p = 881 ∨ p = 907 ∨ p = 919 ∨ p = 929 ∨ p = 941 := by
    interval_cases p <;> norm_num at h12 <;>
      norm_num [Finset.mem_insert, Finset.mem_singleton] at h7 <;>
      norm_num [Finset.mem_insert, Finset.mem_singleton] at h31 <;> norm_num
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ Nat.Prime 715) hp)
  · refine ⟨7, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 277, by decide⟩
  · refine ⟨11, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 240, by decide⟩
  · refine ⟨7, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 30, by decide⟩
  · refine ⟨7, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 165, by decide⟩
  · refine ⟨17, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 203, by decide⟩
  · refine ⟨11, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 451, by decide⟩
  · refine ⟨29, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 140, by decide⟩
  · refine ⟨11, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 137, by decide⟩
  · refine ⟨7, by decide, by decide, ?_⟩
    unfold IsQuadraticResidue
    exact ⟨by decide, 332, by decide⟩
