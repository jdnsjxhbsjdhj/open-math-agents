-- Credit: @chrisneeley
import OMAReductions.R_Green31_green_31_variants_abelian_R1_H2_R1

/-!
Large finite-field-square branch (`Green31.green_31.variants.abelian.R1.H2.R1.H1`):
unpacks the existential hypothesis and applies `field_branch` from the parent reduction.
-/

-- Credit: @longvvy

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R1_H2_R1.H1 := by
  intro G _ _ _ ⟨K, hKf, hKfin, f, hf, hle⟩
  exact @OMA.R_Green31_green_31_variants_abelian_R1_H2_R1.field_branch G _ _ _ K hKf hKfin f hf hle
