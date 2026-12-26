import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split orders seven and eight into order-seven lower bounds, order-eight lower bounds,
and the order-eight upper bound f 8 <= 20. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H2_R1

/-- Lower bounds at order seven. -/
def H1 : Prop := 11 ≤ Erdos1182.F 7 ∧ 16 ≤ Erdos1182.f 7

/-- Lower bounds at order eight. -/
def H2 : Prop := 11 ≤ Erdos1182.F 8 ∧ 20 ≤ Erdos1182.f 8

/-- Upper bound on f at order eight. -/
def H3 : Prop := Erdos1182.f 8 ≤ 20

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1.H2 := by
  rintro ⟨hF7, hf7⟩ ⟨hF8, hf8_ge⟩ hf8_le
  exact ⟨hF7, hf7, hF8, le_antisymm hf8_le hf8_ge⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H2_R1
