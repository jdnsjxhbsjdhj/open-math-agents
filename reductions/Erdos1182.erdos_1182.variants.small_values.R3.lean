import FormalConjectures.ErdosProblems.«1182»

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R3

open Erdos1182

-- Credit: @bigdegenenergy.
/-- The four-vertex case: the diamond is 3-good, but the complete graph is not. -/
def H1 : Prop := F 4 = 5 ∧ f 4 = 5

/-- The remaining rows of the two tables, excluding the four-vertex case. -/
def H2 : Prop :=
    (F 2 = 1 ∧ F 3 = 2 ∧ F 5 = 7 ∧ F 6 = 8 ∧ F 7 = 11 ∧ F 8 = 11 ∧ F 9 = 16 ∧
      F 10 = 18 ∧ F 11 = 23 ∧ F 12 = 23) ∧
    (f 2 = 1 ∧ f 3 = 2 ∧ f 5 = 8 ∧ f 6 = 12 ∧ f 7 = 16 ∧ f 8 = 20 ∧ f 9 = 27 ∧
      f 10 = 33 ∧ f 11 = 41 ∧ f 12 = 49)

theorem main : H1 → H2 → type_of% @Erdos1182.erdos_1182.variants.small_values := by
  rintro ⟨hF4, hf4⟩
    ⟨⟨hF2, hF3, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12⟩,
      ⟨hf2, hf3, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12⟩⟩
  exact ⟨⟨hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11, hF12⟩,
    ⟨hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12⟩⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R3
