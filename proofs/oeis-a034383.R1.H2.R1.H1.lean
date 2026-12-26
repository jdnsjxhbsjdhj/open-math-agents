import OMAReductions.R_oeis_a034383_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a034383_R1_H2_R1.H1 := by
  rintro g e ⟨N₀, K₀, htail⟩
  let M := ∑ m ∈ Finset.range (max 2 N₀), g m ^ 10
  refine ⟨K₀ + M, fun n hn2 => ?_⟩
  by_cases hge : max 2 N₀ ≤ n
  · exact (htail n hge).trans
      (Nat.pow_le_pow_right (by omega : 0 < n) (by omega : e n ^ 2 + K₀ ≤ e n ^ 2 + (K₀ + M)))
  · have hmem : n ∈ Finset.range (max 2 N₀) := Finset.mem_range.mpr (by omega)
    have hle_M : g n ^ 10 ≤ M :=
      Finset.single_le_sum (f := fun m => g m ^ 10) (fun _ _ => Nat.zero_le _) hmem
    calc
      g n ^ 10 ≤ 2 ^ (g n ^ 10) := Nat.lt_two_pow_self.le
      _ ≤ n ^ (g n ^ 10) := Nat.pow_le_pow_left hn2 _
      _ ≤ n ^ (e n ^ 2 + (K₀ + M)) :=
        Nat.pow_le_pow_right (by omega : 0 < n) (by omega)
