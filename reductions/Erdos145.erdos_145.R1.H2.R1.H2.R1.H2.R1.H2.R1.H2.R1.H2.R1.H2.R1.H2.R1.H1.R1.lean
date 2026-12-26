import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Large squares in a window of length L at height v at most L^4, split at
65536 v = L^3. A window point v+j = c*d*d with d above L/8 has c below
64(v+L)/L^2, and for fixed c the admissible d lie in a run of at most 8 values.
For 65536 v at most L^3 this gives at most L/64 points. The heights between
L^3/65536 and L^4 (windows between x^(1/4) and about x^(1/3)) are the open core,
the range of Roth, Richert and Filaseta-Trifonov. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset

/-- Cubic range: 65536 v at most L^3. Few window points are divisible by d*d with d above L/8. -/
def H1 : Prop := ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, 65536 * v ≤ L ^ 3 →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

/-- Open core: the same bound for heights v with L^3 below 65536 v and v at most L^4. -/
def H2 : Prop := ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, L ^ 3 < 65536 * v → v ≤ L ^ 4 →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  unfold OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  refine ⟨max A B, fun L hL v hv => ?_⟩
  by_cases h : 65536 * v ≤ L ^ 3
  · exact hA L (le_of_max_le_left hL) v h
  · exact hB L (le_of_max_le_right hL) v (lt_of_not_ge h) hv

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
