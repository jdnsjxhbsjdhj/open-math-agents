import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Squares d*d with d from L/8 to Y = sqrt(16(v+L)/L) in a window of length L at
height v, split at 512 v = L^3. Each such d exceeds sqrt L, so it divides at most one
window point. For 512 v at most L^3 the number of roots d is at most L/16. The heights
between L^3/512 and L^4 are the open core (Roth, Filaseta-Trifonov range). -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset

/-- Low heights: 512 v at most L^3. -/
def H1 : Prop := ∀ L v : ℕ, 16384 ≤ L → 512 * v ≤ L ^ 3 →
  16 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (Nat.sqrt (16 * (v + L) / L)), d * d ∣ v + j).card ≤ L

/-- Open core: heights v with L^3 below 512 v and v at most L^4. -/
def H2 : Prop := ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, L ^ 3 < 512 * v → v ≤ L ^ 4 →
  16 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (Nat.sqrt (16 * (v + L) / L)), d * d ∣ v + j).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨L0, hL0⟩ := h2
  unfold OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  refine ⟨L0 + 16384, fun L hL v _ hv2 => ?_⟩
  by_cases h : 512 * v ≤ L ^ 3
  · exact h1 L v (by omega) h
  · exact hL0 L (by omega) v (lt_of_not_ge h) hv2

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
