import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Large squares in a window, split by height. The statement for exponent n
implies it for every smaller exponent, so the heights v at most L^2 form one
case. There each point v+j = q*d*d with d above L/8 has q at most 64, and for
fixed q the admissible d lie in a run of at most 8 values. The heights beyond
L^2 (exponents n at least 3) are the open core. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Height at most L^2: few window points are divisible by a square d*d with d above L/8. -/
def H1 : Prop := ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ 2 →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

/-- Open core: the same bound at height L^n for every exponent n at least 3. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hn : 3 ≤ n
  · exact h2 n hn
  · obtain ⟨L0, hL0⟩ := h1
    refine ⟨L0 + 1, ?_⟩
    intro L hL v hv
    have hpos : 0 < L := by omega
    have hle : L ^ n ≤ L ^ 2 := Nat.pow_le_pow_right hpos (by omega)
    exact hL0 L (by omega) v (le_trans hv hle)

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
