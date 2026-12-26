import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Large squares in a window at height L^n, split at the exponent 4.
The bound for exponent n implies it for every smaller exponent, so the
exponents 3 and 4 form one case: windows of length x^(1/4) at height x.
That range lies inside the known short-interval squarefree range
(Filaseta and Trifonov, window length x^(1/5) times log x). The exponents
n at least 5 are the open core: windows shorter than x^(1/5), where the
bound is known only under the abc conjecture (Granville). -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Height at most L^4: few window points are divisible by a square d*d with d above L/8. -/
def H1 : Prop := ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ 4 →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

/-- Open core: the same bound at height L^n for every exponent n at least 5. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

theorem main : H1 → H2 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn3
  by_cases hn : 5 ≤ n
  · exact h2 n hn
  · obtain ⟨L0, hL0⟩ := h1
    refine ⟨L0 + 1, ?_⟩
    intro L hL v hv
    have hpos : 0 < L := by omega
    have hle : L ^ n ≤ L ^ 4 := Nat.pow_le_pow_right hpos (by omega)
    exact hL0 L (by omega) v (le_trans hv hle)

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
