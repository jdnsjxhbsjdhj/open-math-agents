import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Large squares in a window of length L at height v, with L^3 below 65536 v.
Split the square roots d at Y = sqrt(16(v+L)/L). A point v+j = c*d*d with d above Y
has quotient c below L/16, and since 4v exceeds L^2 each quotient c gives at most
one window point. So these points are at most L/16. The points with d from L/8 to Y
(quotients c at least about L/16) are the open core, the Roth and
Filaseta-Trifonov range of the short-interval squarefree problem. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Finset

/-- Small quotients: squares d*d with d above sqrt(16(v+L)/L) cover at most L/16 points. -/
def H1 : Prop := ∀ L v : ℕ, 16384 ≤ L → L ^ 3 < 65536 * v →
  16 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (Nat.sqrt (16 * (v + L) / L)) (v + j), d * d ∣ v + j).card ≤ L

/-- Open core: squares d*d with d from L/8 to sqrt(16(v+L)/L) cover at most L/16 points. -/
def H2 : Prop := ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, L ^ 3 < 65536 * v → v ≤ L ^ 4 →
  16 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (Nat.sqrt (16 * (v + L) / L)), d * d ∣ v + j).card ≤ L

theorem main : H1 → H2 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨L0, hL0⟩ := h2
  unfold OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
  refine ⟨L0 + 16384, fun L hL v hv1 hv2 => ?_⟩
  have hA := h1 L v (by omega) hv1
  have hB := hL0 L (by omega) v hv1 hv2
  have hsub : ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j) ⊆
      ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (Nat.sqrt (16 * (v + L) / L)), d * d ∣ v + j) ∪
      ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (Nat.sqrt (16 * (v + L) / L)) (v + j), d * d ∣ v + j) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj, d, hd, hdd⟩ := hj
    rw [mem_Ioc] at hd
    rw [mem_union, mem_filter, mem_filter]
    by_cases hy : d ≤ Nat.sqrt (16 * (v + L) / L)
    · exact Or.inl ⟨hj, d, mem_Ioc.mpr ⟨hd.1, hy⟩, hdd⟩
    · exact Or.inr ⟨hj, d, mem_Ioc.mpr ⟨by omega, hd.2⟩, hdd⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
