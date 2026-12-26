import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Cofactor at least L/64, split at L/32. A point v+j = q*d*d with d above L/8
in the band L/64 to L/32 has q at least 4 when L is at least 256, so two
points with the same q differ by at least q*(2d+1) > L. Hence the band has at
most L/32 - L/64 points (H1). What is left is the cofactor range from L/32 up
with the tighter bound 64*count + 512 at most L: the open core (short-interval
squarefree problem below x^(1/5), known only under abc). -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Cofactor band L/64 to L/32: at most L/32 - L/64 window points. -/
def H1 : Prop := ∀ v L : ℕ, 256 ≤ L →
  ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧
    L / 64 * (d * d) < v + L ∧ v + L ≤ L / 32 * (d * d)).card ≤ L / 32 - L / 64

/-- Open core: cofactor at least L/32 at height L^n, n at least 5. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  64 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 32 * (d * d) < v + L).card + 512 ≤ L

theorem main : H1 → H2 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨L0, hL0⟩ := h2 n hn
  refine ⟨L0 + 256, ?_⟩
  intro L hL v hv
  have hB := hL0 L (by omega) v hv
  have hA := h1 v L (by omega)
  have hsub : ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 64 * (d * d) < v + L) ⊆
      ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧
        L / 64 * (d * d) < v + L ∧ v + L ≤ L / 32 * (d * d)) ∪
      ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 32 * (d * d) < v + L) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj, d, hd, hdd, hlo⟩ := hj
    rw [mem_union, mem_filter, mem_filter]
    by_cases hy : v + L ≤ L / 32 * (d * d)
    · exact Or.inl ⟨hj, d, hd, hdd, hlo, hy⟩
    · exact Or.inr ⟨hj, d, hd, hdd, Nat.lt_of_not_le hy⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
