import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Squares d*d with d above sqrt L exceed L, so each one divides at most one
point of a window of length L. Hence the squares with d from sqrt L to L/8
cover at most L/8 points. What is left is the open core: squares with d
above L/8 at height L^n. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Medium squares: each d above sqrt L hits at most one window point. -/
def H1 : Prop := ∀ v L M : ℕ,
  ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) M, d * d ∣ v + j).card
    ≤ M - Nat.sqrt L

/-- Open core: squares with d above L/8 cover at most L/8 points of a window at height L^n. -/
def H2 : Prop := ∀ n : ℕ, ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  8 * ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  obtain ⟨L0, hL0⟩ := h2 n
  refine ⟨L0 + 400, ?_⟩
  intro L hL v hv
  have hB := hL0 L (by omega) v hv
  have hA := h1 v L (L / 8)
  have hsub : ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) (v + j), d * d ∣ v + j) ⊆
      ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) (L / 8), d * d ∣ v + j) ∪
      ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj, d, hd, hdd⟩ := hj
    rw [mem_Ioc] at hd
    rw [mem_union, mem_filter, mem_filter]
    by_cases hy : d ≤ L / 8
    · exact Or.inl ⟨hj, d, mem_Ioc.mpr ⟨hd.1, hy⟩, hdd⟩
    · exact Or.inr ⟨hj, d, mem_Ioc.mpr ⟨by omega, hd.2⟩, hdd⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hs20 : 20 ≤ Nat.sqrt L := Nat.le_sqrt.mpr (by omega)
  have hss : Nat.sqrt L * Nat.sqrt L ≤ L := Nat.sqrt_le L
  have h20 : 20 * Nat.sqrt L ≤ Nat.sqrt L * Nat.sqrt L := Nat.mul_le_mul_right _ hs20
  have h3 : 20 * Nat.sqrt L ≤ L := le_trans h20 hss
  have h8 : 8 * (L / 8) ≤ L := Nat.mul_div_le L 8
  omega

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
