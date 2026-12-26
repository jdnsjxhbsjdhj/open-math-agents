import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Large squares in a window at height L^n, split by the cofactor.
A point v+j = q*d*d with d above L/8 and q below L/128 is fixed by the pair
(q, d mod 4): two such points with the same pair differ by at least 8d > L.
So these points number at most 4*(L/128). This range is closed below (H1).
What is left is the middle range, where L/128 * d*d < v+L: the open core
(short-interval squarefree problem below x^(1/5), known only under abc). -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Small cofactor: points with a large square d*d and v+L at most (L/128)*d*d. -/
def H1 : Prop := ∀ v L : ℕ,
  32 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (v + j), v + L ≤ L / 128 * (d * d) ∧ d * d ∣ v + j).card ≤ L

/-- Open core: the middle range, (L/128)*d*d below v+L, at height L^n, n at least 5. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  16 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 128 * (d * d) < v + L).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨L0, hL0⟩ := h2 n hn
  refine ⟨L0, ?_⟩
  intro L hL v hv
  have hB := hL0 L hL v hv
  have hA := h1 v L
  have hsub : ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j) ⊆
      ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (v + j), v + L ≤ L / 128 * (d * d) ∧ d * d ∣ v + j) ∪
      ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 128 * (d * d) < v + L) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj, d, hd, hdd⟩ := hj
    rw [mem_union, mem_filter, mem_filter]
    by_cases hy : v + L ≤ L / 128 * (d * d)
    · exact Or.inl ⟨hj, d, hd, hy, hdd⟩
    · exact Or.inr ⟨hj, d, hd, hdd, Nat.lt_of_not_le hy⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
