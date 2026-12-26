import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Middle range of large squares, split by the cofactor q = (v+j)/(d*d).
In the middle range q is at least L/128 (since d*d is at least L).
The band q below L/64 is closed: the pair (q - L/128, d mod 4) fixes the
point, because two points with the same pair differ by at least 8d > L.
So the band has at most 4*(L/64 - L/128) points, about L/32 (H1).
What is left is q at least L/64 with the bound 32*count + 128 at most L:
the open core (short-interval squarefree problem below x^(1/5)). -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset

/-- Cofactor band L/128 to L/64: at most 4*(L/64 - L/128) window points. -/
def H1 : Prop := ∀ v L : ℕ, 64 ≤ L →
  ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧
    L / 128 * (d * d) < v + L ∧ v + L ≤ L / 64 * (d * d)).card ≤ 4 * (L / 64 - L / 128)

/-- Open core: cofactor at least L/64 at height L^n, n at least 5. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ v : ℕ, v ≤ L ^ n →
  32 * ((Ioo 0 L).filter fun j =>
    ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 64 * (d * d) < v + L).card + 128 ≤ L

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨L0, hL0⟩ := h2 n hn
  refine ⟨L0 + 64, ?_⟩
  intro L hL v hv
  have hB := hL0 L (by omega) v hv
  have hA := h1 v L (by omega)
  have hsub : ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 128 * (d * d) < v + L) ⊆
      ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧
        L / 128 * (d * d) < v + L ∧ v + L ≤ L / 64 * (d * d)) ∪
      ((Ioo 0 L).filter fun j =>
        ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j ∧ L / 64 * (d * d) < v + L) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj, d, hd, hdd, hlo⟩ := hj
    rw [mem_union, mem_filter, mem_filter]
    by_cases hy : v + L ≤ L / 64 * (d * d)
    · exact Or.inl ⟨hj, d, hd, hdd, hlo, hy⟩
    · exact Or.inr ⟨hj, d, hd, hdd, Nat.lt_of_not_le hy⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
