import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open Finset

/-- A square above L divides at most one point of the window. -/
lemma one_point (v L d : ℕ) (hd : L < d * d) :
    ((Ioo 0 L).filter fun j => d * d ∣ v + j).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  rw [mem_filter, mem_Ioo] at ha hb
  obtain ⟨⟨_, ha2⟩, k1, hk1⟩ := ha
  obtain ⟨⟨_, hb2⟩, k2, hk2⟩ := hb
  rcases lt_trichotomy k1 k2 with h | h | h
  · have := Nat.mul_le_mul_left (d * d) (show k1 + 1 ≤ k2 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · subst h; omega
  · have := Nat.mul_le_mul_left (d * d) (show k2 + 1 ≤ k1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Finset in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v L M
  have hsub : ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (Nat.sqrt L) M, d * d ∣ v + j) ⊆
      (Ioc (Nat.sqrt L) M).biUnion (fun d => (Ioo 0 L).filter fun j => d * d ∣ v + j) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj, d, hd, hdd⟩ := hj
    rw [mem_biUnion]
    exact ⟨d, hd, mem_filter.mpr ⟨hj, hdd⟩⟩
  have hsum := (card_le_card hsub).trans card_biUnion_le
  have hone : ∀ d ∈ Ioc (Nat.sqrt L) M,
      ((Ioo 0 L).filter fun j => d * d ∣ v + j).card ≤ 1 := by
    intro d hd
    rw [mem_Ioc] at hd
    apply OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.one_point
    have h2 : Nat.sqrt L + 1 ≤ d := hd.1
    have h3 := Nat.mul_le_mul h2 h2
    exact lt_of_lt_of_le (Nat.lt_succ_sqrt L) h3
  have := (sum_le_sum hone).trans_eq (by rw [sum_const, smul_eq_mul, mul_one, Nat.card_Ioc])
  exact hsum.trans this
