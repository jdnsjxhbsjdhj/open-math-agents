import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Points of a window at height at most L^2 divisible by a large square. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
open Finset

/-- A window point v+j = d*d*c with d above L/8 and v at most L^2 has c below 64,
and d = sqrt(v/c) + 1 + k with k below 8. -/
lemma key (L v j d : ℕ) (hL : 4096 ≤ L) (hv : v ≤ L ^ 2) (hj : j < L) (hj0 : 0 < j)
    (hd : L / 8 < d) (hdd : d * d ∣ v + j) :
    ∃ q k : ℕ, q < 64 ∧ k < 8 ∧ (q + 1) * (Nat.sqrt (v / (q + 1)) + 1 + k) ^ 2 - v = j := by
  obtain ⟨c, hc⟩ := hdd
  have h8 : L + 1 ≤ 8 * d := by omega
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc
      omega
    · exact h
  have hcd : c < 64 := by
    by_contra hcon
    push_neg at hcon
    have A : (L + 1) * (L + 1) ≤ (8 * d) * (8 * d) := Nat.mul_self_le_mul_self h8
    have B : 64 * (d * d) ≤ d * d * c := by
      rw [mul_comm 64 (d * d)]
      exact Nat.mul_le_mul_left _ hcon
    have C : (8 * d) * (8 * d) = 64 * (d * d) := by ring
    have D : L ^ 2 = L * L := by ring
    nlinarith
  set s := Nat.sqrt (v / c) with hsdef
  have hs1 : s * s ≤ v / c := Nat.sqrt_le _
  have hs2 : v / c < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hv1 : c * (s * s) ≤ v := le_trans (Nat.mul_le_mul_left c hs1) (Nat.mul_div_le v c)
  have hv2 : v < (s + 1) * (s + 1) * c := (Nat.div_lt_iff_lt_mul hc0).mp hs2
  have hsd : s < d := by
    by_contra h
    push_neg at h
    have h2 : d * d ≤ s * s := Nat.mul_self_le_mul_self h
    have h3 : d * d * c ≤ c * (s * s) := by
      rw [mul_comm (d * d) c]
      exact Nat.mul_le_mul_left _ h2
    omega
  obtain ⟨k, hk⟩ : ∃ k, d = s + 1 + k := ⟨d - (s + 1), by omega⟩
  have hk8 : k < 8 := by
    by_contra hcon
    push_neg at hcon
    have e1 : d * d * c = (s + 1) * (s + 1) * c + (2 * (s + 1) * k + k * k) * c := by
      rw [hk]; ring
    have e2 : 8 * d ≤ 2 * (s + 1) * k + k * k := by
      rw [hk]; nlinarith
    have e3 : 2 * (s + 1) * k + k * k ≤ (2 * (s + 1) * k + k * k) * c :=
      Nat.le_mul_of_pos_right _ hc0
    omega
  refine ⟨c - 1, k, by omega, hk8, ?_⟩
  have hc1 : c - 1 + 1 = c := by omega
  rw [hc1, ← hsdef, ← hk]
  have : c * d ^ 2 = v + j := by rw [hc]; ring
  omega

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Finset in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  refine ⟨4096, fun L hL v hv => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 64 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 8 := ⟨_, rfl⟩
  have hsub : ((Ioo 0 L).filter fun j => ∃ d ∈ Ioc (L / 8) (v + j), d * d ∣ v + j) ⊆
      ((range A) ×ˢ (range B)).image
        (fun p : ℕ × ℕ => (p.1 + 1) * (Nat.sqrt (v / (p.1 + 1)) + 1 + p.2) ^ 2 - v) := by
    intro j hj
    rw [mem_image]
    have hj' := mem_filter.mp hj
    have hjI := mem_Ioo.mp hj'.1
    have hj0 : 0 < j := hjI.1
    have hjL : j < L := hjI.2
    obtain ⟨d, hdm, hdd⟩ := hj'.2
    have hd := mem_Ioc.mp hdm
    obtain ⟨q, k, hq, hk, he⟩ :=
      OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.key
        L v j d hL hv hjL hj0 hd.1 hdd
    refine ⟨(q, k), ?_, he⟩
    rw [mem_product, mem_range, mem_range]
    exact ⟨by rw [hA]; exact hq, by rw [hB]; exact hk⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_product, card_range, card_range, hA, hB] at hc
  omega
