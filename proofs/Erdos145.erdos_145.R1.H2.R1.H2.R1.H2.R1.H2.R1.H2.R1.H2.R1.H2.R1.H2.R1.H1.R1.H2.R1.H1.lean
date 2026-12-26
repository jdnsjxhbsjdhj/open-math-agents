import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Points of a window of length L at height v, with L^3 below 65536 v, divisible by
a square d*d with d above sqrt(16(v+L)/L). Each such point is c*d*d with c below L/16,
and each quotient c gives at most one window point. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1
open Finset

/-- Two window points with the same quotient c and different roots are at least L apart. -/
lemma gap (L v a b c d1 d2 : ℕ) (h4 : L * L < 4 * v) (ha : c * (d1 * d1) = v + a)
    (hb : c * (d2 * d2) = v + b) (hd : d1 < d2) (hbL : b < L) : False := by
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      omega
    · exact h
  have h2 : L ≤ 2 * c * d1 := by
    by_contra h
    push_neg at h
    have e1 : (2 * c * d1) * (2 * c * d1) < L * L := Nat.mul_self_lt_mul_self h
    have e2 : c * (d1 * d1) ≤ c * (c * (d1 * d1)) := Nat.le_mul_of_pos_left _ hc
    nlinarith
  have h3 : (d1 + 1) * (d1 + 1) ≤ d2 * d2 := Nat.mul_self_le_mul_self hd
  have h5 : c * ((d1 + 1) * (d1 + 1)) ≤ c * (d2 * d2) := Nat.mul_le_mul_left c h3
  nlinarith

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

open Finset in
theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro L v hL hv
  have hL0 : 0 < L := by omega
  have h4v : L * L < 4 * v := by
    have e : 16384 * (L * L) ≤ L ^ 3 := by
      calc 16384 * (L * L) ≤ L * (L * L) := Nat.mul_le_mul_right (L * L) hL
        _ = L ^ 3 := by ring
    omega
  have hN : 16 * (v + L) < L * (16 * (v + L) / L + 1) := Nat.lt_mul_div_succ _ hL0
  have hY : 16 * (v + L) / L < (Nat.sqrt (16 * (v + L) / L) + 1) *
      (Nat.sqrt (16 * (v + L) / L) + 1) := Nat.lt_succ_sqrt _
  let T : ℕ → Finset ℕ := fun c => (Ioo 0 L).filter fun j => ∃ d ≤ v + j, c * (d * d) = v + j
  have hT : ∀ c, (T c).card ≤ 1 := by
    intro c
    rw [card_le_one]
    intro a ha b hb
    simp only [T, mem_filter, mem_Ioo] at ha hb
    obtain ⟨⟨ha0, haL⟩, d1, -, hd1⟩ := ha
    obtain ⟨⟨hb0, hbL⟩, d2, -, hd2⟩ := hb
    rcases lt_trichotomy d1 d2 with h | h | h
    · exact (OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.gap
        L v a b c d1 d2 h4v hd1 hd2 h hbL).elim
    · subst h
      omega
    · exact (OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.gap
        L v b a c d2 d1 h4v hd2 hd1 h haL).elim
  have hsub : ((Ioo 0 L).filter fun j =>
      ∃ d ∈ Ioc (Nat.sqrt (16 * (v + L) / L)) (v + j), d * d ∣ v + j) ⊆
      (Icc 1 ((L - 1) / 16)).biUnion T := by
    intro j hj
    simp only [mem_filter, mem_Ioo, mem_Ioc] at hj
    obtain ⟨⟨hj0, hjL⟩, d, ⟨hdY, hdv⟩, c, hc⟩ := hj
    have hdd : (Nat.sqrt (16 * (v + L) / L) + 1) * (Nat.sqrt (16 * (v + L) / L) + 1) ≤ d * d :=
      Nat.mul_self_le_mul_self hdY
    have hNd : 16 * (v + L) / L + 1 ≤ d * d := by omega
    have hLd : L * (16 * (v + L) / L + 1) ≤ L * (d * d) := Nat.mul_le_mul_left L hNd
    have hlt : 16 * c * (d * d) < L * (d * d) := by
      have : 16 * c * (d * d) = 16 * (v + j) := by rw [hc]; ring
      omega
    have h16 : 16 * c < L := Nat.lt_of_mul_lt_mul_right hlt
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        simp at hc
        omega
      · exact h
    rw [mem_biUnion]
    refine ⟨c, mem_Icc.mpr ⟨hc1, by omega⟩, ?_⟩
    simp only [T, mem_filter, mem_Ioo]
    exact ⟨⟨hj0, hjL⟩, d, hdv, by rw [hc]; ring⟩
  have hcard := calc
    ((Ioo 0 L).filter fun j =>
      ∃ d ∈ Ioc (Nat.sqrt (16 * (v + L) / L)) (v + j), d * d ∣ v + j).card
        ≤ ((Icc 1 ((L - 1) / 16)).biUnion T).card := card_le_card hsub
    _ ≤ ∑ c ∈ Icc 1 ((L - 1) / 16), (T c).card := card_biUnion_le
    _ ≤ ∑ c ∈ Icc 1 ((L - 1) / 16), 1 := sum_le_sum (fun c _ => hT c)
    _ = (Icc 1 ((L - 1) / 16)).card := by simp
  rw [Nat.card_Icc] at hcard
  omega
