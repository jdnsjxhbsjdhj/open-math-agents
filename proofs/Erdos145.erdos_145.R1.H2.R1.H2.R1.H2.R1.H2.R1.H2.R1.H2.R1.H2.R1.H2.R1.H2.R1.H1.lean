import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1
end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Finset

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  classical
  intro v L
  have key : ∀ j ∈ (Ioo 0 L).filter (fun j =>
      ∃ d ∈ Ioc (L / 8) (v + j), v + L ≤ L / 128 * (d * d) ∧ d * d ∣ v + j),
      ∃ d ∈ Ioc (L / 8) (v + j), v + L ≤ L / 128 * (d * d) ∧ d * d ∣ v + j :=
    fun j hj => (mem_filter.mp hj).2
  choose! D hD1 hD2 hD3 using key
  have hcard : ((Ioo 0 L).filter (fun j =>
      ∃ d ∈ Ioc (L / 8) (v + j), v + L ≤ L / 128 * (d * d) ∧ d * d ∣ v + j)).card ≤
      ((range (L / 128)) ×ˢ (range 4)).card :=
    card_le_card_of_injOn (fun j => ((v + j) / (D j * D j), D j % 4)) (by
      intro j hj
      have hjL := (mem_Ioo.mp (mem_filter.mp hj).1).2
      have e := Nat.div_mul_cancel (hD3 j hj)
      have h2 := hD2 j hj
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
      have hlt : (v + j) / (D j * D j) * (D j * D j) < L / 128 * (D j * D j) := by
        rw [e]; omega
      exact Nat.lt_of_mul_lt_mul_right hlt) (by
      intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨hq, hm⟩ := hab
      have ea := Nat.div_mul_cancel (hD3 a ha)
      have eb := Nat.div_mul_cancel (hD3 b hb)
      have ha1 := mem_Ioo.mp (mem_filter.mp ha).1
      have hb1 := mem_Ioo.mp (mem_filter.mp hb).1
      have da := (mem_Ioc.mp (hD1 a ha)).1
      have db := (mem_Ioc.mp (hD1 b hb)).1
      set q := (v + a) / (D a * D a) with hqdef
      rw [← hq] at eb
      have hq1 : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0, zero_mul] at ea; omega
        · exact h0
      have gen : ∀ x y i k : ℕ, L / 8 < x → x % 4 = y % 4 → x < y →
          q * (x * x) = v + i → q * (y * y) = v + k → 0 < i → k < L → False := by
        intro x y i k hx hm hxy ei ek hi hk
        have h4 : x + 4 ≤ y := by omega
        have h8 : L < 8 * x := by omega
        have s1 : (x + 4) * (x + 4) ≤ y * y := Nat.mul_le_mul h4 h4
        have s2 : q * ((x + 4) * (x + 4)) ≤ q * (y * y) := Nat.mul_le_mul_left _ s1
        have s3 : q * ((x + 4) * (x + 4)) = q * (x * x) + q * (8 * x) + 16 * q := by ring
        have s4 : 8 * x ≤ q * (8 * x) := Nat.le_mul_of_pos_left _ hq1
        omega
      rcases lt_trichotomy (D a) (D b) with h | h | h
      · exact (gen _ _ _ _ da hm h (by rw [← ea]; try ring)
          (by rw [← eb]; try ring) ha1.1 hb1.2).elim
      · rw [h] at ea; omega
      · exact (gen _ _ _ _ db hm.symm h (by rw [← eb]; try ring)
          (by rw [← ea]; try ring) hb1.1 ha1.2).elim)
  rw [card_product, card_range, card_range] at hcard
  omega
