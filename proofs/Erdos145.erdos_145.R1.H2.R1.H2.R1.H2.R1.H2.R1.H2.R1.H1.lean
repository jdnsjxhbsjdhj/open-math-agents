import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sieve count: squares d*d with 2 <= d <= sqrt L cover at most 2L/3 + sqrt L points of a window.

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Finset

theorem cnt (v L m : ℕ) (hm : 0 < m) :
    m * ((Ioo 0 L).filter fun j => m ∣ v + j).card ≤ L + m := by
  have hs : ((Ioc 0 v).filter fun x => m ∣ x) ⊆ ((Ioc 0 (v + L)).filter fun x => m ∣ x) := by
    intro x hx
    rw [mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have he := card_sdiff_add_card_eq_card hs
  have h1 : ((Ioo 0 L).filter fun j => m ∣ v + j).card ≤
      (((Ioc 0 (v + L)).filter fun x => m ∣ x) \ ((Ioc 0 v).filter fun x => m ∣ x)).card := by
    apply card_le_card_of_injOn (fun j => v + j)
    · intro j hj
      rw [mem_coe, mem_filter, mem_Ioo] at hj
      obtain ⟨⟨hj0, hjL⟩, hjd⟩ := hj
      show v + j ∈ _
      rw [mem_coe, mem_sdiff, mem_filter, mem_filter, mem_Ioc, mem_Ioc]
      refine ⟨⟨⟨by omega, by omega⟩, hjd⟩, fun h => ?_⟩
      have := h.1.2
      omega
    · intro a _ b _ h
      simp only at h
      omega
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at he
  have h2 : m * ((v + L) / m) ≤ v + L := Nat.mul_div_le (v + L) m
  have h3 : v < m * (v / m) + m := by
    have := Nat.div_add_mod v m
    have := Nat.mod_lt v hm
    linarith
  have h4 := Nat.mul_le_mul_left m h1
  have h6 : m * ((v + L) / m - v / m) = m * ((v + L) / m) - m * (v / m) := Nat.mul_sub _ _ _
  have h7 : (((Ioc 0 (v + L)).filter fun x => m ∣ x) \ ((Ioc 0 v).filter fun x => m ∣ x)).card
      = (v + L) / m - v / m := by omega
  rw [h7, h6] at h4
  generalize m * ((v + L) / m) = P at h2 h4
  generalize m * (v / m) = Q at h3 h4
  generalize m * ((Ioo 0 L).filter fun j => m ∣ v + j).card = R at h4 ⊢
  omega

theorem tele (y : ℕ) :
    (∑ d ∈ Icc 2 (y + 1), 1 / ((d : ℝ) ^ 2)) ≤ 2 / 3 - 2 / (2 * ((y + 1 : ℕ) : ℝ) + 1) := by
  induction y with
  | zero => norm_num
  | succ y ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have key : 1 / (((y + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
        2 / (2 * ((y + 1 : ℕ) : ℝ) + 1) - 2 / (2 * ((y + 1 + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem sumsq (y : ℕ) : (∑ d ∈ Icc 2 y, 1 / ((d : ℝ) ^ 2)) ≤ 2 / 3 := by
  rcases y with _ | y
  · norm_num
  · have := tele y
    have : (0:ℝ) ≤ 2 / (2 * ((y + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith

theorem small (v L : ℕ) :
    3 * ((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 (Nat.sqrt L), d * d ∣ v + j).card
      ≤ 2 * L + 3 * Nat.sqrt L := by
  set y := Nat.sqrt L
  have hsub : ((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 y, d * d ∣ v + j) ⊆
      (Icc 2 y).biUnion (fun d => (Ioo 0 L).filter fun j => d * d ∣ v + j) := by
    intro j hj
    rw [mem_filter] at hj
    obtain ⟨d, hd, hdd⟩ := hj.2
    rw [mem_biUnion]
    exact ⟨d, hd, mem_filter.mpr ⟨hj.1, hdd⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hb : ∀ d ∈ Icc 2 y, ((((Ioo 0 L).filter fun j => d * d ∣ v + j).card : ℕ) : ℝ)
      ≤ (L : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1 := by
    intro d hd
    have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
    have hpos : 0 < d * d := by positivity
    have h := cnt v L (d * d) hpos
    have hr : ((d : ℝ) * d) * (((Ioo 0 L).filter fun j => d * d ∣ v + j).card : ℝ) ≤ L + (d : ℝ) * d := by
      exact_mod_cast h
    have hdr : (0 : ℝ) < (d : ℝ) * d := by exact_mod_cast hpos
    have hle : (((Ioo 0 L).filter fun j => d * d ∣ v + j).card : ℝ) ≤ ((L : ℝ) + d * d) / (d * d) := by
      rw [le_div_iff₀ hdr]; linarith
    have e : ((L : ℝ) + d * d) / (d * d) = (L : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1 := by
      rw [add_div, div_self (ne_of_gt hdr)]; ring
    linarith
  have hsum : ((∑ d ∈ Icc 2 y, ((Ioo 0 L).filter fun j => d * d ∣ v + j).card : ℕ) : ℝ)
      ≤ (L : ℝ) * (2 / 3) + y := by
    push_cast
    calc _ ≤ ∑ d ∈ Icc 2 y, ((L : ℝ) * (1 / ((d : ℝ) ^ 2)) + 1) := sum_le_sum hb
      _ = (L : ℝ) * (∑ d ∈ Icc 2 y, 1 / ((d : ℝ) ^ 2)) + ((Icc 2 y).card : ℝ) := by
        rw [sum_add_distrib, mul_sum]; simp
      _ ≤ (L : ℝ) * (2 / 3) + y := by
        have h1 := mul_le_mul_of_nonneg_left (sumsq y) (Nat.cast_nonneg L)
        have h2 : ((Icc 2 y).card : ℝ) ≤ y := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : y + 1 - 2 ≤ y)
        linarith
  have hcr : (((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 y, d * d ∣ v + j).card : ℝ)
      ≤ (L : ℝ) * (2 / 3) + y := by
    have : (((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 y, d * d ∣ v + j).card : ℝ) ≤
        ((∑ d ∈ Icc 2 y, ((Ioo 0 L).filter fun j => d * d ∣ v + j).card : ℕ) : ℝ) := by
      exact_mod_cast hc
    linarith
  have : (3 * ((Ioo 0 L).filter fun j => ∃ d ∈ Icc 2 y, d * d ∣ v + j).card : ℝ) ≤ 2 * L + 3 * y := by
    linarith
  exact_mod_cast this

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v L
  exact OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.small v L
