import OMAStatements.S_mo_306577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306577.main := by
  intro N0 h0 h1 hrec
  have h2 : N0 2 = 1 := by
    rw [hrec 2 (by omega)]
    norm_num [Finset.sum_Ico_succ_top, h1]
  have h3 : N0 3 = 12 := by
    rw [hrec 3 (by omega)]
    norm_num [Finset.sum_Ico_succ_top, h1, h2]; decide
  have h4 : N0 4 = 620 := by
    rw [hrec 4 (by omega)]
    norm_num [Finset.sum_Ico_succ_top, h1, h2, h3]; decide
  have h5 : N0 5 = 87304 := by
    rw [hrec 5 (by omega)]
    norm_num [Finset.sum_Ico_succ_top, h1, h2, h3, h4]; decide
  refine ⟨h1, h2, h3, h4, h5, fun d d₁ h1d hd ↦ by omega, ?_, by decide⟩
  intro d hd
  have hch : Nat.choose (d + 2) 2 = (d + 2) * (d + 1) / 2 := Nat.choose_two_right (d + 2)
  rw [hch]
  have h1e : 2 ∣ (d + 2) * (d + 1) := (Nat.even_mul_pred_self (d + 2)).two_dvd
  have h2e : 2 ∣ (d - 1) * (d - 2) := by
    have := Nat.even_mul_pred_self (d - 1)
    rw [show (d - 1) - 1 = d - 2 by omega] at this
    exact this.two_dvd
  obtain ⟨a, ha⟩ := h1e
  obtain ⟨b, hb⟩ := h2e
  rw [ha, hb, Nat.mul_div_right a (by omega), Nat.mul_div_right b (by omega)]
  have hdiff : (d + 2) * (d + 1) = (d - 1) * (d - 2) + 6 * d := by
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
  have ha_pos : 1 ≤ a := by nlinarith
  have hb_pos : 1 ≤ b := by nlinarith
  omega
