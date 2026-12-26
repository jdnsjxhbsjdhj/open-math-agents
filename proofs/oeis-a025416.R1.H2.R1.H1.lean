import OMAReductions.R_oeis_a025416_R1_H2_R1
import Mathlib

open OMA.S_oeis_a025416

theorem OMA.solution : OMA.R_oeis_a025416_R1_H2_R1.H1 := by
  intro m
  unfold r
  congr 1
  ext ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩, ⟨hc1, _⟩, ⟨hd1, _⟩⟩, hab, hbc, hcd, hsum⟩
    have ha_sq : a * a ≤ m := by nlinarith
    have hb_sq : b * b ≤ m := by nlinarith
    have hc_sq : c * c ≤ m := by nlinarith
    have hd_sq : d * d ≤ m := by nlinarith
    exact ⟨⟨⟨ha1, Nat.le_sqrt.mpr ha_sq⟩, ⟨hb1, Nat.le_sqrt.mpr hb_sq⟩,
      ⟨hc1, Nat.le_sqrt.mpr hc_sq⟩, ⟨hd1, Nat.le_sqrt.mpr hd_sq⟩⟩, hab, hbc, hcd, hsum⟩
  · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩, hab, hbc, hcd, hsum⟩
    have hsm : m.sqrt ≤ m := Nat.sqrt_le_self m
    exact ⟨⟨⟨ha1, ha2.trans hsm⟩, ⟨hb1, hb2.trans hsm⟩,
      ⟨hc1, hc2.trans hsm⟩, ⟨hd1, hd2.trans hsm⟩⟩, hab, hbc, hcd, hsum⟩
