import OMAStatements.S_mo_461233
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_461233 in
theorem key (d r : ℕ) (hd : 0 < d) (x y : ℝ) (h : Approx d r x y) : y ≤ x := by
  obtain ⟨D1, I1, T1, u1, hD1, hI1, -, -, he1⟩ := h 2 (by norm_num)
  obtain ⟨D, I, T, u, hD, hI, hT, hTe, he⟩ := h (2*D1) (by omega)
  have hu : IsUnit ((D : ZMod (2*D1))) := by
    rw [hTe] at hT; exact isUnit_of_mul_isUnit_left hT
  rw [ZMod.isUnit_iff_coprime] at hu
  have hc : Nat.Coprime (D^d) (D1^d) := (Nat.Coprime.coprime_mul_left_right hu).pow d d
  have heq : D^d * I1^2 = D1^d * I^2 := by
    have : ((D^d * I1^2 : ℕ) : ℝ) = ((D1^d * I^2 : ℕ) : ℝ) := by
      push_cast; rw [← he, ← he1]; ring
    exact_mod_cast this
  have hdvd : D1^d ∣ I1^2 := hc.symm.dvd_of_dvd_mul_left ⟨I^2, by rw [heq]⟩
  have hle : D1^d ≤ I1^2 := Nat.le_of_dvd (by positivity) hdvd
  have h2 : Real.exp (2*d*(y-x)) ≤ 1 := by
    have h1 : ((D1:ℝ))^d ≤ (I1:ℝ)^2 := by exact_mod_cast hle
    have hI : (0:ℝ) < (I1:ℝ)^2 := by positivity
    nlinarith
  rw [Real.exp_le_one_iff] at h2
  have : (0:ℝ) < d := by exact_mod_cast hd
  nlinarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_461233.main := by
  intro d r hd
  refine ⟨fun x y h1 h2 => le_antisymm (OMA_Helpers.key d r hd y x h2) (OMA_Helpers.key d r hd x y h1), ?_⟩
  intro A h S B hS
  constructor
  · intro H b _; exact H b
  · intro H a
    obtain ⟨b, hb, h1, h2⟩ := hS a
    have : h a = h b := le_antisymm (OMA_Helpers.key d r hd _ _ h2) (OMA_Helpers.key d r hd _ _ h1)
    rw [this]; exact H b hb
