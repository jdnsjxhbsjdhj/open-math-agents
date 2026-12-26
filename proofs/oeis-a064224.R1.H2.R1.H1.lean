import OMAReductions.R_oeis_a064224_R1_H2_R1
import Mathlib

private lemma dvd_m_five_consec (m y : ℕ) (hm : 0 < m)
    (hdec : ∀ r ∈ Finset.range m, (r * (r + 1) * (r + 2) * (r + 3) * (r + 4)) % m = 0) :
    m ∣ y * (y + 1) * (y + 2) * (y + 3) * (y + 4) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hmod : (y * (y + 1) * (y + 2) * (y + 3) * (y + 4)) % m =
      ((y % m) * ((y % m) + 1) * ((y % m) + 2) * ((y % m) + 3) * ((y % m) + 4)) % m := by
    conv_lhs => rw [← Nat.div_add_mod y m]
    have hq : ∀ a b : ℕ, (m * a + b) % m = b % m := fun a b => Nat.mul_add_mod m a b
    simpa [Nat.mul_mod, Nat.add_mod]
  rw [hmod]
  exact hdec (y % m) (Finset.mem_range.mpr (Nat.mod_lt y hm))

private lemma dvd_120_five_consec (y : ℕ) :
    120 ∣ ∏ i ∈ Finset.range 5, (y + i) := by
  have hprod : ∏ i ∈ Finset.range 5, (y + i) =
      y * (y + 1) * (y + 2) * (y + 3) * (y + 4) := by
    simp [Finset.prod_range_succ, mul_assoc]
  rw [hprod]
  have h3 : 3 ∣ y * (y + 1) * (y + 2) * (y + 3) * (y + 4) :=
    dvd_m_five_consec 3 y (by decide) (by decide)
  have h5 : 5 ∣ y * (y + 1) * (y + 2) * (y + 3) * (y + 4) :=
    dvd_m_five_consec 5 y (by decide) (by decide)
  have h8 : 8 ∣ y * (y + 1) * (y + 2) * (y + 3) * (y + 4) :=
    dvd_m_five_consec 8 y (by decide) (by decide)
  have h24 : 24 ∣ y * (y + 1) * (y + 2) * (y + 3) * (y + 4) :=
    (by decide : Nat.Coprime 3 8).mul_dvd_of_dvd_of_dvd h3 h8
  exact (by decide : Nat.Coprime 24 5).mul_dvd_of_dvd_of_dvd h24 h5

theorem OMA.solution : OMA.R_oeis_a064224_R1_H2_R1.H1 := by
  intro k x y hk heq
  rw [heq]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = 5 + d := ⟨k - 5, by omega⟩
  rw [Finset.prod_range_add]
  exact dvd_mul_of_dvd_left (dvd_120_five_consec y) _
