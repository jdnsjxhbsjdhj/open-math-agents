import OMAReductions.R_oeis_a298472_R2_H2_R1
import Mathlib

private lemma choose_step_le {m a : ℕ} (ha : 2 * (a + 1) ≤ m) :
    m.choose a ≤ m.choose (a + 1) := by
  have hid := Nat.choose_succ_right_eq m a
  have hle : m.choose a * (a + 1) ≤ m.choose (a + 1) * (a + 1) := by
    calc
      m.choose a * (a + 1) ≤ m.choose a * (m - a) := Nat.mul_le_mul_left _ (by omega)
      _ = m.choose (a + 1) * (a + 1) := hid.symm
  exact Nat.le_of_mul_le_mul_right hle (by omega)

private lemma choose_mono_half {m a b : ℕ} (hab : a ≤ b) (hbm : 2 * b ≤ m) :
    m.choose a ≤ m.choose b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      exact (ih (Nat.le_add_right a d) (by omega)).trans (choose_step_le (by omega))

theorem OMA.solution : OMA.R_oeis_a298472_R2_H2_R1.H1 := by
  intro n k m l hk hn hl hm hcase heq
  exfalso
  rcases hcase with rfl | ⟨rfl, hnm⟩
  · by_cases hkl : k ≤ l
    · have := choose_mono_half hkl hm
      omega
    · have hlk1 : l + 1 ≤ k := by omega
      have h1 : n.choose (l + 1) ≤ n.choose k := choose_mono_half hlk1 hn
      have hid := Nat.choose_succ_right_eq n l
      have h2 : n.choose l * (l + 2) ≤ n.choose (l + 1) * (l + 1) := by
        rw [hid]
        exact Nat.mul_le_mul_left _ (by omega)
      have h3 : n.choose l ≤ l + 1 := by nlinarith
      have h4 : (2 * l + 2).choose 2 ≤ n.choose l :=
        (Nat.choose_le_choose 2 (by omega : 2 * l + 2 ≤ n)).trans (choose_mono_half hl hm)
      have h5 : 5 * (l + 1) ≤ (2 * l + 2).choose 2 := by
        rw [Nat.choose_two_right, show 2 * l + 2 - 1 = 2 * l + 1 by omega]
        have : (2 * l + 2) * (2 * l + 1) / 2 = (l + 1) * (2 * l + 1) := by
          have hev : (2 * l + 2) * (2 * l + 1) = 2 * ((l + 1) * (2 * l + 1)) := by ring
          rw [hev, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        rw [this]
        nlinarith
      omega
  · have h1 : n.choose 2 ≤ m.choose 2 := Nat.choose_le_choose 2 hnm
    have h2 : m.choose 2 ≤ m.choose l := choose_mono_half hl hm
    omega
