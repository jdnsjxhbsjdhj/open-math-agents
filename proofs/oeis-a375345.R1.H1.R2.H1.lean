import OMAReductions.R_oeis_a375345_R1_H1_R2

/-!
# Proof of oeis-a375345.R1.H1.R2.H1

Proves the quadratic bound `4 * (b n (n / 3) + (n - 1 - n / 3)) ≤ n ^ 2` for all `n ≥ 128`
using a monotone potential function combining the odd-parity gcd bound (`g ≤ r / 2` for even
countdown `r` and `g ≤ r` for odd `r`) with the quadratic tail `3 * r * (r + 1)`.
-/

-- Step oeis-a375345.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a375345.R1.H1.R2
-- Credit: @ordinarybob

namespace OMA.P_oeis_a375345_R1_H1_R2_H1

open OMA.S_oeis_a375345 OMA.R_oeis_a375345_R1_H1_R2

private def pot (n m : ℕ) : ℕ :=
  let r := n - 1 - m
  8 * (b n m + r) + 2 * (if r % 2 = 1 then r else 0) + 3 * r * (r + 1)

private lemma pot_step (n m : ℕ) (hm : m + 1 < n) : pot n (m + 1) ≤ pot n m := by
  set r := n - 1 - m with hr_def
  have hr : 1 ≤ r := by omega
  have hrm : n - 1 - (m + 1) = r - 1 := by omega
  have hnm : n - (m + 1) = r := by omega
  have hodd : (b n m + r) % 2 = 1 := oddTotal n m r (by omega)
  set g := Nat.gcd (b n m) r with hg_def
  have hgb : g ∣ b n m := Nat.gcd_dvd_left _ _
  have hgr : g ∣ r := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_le : g ≤ r := Nat.le_of_dvd (by omega) hgr
  have hg_odd : g % 2 = 1 := by
    by_contra h
    have h2g : 2 ∣ g := by omega
    have h2s : 2 ∣ b n m + r := h2g.trans (Nat.dvd_add hgb hgr)
    omega
  have hb_step : b n (m + 1) = b n m + g := by
    rw [b, hnm]
  have hquad : 3 * (r - 1) * (r - 1 + 1) + 6 * r = 3 * r * (r + 1) := by
    have : r - 1 + 1 = r := by omega
    rw [this]
    zify [hr]
    ring
  unfold pot
  dsimp only
  rw [← hr_def, hrm, hb_step]
  by_cases hpar : r % 2 = 1
  · have hpar' : (r - 1) % 2 ≠ 1 := by omega
    rw [if_pos hpar, if_neg hpar']
    omega
  · have hpar' : (r - 1) % 2 = 1 := by omega
    rw [if_neg hpar, if_pos hpar']
    obtain ⟨k, hk⟩ := hgr
    have hk2 : 2 ≤ k := by
      by_contra hk_lt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp at hk; omega
      · simp at hk; omega
    have h2g : 2 * g ≤ r := by
      calc 2 * g = g * 2 := by ring
        _ ≤ g * k := Nat.mul_le_mul_left g hk2
        _ = r := hk.symm
    omega

private lemma pot_le_zero (n m : ℕ) (hm : m < n) : pot n m ≤ pot n 0 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (pot_step n m hm).trans (ih (by omega))

end OMA.P_oeis_a375345_R1_H1_R2_H1

theorem OMA.solution : OMA.R_oeis_a375345_R1_H1_R2.H1 := by
  intro n hn
  have hle := OMA.P_oeis_a375345_R1_H1_R2_H1.pot_le_zero n (n / 3) (by omega)
  unfold OMA.P_oeis_a375345_R1_H1_R2_H1.pot at hle
  simp only [Nat.sub_zero, OMA.S_oeis_a375345.b] at hle
  set r := n - 1 - n / 3 with hr_def
  have hpar_le : 2 * (if (n - 1) % 2 = 1 then n - 1 else 0) ≤ 2 * (n - 1) := by
    split_ifs <;> omega
  have h3r : 2 * n - 3 ≤ 3 * r := by omega
  have hquad_lo : (2 * n - 3) * (2 * n) ≤ (3 * r) * (3 * r + 3) :=
    Nat.mul_le_mul h3r (by omega)
  have hquad_eq : (3 * r) * (3 * r + 3) = 9 * (r * (r + 1)) := by ring
  have hmain : 8 * (OMA.S_oeis_a375345.b n (n / 3) + r) + 3 * r * (r + 1) ≤
      8 * (n + (n - 1)) + 2 * (n - 1) + 3 * (n - 1) * (n - 1 + 1) := by
    omega
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hmain
  zify [show 1 ≤ n by omega, show 3 ≤ 2 * n by omega] at hmain hquad_lo hquad_eq ⊢
  nlinarith
