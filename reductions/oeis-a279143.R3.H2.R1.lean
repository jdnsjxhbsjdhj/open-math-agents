import OMAReductions.R_oeis_a279143_R3

-- Reduction oeis-a279143.R3.H2.R1 of step oeis-a279143.R3.H2
-- Credit: @LiamQuatrevaux
--
-- The target H2 concerns the odd axis columns x = 8m+7.  It is reduced to two
-- statements about this orbit:
--   H1: the interior (8,8) self-similarity on class-7 axis cells holds;
--   H2: the fixed column x = 7 returns three steps after a lit stage.
-- Both hypotheses were verified numerically for all times up to 1100.

namespace OMA.R_oeis_a279143_R3_H2_R1
open OMA.R_oeis_a279143_R3
open OMA.S_oeis_a279143

/-- (8,8) dyadic self-similarity on class-7 axis cells. -/
def H1 : Prop := ∀ (t : ℕ) (x : ℤ), 0 ≤ x → x % 8 = 7 →
  cell 137 (t + 8) (x + 8) 0 = cell 137 t x 0

/-- Three-step return of the column x = 7 from time 21 on. -/
def H2 : Prop := ∀ (t : ℕ), 21 ≤ t → cell 137 t 7 0 = true → cell 137 (t + 3) 7 0 = true

lemma mod8_seven (x : ℤ) (hx : 0 ≤ x) (h : x % 8 = 7) :
    ∃ m : ℕ, x = 8 * (m : ℤ) + 7 := by
  have hd : 0 ≤ (x - 7) / 8 := by omega
  refine ⟨((x - 7) / 8).toNat, ?_⟩
  have hcast : (((x - 7) / 8).toNat : ℤ) = (x - 7) / 8 := Int.toNat_of_nonneg hd
  omega

lemma shift_up (h : H1) (m : ℕ) (t : ℕ) :
    cell 137 (t + 8 * m) (8 * (m : ℤ) + 7) 0 = cell 137 t 7 0 := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have hx0 : 0 ≤ 8 * (m : ℤ) + 7 := by positivity
    have hx7 : (8 * (m : ℤ) + 7) % 8 = 7 := by omega
    have step := h (t + 8 * m) (8 * (m : ℤ) + 7) hx0 hx7
    have e1 : t + 8 * (m + 1) = (t + 8 * m) + 8 := by ring
    have e2 : 8 * ((m + 1 : ℕ) : ℤ) + 7 = 8 * (m : ℤ) + 7 + 8 := by push_cast; ring
    rw [e1, e2, step, ih t]

lemma shift_down (h : H1) (m : ℕ) (t : ℕ) (ht : 8 * m ≤ t) :
    cell 137 t (8 * (m : ℤ) + 7) 0 = cell 137 (t - 8 * m) 7 0 := by
  have e : t - 8 * m + 8 * m = t := by omega
  have s := shift_up h m (t - 8 * m)
  rwa [e] at s

theorem main : H1 → H2 → OMA.R_oeis_a279143_R3.H2 := by
  intro h1 h2 t x ht hx0 hxt hmod hcell
  obtain ⟨m, rfl⟩ := mod8_seven x hx0 hmod
  have ht8m : 8 * m ≤ t := by omega
  have hd := shift_down h1 m t ht8m
  rw [hd] at hcell
  have hbase : 21 ≤ t - 8 * m := by omega
  have hstep := h2 (t - 8 * m) hbase hcell
  have su := shift_up h1 m (t - 8 * m + 3)
  have e : t - 8 * m + 3 + 8 * m = t + 3 := by omega
  rw [e] at su
  rw [su]
  exact hstep

end OMA.R_oeis_a279143_R3_H2_R1
