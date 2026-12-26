import OMAReductions.R_oeis_a160266_R1_H1_R1
import Mathlib

/-!
# Proof of `oeis-a160266.R1.H1.R1.H1`

For every `1 ≤ n ≤ 301` with `n % 4 = 1`, we verify that the odd-part Collatz map
`f m = (3 * m + 1) / 2 ^ padicValNat 2 (3 * m + 1)` reaches `1` from `2 * n + 1` in at most
`55` steps, with every intermediate `3 * m + 1 < 2 ^ 15`.
-/

namespace OMA.Proof_oeis_a160266_R1_H1_R1_H1

open OMA.S_oeis_a160266

private def stripTwo : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then stripTwo fuel (x / 2) else x

private theorem stripTwo_eq :
    ∀ fuel x, 0 < x → padicValNat 2 x ≤ fuel → stripTwo fuel x = x / 2 ^ padicValNat 2 x := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro fuel
  induction fuel with
  | zero =>
    intro x _ hv
    have h0 : padicValNat 2 x = 0 := by omega
    simp [stripTwo, h0]
  | succ fuel ih =>
    intro x hx hv
    by_cases h2 : x % 2 = 0
    · have hx2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero h2
      have hpos : 0 < x / 2 := Nat.div_pos (Nat.le_of_dvd hx hx2) (by omega)
      have hmul : 2 * (x / 2) = x := Nat.mul_div_cancel' hx2
      have hval : padicValNat 2 x = padicValNat 2 (x / 2) + 1 := by
        have h1 := padicValNat.mul (p := 2) (a := 2) (b := x / 2) (by omega) (by omega)
        rw [hmul, padicValNat.self (by omega)] at h1
        omega
      simp only [stripTwo, h2, ↓reduceIte]
      rw [ih (x / 2) hpos (by omega), Nat.div_div_eq_div_mul, hval, pow_succ']
    · have hndvd : ¬ (2 ∣ x) := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      have hval : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      simp [stripTwo, h2, hval]

private theorem padicValNat_le_of_lt {x : ℕ} (hx : 0 < x) (hlt : x < 2 ^ 15) :
    padicValNat 2 x ≤ 15 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : 2 ^ padicValNat 2 x ≤ x := Nat.le_of_dvd hx pow_padicValNat_dvd
  have hlt2 : 2 ^ padicValNat 2 x < 2 ^ 15 := lt_of_le_of_lt hle hlt
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2)

private def fFast (m : ℕ) : ℕ := stripTwo 15 (3 * m + 1)

private theorem fFast_eq (m : ℕ) (h : 3 * m + 1 < 2 ^ 15) : fFast m = f m :=
  stripTwo_eq 15 (3 * m + 1) (by omega) (padicValNat_le_of_lt (by omega) h)

private def reachesOne : ℕ → ℕ → Bool
  | 0, m => m == 1
  | fuel + 1, m =>
    if m == 1 then true
    else decide (3 * m + 1 < 2 ^ 15) && reachesOne fuel (fFast m)

private theorem reachesOne_sound :
    ∀ fuel m, reachesOne fuel m = true → ∃ k : ℕ, f^[k] m = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m h
    simp only [reachesOne, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ fuel ih =>
    intro m h
    unfold reachesOne at h
    by_cases hm : m = 1
    · exact ⟨0, hm⟩
    · have hbeq : (m == 1) = false := beq_false_of_ne hm
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases ih (fFast m) h.2 with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← fFast_eq m h.1]
      exact hk

private def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, k => reachesOne 55 (8 * k + 3) && checkAll count (k + 1)

private theorem checkAll_sound :
    ∀ count lo, checkAll count lo = true →
      ∀ k, lo ≤ k → k < lo + count → reachesOne 55 (8 * k + 3) = true := by
  intro count
  induction count with
  | zero => intro lo _ k h1 h2; omega
  | succ count ih =>
    intro lo h k h1 h2
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private theorem all_ok : checkAll 76 0 = true := by decide +kernel

end OMA.Proof_oeis_a160266_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a160266_R1_H1_R1.H1 := by
  intro n hlo hhi hmod
  have hq : n / 4 < 76 := by omega
  have hval : 2 * n + 1 = 8 * (n / 4) + 3 := by omega
  rw [hval]
  exact OMA.Proof_oeis_a160266_R1_H1_R1_H1.reachesOne_sound 55 (8 * (n / 4) + 3)
    (OMA.Proof_oeis_a160266_R1_H1_R1_H1.checkAll_sound 76 0
      OMA.Proof_oeis_a160266_R1_H1_R1_H1.all_ok (n / 4) (Nat.zero_le _) hq)
