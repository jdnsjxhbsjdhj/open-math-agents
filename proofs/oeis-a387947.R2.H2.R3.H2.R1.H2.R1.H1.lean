import OMAReductions.R_oeis_a387947_R2_H2_R3_H2_R1_H2_R1
import Mathlib

private def wits : Array ℕ :=
  #[5, 13, 5, 17, 3, 5, 11, 3, 5, 3, 3, 7, 5, 19, 5, 3, 3, 7, 11, 3,
    7, 3, 3, 7, 3, 3, 7, 5, 19, 13, 3, 7, 11, 17, 19, 5, 3, 7, 11, 5,
    3, 7, 3, 7, 5, 17, 3, 7, 5, 3, 5, 3, 7, 5, 3, 7, 11, 3, 7, 11,
    3, 3, 7, 5, 3, 5, 11, 13, 5, 5, 3, 7, 3, 7, 11, 5, 19, 5, 17, 3,
    7, 3, 7, 5, 3, 3, 7, 3, 7, 5, 5, 13, 5, 5, 13, 13, 3, 7, 11, 5,
    19, 13, 3, 7, 11, 3, 3, 5, 11, 3, 7, 11, 31, 5, 3, 3, 7, 11, 19, 5,
    3, 3, 7, 11, 19, 19, 3, 3, 7, 3, 7, 11, 5, 19, 5, 5, 3, 7, 5, 43,
    13, 3, 3, 7, 5, 3, 7, 3, 7, 5]

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | k + 1 => (decide (n ≤ k) || decide (n % k ≠ 0)) && noDivBelow n k

private lemma noDivBelow_sound (n d : ℕ) (h : noDivBelow n d = true) :
    ∀ k, 2 ≤ k → k < d → k < n → n % k ≠ 0 := by
  induction d with
  | zero => intro k _ hk; omega
  | succ d ih =>
    cases d with
    | zero => intro k hk1 hk2; omega
    | succ d' =>
      cases d' with
      | zero => intro k hk1 hk2; omega
      | succ d'' =>
        simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        intro k hk1 hk2 hkn
        by_cases hkd : k = d'' + 2
        · subst hkd
          rcases h.1 with hle | hmod
          · omega
          · exact hmod
        · exact ih h.2 k hk1 (by omega) hkn

private def isPrimeLt1024 (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 1024) && noDivBelow n 32

private lemma prime_of_isPrimeLt1024 (n : ℕ) (h : isPrimeLt1024 n = true) : n.Prime := by
  simp only [isPrimeLt1024, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h2, hlt⟩, hnd⟩
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime hne1
  have hm2 : 2 ≤ n.minFac := hmp.two_le
  have hmlt32 : n.minFac < 32 := by nlinarith
  have hmltn : n.minFac < n := by nlinarith
  have hmod : n % n.minFac ≠ 0 := noDivBelow_sound n 32 hnd n.minFac hm2 hmlt32 hmltn
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private def checkOne (i : ℕ) : Bool :=
  let m := 202 + 2 * i
  let s := wits.getD i 0
  let r := 2 * m + 2 - s
  decide (2 < s) && decide (s < r) && decide (r ≤ 2 * m) &&
    isPrimeLt1024 r && isPrimeLt1024 s

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne n && checkAll n

private lemma checkAll_sound (n : ℕ) (h : checkAll n = true) :
    ∀ i < n, checkOne i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi
    by_cases hin : i = n
    · subst hin; exact h.1
    · exact ih h.2 i (by omega)

private theorem checkAll_150 : checkAll 150 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a387947_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro m hm1 hm2 he
  rcases he with ⟨t, rfl⟩
  have hi : t - 101 < 150 := by omega
  have hc := checkAll_sound 150 checkAll_150 (t - 101) hi
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨h2s, hsr⟩, hrm⟩, hrp⟩, hsp⟩
  refine ⟨2 * (202 + 2 * (t - 101)) + 2 - wits.getD (t - 101) 0, wits.getD (t - 101) 0,
    prime_of_isPrimeLt1024 _ hrp, prime_of_isPrimeLt1024 _ hsp, h2s, hsr, by omega, ⟨2, by omega⟩⟩
