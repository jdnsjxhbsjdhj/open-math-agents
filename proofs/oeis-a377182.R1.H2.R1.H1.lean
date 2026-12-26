import OMAReductions.R_oeis_a377182_R1_H2_R1
import Mathlib

open OMA.S_oeis_a377182

private def bSeq : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | k + 3 => 6 * 2 ^ k

private lemma bSeq_strictMono : StrictMono bSeq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
      change 6 * 2 ^ k < 6 * 2 ^ (k + 1)
      have hpos : 0 < 2 ^ k := pow_pos (by decide) k
      rw [pow_succ]
      omega

private lemma bSeq_rem (i : ℕ) : remainder bSeq i = bSeq i :=
  Nat.mod_eq_of_lt (bSeq_strictMono (Nat.lt_succ_self i))

private lemma bSeq_valid : Valid bSeq := by
  have hrem_eq : remainder bSeq = bSeq := funext bSeq_rem
  refine ⟨bSeq_strictMono.injective, ?_, ?_, ?_⟩
  · intro i
    have h0 : 2 ≤ bSeq i := by
      simpa [bSeq] using bSeq_strictMono.monotone (Nat.zero_le i)
    omega
  · rw [hrem_eq]
    exact bSeq_strictMono.injective
  · intro i
    rw [bSeq_rem]
    constructor
    · have h0 : 2 ≤ bSeq i := by
        simpa [bSeq] using bSeq_strictMono.monotone (Nat.zero_le i)
      omega
    · match i with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | k + 3 =>
          change 1 < Nat.gcd (6 * 2 ^ (k + 2)) (6 * 2 ^ k)
          have hdvd : 6 * 2 ^ k ∣ 6 * 2 ^ (k + 2) := ⟨4, by ring⟩
          rw [Nat.gcd_eq_right hdvd]
          have hpos : 0 < 2 ^ k := pow_pos (by decide) k
          omega

theorem OMA.solution : OMA.R_oeis_a377182_R1_H2_R1.H1 := by
  intro a ha hlex m hm1 hm4 hnp
  have hm_eq : m = 4 := by
    interval_cases m <;> first | rfl | exact absurd (by norm_num) hnp
  subst hm_eq
  have ha0_ge : 2 ≤ a 0 := by
    have hpos := ha.2.1 0
    have hgt1 : 1 < a 0 % a 1 := (ha.2.2.2 0).1
    by_contra hlt2
    have h1 : a 0 = 1 := by omega
    rw [h1] at hgt1
    have hle1 : 1 % a 1 ≤ 1 := Nat.mod_le 1 (a 1)
    omega
  have ha0 : a 0 = 2 := by
    rcases hlex bSeq bSeq_valid with rfl | ⟨i, hpre, hlt⟩
    · rfl
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · change a 0 < 2 at hlt
        omega
      · exact hpre 0 hi
  have ha1_ge : 3 ≤ a 1 := by
    have hpos := ha.2.1 1
    have hne2 : a 1 ≠ 2 := fun h => absurd (h.trans ha0.symm) (fun heq => by have := ha.1 heq; omega)
    have hne1 : a 1 ≠ 1 := by
      intro h1
      have hgt1 := (ha.2.2.2 0).1
      unfold remainder at hgt1
      rw [ha0, h1] at hgt1
      norm_num at hgt1
    omega
  have ha1 : a 1 = 3 := by
    rcases hlex bSeq bSeq_valid with rfl | ⟨i, hpre, hlt⟩
    · rfl
    · match i with
      | 0 =>
          change a 0 < 2 at hlt
          omega
      | 1 =>
          change a 1 < 3 at hlt
          omega
      | k + 2 =>
          exact hpre 1 (by omega)
  have ha2_ge : 4 ≤ a 2 := by
    have hpos := ha.2.1 2
    have hne2 : a 2 ≠ 2 := fun h => by
      have := ha.1 (h.trans ha0.symm)
      omega
    have hgcd : 1 < Nat.gcd (a 2) (a 0 % a 1) := (ha.2.2.2 0).2
    rw [ha0, ha1] at hgcd
    norm_num at hgcd
    have hdvd2 : Nat.gcd (a 2) 2 ∣ 2 := Nat.gcd_dvd_right (a 2) 2
    have hle2 : Nat.gcd (a 2) 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hgcd_eq : Nat.gcd (a 2) 2 = 2 := by omega
    have heven : 2 ∣ a 2 := by
      have hd := Nat.gcd_dvd_left (a 2) 2
      rwa [hgcd_eq] at hd
    obtain ⟨t, ht⟩ := heven
    omega
  have ha2 : a 2 = 4 := by
    rcases hlex bSeq bSeq_valid with rfl | ⟨i, hpre, hlt⟩
    · rfl
    · match i with
      | 0 =>
          change a 0 < 2 at hlt
          omega
      | 1 =>
          change a 1 < 3 at hlt
          omega
      | 2 =>
          change a 2 < 4 at hlt
          omega
      | k + 3 =>
          exact hpre 2 (by omega)
  exact ⟨2, ha2⟩
