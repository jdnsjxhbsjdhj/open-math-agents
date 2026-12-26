import OMAReductions.R_oeis_a377236_R1_H2_R1
import Mathlib

open OMA.S_oeis_a377236

private def evenSeq (i : ℕ) : ℕ := 2 * i + 2

private lemma evenSeq_strictMono : StrictMono evenSeq :=
  strictMono_nat_of_lt_succ fun i => by simp [evenSeq]

private lemma evenSeq_rem (i : ℕ) : remainder evenSeq i = evenSeq i :=
  Nat.mod_eq_of_lt (evenSeq_strictMono (Nat.lt_succ_self i))

private lemma evenSeq_valid : Valid evenSeq := by
  have hrem : remainder evenSeq = evenSeq := funext evenSeq_rem
  refine ⟨evenSeq_strictMono.injective, fun i => by simp [evenSeq], ?_, ?_⟩
  · rw [hrem]
    exact evenSeq_strictMono.injective
  · intro i
    rw [evenSeq_rem]
    refine ⟨by simp [evenSeq], ?_⟩
    have hd2_l : 2 ∣ evenSeq (i + 2) := ⟨i + 3, by simp [evenSeq]; ring⟩
    have hd2_r : 2 ∣ evenSeq i := ⟨i + 1, by simp [evenSeq]; ring⟩
    have hd2 : 2 ∣ Nat.gcd (evenSeq (i + 2)) (evenSeq i) := Nat.dvd_gcd hd2_l hd2_r
    have hpos : 0 < Nat.gcd (evenSeq (i + 2)) (evenSeq i) :=
      Nat.gcd_pos_of_pos_right _ (by simp [evenSeq])
    have hle := Nat.le_of_dvd hpos hd2
    omega

theorem OMA.solution : OMA.R_oeis_a377236_R1_H2_R1.H1 := by
  intro a ha hlex m hm1 hm2
  have hm_eq : m = 2 := by omega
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
    rcases hlex evenSeq evenSeq_valid with rfl | ⟨i, hpre, hlt⟩
    · rfl
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · change a 0 < 2 at hlt
        omega
      · exact hpre 0 hi
  refine ⟨0, ?_⟩
  have hgt1 : 1 < a 0 % a 1 := (ha.2.2.2 0).1
  change a 0 % a 1 = 2
  rw [ha0] at hgt1 ⊢
  have hle2 : 2 % a 1 ≤ 2 := Nat.mod_le 2 (a 1)
  omega
