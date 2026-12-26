import OMAReductions.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155114.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma fib_1 : Nat.fib 1 = 1 := by decide
private lemma fib_3 : Nat.fib 3 = 2 := by decide
private lemma fib_4 : Nat.fib 4 = 3 := by decide
private lemma fib_5 : Nat.fib 5 = 5 := by decide
private lemma fib_6 : Nat.fib 6 = 8 := by decide
private lemma fib_7 : Nat.fib 7 = 13 := by decide
private lemma fib_8 : Nat.fib 8 = 21 := by decide
private lemma fib_9 : Nat.fib 9 = 34 := by decide
private lemma fib_10 : Nat.fib 10 = 55 := by decide
private lemma fib_12 : Nat.fib 12 = 144 := by decide
private lemma fib_13 : Nat.fib 13 = 233 := by decide
private lemma fib_14 : Nat.fib 14 = 377 := by decide
private lemma fib_15 : Nat.fib 15 = 610 := by decide

private theorem exists_601 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (601 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_602 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (602 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_603 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (603 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_604 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (604 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_605 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (605 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_606 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (606 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_607 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (607 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_608 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (608 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_609 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (609 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_610 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (610 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_611 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (611 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_612 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (612 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_613 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (613 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_614 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (614 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_615 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (615 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_616 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (616 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_617 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (617 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_618 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (618 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_619 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (619 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_620 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (620 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_621 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (621 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_622 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (622 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_623 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (623 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_624 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (624 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_625 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (625 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_626 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (626 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_627 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (627 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_628 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (628 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_629 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (629 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_630 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (630 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_631 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (631 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_632 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (632 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_633 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (633 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 15, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_15]; norm_num⟩
private theorem exists_634 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (634 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_635 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (635 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_636 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (636 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_637 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (637 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_638 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (638 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 13, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_13]; norm_num⟩
private theorem exists_639 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (639 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_640 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (640 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_641 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (641 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_642 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (642 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_643 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (643 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_644 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (644 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_645 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (645 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_646 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (646 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_647 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (647 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_648 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (648 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_649 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (649 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_650 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (650 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_651 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (651 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_652 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (652 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_653 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (653 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_654 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (654 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_655 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (655 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_656 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (656 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_657 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (657 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_658 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (658 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_659 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (659 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_660 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (660 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_661 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (661 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_662 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (662 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_663 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (663 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_664 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (664 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_665 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (665 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_666 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (666 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_667 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (667 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_668 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (668 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_669 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (669 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_670 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (670 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_671 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (671 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_672 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (672 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_673 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (673 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_674 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (674 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_675 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (675 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_676 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (676 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_677 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (677 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 14, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_14]; norm_num⟩
private theorem exists_678 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (678 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_679 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (679 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_680 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (680 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_681 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (681 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_682 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (682 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_683 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (683 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_684 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (684 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_685 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (685 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_686 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (686 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_687 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (687 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_688 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (688 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_689 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (689 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_690 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (690 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 12, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_12]; norm_num⟩
private theorem exists_691 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (691 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_692 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (692 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_693 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (693 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_694 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (694 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_695 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (695 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_696 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (696 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_697 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (697 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_698 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (698 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_699 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (699 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_700 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (700 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_701 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (701 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_702 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (702 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_703 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (703 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_704 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (704 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_705 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (705 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_706 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (706 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_707 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (707 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_708 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (708 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_709 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (709 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_710 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (710 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨1, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 1 + (⟨0, by decide⟩ : Fin 2).val + 1 = 4 by rfl, fib_4, fib_5]; norm_num⟩
private theorem exists_711 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (711 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_712 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (712 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_713 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (713 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_714 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (714 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_715 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (715 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_716 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (716 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_717 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (717 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_718 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (718 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_719 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (719 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_720 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (720 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_721 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (721 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_722 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (722 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_723 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (723 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 15, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_15]; norm_num⟩
private theorem exists_724 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (724 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_725 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (725 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_726 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (726 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_727 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (727 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_728 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (728 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_729 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (729 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_730 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (730 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_731 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (731 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_732 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (732 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_733 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (733 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_734 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (734 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_735 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (735 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_736 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (736 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_737 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (737 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_738 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (738 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_739 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (739 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_740 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (740 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_741 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (741 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_742 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (742 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_743 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (743 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_744 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (744 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_745 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (745 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_746 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (746 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_747 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (747 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_748 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (748 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_749 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (749 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_750 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (750 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩

private theorem block_601_625 (m : ℕ) (hlo : 601 ≤ m) (hhi : m ≤ 625) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (m : ℕ) (hlo : 626 ≤ m) (hhi : m ≤ 650) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (m : ℕ) (hlo : 651 ≤ m) (hhi : m ≤ 675) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (m : ℕ) (hlo : 676 ≤ m) (hhi : m ≤ 700) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (m : ℕ) (hlo : 701 ≤ m) (hhi : m ≤ 725) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (m : ℕ) (hlo : 726 ≤ m) (hhi : m ≤ 750) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (m : ℕ) (hlo : 601 ≤ m) (hN : m ≤ 750) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  rcases Nat.lt_or_ge m 626 with h626 | h626
  · exact block_601_625 m hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge m 651 with h651 | h651
  · exact block_626_650 m h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge m 676 with h676 | h676
  · exact block_651_675 m h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge m 701 with h701 | h701
  · exact block_676_700 m h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge m 726 with h726 | h726
  · exact block_701_725 m h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 m h726 hN

def H1 : Prop := ∀ m : ℕ, 600 < m → m ≤ 750 → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

def H2 : Prop := ∀ m : ℕ, 750 < m → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 601 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 750
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
