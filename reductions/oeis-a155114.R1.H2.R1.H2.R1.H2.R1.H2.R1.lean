import OMAReductions.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155114.R1.H2.R1.H2.R1.H2.R1 at m = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma fib_1 : Nat.fib 1 = 1 := by decide
private lemma fib_2 : Nat.fib 2 = 1 := by decide
private lemma fib_3 : Nat.fib 3 = 2 := by decide
private lemma fib_4 : Nat.fib 4 = 3 := by decide
private lemma fib_5 : Nat.fib 5 = 5 := by decide
private lemma fib_6 : Nat.fib 6 = 8 := by decide
private lemma fib_7 : Nat.fib 7 = 13 := by decide
private lemma fib_8 : Nat.fib 8 = 21 := by decide
private lemma fib_9 : Nat.fib 9 = 34 := by decide
private lemma fib_10 : Nat.fib 10 = 55 := by decide
private lemma fib_11 : Nat.fib 11 = 89 := by decide
private lemma fib_12 : Nat.fib 12 = 144 := by decide
private lemma fib_13 : Nat.fib 13 = 233 := by decide

private theorem exists_451 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (451 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_452 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (452 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_453 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (453 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_454 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (454 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_455 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (455 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_456 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (456 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_457 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (457 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_458 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (458 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_459 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (459 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_460 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (460 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_461 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (461 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_462 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (462 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_463 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (463 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_464 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (464 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_465 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (465 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_466 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (466 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_467 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (467 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_468 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (468 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_469 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (469 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_470 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (470 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_471 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (471 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_472 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (472 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_473 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (473 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_474 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (474 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_475 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (475 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_476 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (476 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_477 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (477 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_478 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (478 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_479 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (479 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_480 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (480 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_481 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (481 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_482 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (482 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 11, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_11]; norm_num⟩
private theorem exists_483 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (483 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_484 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (484 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_485 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (485 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_486 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (486 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_487 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (487 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_488 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (488 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_489 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (489 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_490 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (490 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_491 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (491 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_492 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (492 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_493 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (493 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_494 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (494 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_495 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (495 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_496 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (496 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_497 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (497 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_498 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (498 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_499 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (499 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_500 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (500 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_501 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (501 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_502 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (502 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_503 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (503 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_504 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (504 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_505 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (505 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_506 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (506 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_507 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (507 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_508 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (508 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_509 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (509 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_510 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (510 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_511 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (511 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_512 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (512 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_513 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (513 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_514 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (514 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_515 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (515 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_516 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (516 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_517 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (517 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_518 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (518 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_519 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (519 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_520 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (520 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_521 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (521 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_522 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (522 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_523 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (523 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_524 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (524 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_525 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (525 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_526 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (526 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_527 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (527 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_528 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (528 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_529 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (529 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_530 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (530 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_531 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (531 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_532 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (532 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_533 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (533 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_534 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (534 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_535 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (535 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_536 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (536 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_537 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (537 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_538 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (538 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_539 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (539 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_540 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (540 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_541 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (541 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 13, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_13]; norm_num⟩
private theorem exists_542 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (542 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_543 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (543 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_544 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (544 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_545 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (545 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_546 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (546 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_547 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (547 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_548 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (548 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_549 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (549 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_550 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (550 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_551 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (551 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_552 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (552 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_553 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (553 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_554 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (554 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_555 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (555 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_556 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (556 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_557 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (557 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_558 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (558 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_559 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (559 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_560 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (560 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_561 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (561 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_562 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (562 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_563 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (563 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_564 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (564 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_565 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (565 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_566 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (566 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_567 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (567 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_568 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (568 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_569 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (569 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_570 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (570 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_571 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (571 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_572 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (572 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_573 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (573 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 12, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_12]; norm_num⟩
private theorem exists_574 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (574 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_575 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (575 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_576 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (576 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_577 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (577 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_578 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (578 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_579 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (579 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_580 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (580 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_581 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (581 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_582 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (582 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_583 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (583 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_584 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (584 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_585 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (585 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_586 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (586 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_587 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (587 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_588 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (588 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_589 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (589 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_590 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (590 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_591 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (591 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_592 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (592 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_593 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (593 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_594 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (594 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_595 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (595 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_596 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (596 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_597 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (597 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_598 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (598 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_599 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (599 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_600 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (600 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩

private theorem block_451_475 (m : ℕ) (hlo : 451 ≤ m) (hhi : m ≤ 475) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (m : ℕ) (hlo : 476 ≤ m) (hhi : m ≤ 500) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
private theorem block_501_525 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 525) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (m : ℕ) (hlo : 526 ≤ m) (hhi : m ≤ 550) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (m : ℕ) (hlo : 551 ≤ m) (hhi : m ≤ 575) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (m : ℕ) (hlo : 576 ≤ m) (hhi : m ≤ 600) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem of_range (m : ℕ) (hlo : 451 ≤ m) (hN : m ≤ 600) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  rcases Nat.lt_or_ge m 476 with h476 | h476
  · exact block_451_475 m hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge m 501 with h501 | h501
  · exact block_476_500 m h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge m 526 with h526 | h526
  · exact block_501_525 m h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge m 551 with h551 | h551
  · exact block_526_550 m h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge m 576 with h576 | h576
  · exact block_551_575 m h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 m h576 hN

def H1 : Prop := ∀ m : ℕ, 450 < m → m ≤ 600 → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

def H2 : Prop := ∀ m : ℕ, 600 < m → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 451 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 600
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1_H2_R1
