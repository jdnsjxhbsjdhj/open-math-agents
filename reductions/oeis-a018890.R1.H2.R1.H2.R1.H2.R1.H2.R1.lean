import OMAReductions.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018890.R1.H2.R1.H2.R1.H2.R1 at n = 20600 (cases in [20451, 20600]). -/

namespace OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_20451 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20451 :=
  ⟨[1, 9, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20452 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20452 :=
  ⟨[1, 1, 9, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20453 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20453 :=
  ⟨[2, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20454 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20454 :=
  ⟨[6, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20455 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20455 :=
  ⟨[15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20456 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20456 :=
  ⟨[1, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20457 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20457 :=
  ⟨[1, 1, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20458 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20458 :=
  ⟨[2, 9, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20459 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20459 :=
  ⟨[7, 7, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20460 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20460 :=
  ⟨[7, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20461 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20461 :=
  ⟨[1, 7, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20462 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20462 :=
  ⟨[2, 6, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20463 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20463 :=
  ⟨[2, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20464 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20464 :=
  ⟨[1, 2, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20465 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20465 :=
  ⟨[12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20466 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20466 :=
  ⟨[1, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20467 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20467 :=
  ⟨[6, 14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20468 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20468 :=
  ⟨[6, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20469 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20469 :=
  ⟨[1, 6, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20470 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20470 :=
  ⟨[1, 1, 6, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20471 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20471 :=
  ⟨[2, 2, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20472 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20472 :=
  ⟨[3, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20473 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20473 :=
  ⟨[2, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20474 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20474 :=
  ⟨[17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20475 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20475 :=
  ⟨[1, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20476 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20476 :=
  ⟨[4, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20477 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20477 :=
  ⟨[1, 4, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20478 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20478 :=
  ⟨[1, 1, 4, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20479 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20479 :=
  ⟨[4, 13, 13, 13, 24], by decide, by decide, by decide⟩
private theorem exists_20480 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20480 :=
  ⟨[2, 3, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20481 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20481 :=
  ⟨[2, 2, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20482 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20482 :=
  ⟨[2, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20483 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20483 :=
  ⟨[13, 14, 15, 23], by decide, by decide, by decide⟩
private theorem exists_20484 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20484 :=
  ⟨[2, 4, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20485 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20485 :=
  ⟨[4, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20486 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20486 :=
  ⟨[1, 4, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20487 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20487 :=
  ⟨[3, 7, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20488 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20488 :=
  ⟨[5, 5, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20489 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20489 :=
  ⟨[1, 5, 5, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20490 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20490 :=
  ⟨[2, 2, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20491 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20491 :=
  ⟨[8, 11, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20492 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20492 :=
  ⟨[3, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20493 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20493 :=
  ⟨[12, 13, 14, 24], by decide, by decide, by decide⟩
private theorem exists_20494 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20494 :=
  ⟨[5, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20495 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20495 :=
  ⟨[10, 15, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20496 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20496 :=
  ⟨[1, 10, 15, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20497 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20497 :=
  ⟨[4, 4, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20498 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20498 :=
  ⟨[1, 4, 4, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20499 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20499 :=
  ⟨[2, 8, 11, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20500 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20500 :=
  ⟨[2, 3, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20501 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20501 :=
  ⟨[3, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20502 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20502 :=
  ⟨[9, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20503 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20503 :=
  ⟨[1, 9, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20504 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20504 :=
  ⟨[1, 1, 9, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20505 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20505 :=
  ⟨[7, 15, 16, 18, 19], by decide, by decide, by decide⟩
private theorem exists_20506 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20506 :=
  ⟨[1, 7, 15, 16, 18, 19], by decide, by decide, by decide⟩
private theorem exists_20507 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20507 :=
  ⟨[10, 10, 10, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20508 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20508 :=
  ⟨[5, 6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20509 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20509 :=
  ⟨[4, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20510 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20510 :=
  ⟨[7, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20511 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20511 :=
  ⟨[1, 7, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20512 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20512 :=
  ⟨[8, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20513 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20513 :=
  ⟨[1, 8, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20514 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20514 :=
  ⟨[4, 9, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20515 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20515 :=
  ⟨[1, 4, 9, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20516 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20516 :=
  ⟨[2, 5, 6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20517 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20517 :=
  ⟨[8, 14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20518 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20518 :=
  ⟨[2, 7, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20519 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20519 :=
  ⟨[4, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20520 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20520 :=
  ⟨[6, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20521 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20521 :=
  ⟨[1, 6, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20522 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20522 :=
  ⟨[10, 10, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20523 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20523 :=
  ⟨[1, 10, 10, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20524 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20524 :=
  ⟨[4, 7, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20525 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20525 :=
  ⟨[2, 8, 14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20526 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20526 :=
  ⟨[2, 2, 7, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20527 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20527 :=
  ⟨[2, 4, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20528 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20528 :=
  ⟨[2, 6, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20529 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20529 :=
  ⟨[3, 9, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20530 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20530 :=
  ⟨[1, 3, 9, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20531 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20531 :=
  ⟨[8, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20532 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20532 :=
  ⟨[1, 8, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20533 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20533 :=
  ⟨[1, 1, 8, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20534 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20534 :=
  ⟨[2, 2, 2, 7, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20535 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20535 :=
  ⟨[3, 5, 6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20536 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20536 :=
  ⟨[6, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20537 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20537 :=
  ⟨[5, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20538 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20538 :=
  ⟨[17, 25], by decide, by decide, by decide⟩
private theorem exists_20539 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20539 :=
  ⟨[1, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20540 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20540 :=
  ⟨[1, 1, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20541 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20541 :=
  ⟨[1, 1, 1, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20542 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20542 :=
  ⟨[5, 5, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20543 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20543 :=
  ⟨[5, 11, 17, 17, 21], by decide, by decide, by decide⟩
private theorem exists_20544 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20544 :=
  ⟨[2, 6, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20545 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20545 :=
  ⟨[2, 5, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20546 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20546 :=
  ⟨[2, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20547 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20547 :=
  ⟨[1, 2, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20548 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20548 :=
  ⟨[1, 1, 2, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20549 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20549 :=
  ⟨[3, 10, 10, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20550 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20550 :=
  ⟨[10, 12, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20551 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20551 :=
  ⟨[1, 10, 12, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20552 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20552 :=
  ⟨[2, 2, 6, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20553 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20553 :=
  ⟨[9, 14, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20554 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20554 :=
  ⟨[2, 2, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20555 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20555 :=
  ⟨[11, 14, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20556 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20556 :=
  ⟨[1, 11, 14, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20557 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20557 :=
  ⟨[4, 12, 13, 14, 24], by decide, by decide, by decide⟩
private theorem exists_20558 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20558 :=
  ⟨[14, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20559 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20559 :=
  ⟨[7, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20560 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20560 :=
  ⟨[1, 7, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20561 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20561 :=
  ⟨[2, 9, 14, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20562 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20562 :=
  ⟨[2, 2, 2, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20563 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20563 :=
  ⟨[3, 6, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20564 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20564 :=
  ⟨[3, 5, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20565 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20565 :=
  ⟨[3, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20566 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20566 :=
  ⟨[13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20567 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20567 :=
  ⟨[1, 13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20568 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20568 :=
  ⟨[12, 16, 16, 22], by decide, by decide, by decide⟩
private theorem exists_20569 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20569 :=
  ⟨[1, 12, 16, 16, 22], by decide, by decide, by decide⟩
private theorem exists_20570 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20570 :=
  ⟨[5, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20571 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20571 :=
  ⟨[17, 17, 17, 18], by decide, by decide, by decide⟩
private theorem exists_20572 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20572 :=
  ⟨[1, 17, 17, 17, 18], by decide, by decide, by decide⟩
private theorem exists_20573 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20573 :=
  ⟨[2, 3, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20574 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20574 :=
  ⟨[15, 15, 24], by decide, by decide, by decide⟩
private theorem exists_20575 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20575 :=
  ⟨[1, 15, 15, 24], by decide, by decide, by decide⟩
private theorem exists_20576 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20576 :=
  ⟨[16, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20577 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20577 :=
  ⟨[19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20578 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20578 :=
  ⟨[1, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20579 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20579 :=
  ⟨[1, 1, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20580 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20580 :=
  ⟨[5, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20581 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20581 :=
  ⟨[7, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20582 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20582 :=
  ⟨[2, 15, 15, 24], by decide, by decide, by decide⟩
private theorem exists_20583 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20583 :=
  ⟨[1, 2, 15, 15, 24], by decide, by decide, by decide⟩
private theorem exists_20584 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20584 :=
  ⟨[2, 16, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20585 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20585 :=
  ⟨[2, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20586 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20586 :=
  ⟨[1, 2, 19, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20587 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20587 :=
  ⟨[8, 11, 14, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20588 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20588 :=
  ⟨[2, 5, 15, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20589 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20589 :=
  ⟨[2, 7, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20590 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20590 :=
  ⟨[5, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20591 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20591 :=
  ⟨[1, 5, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20592 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20592 :=
  ⟨[3, 3, 17, 25], by decide, by decide, by decide⟩
private theorem exists_20593 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20593 :=
  ⟨[3, 13, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20594 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20594 :=
  ⟨[7, 14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20595 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20595 :=
  ⟨[7, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20596 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20596 :=
  ⟨[1, 7, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20597 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20597 :=
  ⟨[3, 5, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20598 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20598 :=
  ⟨[2, 5, 12, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20599 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20599 :=
  ⟨[5, 17, 17, 22], by decide, by decide, by decide⟩
private theorem exists_20600 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20600 :=
  ⟨[4, 6, 14, 26], by decide, by decide, by decide⟩

private theorem block_20451_20475 (n : ℕ) (hlo : 20451 ≤ n) (hhi : n ≤ 20475) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20451
  · exact exists_20452
  · exact exists_20453
  · exact exists_20454
  · exact exists_20455
  · exact exists_20456
  · exact exists_20457
  · exact exists_20458
  · exact exists_20459
  · exact exists_20460
  · exact exists_20461
  · exact exists_20462
  · exact exists_20463
  · exact exists_20464
  · exact exists_20465
  · exact exists_20466
  · exact exists_20467
  · exact exists_20468
  · exact exists_20469
  · exact exists_20470
  · exact exists_20471
  · exact exists_20472
  · exact exists_20473
  · exact exists_20474
  · exact exists_20475
private theorem block_20476_20500 (n : ℕ) (hlo : 20476 ≤ n) (hhi : n ≤ 20500) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20476
  · exact exists_20477
  · exact exists_20478
  · exact exists_20479
  · exact exists_20480
  · exact exists_20481
  · exact exists_20482
  · exact exists_20483
  · exact exists_20484
  · exact exists_20485
  · exact exists_20486
  · exact exists_20487
  · exact exists_20488
  · exact exists_20489
  · exact exists_20490
  · exact exists_20491
  · exact exists_20492
  · exact exists_20493
  · exact exists_20494
  · exact exists_20495
  · exact exists_20496
  · exact exists_20497
  · exact exists_20498
  · exact exists_20499
  · exact exists_20500
private theorem block_20501_20525 (n : ℕ) (hlo : 20501 ≤ n) (hhi : n ≤ 20525) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20501
  · exact exists_20502
  · exact exists_20503
  · exact exists_20504
  · exact exists_20505
  · exact exists_20506
  · exact exists_20507
  · exact exists_20508
  · exact exists_20509
  · exact exists_20510
  · exact exists_20511
  · exact exists_20512
  · exact exists_20513
  · exact exists_20514
  · exact exists_20515
  · exact exists_20516
  · exact exists_20517
  · exact exists_20518
  · exact exists_20519
  · exact exists_20520
  · exact exists_20521
  · exact exists_20522
  · exact exists_20523
  · exact exists_20524
  · exact exists_20525
private theorem block_20526_20550 (n : ℕ) (hlo : 20526 ≤ n) (hhi : n ≤ 20550) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20526
  · exact exists_20527
  · exact exists_20528
  · exact exists_20529
  · exact exists_20530
  · exact exists_20531
  · exact exists_20532
  · exact exists_20533
  · exact exists_20534
  · exact exists_20535
  · exact exists_20536
  · exact exists_20537
  · exact exists_20538
  · exact exists_20539
  · exact exists_20540
  · exact exists_20541
  · exact exists_20542
  · exact exists_20543
  · exact exists_20544
  · exact exists_20545
  · exact exists_20546
  · exact exists_20547
  · exact exists_20548
  · exact exists_20549
  · exact exists_20550
private theorem block_20551_20575 (n : ℕ) (hlo : 20551 ≤ n) (hhi : n ≤ 20575) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20551
  · exact exists_20552
  · exact exists_20553
  · exact exists_20554
  · exact exists_20555
  · exact exists_20556
  · exact exists_20557
  · exact exists_20558
  · exact exists_20559
  · exact exists_20560
  · exact exists_20561
  · exact exists_20562
  · exact exists_20563
  · exact exists_20564
  · exact exists_20565
  · exact exists_20566
  · exact exists_20567
  · exact exists_20568
  · exact exists_20569
  · exact exists_20570
  · exact exists_20571
  · exact exists_20572
  · exact exists_20573
  · exact exists_20574
  · exact exists_20575
private theorem block_20576_20600 (n : ℕ) (hlo : 20576 ≤ n) (hhi : n ≤ 20600) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20576
  · exact exists_20577
  · exact exists_20578
  · exact exists_20579
  · exact exists_20580
  · exact exists_20581
  · exact exists_20582
  · exact exists_20583
  · exact exists_20584
  · exact exists_20585
  · exact exists_20586
  · exact exists_20587
  · exact exists_20588
  · exact exists_20589
  · exact exists_20590
  · exact exists_20591
  · exact exists_20592
  · exact exists_20593
  · exact exists_20594
  · exact exists_20595
  · exact exists_20596
  · exact exists_20597
  · exact exists_20598
  · exact exists_20599
  · exact exists_20600

private theorem of_range (n : ℕ) (hlo : 20451 ≤ n) (hN : n ≤ 20600) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  rcases Nat.lt_or_ge n 20476 with h20476 | h20476
  · exact block_20451_20475 n hlo (Nat.lt_succ_iff.mp h20476)
  rcases Nat.lt_or_ge n 20501 with h20501 | h20501
  · exact block_20476_20500 n h20476 (Nat.lt_succ_iff.mp h20501)
  rcases Nat.lt_or_ge n 20526 with h20526 | h20526
  · exact block_20501_20525 n h20501 (Nat.lt_succ_iff.mp h20526)
  rcases Nat.lt_or_ge n 20551 with h20551 | h20551
  · exact block_20526_20550 n h20526 (Nat.lt_succ_iff.mp h20551)
  rcases Nat.lt_or_ge n 20576 with h20576 | h20576
  · exact block_20551_20575 n h20551 (Nat.lt_succ_iff.mp h20576)
  exact block_20576_20600 n h20576 hN

def H1 : Prop := ∀ n : ℕ, 20450 < n → n ≤ 20600 → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

def H2 : Prop := ∀ n : ℕ, 20600 < n → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 20451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 20600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1_H2_R1
