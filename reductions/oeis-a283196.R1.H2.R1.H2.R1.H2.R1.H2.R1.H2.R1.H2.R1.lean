import OMAReductions.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283196.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 601 :=
  ⟨(0 : ℤ), (9 : ℤ), (18 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_602 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 602 :=
  ⟨(1 : ℤ), (0 : ℤ), (24 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_603 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 603 :=
  ⟨(1 : ℤ), (-1 : ℤ), (24 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_604 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 604 :=
  ⟨(11 : ℤ), (-11 : ℤ), (-1 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_605 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 605 :=
  ⟨(0 : ℤ), (16 : ℤ), (18 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_606 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 606 :=
  ⟨(3 : ℤ), (-2 : ℤ), (23 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_607 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 607 :=
  ⟨(2 : ℤ), (23 : ℤ), (7 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_608 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 608 :=
  ⟨(4 : ℤ), (-4 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_609 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 609 :=
  ⟨(0 : ℤ), (4 : ℤ), (8 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_610 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 610 :=
  ⟨(0 : ℤ), (9 : ℤ), (0 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_611 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 611 :=
  ⟨(1 : ℤ), (3 : ℤ), (24 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_612 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 612 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-2 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_613 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 613 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_614 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 614 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_615 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 615 :=
  ⟨(2 : ℤ), (23 : ℤ), (-1 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_616 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 616 :=
  ⟨(0 : ℤ), (16 : ℤ), (18 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_617 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 617 :=
  ⟨(0 : ℤ), (16 : ℤ), (0 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_618 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 618 :=
  ⟨(1 : ℤ), (24 : ℤ), (4 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_619 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 619 :=
  ⟨(9 : ℤ), (-9 : ℤ), (-4 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_620 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 620 :=
  ⟨(3 : ℤ), (1 : ℤ), (23 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_621 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 621 :=
  ⟨(0 : ℤ), (16 : ℤ), (2 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_622 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 622 :=
  ⟨(1 : ℤ), (3 : ℤ), (24 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_623 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 623 :=
  ⟨(3 : ℤ), (-3 : ℤ), (11 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_624 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 624 :=
  ⟨(12 : ℤ), (-8 : ℤ), (-4 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_625 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 625 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_626 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 626 :=
  ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_627 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 627 :=
  ⟨(1 : ℤ), (-1 : ℤ), (0 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_628 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 628 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_629 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 629 :=
  ⟨(0 : ℤ), (0 : ℤ), (2 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_630 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 630 :=
  ⟨(0 : ℤ), (1 : ℤ), (2 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_631 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 631 :=
  ⟨(2 : ℤ), (-1 : ℤ), (-1 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_632 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 632 :=
  ⟨(16 : ℤ), (-12 : ℤ), (-6 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_633 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 633 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_634 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 634 :=
  ⟨(0 : ℤ), (25 : ℤ), (0 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_635 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 635 :=
  ⟨(1 : ℤ), (3 : ℤ), (0 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_636 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 636 :=
  ⟨(3 : ℤ), (1 : ℤ), (-1 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_637 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 637 :=
  ⟨(4 : ℤ), (-3 : ℤ), (6 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_638 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 638 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_639 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 639 :=
  ⟨(3 : ℤ), (-2 : ℤ), (-1 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_640 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 640 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_641 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 641 :=
  ⟨(0 : ℤ), (1 : ℤ), (8 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_642 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 642 :=
  ⟨(1 : ℤ), (-1 : ℤ), (24 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_643 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 643 :=
  ⟨(1 : ℤ), (-1 : ℤ), (4 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_644 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 644 :=
  ⟨(0 : ℤ), (16 : ℤ), (8 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_645 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 645 :=
  ⟨(0 : ℤ), (4 : ℤ), (2 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_646 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 646 :=
  ⟨(2 : ℤ), (23 : ℤ), (7 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_647 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 647 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_648 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 648 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_649 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 649 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_650 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 650 :=
  ⟨(0 : ℤ), (25 : ℤ), (0 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_651 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 651 :=
  ⟨(1 : ℤ), (3 : ℤ), (4 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_652 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 652 :=
  ⟨(3 : ℤ), (-3 : ℤ), (3 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_653 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 653 :=
  ⟨(4 : ℤ), (5 : ℤ), (6 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_654 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 654 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_655 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 655 :=
  ⟨(2 : ℤ), (-1 : ℤ), (17 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_656 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 656 :=
  ⟨(0 : ℤ), (4 : ℤ), (8 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_657 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 657 :=
  ⟨(0 : ℤ), (9 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_658 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 658 :=
  ⟨(1 : ℤ), (0 : ℤ), (24 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_659 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 659 :=
  ⟨(1 : ℤ), (-1 : ℤ), (24 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_660 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 660 :=
  ⟨(0 : ℤ), (16 : ℤ), (2 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_661 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 661 :=
  ⟨(0 : ℤ), (9 : ℤ), (2 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_662 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 662 :=
  ⟨(4 : ℤ), (21 : ℤ), (6 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_663 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 663 :=
  ⟨(2 : ℤ), (23 : ℤ), (7 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_664 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 664 :=
  ⟨(0 : ℤ), (4 : ℤ), (18 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_665 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 665 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_666 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 666 :=
  ⟨(1 : ℤ), (8 : ℤ), (24 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_667 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 667 :=
  ⟨(1 : ℤ), (3 : ℤ), (24 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_668 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 668 :=
  ⟨(3 : ℤ), (-3 : ℤ), (11 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_669 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 669 :=
  ⟨(5 : ℤ), (-4 : ℤ), (22 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_670 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 670 :=
  ⟨(4 : ℤ), (5 : ℤ), (-2 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_671 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 671 :=
  ⟨(3 : ℤ), (6 : ℤ), (-1 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_672 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 672 :=
  ⟨(4 : ℤ), (0 : ℤ), (16 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_673 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 673 :=
  ⟨(6 : ℤ), (-6 : ℤ), (5 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_674 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 674 :=
  ⟨(0 : ℤ), (9 : ℤ), (8 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_675 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 675 :=
  ⟨(1 : ℤ), (-1 : ℤ), (12 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_676 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 676 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_677 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 677 :=
  ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_678 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 678 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_679 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 679 :=
  ⟨(2 : ℤ), (-1 : ℤ), (7 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_680 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 680 :=
  ⟨(0 : ℤ), (0 : ℤ), (2 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_681 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 681 :=
  ⟨(0 : ℤ), (1 : ℤ), (2 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_682 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 682 :=
  ⟨(2 : ℤ), (-2 : ℤ), (7 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_683 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 683 :=
  ⟨(1 : ℤ), (3 : ℤ), (12 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_684 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 684 :=
  ⟨(7 : ℤ), (-3 : ℤ), (1 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_685 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 685 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_686 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 686 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_687 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 687 :=
  ⟨(3 : ℤ), (1 : ℤ), (-1 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_688 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 688 :=
  ⟨(4 : ℤ), (-4 : ℤ), (16 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_689 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 689 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_690 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 690 :=
  ⟨(0 : ℤ), (1 : ℤ), (8 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_691 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 691 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_692 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 692 :=
  ⟨(0 : ℤ), (4 : ℤ), (0 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_693 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 693 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_694 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 694 :=
  ⟨(0 : ℤ), (9 : ℤ), (18 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_695 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 695 :=
  ⟨(3 : ℤ), (-3 : ℤ), (-1 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_696 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 696 :=
  ⟨(0 : ℤ), (4 : ℤ), (2 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_697 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 697 :=
  ⟨(0 : ℤ), (16 : ℤ), (0 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_698 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 698 :=
  ⟨(0 : ℤ), (25 : ℤ), (8 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_699 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 699 :=
  ⟨(1 : ℤ), (-1 : ℤ), (24 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_700 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 700 :=
  ⟨(11 : ℤ), (-7 : ℤ), (-1 : ℤ), (23 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_701 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 701 :=
  ⟨(0 : ℤ), (4 : ℤ), (18 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_702 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 702 :=
  ⟨(1 : ℤ), (3 : ℤ), (4 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_703 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 703 :=
  ⟨(2 : ℤ), (7 : ℤ), (17 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_704 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 704 :=
  ⟨(12 : ℤ), (-12 : ℤ), (-4 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_705 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 705 :=
  ⟨(0 : ℤ), (4 : ℤ), (8 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_706 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 706 :=
  ⟨(0 : ℤ), (9 : ℤ), (0 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_707 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 707 :=
  ⟨(1 : ℤ), (3 : ℤ), (24 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_708 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 708 :=
  ⟨(3 : ℤ), (1 : ℤ), (23 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_709 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 709 :=
  ⟨(8 : ℤ), (-7 : ℤ), (14 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_710 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 710 :=
  ⟨(0 : ℤ), (9 : ℤ), (2 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_711 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 711 :=
  ⟨(3 : ℤ), (-2 : ℤ), (23 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_712 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 712 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-2 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_713 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 713 :=
  ⟨(4 : ℤ), (0 : ℤ), (16 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_714 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 714 :=
  ⟨(0 : ℤ), (25 : ℤ), (8 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_715 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 715 :=
  ⟨(3 : ℤ), (-3 : ℤ), (11 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_716 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 716 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_717 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 717 :=
  ⟨(4 : ℤ), (5 : ℤ), (0 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_718 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 718 :=
  ⟨(3 : ℤ), (6 : ℤ), (23 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_719 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 719 :=
  ⟨(3 : ℤ), (22 : ℤ), (-1 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_720 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 720 :=
  ⟨(0 : ℤ), (16 : ℤ), (8 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_721 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 721 :=
  ⟨(0 : ℤ), (9 : ℤ), (8 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_722 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 722 :=
  ⟨(1 : ℤ), (-1 : ℤ), (12 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_723 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 723 :=
  ⟨(3 : ℤ), (13 : ℤ), (23 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_724 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 724 :=
  ⟨(0 : ℤ), (0 : ℤ), (18 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_725 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 725 :=
  ⟨(0 : ℤ), (1 : ℤ), (18 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_726 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 726 :=
  ⟨(1 : ℤ), (15 : ℤ), (4 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_727 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 727 :=
  ⟨(2 : ℤ), (7 : ℤ), (7 : ℤ), (25 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_728 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 728 :=
  ⟨(4 : ℤ), (0 : ℤ), (6 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_729 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 729 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_730 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 730 :=
  ⟨(0 : ℤ), (1 : ℤ), (0 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_731 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 731 :=
  ⟨(1 : ℤ), (-1 : ℤ), (0 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_732 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 732 :=
  ⟨(3 : ℤ), (13 : ℤ), (23 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_733 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 733 :=
  ⟨(0 : ℤ), (0 : ℤ), (2 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_734 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 734 :=
  ⟨(0 : ℤ), (1 : ℤ), (2 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_735 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 735 :=
  ⟨(2 : ℤ), (-1 : ℤ), (-1 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_736 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 736 :=
  ⟨(4 : ℤ), (12 : ℤ), (0 : ℤ), (24 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_737 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 737 :=
  ⟨(1 : ℤ), (24 : ℤ), (4 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_738 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 738 :=
  ⟨(0 : ℤ), (25 : ℤ), (8 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_739 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 739 :=
  ⟨(1 : ℤ), (3 : ℤ), (0 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_740 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 740 :=
  ⟨(0 : ℤ), (0 : ℤ), (8 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_741 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 741 :=
  ⟨(0 : ℤ), (1 : ℤ), (8 : ℤ), (26 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_742 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 742 :=
  ⟨(2 : ℤ), (7 : ℤ), (17 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_743 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 743 :=
  ⟨(3 : ℤ), (-3 : ℤ), (23 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_744 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 744 :=
  ⟨(0 : ℤ), (16 : ℤ), (2 : ℤ), (22 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_745 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 745 :=
  ⟨(0 : ℤ), (4 : ℤ), (0 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_746 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 746 :=
  ⟨(0 : ℤ), (25 : ℤ), (0 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_747 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 747 :=
  ⟨(1 : ℤ), (-1 : ℤ), (4 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_748 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 748 :=
  ⟨(3 : ℤ), (-3 : ℤ), (-1 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_749 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 749 :=
  ⟨(0 : ℤ), (4 : ℤ), (2 : ℤ), (27 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_750 : ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 750 :=
  ⟨(0 : ℤ), (25 : ℤ), (2 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) :
    ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 n h726 hN

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ x y z w : ℤ, 0 ≤ x ∧ 0 < w ∧ IsSquare (x + y) ∧ IsSquare (x + 2 * z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n (by omega) hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283196_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
