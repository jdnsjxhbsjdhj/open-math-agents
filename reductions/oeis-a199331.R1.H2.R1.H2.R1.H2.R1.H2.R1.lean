import OMAReductions.R_oeis_a199331_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a199331

/-! Threshold split for H2 of oeis-a199331.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a199331_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 601 :=
  ⟨4, 597, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_602 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 602 :=
  ⟨21, 581, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_603 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 603 :=
  ⟨6, 597, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_604 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 604 :=
  ⟨15, 589, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_605 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 605 :=
  ⟨14, 591, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_606 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 606 :=
  ⟨9, 597, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_607 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 607 :=
  ⟨10, 597, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_608 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 608 :=
  ⟨22, 586, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_609 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 609 :=
  ⟨26, 583, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_610 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 610 :=
  ⟨21, 589, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_611 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 611 :=
  ⟨14, 597, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_612 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 612 :=
  ⟨15, 597, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_613 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 613 :=
  ⟨22, 591, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_614 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 614 :=
  ⟨25, 589, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_615 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 615 :=
  ⟨26, 589, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_616 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 616 :=
  ⟨25, 591, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_617 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 617 :=
  ⟨26, 591, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_618 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 618 :=
  ⟨21, 597, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_619 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 619 :=
  ⟨22, 597, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_620 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 620 :=
  ⟨34, 586, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_621 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 621 :=
  ⟨35, 586, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_622 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 622 :=
  ⟨25, 597, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_623 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 623 :=
  ⟨26, 597, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_624 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 624 :=
  ⟨33, 591, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_625 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 625 :=
  ⟨34, 591, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_626 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 626 :=
  ⟨35, 591, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_627 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 627 :=
  ⟨38, 589, ⟨2, 19, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_628 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 628 :=
  ⟨39, 589, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_629 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 629 :=
  ⟨38, 591, ⟨2, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_630 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 630 :=
  ⟨33, 597, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_631 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 631 :=
  ⟨34, 597, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_632 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 632 :=
  ⟨35, 597, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_633 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 633 :=
  ⟨74, 559, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_634 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 634 :=
  ⟨51, 583, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_635 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 635 :=
  ⟨38, 597, ⟨2, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_636 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 636 :=
  ⟨39, 597, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_637 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 637 :=
  ⟨46, 591, ⟨2, 23, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_638 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 638 :=
  ⟨49, 589, ⟨7, 7, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_639 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 639 :=
  ⟨58, 581, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_640 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 640 :=
  ⟨49, 591, ⟨7, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_641 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 641 :=
  ⟨55, 586, ⟨5, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_642 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 642 :=
  ⟨51, 591, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_643 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 643 :=
  ⟨46, 597, ⟨2, 23, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_644 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 644 :=
  ⟨55, 589, ⟨5, 11, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_645 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 645 :=
  ⟨62, 583, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_646 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 646 :=
  ⟨49, 597, ⟨7, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_647 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 647 :=
  ⟨58, 589, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_648 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 648 :=
  ⟨51, 597, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_649 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 649 :=
  ⟨58, 591, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_650 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 650 :=
  ⟨69, 581, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_651 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 651 :=
  ⟨62, 589, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_652 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 652 :=
  ⟨55, 597, ⟨5, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_653 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 653 :=
  ⟨62, 591, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_654 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 654 :=
  ⟨57, 597, ⟨3, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_655 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 655 :=
  ⟨58, 597, ⟨2, 29, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_656 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 656 :=
  ⟨65, 591, ⟨5, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_657 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 657 :=
  ⟨74, 583, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_658 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 658 :=
  ⟨69, 589, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_659 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 659 :=
  ⟨62, 597, ⟨2, 31, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_660 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 660 :=
  ⟨69, 591, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_661 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 661 :=
  ⟨82, 579, ⟨2, 41, by norm_num, by norm_num, by norm_num⟩, ⟨3, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_662 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 662 :=
  ⟨65, 597, ⟨5, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_663 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 663 :=
  ⟨74, 589, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_664 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 664 :=
  ⟨85, 579, ⟨5, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_665 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 665 :=
  ⟨74, 591, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_666 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 666 :=
  ⟨69, 597, ⟨3, 23, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_667 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 667 :=
  ⟨86, 581, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_668 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 668 :=
  ⟨77, 591, ⟨7, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_669 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 669 :=
  ⟨86, 583, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_670 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 670 :=
  ⟨87, 583, ⟨3, 29, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_671 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 671 :=
  ⟨74, 597, ⟨2, 37, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_672 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 672 :=
  ⟨86, 586, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_673 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 673 :=
  ⟨82, 591, ⟨2, 41, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_674 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 674 :=
  ⟨77, 597, ⟨7, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_675 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 675 :=
  ⟨86, 589, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_676 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 676 :=
  ⟨85, 591, ⟨5, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_677 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 677 :=
  ⟨86, 591, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_678 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 678 :=
  ⟨87, 591, ⟨3, 29, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_679 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 679 :=
  ⟨82, 597, ⟨2, 41, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_680 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 680 :=
  ⟨91, 589, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_681 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 681 :=
  ⟨95, 586, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_682 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 682 :=
  ⟨85, 597, ⟨5, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_683 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 683 :=
  ⟨86, 597, ⟨2, 43, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_684 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 684 :=
  ⟨87, 597, ⟨3, 29, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_685 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 685 :=
  ⟨94, 591, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_686 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 686 :=
  ⟨95, 591, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_687 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 687 :=
  ⟨106, 581, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_688 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 688 :=
  ⟨91, 597, ⟨7, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_689 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 689 :=
  ⟨106, 583, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_690 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 690 :=
  ⟨93, 597, ⟨3, 31, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_691 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 691 :=
  ⟨94, 597, ⟨2, 47, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_692 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 692 :=
  ⟨95, 597, ⟨5, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_693 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 693 :=
  ⟨134, 559, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, ⟨13, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_694 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 694 :=
  ⟨111, 583, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_695 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 695 :=
  ⟨106, 589, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_696 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 696 :=
  ⟨115, 581, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_697 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 697 :=
  ⟨106, 591, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_698 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 698 :=
  ⟨115, 583, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_699 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 699 :=
  ⟨118, 581, ⟨2, 59, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_700 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 700 :=
  ⟨111, 589, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_701 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 701 :=
  ⟨115, 586, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_702 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 702 :=
  ⟨111, 591, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_703 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 703 :=
  ⟨106, 597, ⟨2, 53, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_704 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 704 :=
  ⟨115, 589, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_705 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 705 :=
  ⟨119, 586, ⟨7, 17, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_706 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 706 :=
  ⟨115, 591, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_707 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 707 :=
  ⟨118, 589, ⟨2, 59, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_708 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 708 :=
  ⟨111, 597, ⟨3, 37, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_709 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 709 :=
  ⟨118, 591, ⟨2, 59, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_710 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 710 :=
  ⟨119, 591, ⟨7, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_711 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 711 :=
  ⟨122, 589, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_712 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 712 :=
  ⟨115, 597, ⟨5, 23, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_713 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 713 :=
  ⟨122, 591, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_714 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 714 :=
  ⟨123, 591, ⟨3, 41, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_715 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 715 :=
  ⟨118, 597, ⟨2, 59, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_716 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 716 :=
  ⟨119, 597, ⟨7, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_717 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 717 :=
  ⟨134, 583, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_718 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 718 :=
  ⟨121, 597, ⟨11, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_719 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 719 :=
  ⟨122, 597, ⟨2, 61, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_720 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 720 :=
  ⟨123, 597, ⟨3, 41, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_721 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 721 :=
  ⟨142, 579, ⟨2, 71, by norm_num, by norm_num, by norm_num⟩, ⟨3, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_722 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 722 :=
  ⟨133, 589, ⟨7, 19, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_723 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 723 :=
  ⟨134, 589, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_724 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 724 :=
  ⟨133, 591, ⟨7, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_725 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 725 :=
  ⟨134, 591, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_726 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 726 :=
  ⟨129, 597, ⟨3, 43, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_727 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 727 :=
  ⟨141, 586, ⟨3, 47, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_728 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 728 :=
  ⟨142, 586, ⟨2, 71, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_729 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 729 :=
  ⟨143, 586, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_730 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 730 :=
  ⟨133, 597, ⟨7, 19, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_731 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 731 :=
  ⟨134, 597, ⟨2, 67, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_732 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 732 :=
  ⟨141, 591, ⟨3, 47, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_733 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 733 :=
  ⟨142, 591, ⟨2, 71, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_734 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 734 :=
  ⟨143, 591, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_735 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 735 :=
  ⟨146, 589, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_736 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 736 :=
  ⟨145, 591, ⟨5, 29, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_737 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 737 :=
  ⟨146, 591, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_738 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 738 :=
  ⟨141, 597, ⟨3, 47, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_739 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 739 :=
  ⟨142, 597, ⟨2, 71, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_740 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 740 :=
  ⟨143, 597, ⟨11, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_741 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 741 :=
  ⟨155, 586, ⟨5, 31, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_742 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 742 :=
  ⟨145, 597, ⟨5, 29, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_743 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 743 :=
  ⟨146, 597, ⟨2, 73, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_744 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 744 :=
  ⟨155, 589, ⟨5, 31, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_745 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 745 :=
  ⟨159, 586, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_746 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 746 :=
  ⟨155, 591, ⟨5, 31, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_747 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 747 :=
  ⟨158, 589, ⟨2, 79, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_748 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 748 :=
  ⟨159, 589, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_749 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 749 :=
  ⟨158, 591, ⟨2, 79, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_750 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 750 :=
  ⟨159, 591, ⟨3, 53, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a199331_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a199331_R1_H2_R1_H2_R1_H2_R1_H2_R1
