import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 at k = 761 (cases in [612, 761]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_612 : ∃ a ≤ 612, (24 * a + 17).Prime ∧ (24 * (612 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ a ≤ 613, (24 * a + 17).Prime ∧ (24 * (613 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ a ≤ 614, (24 * a + 17).Prime ∧ (24 * (614 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ a ≤ 615, (24 * a + 17).Prime ∧ (24 * (615 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ a ≤ 616, (24 * a + 17).Prime ∧ (24 * (616 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ a ≤ 617, (24 * a + 17).Prime ∧ (24 * (617 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ a ≤ 618, (24 * a + 17).Prime ∧ (24 * (618 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ a ≤ 619, (24 * a + 17).Prime ∧ (24 * (619 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ a ≤ 620, (24 * a + 17).Prime ∧ (24 * (620 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ a ≤ 621, (24 * a + 17).Prime ∧ (24 * (621 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ a ≤ 622, (24 * a + 17).Prime ∧ (24 * (622 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ a ≤ 623, (24 * a + 17).Prime ∧ (24 * (623 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ a ≤ 624, (24 * a + 17).Prime ∧ (24 * (624 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ a ≤ 625, (24 * a + 17).Prime ∧ (24 * (625 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ a ≤ 626, (24 * a + 17).Prime ∧ (24 * (626 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ a ≤ 627, (24 * a + 17).Prime ∧ (24 * (627 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ a ≤ 628, (24 * a + 17).Prime ∧ (24 * (628 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ a ≤ 629, (24 * a + 17).Prime ∧ (24 * (629 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ a ≤ 630, (24 * a + 17).Prime ∧ (24 * (630 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ a ≤ 631, (24 * a + 17).Prime ∧ (24 * (631 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ a ≤ 632, (24 * a + 17).Prime ∧ (24 * (632 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ a ≤ 633, (24 * a + 17).Prime ∧ (24 * (633 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ a ≤ 634, (24 * a + 17).Prime ∧ (24 * (634 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ a ≤ 635, (24 * a + 17).Prime ∧ (24 * (635 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ a ≤ 636, (24 * a + 17).Prime ∧ (24 * (636 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ a ≤ 637, (24 * a + 17).Prime ∧ (24 * (637 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ a ≤ 638, (24 * a + 17).Prime ∧ (24 * (638 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ a ≤ 639, (24 * a + 17).Prime ∧ (24 * (639 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ a ≤ 640, (24 * a + 17).Prime ∧ (24 * (640 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ a ≤ 641, (24 * a + 17).Prime ∧ (24 * (641 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ a ≤ 642, (24 * a + 17).Prime ∧ (24 * (642 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ a ≤ 643, (24 * a + 17).Prime ∧ (24 * (643 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ a ≤ 644, (24 * a + 17).Prime ∧ (24 * (644 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ a ≤ 645, (24 * a + 17).Prime ∧ (24 * (645 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ a ≤ 646, (24 * a + 17).Prime ∧ (24 * (646 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ a ≤ 647, (24 * a + 17).Prime ∧ (24 * (647 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ a ≤ 648, (24 * a + 17).Prime ∧ (24 * (648 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ a ≤ 649, (24 * a + 17).Prime ∧ (24 * (649 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ a ≤ 650, (24 * a + 17).Prime ∧ (24 * (650 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ a ≤ 651, (24 * a + 17).Prime ∧ (24 * (651 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ a ≤ 652, (24 * a + 17).Prime ∧ (24 * (652 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ a ≤ 653, (24 * a + 17).Prime ∧ (24 * (653 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ a ≤ 654, (24 * a + 17).Prime ∧ (24 * (654 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ a ≤ 655, (24 * a + 17).Prime ∧ (24 * (655 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ a ≤ 656, (24 * a + 17).Prime ∧ (24 * (656 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ a ≤ 657, (24 * a + 17).Prime ∧ (24 * (657 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ a ≤ 658, (24 * a + 17).Prime ∧ (24 * (658 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ a ≤ 659, (24 * a + 17).Prime ∧ (24 * (659 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ a ≤ 660, (24 * a + 17).Prime ∧ (24 * (660 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ a ≤ 661, (24 * a + 17).Prime ∧ (24 * (661 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ a ≤ 662, (24 * a + 17).Prime ∧ (24 * (662 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ a ≤ 663, (24 * a + 17).Prime ∧ (24 * (663 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ a ≤ 664, (24 * a + 17).Prime ∧ (24 * (664 - a) + 5).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ a ≤ 665, (24 * a + 17).Prime ∧ (24 * (665 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ a ≤ 666, (24 * a + 17).Prime ∧ (24 * (666 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ a ≤ 667, (24 * a + 17).Prime ∧ (24 * (667 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ a ≤ 668, (24 * a + 17).Prime ∧ (24 * (668 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ a ≤ 669, (24 * a + 17).Prime ∧ (24 * (669 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ a ≤ 670, (24 * a + 17).Prime ∧ (24 * (670 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ a ≤ 671, (24 * a + 17).Prime ∧ (24 * (671 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ a ≤ 672, (24 * a + 17).Prime ∧ (24 * (672 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ a ≤ 673, (24 * a + 17).Prime ∧ (24 * (673 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ a ≤ 674, (24 * a + 17).Prime ∧ (24 * (674 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ a ≤ 675, (24 * a + 17).Prime ∧ (24 * (675 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ a ≤ 676, (24 * a + 17).Prime ∧ (24 * (676 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ a ≤ 677, (24 * a + 17).Prime ∧ (24 * (677 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ a ≤ 678, (24 * a + 17).Prime ∧ (24 * (678 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ a ≤ 679, (24 * a + 17).Prime ∧ (24 * (679 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ a ≤ 680, (24 * a + 17).Prime ∧ (24 * (680 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ a ≤ 681, (24 * a + 17).Prime ∧ (24 * (681 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ a ≤ 682, (24 * a + 17).Prime ∧ (24 * (682 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ a ≤ 683, (24 * a + 17).Prime ∧ (24 * (683 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ a ≤ 684, (24 * a + 17).Prime ∧ (24 * (684 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ a ≤ 685, (24 * a + 17).Prime ∧ (24 * (685 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ a ≤ 686, (24 * a + 17).Prime ∧ (24 * (686 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ a ≤ 687, (24 * a + 17).Prime ∧ (24 * (687 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ a ≤ 688, (24 * a + 17).Prime ∧ (24 * (688 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ a ≤ 689, (24 * a + 17).Prime ∧ (24 * (689 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ a ≤ 690, (24 * a + 17).Prime ∧ (24 * (690 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ a ≤ 691, (24 * a + 17).Prime ∧ (24 * (691 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ a ≤ 692, (24 * a + 17).Prime ∧ (24 * (692 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ a ≤ 693, (24 * a + 17).Prime ∧ (24 * (693 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ a ≤ 694, (24 * a + 17).Prime ∧ (24 * (694 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ a ≤ 695, (24 * a + 17).Prime ∧ (24 * (695 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ a ≤ 696, (24 * a + 17).Prime ∧ (24 * (696 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ a ≤ 697, (24 * a + 17).Prime ∧ (24 * (697 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ a ≤ 698, (24 * a + 17).Prime ∧ (24 * (698 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ a ≤ 699, (24 * a + 17).Prime ∧ (24 * (699 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ a ≤ 700, (24 * a + 17).Prime ∧ (24 * (700 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ a ≤ 701, (24 * a + 17).Prime ∧ (24 * (701 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ a ≤ 702, (24 * a + 17).Prime ∧ (24 * (702 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ a ≤ 703, (24 * a + 17).Prime ∧ (24 * (703 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ a ≤ 704, (24 * a + 17).Prime ∧ (24 * (704 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ a ≤ 705, (24 * a + 17).Prime ∧ (24 * (705 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ a ≤ 706, (24 * a + 17).Prime ∧ (24 * (706 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ a ≤ 707, (24 * a + 17).Prime ∧ (24 * (707 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ a ≤ 708, (24 * a + 17).Prime ∧ (24 * (708 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ a ≤ 709, (24 * a + 17).Prime ∧ (24 * (709 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ a ≤ 710, (24 * a + 17).Prime ∧ (24 * (710 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ a ≤ 711, (24 * a + 17).Prime ∧ (24 * (711 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ a ≤ 712, (24 * a + 17).Prime ∧ (24 * (712 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ a ≤ 713, (24 * a + 17).Prime ∧ (24 * (713 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ a ≤ 714, (24 * a + 17).Prime ∧ (24 * (714 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ a ≤ 715, (24 * a + 17).Prime ∧ (24 * (715 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ a ≤ 716, (24 * a + 17).Prime ∧ (24 * (716 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ a ≤ 717, (24 * a + 17).Prime ∧ (24 * (717 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ a ≤ 718, (24 * a + 17).Prime ∧ (24 * (718 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ a ≤ 719, (24 * a + 17).Prime ∧ (24 * (719 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ a ≤ 720, (24 * a + 17).Prime ∧ (24 * (720 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ a ≤ 721, (24 * a + 17).Prime ∧ (24 * (721 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ a ≤ 722, (24 * a + 17).Prime ∧ (24 * (722 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ a ≤ 723, (24 * a + 17).Prime ∧ (24 * (723 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ a ≤ 724, (24 * a + 17).Prime ∧ (24 * (724 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ a ≤ 725, (24 * a + 17).Prime ∧ (24 * (725 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ a ≤ 726, (24 * a + 17).Prime ∧ (24 * (726 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ a ≤ 727, (24 * a + 17).Prime ∧ (24 * (727 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ a ≤ 728, (24 * a + 17).Prime ∧ (24 * (728 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ a ≤ 729, (24 * a + 17).Prime ∧ (24 * (729 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ a ≤ 730, (24 * a + 17).Prime ∧ (24 * (730 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ a ≤ 731, (24 * a + 17).Prime ∧ (24 * (731 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ a ≤ 732, (24 * a + 17).Prime ∧ (24 * (732 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ a ≤ 733, (24 * a + 17).Prime ∧ (24 * (733 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ a ≤ 734, (24 * a + 17).Prime ∧ (24 * (734 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ a ≤ 735, (24 * a + 17).Prime ∧ (24 * (735 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ a ≤ 736, (24 * a + 17).Prime ∧ (24 * (736 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ a ≤ 737, (24 * a + 17).Prime ∧ (24 * (737 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ a ≤ 738, (24 * a + 17).Prime ∧ (24 * (738 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ a ≤ 739, (24 * a + 17).Prime ∧ (24 * (739 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ a ≤ 740, (24 * a + 17).Prime ∧ (24 * (740 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ a ≤ 741, (24 * a + 17).Prime ∧ (24 * (741 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ a ≤ 742, (24 * a + 17).Prime ∧ (24 * (742 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ a ≤ 743, (24 * a + 17).Prime ∧ (24 * (743 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ a ≤ 744, (24 * a + 17).Prime ∧ (24 * (744 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ a ≤ 745, (24 * a + 17).Prime ∧ (24 * (745 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ a ≤ 746, (24 * a + 17).Prime ∧ (24 * (746 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ a ≤ 747, (24 * a + 17).Prime ∧ (24 * (747 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ a ≤ 748, (24 * a + 17).Prime ∧ (24 * (748 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ a ≤ 749, (24 * a + 17).Prime ∧ (24 * (749 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ a ≤ 750, (24 * a + 17).Prime ∧ (24 * (750 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ a ≤ 751, (24 * a + 17).Prime ∧ (24 * (751 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ a ≤ 752, (24 * a + 17).Prime ∧ (24 * (752 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ a ≤ 753, (24 * a + 17).Prime ∧ (24 * (753 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ a ≤ 754, (24 * a + 17).Prime ∧ (24 * (754 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ a ≤ 755, (24 * a + 17).Prime ∧ (24 * (755 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ a ≤ 756, (24 * a + 17).Prime ∧ (24 * (756 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ a ≤ 757, (24 * a + 17).Prime ∧ (24 * (757 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ a ≤ 758, (24 * a + 17).Prime ∧ (24 * (758 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ a ≤ 759, (24 * a + 17).Prime ∧ (24 * (759 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ a ≤ 760, (24 * a + 17).Prime ∧ (24 * (760 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ a ≤ 761, (24 * a + 17).Prime ∧ (24 * (761 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩

private theorem block_612_636 (k : ℕ) (hlo : 612 ≤ k) (hhi : k ≤ 636) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_637_661 (k : ℕ) (hlo : 637 ≤ k) (hhi : k ≤ 661) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_662_686 (k : ℕ) (hlo : 662 ≤ k) (hhi : k ≤ 686) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_687_711 (k : ℕ) (hlo : 687 ≤ k) (hhi : k ≤ 711) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_712_736 (k : ℕ) (hlo : 712 ≤ k) (hhi : k ≤ 736) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_737_761 (k : ℕ) (hlo : 737 ≤ k) (hhi : k ≤ 761) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761

private theorem of_range (k : ℕ) (hlo : 612 ≤ k) (hN : k ≤ 761) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 637 with h637 | h637
  · exact block_612_636 k hlo (Nat.lt_succ_iff.mp h637)
  rcases Nat.lt_or_ge k 662 with h662 | h662
  · exact block_637_661 k h637 (Nat.lt_succ_iff.mp h662)
  rcases Nat.lt_or_ge k 687 with h687 | h687
  · exact block_662_686 k h662 (Nat.lt_succ_iff.mp h687)
  rcases Nat.lt_or_ge k 712 with h712 | h712
  · exact block_687_711 k h687 (Nat.lt_succ_iff.mp h712)
  rcases Nat.lt_or_ge k 737 with h737 | h737
  · exact block_712_736 k h712 (Nat.lt_succ_iff.mp h737)
  exact block_737_761 k h737 hN

def H1 : Prop := ∀ k : ℕ, 611 < k → k ≤ 761 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 761 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 612 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 761
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
