import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083396.R1.H2.R1.H2.R1.H2.R1 at k = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 601) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_602 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 602) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_603 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 603) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_604 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 604) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_605 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 605) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_606 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 606) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_607 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 607) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_608 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 608) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_609 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 609) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_610 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 610) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_611 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 611) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_612 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 612) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_613 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 613) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_614 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 614) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_615 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 615) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_616 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 616) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_617 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 617) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_618 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 618) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_619 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 619) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_620 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 620) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_621 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 621) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_622 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 622) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_623 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 623) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_624 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 624) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_625 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 625) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_626 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 626) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_627 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 627) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_628 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 628) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_629 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 629) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_630 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 630) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_631 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 631) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_632 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 632) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_633 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 633) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_634 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 634) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_635 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 635) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_636 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 636) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_637 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 637) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_638 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 638) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_639 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 639) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_640 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 640) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_641 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 641) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_642 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 642) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_643 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 643) :=
  ⟨923, ⟨13, 71, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_644 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 644) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_645 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 645) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_646 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 646) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_647 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 647) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_648 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 648) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_649 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 649) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_650 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 650) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_651 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 651) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_652 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 652) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_653 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 653) :=
  ⟨1843, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_654 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 654) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_655 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 655) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_656 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 656) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_657 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 657) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_658 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 658) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_659 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 659) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_660 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 660) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_661 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 661) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_662 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 662) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_663 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 663) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_664 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 664) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_665 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 665) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_666 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 666) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_667 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 667) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_668 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 668) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_669 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 669) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_670 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 670) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_671 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 671) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_672 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 672) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_673 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 673) :=
  ⟨713, ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_674 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 674) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_675 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 675) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_676 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 676) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_677 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 677) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_678 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 678) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_679 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 679) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_680 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 680) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_681 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 681) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_682 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 682) :=
  ⟨527, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_683 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 683) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_684 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 684) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_685 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 685) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_686 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 686) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_687 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 687) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_688 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 688) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_689 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 689) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_690 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 690) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_691 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 691) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_692 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 692) :=
  ⟨559, ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_693 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 693) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_694 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 694) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_695 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 695) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_696 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 696) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_697 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 697) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_698 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 698) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_699 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 699) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_700 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 700) :=
  ⟨527, ⟨17, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_701 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 701) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_702 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 702) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_703 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 703) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_704 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 704) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_705 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 705) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_706 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 706) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_707 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 707) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_708 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 708) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_709 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 709) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_710 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 710) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_711 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 711) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_712 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 712) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_713 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 713) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_714 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 714) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_715 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 715) :=
  ⟨629, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_716 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 716) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_717 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 717) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_718 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 718) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_719 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 719) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_720 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 720) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_721 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 721) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_722 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 722) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_723 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 723) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_724 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 724) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_725 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 725) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_726 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 726) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_727 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 727) :=
  ⟨437, ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_728 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 728) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_729 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 729) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_730 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 730) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_731 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 731) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_732 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 732) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_733 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 733) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_734 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 734) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_735 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 735) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_736 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 736) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_737 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 737) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_738 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 738) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_739 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 739) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_740 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 740) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_741 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 741) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_742 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 742) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_743 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 743) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_744 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 744) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_745 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 745) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_746 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 746) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_747 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 747) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_748 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 748) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_749 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 749) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_750 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 750) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private theorem block_601_625 (k : ℕ) (hlo : 601 ≤ k) (hhi : k ≤ 625) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_626_650 (k : ℕ) (hlo : 626 ≤ k) (hhi : k ≤ 650) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_651_675 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 675) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_676_700 (k : ℕ) (hlo : 676 ≤ k) (hhi : k ≤ 700) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_701_725 (k : ℕ) (hlo : 701 ≤ k) (hhi : k ≤ 725) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_726_750 (k : ℕ) (hlo : 726 ≤ k) (hhi : k ≤ 750) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 601 ≤ k) (hN : k ≤ 750) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 626 with h626 | h626
  · exact block_601_625 k hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge k 651 with h651 | h651
  · exact block_626_650 k h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge k 676 with h676 | h676
  · exact block_651_675 k h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge k 701 with h701 | h701
  · exact block_676_700 k h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge k 726 with h726 | h726
  · exact block_701_725 k h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 k h726 hN

def H1 : Prop := ∀ k : ℕ, 600 < k → k ≤ 750 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop := ∀ k : ℕ, 750 < k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 601 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 750
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1
