import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at b = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hs : ¬ (∃ u v : ℕ, 601 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 601 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 601 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 24, by decide⟩ hs
private theorem exists_602 (hs : ¬ (∃ u v : ℕ, 602 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 602 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 602 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 48, 15, by decide⟩ hb
private theorem exists_603 (hs : ¬ (∃ u v : ℕ, 603 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 603 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 603 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 48, 31, by decide⟩ hb
private theorem exists_604 (hs : ¬ (∃ u v : ℕ, 604 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 604 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 604 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 49, 17, by decide⟩ hb
private theorem exists_605 (hs : ¬ (∃ u v : ℕ, 605 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 605 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 605 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 22, by decide⟩ hs
private theorem exists_606 (hs : ¬ (∃ u v : ℕ, 606 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 606 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 606 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 44, 15, by decide⟩ hb
private theorem exists_607 (hs : ¬ (∃ u v : ℕ, 607 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 607 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 607 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 49, 31, by decide⟩ hb
private theorem exists_608 (hs : ¬ (∃ u v : ℕ, 608 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 608 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 608 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 49, 17, by decide⟩ hb
private theorem exists_609 (hs : ¬ (∃ u v : ℕ, 609 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 609 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 609 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 49, 33, by decide⟩ hb
private theorem exists_610 (hs : ¬ (∃ u v : ℕ, 610 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 610 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 610 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 23, by decide⟩ hs
private theorem exists_611 (hs : ¬ (∃ u v : ℕ, 611 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 611 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 611 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 46, 15, by decide⟩ hb
private theorem exists_612 (hs : ¬ (∃ u v : ℕ, 612 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 612 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 612 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 24, by decide⟩ hs
private theorem exists_613 (hs : ¬ (∃ u v : ℕ, 613 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 613 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 613 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 18, by decide⟩ hs
private theorem exists_614 (hs : ¬ (∃ u v : ℕ, 614 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 614 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 614 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 36, 15, by decide⟩ hb
private theorem exists_615 (hs : ¬ (∃ u v : ℕ, 615 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 615 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 615 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 47, 81, by decide⟩ hb
private theorem exists_616 (hs : ¬ (∃ u v : ℕ, 616 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 616 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 616 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 37, 17, by decide⟩ hb
private theorem exists_617 (hs : ¬ (∃ u v : ℕ, 617 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 617 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 617 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 19, by decide⟩ hs
private theorem exists_618 (hs : ¬ (∃ u v : ℕ, 618 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 618 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 618 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨32, 38, 15, by decide⟩ hb
private theorem exists_619 (hs : ¬ (∃ u v : ℕ, 619 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 619 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 619 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 49, 47, by decide⟩ hb
private theorem exists_620 (hs : ¬ (∃ u v : ℕ, 620 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 620 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 620 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 43, 17, by decide⟩ hb
private theorem exists_621 (hs : ¬ (∃ u v : ℕ, 621 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 621 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 621 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 42, 95, by decide⟩ hb
private theorem exists_622 (hs : ¬ (∃ u v : ℕ, 622 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 622 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 622 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 49, 17, by decide⟩ hb
private theorem exists_623 (hs : ¬ (∃ u v : ℕ, 623 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 623 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 623 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 49, 31, by decide⟩ hb
private theorem exists_624 (hs : ¬ (∃ u v : ℕ, 624 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 624 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 624 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 49, 33, by decide⟩ hb
private theorem exists_625 (hs : ¬ (∃ u v : ℕ, 625 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 625 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 625 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 25, by decide⟩ hs
private theorem exists_626 (hs : ¬ (∃ u v : ℕ, 626 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 626 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 626 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 25, by decide⟩ hs
private theorem exists_627 (hs : ¬ (∃ u v : ℕ, 627 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 627 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 627 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 50, 15, by decide⟩ hb
private theorem exists_628 (hs : ¬ (∃ u v : ℕ, 628 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 628 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 628 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 22, by decide⟩ hs
private theorem exists_629 (hs : ¬ (∃ u v : ℕ, 629 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 629 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 629 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 25, by decide⟩ hs
private theorem exists_630 (hs : ¬ (∃ u v : ℕ, 630 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 630 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 630 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 50, 15, by decide⟩ hb
private theorem exists_631 (hs : ¬ (∃ u v : ℕ, 631 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 631 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 631 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 42, 33, by decide⟩ hb
private theorem exists_632 (hs : ¬ (∃ u v : ℕ, 632 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 632 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 632 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 49, 17, by decide⟩ hb
private theorem exists_633 (hs : ¬ (∃ u v : ℕ, 633 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 633 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 633 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 50, 33, by decide⟩ hb
private theorem exists_634 (hs : ¬ (∃ u v : ℕ, 634 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 634 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 634 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 25, by decide⟩ hs
private theorem exists_635 (hs : ¬ (∃ u v : ℕ, 635 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 635 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 635 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 50, 15, by decide⟩ hb
private theorem exists_636 (hs : ¬ (∃ u v : ℕ, 636 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 636 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 636 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 42, 143, by decide⟩ hb
private theorem exists_637 (hs : ¬ (∃ u v : ℕ, 637 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 637 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 637 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 21, by decide⟩ hs
private theorem exists_638 (hs : ¬ (∃ u v : ℕ, 638 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 638 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 638 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 42, 15, by decide⟩ hb
private theorem exists_639 (hs : ¬ (∃ u v : ℕ, 639 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 639 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 639 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 48, 31, by decide⟩ hb
private theorem exists_640 (hs : ¬ (∃ u v : ℕ, 640 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 640 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 640 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 24, by decide⟩ hs
private theorem exists_641 (hs : ¬ (∃ u v : ℕ, 641 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 641 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 641 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 25, by decide⟩ hs
private theorem exists_642 (hs : ¬ (∃ u v : ℕ, 642 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 642 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 642 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 50, 15, by decide⟩ hb
private theorem exists_643 (hs : ¬ (∃ u v : ℕ, 643 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 643 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 643 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 49, 31, by decide⟩ hb
private theorem exists_644 (hs : ¬ (∃ u v : ℕ, 644 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 644 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 644 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 49, 17, by decide⟩ hb
private theorem exists_645 (hs : ¬ (∃ u v : ℕ, 645 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 645 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 645 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 50, 33, by decide⟩ hb
private theorem exists_646 (hs : ¬ (∃ u v : ℕ, 646 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 646 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 646 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 43, 17, by decide⟩ hb
private theorem exists_647 (hs : ¬ (∃ u v : ℕ, 647 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 647 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 647 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 44, 31, by decide⟩ hb
private theorem exists_648 (hs : ¬ (∃ u v : ℕ, 648 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 648 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 648 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 18, by decide⟩ hs
private theorem exists_649 (hs : ¬ (∃ u v : ℕ, 649 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 649 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 649 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 36, 15, by decide⟩ hb
private theorem exists_650 (hs : ¬ (∃ u v : ℕ, 650 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 650 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 650 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 25, by decide⟩ hs
private theorem exists_651 (hs : ¬ (∃ u v : ℕ, 651 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 651 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 651 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 50, 15, by decide⟩ hb
private theorem exists_652 (hs : ¬ (∃ u v : ℕ, 652 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 652 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 652 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 51, 17, by decide⟩ hb
private theorem exists_653 (hs : ¬ (∃ u v : ℕ, 653 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 653 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 653 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 22, by decide⟩ hs
private theorem exists_654 (hs : ¬ (∃ u v : ℕ, 654 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 654 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 654 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 44, 15, by decide⟩ hb
private theorem exists_655 (hs : ¬ (∃ u v : ℕ, 655 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 655 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 655 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 48, 31, by decide⟩ hb
private theorem exists_656 (hs : ¬ (∃ u v : ℕ, 656 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 656 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 656 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 20, by decide⟩ hs
private theorem exists_657 (hs : ¬ (∃ u v : ℕ, 657 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 657 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 657 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 24, by decide⟩ hs
private theorem exists_658 (hs : ¬ (∃ u v : ℕ, 658 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 658 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 658 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 48, 15, by decide⟩ hb
private theorem exists_659 (hs : ¬ (∃ u v : ℕ, 659 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 659 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 659 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 47, 31, by decide⟩ hb
private theorem exists_660 (hs : ¬ (∃ u v : ℕ, 660 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 660 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 660 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 47, 33, by decide⟩ hb
private theorem exists_661 (hs : ¬ (∃ u v : ℕ, 661 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 661 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 661 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 25, by decide⟩ hs
private theorem exists_662 (hs : ¬ (∃ u v : ℕ, 662 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 662 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 662 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 50, 15, by decide⟩ hb
private theorem exists_663 (hs : ¬ (∃ u v : ℕ, 663 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 663 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 663 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 50, 33, by decide⟩ hb
private theorem exists_664 (hs : ¬ (∃ u v : ℕ, 664 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 664 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 664 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 51, 17, by decide⟩ hb
private theorem exists_665 (hs : ¬ (∃ u v : ℕ, 665 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 665 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 665 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 43, 31, by decide⟩ hb
private theorem exists_666 (hs : ¬ (∃ u v : ℕ, 666 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 666 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 666 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 21, by decide⟩ hs
private theorem exists_667 (hs : ¬ (∃ u v : ℕ, 667 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 667 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 667 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 42, 15, by decide⟩ hb
private theorem exists_668 (hs : ¬ (∃ u v : ℕ, 668 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 668 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 668 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 46, 31, by decide⟩ hb
private theorem exists_669 (hs : ¬ (∃ u v : ℕ, 669 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 669 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 669 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 46, 33, by decide⟩ hb
private theorem exists_670 (hs : ¬ (∃ u v : ℕ, 670 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 670 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 670 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 49, 95, by decide⟩ hb
private theorem exists_671 (hs : ¬ (∃ u v : ℕ, 671 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 671 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 671 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 49, 31, by decide⟩ hb
private theorem exists_672 (hs : ¬ (∃ u v : ℕ, 672 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 672 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 672 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 51, 17, by decide⟩ hb
private theorem exists_673 (hs : ¬ (∃ u v : ℕ, 673 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 673 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 673 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 23, by decide⟩ hs
private theorem exists_674 (hs : ¬ (∃ u v : ℕ, 674 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 674 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 674 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 25, by decide⟩ hs
private theorem exists_675 (hs : ¬ (∃ u v : ℕ, 675 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 675 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 675 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 50, 15, by decide⟩ hb
private theorem exists_676 (hs : ¬ (∃ u v : ℕ, 676 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 676 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 676 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 26, by decide⟩ hs
private theorem exists_677 (hs : ¬ (∃ u v : ℕ, 677 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 677 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 677 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 26, by decide⟩ hs
private theorem exists_678 (hs : ¬ (∃ u v : ℕ, 678 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 678 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 678 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 52, 15, by decide⟩ hb
private theorem exists_679 (hs : ¬ (∃ u v : ℕ, 679 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 679 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 679 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨33, 40, 31, by decide⟩ hb
private theorem exists_680 (hs : ¬ (∃ u v : ℕ, 680 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 680 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 680 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 26, by decide⟩ hs
private theorem exists_681 (hs : ¬ (∃ u v : ℕ, 681 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 681 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 681 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 52, 15, by decide⟩ hb
private theorem exists_682 (hs : ¬ (∃ u v : ℕ, 682 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 682 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 682 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 51, 17, by decide⟩ hb
private theorem exists_683 (hs : ¬ (∃ u v : ℕ, 683 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 683 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 683 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 52, 31, by decide⟩ hb
private theorem exists_684 (hs : ¬ (∃ u v : ℕ, 684 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 684 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 684 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 52, 33, by decide⟩ hb
private theorem exists_685 (hs : ¬ (∃ u v : ℕ, 685 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 685 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 685 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 26, by decide⟩ hs
private theorem exists_686 (hs : ¬ (∃ u v : ℕ, 686 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 686 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 686 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 52, 15, by decide⟩ hb
private theorem exists_687 (hs : ¬ (∃ u v : ℕ, 687 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 687 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 687 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 51, 47, by decide⟩ hb
private theorem exists_688 (hs : ¬ (∃ u v : ℕ, 688 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 688 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 688 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 39, 17, by decide⟩ hb
private theorem exists_689 (hs : ¬ (∃ u v : ℕ, 689 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 689 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 689 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 25, by decide⟩ hs
private theorem exists_690 (hs : ¬ (∃ u v : ℕ, 690 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 690 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 690 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 50, 15, by decide⟩ hb
private theorem exists_691 (hs : ¬ (∃ u v : ℕ, 691 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 691 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 691 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 46, 49, by decide⟩ hb
private theorem exists_692 (hs : ¬ (∃ u v : ℕ, 692 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 692 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 692 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 26, by decide⟩ hs
private theorem exists_693 (hs : ¬ (∃ u v : ℕ, 693 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 693 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 693 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 52, 15, by decide⟩ hb
private theorem exists_694 (hs : ¬ (∃ u v : ℕ, 694 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 694 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 694 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 51, 17, by decide⟩ hb
private theorem exists_695 (hs : ¬ (∃ u v : ℕ, 695 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 695 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 695 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 52, 31, by decide⟩ hb
private theorem exists_696 (hs : ¬ (∃ u v : ℕ, 696 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 696 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 696 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 52, 33, by decide⟩ hb
private theorem exists_697 (hs : ¬ (∃ u v : ℕ, 697 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 697 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 697 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 24, by decide⟩ hs
private theorem exists_698 (hs : ¬ (∃ u v : ℕ, 698 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 698 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 698 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 23, by decide⟩ hs
private theorem exists_699 (hs : ¬ (∃ u v : ℕ, 699 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 699 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 699 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 46, 15, by decide⟩ hb
private theorem exists_700 (hs : ¬ (∃ u v : ℕ, 700 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 700 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 700 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 36, 95, by decide⟩ hb
private theorem exists_701 (hs : ¬ (∃ u v : ℕ, 701 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 701 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 701 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 26, by decide⟩ hs
private theorem exists_702 (hs : ¬ (∃ u v : ℕ, 702 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 702 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 702 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 52, 15, by decide⟩ hb
private theorem exists_703 (hs : ¬ (∃ u v : ℕ, 703 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 703 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 703 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 52, 31, by decide⟩ hb
private theorem exists_704 (hs : ¬ (∃ u v : ℕ, 704 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 704 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 704 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 53, 17, by decide⟩ hb
private theorem exists_705 (hs : ¬ (∃ u v : ℕ, 705 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 705 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 705 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 50, 33, by decide⟩ hb
private theorem exists_706 (hs : ¬ (∃ u v : ℕ, 706 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 706 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 706 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 25, by decide⟩ hs
private theorem exists_707 (hs : ¬ (∃ u v : ℕ, 707 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 707 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 707 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 50, 15, by decide⟩ hb
private theorem exists_708 (hs : ¬ (∃ u v : ℕ, 708 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 708 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 708 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 51, 17, by decide⟩ hb
private theorem exists_709 (hs : ¬ (∃ u v : ℕ, 709 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 709 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 709 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 22, by decide⟩ hs
private theorem exists_710 (hs : ¬ (∃ u v : ℕ, 710 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 710 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 710 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨30, 44, 15, by decide⟩ hb
private theorem exists_711 (hs : ¬ (∃ u v : ℕ, 711 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 711 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 711 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨36, 39, 31, by decide⟩ hb
private theorem exists_712 (hs : ¬ (∃ u v : ℕ, 712 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 712 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 712 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 26, by decide⟩ hs
private theorem exists_713 (hs : ¬ (∃ u v : ℕ, 713 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 713 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 713 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 52, 15, by decide⟩ hb
private theorem exists_714 (hs : ¬ (∃ u v : ℕ, 714 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 714 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 714 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 53, 33, by decide⟩ hb
private theorem exists_715 (hs : ¬ (∃ u v : ℕ, 715 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 715 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 715 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 48, 31, by decide⟩ hb
private theorem exists_716 (hs : ¬ (∃ u v : ℕ, 716 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 716 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 716 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 53, 17, by decide⟩ hb
private theorem exists_717 (hs : ¬ (∃ u v : ℕ, 717 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 717 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 717 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨34, 41, 33, by decide⟩ hb
private theorem exists_718 (hs : ¬ (∃ u v : ℕ, 718 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 718 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 718 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨29, 45, 17, by decide⟩ hb
private theorem exists_719 (hs : ¬ (∃ u v : ℕ, 719 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 719 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 719 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 53, 33, by decide⟩ hb
private theorem exists_720 (hs : ¬ (∃ u v : ℕ, 720 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 720 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 720 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 24, by decide⟩ hs
private theorem exists_721 (hs : ¬ (∃ u v : ℕ, 721 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 721 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 721 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 48, 15, by decide⟩ hb
private theorem exists_722 (hs : ¬ (∃ u v : ℕ, 722 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 722 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 722 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 19, by decide⟩ hs
private theorem exists_723 (hs : ¬ (∃ u v : ℕ, 723 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 723 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 723 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨38, 38, 15, by decide⟩ hb
private theorem exists_724 (hs : ¬ (∃ u v : ℕ, 724 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 724 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 724 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 20, by decide⟩ hs
private theorem exists_725 (hs : ¬ (∃ u v : ℕ, 725 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 725 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 725 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 26, by decide⟩ hs
private theorem exists_726 (hs : ¬ (∃ u v : ℕ, 726 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 726 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 726 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 52, 15, by decide⟩ hb
private theorem exists_727 (hs : ¬ (∃ u v : ℕ, 727 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 727 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 727 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 49, 47, by decide⟩ hb
private theorem exists_728 (hs : ¬ (∃ u v : ℕ, 728 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 728 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 728 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 41, 17, by decide⟩ hb
private theorem exists_729 (hs : ¬ (∃ u v : ℕ, 729 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 729 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 729 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 27, by decide⟩ hs
private theorem exists_730 (hs : ¬ (∃ u v : ℕ, 730 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 730 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 730 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 27, by decide⟩ hs
private theorem exists_731 (hs : ¬ (∃ u v : ℕ, 731 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 731 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 731 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 54, 15, by decide⟩ hb
private theorem exists_732 (hs : ¬ (∃ u v : ℕ, 732 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 732 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 732 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨31, 44, 33, by decide⟩ hb
private theorem exists_733 (hs : ¬ (∃ u v : ℕ, 733 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 733 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 733 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 27, by decide⟩ hs
private theorem exists_734 (hs : ¬ (∃ u v : ℕ, 734 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 734 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 734 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 54, 15, by decide⟩ hb
private theorem exists_735 (hs : ¬ (∃ u v : ℕ, 735 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 735 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 735 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 53, 33, by decide⟩ hb
private theorem exists_736 (hs : ¬ (∃ u v : ℕ, 736 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 736 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 736 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 47, 17, by decide⟩ hb
private theorem exists_737 (hs : ¬ (∃ u v : ℕ, 737 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 737 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 737 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 54, 33, by decide⟩ hb
private theorem exists_738 (hs : ¬ (∃ u v : ℕ, 738 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 738 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 738 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 27, by decide⟩ hs
private theorem exists_739 (hs : ¬ (∃ u v : ℕ, 739 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 739 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 739 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 54, 15, by decide⟩ hb
private theorem exists_740 (hs : ¬ (∃ u v : ℕ, 740 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 740 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 740 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 26, by decide⟩ hs
private theorem exists_741 (hs : ¬ (∃ u v : ℕ, 741 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 741 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 741 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 52, 15, by decide⟩ hb
private theorem exists_742 (hs : ¬ (∃ u v : ℕ, 742 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 742 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 742 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 51, 17, by decide⟩ hb
private theorem exists_743 (hs : ¬ (∃ u v : ℕ, 743 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 743 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 743 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 54, 33, by decide⟩ hb
private theorem exists_744 (hs : ¬ (∃ u v : ℕ, 744 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 744 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 744 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨35, 37, 111, by decide⟩ hb
private theorem exists_745 (hs : ¬ (∃ u v : ℕ, 745 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 745 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 745 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 27, by decide⟩ hs
private theorem exists_746 (hs : ¬ (∃ u v : ℕ, 746 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 746 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 746 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 25, by decide⟩ hs
private theorem exists_747 (hs : ¬ (∃ u v : ℕ, 747 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 747 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 747 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 50, 15, by decide⟩ hb
private theorem exists_748 (hs : ¬ (∃ u v : ℕ, 748 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 748 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 748 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨31, 45, 17, by decide⟩ hb
private theorem exists_749 (hs : ¬ (∃ u v : ℕ, 749 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 749 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 749 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 40, 31, by decide⟩ hb
private theorem exists_750 (hs : ¬ (∃ u v : ℕ, 750 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 750 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 750 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨37, 40, 33, by decide⟩ hb

private theorem block_601_625 (b : ℕ) (hlo : 601 ≤ b) (hhi : b ≤ 625) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (b : ℕ) (hlo : 626 ≤ b) (hhi : b ≤ 650) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
private theorem block_651_675 (b : ℕ) (hlo : 651 ≤ b) (hhi : b ≤ 675) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (b : ℕ) (hlo : 676 ≤ b) (hhi : b ≤ 700) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (b : ℕ) (hlo : 701 ≤ b) (hhi : b ≤ 725) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (b : ℕ) (hlo : 726 ≤ b) (hhi : b ≤ 750) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1

private theorem of_range (b : ℕ) (hlo : 601 ≤ b) (hN : b ≤ 750) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 626 with h626 | h626
  · exact block_601_625 b hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge b 651 with h651 | h651
  · exact block_626_650 b h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge b 676 with h676 | h676
  · exact block_651_675 b h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge b 701 with h701 | h701
  · exact block_676_700 b h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge b 726 with h726 | h726
  · exact block_701_725 b h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 b h726 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 600 < b → b ≤ 750 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 750 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 601 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 750
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
