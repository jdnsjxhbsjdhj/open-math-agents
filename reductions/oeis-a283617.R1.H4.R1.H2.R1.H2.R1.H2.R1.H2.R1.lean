import OMAReductions.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283617.R1.H4.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (hc : 601%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=601) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=601) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=601 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_602 (hc : 602%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=602) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=602) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=602 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_603 (hc : 603%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=603) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=603) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=603 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_604 (hc : 604%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=604) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=604) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=604 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_605 (hc : 605%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=605) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=605) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=605 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_606 (hc : 606%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=606) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=606) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=606 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨7, 19, by norm_num, by norm_num⟩ h5
private theorem exists_607 (hc : 607%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=607) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=607) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=607 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_608 (hc : 608%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=608) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=608) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=608 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_609 (hc : 609%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=609) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=609) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=609 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_610 (hc : 610%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=610) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=610) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=610 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_611 (hc : 611%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=611) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=611) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=611 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_612 (hc : 612%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=612) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=612) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=612 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_613 (hc : 613%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=613) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=613) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=613 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_614 (hc : 614%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=614) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=614) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=614 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_615 (hc : 615%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=615) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=615) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=615 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_616 (hc : 616%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=616) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=616) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=616 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_617 (hc : 617%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=617) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=617) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=617 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_618 (hc : 618%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=618) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=618) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=618 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_619 (hc : 619%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=619) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=619) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=619 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_620 (hc : 620%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=620) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=620) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=620 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_621 (hc : 621%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=621) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=621) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=621 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_622 (hc : 622%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=622) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=622) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=622 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-23 : ℤ), 5, 8, 2, (-4 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hc : 623%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=623) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=623) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=623 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_624 (hc : 624%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=624) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=624) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=624 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_625 (hc : 625%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=625) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=625) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=625 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_626 (hc : 626%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=626) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=626) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=626 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_627 (hc : 627%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=627) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=627) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=627 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_628 (hc : 628%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=628) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=628) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=628 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_629 (hc : 629%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=629) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=629) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=629 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_630 (hc : 630%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=630) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=630) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=630 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_631 (hc : 631%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=631) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=631) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=631 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_632 (hc : 632%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=632) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=632) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=632 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_633 (hc : 633%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=633) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=633) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=633 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_634 (hc : 634%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=634) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=634) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=634 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_635 (hc : 635%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=635) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=635) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=635 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_636 (hc : 636%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=636) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=636) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=636 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_637 (hc : 637%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=637) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=637) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=637 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_638 (hc : 638%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=638) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=638) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=638 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-21 : ℤ), 0, 14, 1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hc : 639%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=639) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=639) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=639 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_640 (hc : 640%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=640) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=640) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=640 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_641 (hc : 641%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=641) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=641) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=641 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_642 (hc : 642%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=642) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=642) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=642 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_643 (hc : 643%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=643) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=643) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=643 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_644 (hc : 644%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=644) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=644) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=644 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_645 (hc : 645%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=645) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=645) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=645 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_646 (hc : 646%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=646) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=646) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=646 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_647 (hc : 647%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=647) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=647) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=647 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_648 (hc : 648%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=648) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=648) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=648 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_649 (hc : 649%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=649) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=649) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=649 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_650 (hc : 650%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=650) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=650) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=650 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_651 (hc : 651%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=651) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=651) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=651 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_652 (hc : 652%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=652) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=652) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=652 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_653 (hc : 653%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=653) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=653) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=653 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_654 (hc : 654%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=654) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=654) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=654 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨5, 23, by norm_num, by norm_num⟩ h5
private theorem exists_655 (hc : 655%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=655) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=655) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=655 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_656 (hc : 656%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=656) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=656) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=656 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_657 (hc : 657%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=657) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=657) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=657 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_658 (hc : 658%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=658) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=658) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=658 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_659 (hc : 659%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=659) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=659) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=659 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_660 (hc : 660%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=660) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=660) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=660 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_661 (hc : 661%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=661) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=661) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=661 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_662 (hc : 662%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=662) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=662) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=662 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_663 (hc : 663%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=663) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=663) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=663 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_664 (hc : 664%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=664) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=664) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=664 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_665 (hc : 665%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=665) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=665) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=665 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_666 (hc : 666%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=666) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=666) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=666 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_667 (hc : 667%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=667) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=667) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=667 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_668 (hc : 668%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=668) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=668) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=668 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_669 (hc : 669%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=669) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=669) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=669 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_670 (hc : 670%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=670) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=670) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=670 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 25, by norm_num, by norm_num⟩ h5
private theorem exists_671 (hc : 671%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=671) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=671) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=671 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_672 (hc : 672%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=672) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=672) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=672 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_673 (hc : 673%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=673) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=673) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=673 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_674 (hc : 674%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=674) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=674) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=674 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_675 (hc : 675%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=675) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=675) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=675 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_676 (hc : 676%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=676) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=676) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=676 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_677 (hc : 677%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=677) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=677) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=677 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_678 (hc : 678%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=678) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=678) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=678 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_679 (hc : 679%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=679) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=679) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=679 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_680 (hc : 680%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=680) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=680) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=680 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_681 (hc : 681%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=681) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=681) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=681 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_682 (hc : 682%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=682) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=682) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=682 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_683 (hc : 683%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=683) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=683) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=683 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_684 (hc : 684%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=684) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=684) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=684 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_685 (hc : 685%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=685) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=685) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=685 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_686 (hc : 686%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=686) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=686) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=686 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨7, 21, by norm_num, by norm_num⟩ h5
private theorem exists_687 (hc : 687%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=687) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=687) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=687 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_688 (hc : 688%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=688) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=688) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=688 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_689 (hc : 689%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=689) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=689) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=689 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_690 (hc : 690%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=690) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=690) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=690 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_691 (hc : 691%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=691) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=691) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=691 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_692 (hc : 692%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=692) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=692) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=692 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_693 (hc : 693%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=693) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=693) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=693 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_694 (hc : 694%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=694) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=694) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=694 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_695 (hc : 695%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=695) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=695) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=695 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_696 (hc : 696%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=696) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=696) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=696 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_697 (hc : 697%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=697) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=697) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=697 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_698 (hc : 698%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=698) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=698) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=698 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_699 (hc : 699%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=699) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=699) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=699 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_700 (hc : 700%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=700) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=700) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=700 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_701 (hc : 701%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=701) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=701) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=701 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_702 (hc : 702%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=702) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=702) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=702 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-18 : ℤ), 12, 15, 3, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hc : 703%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=703) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=703) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=703 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_704 (hc : 704%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=704) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=704) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=704 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_705 (hc : 705%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=705) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=705) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=705 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_706 (hc : 706%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=706) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=706) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=706 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_707 (hc : 707%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=707) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=707) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=707 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_708 (hc : 708%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=708) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=708) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=708 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_709 (hc : 709%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=709) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=709) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=709 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_710 (hc : 710%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=710) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=710) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=710 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_711 (hc : 711%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=711) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=711) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=711 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_712 (hc : 712%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=712) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=712) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=712 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_713 (hc : 713%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=713) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=713) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=713 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_714 (hc : 714%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=714) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=714) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=714 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_715 (hc : 715%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=715) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=715) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=715 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_716 (hc : 716%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=716) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=716) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=716 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_717 (hc : 717%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=717) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=717) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=717 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_718 (hc : 718%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=718) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=718) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=718 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-18 : ℤ), 12, 15, 5, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hc : 719%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=719) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=719) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=719 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_720 (hc : 720%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=720) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=720) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=720 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_721 (hc : 721%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=721) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=721) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=721 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_722 (hc : 722%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=722) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=722) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=722 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_723 (hc : 723%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=723) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=723) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=723 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_724 (hc : 724%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=724) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=724) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=724 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_725 (hc : 725%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=725) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=725) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=725 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_726 (hc : 726%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=726) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=726) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=726 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_727 (hc : 727%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=727) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=727) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=727 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_728 (hc : 728%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=728) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=728) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=728 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_729 (hc : 729%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=729) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=729) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=729 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_730 (hc : 730%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=730) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=730) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=730 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_731 (hc : 731%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=731) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=731) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=731 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_732 (hc : 732%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=732) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=732) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=732 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_733 (hc : 733%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=733) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=733) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=733 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_734 (hc : 734%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=734) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=734) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=734 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 27, by norm_num, by norm_num⟩ h5
private theorem exists_735 (hc : 735%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=735) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=735) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=735 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_736 (hc : 736%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=736) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=736) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=736 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_737 (hc : 737%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=737) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=737) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=737 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_738 (hc : 738%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=738) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=738) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=738 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_739 (hc : 739%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=739) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=739) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=739 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_740 (hc : 740%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=740) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=740) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=740 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_741 (hc : 741%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=741) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=741) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=741 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_742 (hc : 742%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=742) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=742) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=742 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_743 (hc : 743%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=743) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=743) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=743 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_744 (hc : 744%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=744) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=744) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=744 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_745 (hc : 745%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=745) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=745) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=745 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_746 (hc : 746%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=746) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=746) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=746 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_747 (hc : 747%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=747) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=747) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=747 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_748 (hc : 748%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=748) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=748) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=748 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_749 (hc : 749%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=749) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=749) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=749 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_750 (hc : 750%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=750) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=750) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=750 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨5, 25, by norm_num, by norm_num⟩ h5

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_601 h0 h1 h2
  · exact exists_602 h0 h1 h2
  · exact exists_603 h0 h1 h2
  · exact exists_604 h0 h1 h2
  · exact exists_605 h0 h1 h2
  · exact exists_606 h0 h1 h2
  · exact exists_607 h0 h1 h2
  · exact exists_608 h0 h1 h2
  · exact exists_609 h0 h1 h2
  · exact exists_610 h0 h1 h2
  · exact exists_611 h0 h1 h2
  · exact exists_612 h0 h1 h2
  · exact exists_613 h0 h1 h2
  · exact exists_614 h0 h1 h2
  · exact exists_615 h0 h1 h2
  · exact exists_616 h0 h1 h2
  · exact exists_617 h0 h1 h2
  · exact exists_618 h0 h1 h2
  · exact exists_619 h0 h1 h2
  · exact exists_620 h0 h1 h2
  · exact exists_621 h0 h1 h2
  · exact exists_622 h0 h1 h2
  · exact exists_623 h0 h1 h2
  · exact exists_624 h0 h1 h2
  · exact exists_625 h0 h1 h2
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_626 h0 h1 h2
  · exact exists_627 h0 h1 h2
  · exact exists_628 h0 h1 h2
  · exact exists_629 h0 h1 h2
  · exact exists_630 h0 h1 h2
  · exact exists_631 h0 h1 h2
  · exact exists_632 h0 h1 h2
  · exact exists_633 h0 h1 h2
  · exact exists_634 h0 h1 h2
  · exact exists_635 h0 h1 h2
  · exact exists_636 h0 h1 h2
  · exact exists_637 h0 h1 h2
  · exact exists_638 h0 h1 h2
  · exact exists_639 h0 h1 h2
  · exact exists_640 h0 h1 h2
  · exact exists_641 h0 h1 h2
  · exact exists_642 h0 h1 h2
  · exact exists_643 h0 h1 h2
  · exact exists_644 h0 h1 h2
  · exact exists_645 h0 h1 h2
  · exact exists_646 h0 h1 h2
  · exact exists_647 h0 h1 h2
  · exact exists_648 h0 h1 h2
  · exact exists_649 h0 h1 h2
  · exact exists_650 h0 h1 h2
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1 h2
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1 h2
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1 h2
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1 h2
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1 h2
  exact block_726_750 n h726 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

def H2 : Prop := ∀ n : ℕ, 750 < n → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
