import OMAReductions.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262357.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262357

private theorem exists_601 (hpos : 0<601) (h4 : ¬4∣601) (hc : (∀ u v : ℕ, 0<u → 601≠u^2+v^2 ∧ 601≠2*u^2+v^2 ∧ 601≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 601 w x y z :=
  have h := hc 5 24 (by decide)
  absurd rfl (h.1 : 601≠1*5^2+24^2)
private theorem exists_602 (hpos : 0<602) (h4 : ¬4∣602) (hc : (∀ u v : ℕ, 0<u → 602≠u^2+v^2 ∧ 602≠2*u^2+v^2 ∧ 602≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 602 w x y z :=
  ⟨3, 20, 12, 7, by unfold P; exact ⟨by norm_num, by norm_num, ⟨930, by norm_num⟩⟩⟩
private theorem exists_603 (hpos : 0<603) (h4 : ¬4∣603) (hc : (∀ u v : ℕ, 0<u → 603≠u^2+v^2 ∧ 603≠2*u^2+v^2 ∧ 603≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 603 w x y z :=
  have h := hc 9 21 (by decide)
  absurd rfl (h.2.1 : 603≠2*9^2+21^2)
private theorem exists_604 (hpos : 0<604) (h4 : ¬4∣604) (hc : (∀ u v : ℕ, 0<u → 604≠u^2+v^2 ∧ 604≠2*u^2+v^2 ∧ 604≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 604 w x y z :=
  absurd (by decide) h4
private theorem exists_605 (hpos : 0<605) (h4 : ¬4∣605) (hc : (∀ u v : ℕ, 0<u → 605≠u^2+v^2 ∧ 605≠2*u^2+v^2 ∧ 605≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 605 w x y z :=
  have h := hc 11 22 (by decide)
  absurd rfl (h.1 : 605≠1*11^2+22^2)
private theorem exists_606 (hpos : 0<606) (h4 : ¬4∣606) (hc : (∀ u v : ℕ, 0<u → 606≠u^2+v^2 ∧ 606≠2*u^2+v^2 ∧ 606≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 606 w x y z :=
  have h := hc 7 19 (by decide)
  absurd rfl (h.2.2 : 606≠5*7^2+19^2)
private theorem exists_607 (hpos : 0<607) (h4 : ¬4∣607) (hc : (∀ u v : ℕ, 0<u → 607≠u^2+v^2 ∧ 607≠2*u^2+v^2 ∧ 607≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 607 w x y z :=
  ⟨2, 17, 5, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨799, by norm_num⟩⟩⟩
private theorem exists_608 (hpos : 0<608) (h4 : ¬4∣608) (hc : (∀ u v : ℕ, 0<u → 608≠u^2+v^2 ∧ 608≠2*u^2+v^2 ∧ 608≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 608 w x y z :=
  absurd (by decide) h4
private theorem exists_609 (hpos : 0<609) (h4 : ¬4∣609) (hc : (∀ u v : ℕ, 0<u → 609≠u^2+v^2 ∧ 609≠2*u^2+v^2 ∧ 609≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 609 w x y z :=
  have h := hc 4 23 (by decide)
  absurd rfl (h.2.2 : 609≠5*4^2+23^2)
private theorem exists_610 (hpos : 0<610) (h4 : ¬4∣610) (hc : (∀ u v : ℕ, 0<u → 610≠u^2+v^2 ∧ 610≠2*u^2+v^2 ∧ 610≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 610 w x y z :=
  have h := hc 9 23 (by decide)
  absurd rfl (h.1 : 610≠1*9^2+23^2)
private theorem exists_611 (hpos : 0<611) (h4 : ¬4∣611) (hc : (∀ u v : ℕ, 0<u → 611≠u^2+v^2 ∧ 611≠2*u^2+v^2 ∧ 611≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 611 w x y z :=
  ⟨3, 16, 15, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1578, by norm_num⟩⟩⟩
private theorem exists_612 (hpos : 0<612) (h4 : ¬4∣612) (hc : (∀ u v : ℕ, 0<u → 612≠u^2+v^2 ∧ 612≠2*u^2+v^2 ∧ 612≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 612 w x y z :=
  absurd (by decide) h4
private theorem exists_613 (hpos : 0<613) (h4 : ¬4∣613) (hc : (∀ u v : ℕ, 0<u → 613≠u^2+v^2 ∧ 613≠2*u^2+v^2 ∧ 613≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 613 w x y z :=
  have h := hc 17 18 (by decide)
  absurd rfl (h.1 : 613≠1*17^2+18^2)
private theorem exists_614 (hpos : 0<614) (h4 : ¬4∣614) (hc : (∀ u v : ℕ, 0<u → 614≠u^2+v^2 ∧ 614≠2*u^2+v^2 ∧ 614≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 614 w x y z :=
  have h := hc 11 3 (by decide)
  absurd rfl (h.2.2 : 614≠5*11^2+3^2)
private theorem exists_615 (hpos : 0<615) (h4 : ¬4∣615) (hc : (∀ u v : ℕ, 0<u → 615≠u^2+v^2 ∧ 615≠2*u^2+v^2 ∧ 615≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 615 w x y z :=
  ⟨1, 11, 22, 3, by unfold P; exact ⟨by norm_num, by norm_num, ⟨801, by norm_num⟩⟩⟩
private theorem exists_616 (hpos : 0<616) (h4 : ¬4∣616) (hc : (∀ u v : ℕ, 0<u → 616≠u^2+v^2 ∧ 616≠2*u^2+v^2 ∧ 616≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 616 w x y z :=
  absurd (by decide) h4
private theorem exists_617 (hpos : 0<617) (h4 : ¬4∣617) (hc : (∀ u v : ℕ, 0<u → 617≠u^2+v^2 ∧ 617≠2*u^2+v^2 ∧ 617≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 617 w x y z :=
  have h := hc 14 15 (by decide)
  absurd rfl (h.2.1 : 617≠2*14^2+15^2)
private theorem exists_618 (hpos : 0<618) (h4 : ¬4∣618) (hc : (∀ u v : ℕ, 0<u → 618≠u^2+v^2 ∧ 618≠2*u^2+v^2 ∧ 618≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 618 w x y z :=
  ⟨1, 0, 19, 16, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2720, by norm_num⟩⟩⟩
private theorem exists_619 (hpos : 0<619) (h4 : ¬4∣619) (hc : (∀ u v : ℕ, 0<u → 619≠u^2+v^2 ∧ 619≠2*u^2+v^2 ∧ 619≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 619 w x y z :=
  have h := hc 15 13 (by decide)
  absurd rfl (h.2.1 : 619≠2*15^2+13^2)
private theorem exists_620 (hpos : 0<620) (h4 : ¬4∣620) (hc : (∀ u v : ℕ, 0<u → 620≠u^2+v^2 ∧ 620≠2*u^2+v^2 ∧ 620≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 620 w x y z :=
  absurd (by decide) h4
private theorem exists_621 (hpos : 0<621) (h4 : ¬4∣621) (hc : (∀ u v : ℕ, 0<u → 621≠u^2+v^2 ∧ 621≠2*u^2+v^2 ∧ 621≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 621 w x y z :=
  have h := hc 3 24 (by decide)
  absurd rfl (h.2.2 : 621≠5*3^2+24^2)
private theorem exists_622 (hpos : 0<622) (h4 : ¬4∣622) (hc : (∀ u v : ℕ, 0<u → 622≠u^2+v^2 ∧ 622≠2*u^2+v^2 ∧ 622≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 622 w x y z :=
  ⟨1, 4, 22, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2174, by norm_num⟩⟩⟩
private theorem exists_623 (hpos : 0<623) (h4 : ¬4∣623) (hc : (∀ u v : ℕ, 0<u → 623≠u^2+v^2 ∧ 623≠2*u^2+v^2 ∧ 623≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 623 w x y z :=
  ⟨3, 17, 6, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨969, by norm_num⟩⟩⟩
private theorem exists_624 (hpos : 0<624) (h4 : ¬4∣624) (hc : (∀ u v : ℕ, 0<u → 624≠u^2+v^2 ∧ 624≠2*u^2+v^2 ∧ 624≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 624 w x y z :=
  absurd (by decide) h4
private theorem exists_625 (hpos : 0<625) (h4 : ¬4∣625) (hc : (∀ u v : ℕ, 0<u → 625≠u^2+v^2 ∧ 625≠2*u^2+v^2 ∧ 625≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 625 w x y z :=
  have h := hc 7 24 (by decide)
  absurd rfl (h.1 : 625≠1*7^2+24^2)
private theorem exists_626 (hpos : 0<626) (h4 : ¬4∣626) (hc : (∀ u v : ℕ, 0<u → 626≠u^2+v^2 ∧ 626≠2*u^2+v^2 ∧ 626≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 626 w x y z :=
  have h := hc 1 25 (by decide)
  absurd rfl (h.1 : 626≠1*1^2+25^2)
private theorem exists_627 (hpos : 0<627) (h4 : ¬4∣627) (hc : (∀ u v : ℕ, 0<u → 627≠u^2+v^2 ∧ 627≠2*u^2+v^2 ∧ 627≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 627 w x y z :=
  have h := hc 1 25 (by decide)
  absurd rfl (h.2.1 : 627≠2*1^2+25^2)
private theorem exists_628 (hpos : 0<628) (h4 : ¬4∣628) (hc : (∀ u v : ℕ, 0<u → 628≠u^2+v^2 ∧ 628≠2*u^2+v^2 ∧ 628≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 628 w x y z :=
  absurd (by decide) h4
private theorem exists_629 (hpos : 0<629) (h4 : ¬4∣629) (hc : (∀ u v : ℕ, 0<u → 629≠u^2+v^2 ∧ 629≠2*u^2+v^2 ∧ 629≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 629 w x y z :=
  have h := hc 2 25 (by decide)
  absurd rfl (h.1 : 629≠1*2^2+25^2)
private theorem exists_630 (hpos : 0<630) (h4 : ¬4∣630) (hc : (∀ u v : ℕ, 0<u → 630≠u^2+v^2 ∧ 630≠2*u^2+v^2 ∧ 630≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 630 w x y z :=
  have h := hc 1 25 (by decide)
  absurd rfl (h.2.2 : 630≠5*1^2+25^2)
private theorem exists_631 (hpos : 0<631) (h4 : ¬4∣631) (hc : (∀ u v : ℕ, 0<u → 631≠u^2+v^2 ∧ 631≠2*u^2+v^2 ∧ 631≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 631 w x y z :=
  ⟨1, 1, 2, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨461, by norm_num⟩⟩⟩
private theorem exists_632 (hpos : 0<632) (h4 : ¬4∣632) (hc : (∀ u v : ℕ, 0<u → 632≠u^2+v^2 ∧ 632≠2*u^2+v^2 ∧ 632≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 632 w x y z :=
  absurd (by decide) h4
private theorem exists_633 (hpos : 0<633) (h4 : ¬4∣633) (hc : (∀ u v : ℕ, 0<u → 633≠u^2+v^2 ∧ 633≠2*u^2+v^2 ∧ 633≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 633 w x y z :=
  have h := hc 2 25 (by decide)
  absurd rfl (h.2.1 : 633≠2*2^2+25^2)
private theorem exists_634 (hpos : 0<634) (h4 : ¬4∣634) (hc : (∀ u v : ℕ, 0<u → 634≠u^2+v^2 ∧ 634≠2*u^2+v^2 ∧ 634≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 634 w x y z :=
  have h := hc 3 25 (by decide)
  absurd rfl (h.1 : 634≠1*3^2+25^2)
private theorem exists_635 (hpos : 0<635) (h4 : ¬4∣635) (hc : (∀ u v : ℕ, 0<u → 635≠u^2+v^2 ∧ 635≠2*u^2+v^2 ∧ 635≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 635 w x y z :=
  ⟨1, 20, 3, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨430, by norm_num⟩⟩⟩
private theorem exists_636 (hpos : 0<636) (h4 : ¬4∣636) (hc : (∀ u v : ℕ, 0<u → 636≠u^2+v^2 ∧ 636≠2*u^2+v^2 ∧ 636≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 636 w x y z :=
  absurd (by decide) h4
private theorem exists_637 (hpos : 0<637) (h4 : ¬4∣637) (hc : (∀ u v : ℕ, 0<u → 637≠u^2+v^2 ∧ 637≠2*u^2+v^2 ∧ 637≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 637 w x y z :=
  have h := hc 14 21 (by decide)
  absurd rfl (h.1 : 637≠1*14^2+21^2)
private theorem exists_638 (hpos : 0<638) (h4 : ¬4∣638) (hc : (∀ u v : ℕ, 0<u → 638≠u^2+v^2 ∧ 638≠2*u^2+v^2 ∧ 638≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 638 w x y z :=
  ⟨2, 25, 3, 0, by unfold P; exact ⟨by norm_num, by norm_num, ⟨175, by norm_num⟩⟩⟩
private theorem exists_639 (hpos : 0<639) (h4 : ¬4∣639) (hc : (∀ u v : ℕ, 0<u → 639≠u^2+v^2 ∧ 639≠2*u^2+v^2 ∧ 639≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 639 w x y z :=
  ⟨3, 15, 18, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1575, by norm_num⟩⟩⟩
private theorem exists_640 (hpos : 0<640) (h4 : ¬4∣640) (hc : (∀ u v : ℕ, 0<u → 640≠u^2+v^2 ∧ 640≠2*u^2+v^2 ∧ 640≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 640 w x y z :=
  absurd (by decide) h4
private theorem exists_641 (hpos : 0<641) (h4 : ¬4∣641) (hc : (∀ u v : ℕ, 0<u → 641≠u^2+v^2 ∧ 641≠2*u^2+v^2 ∧ 641≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 641 w x y z :=
  have h := hc 4 25 (by decide)
  absurd rfl (h.1 : 641≠1*4^2+25^2)
private theorem exists_642 (hpos : 0<642) (h4 : ¬4∣642) (hc : (∀ u v : ℕ, 0<u → 642≠u^2+v^2 ∧ 642≠2*u^2+v^2 ∧ 642≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 642 w x y z :=
  have h := hc 11 20 (by decide)
  absurd rfl (h.2.1 : 642≠2*11^2+20^2)
private theorem exists_643 (hpos : 0<643) (h4 : ¬4∣643) (hc : (∀ u v : ℕ, 0<u → 643≠u^2+v^2 ∧ 643≠2*u^2+v^2 ∧ 643≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 643 w x y z :=
  have h := hc 3 25 (by decide)
  absurd rfl (h.2.1 : 643≠2*3^2+25^2)
private theorem exists_644 (hpos : 0<644) (h4 : ¬4∣644) (hc : (∀ u v : ℕ, 0<u → 644≠u^2+v^2 ∧ 644≠2*u^2+v^2 ∧ 644≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 644 w x y z :=
  absurd (by decide) h4
private theorem exists_645 (hpos : 0<645) (h4 : ¬4∣645) (hc : (∀ u v : ℕ, 0<u → 645≠u^2+v^2 ∧ 645≠2*u^2+v^2 ∧ 645≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 645 w x y z :=
  have h := hc 2 25 (by decide)
  absurd rfl (h.2.2 : 645≠5*2^2+25^2)
private theorem exists_646 (hpos : 0<646) (h4 : ¬4∣646) (hc : (∀ u v : ℕ, 0<u → 646≠u^2+v^2 ∧ 646≠2*u^2+v^2 ∧ 646≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 646 w x y z :=
  have h := hc 9 22 (by decide)
  absurd rfl (h.2.1 : 646≠2*9^2+22^2)
private theorem exists_647 (hpos : 0<647) (h4 : ¬4∣647) (hc : (∀ u v : ℕ, 0<u → 647≠u^2+v^2 ∧ 647≠2*u^2+v^2 ∧ 647≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 647 w x y z :=
  ⟨9, 11, 18, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1881, by norm_num⟩⟩⟩
private theorem exists_648 (hpos : 0<648) (h4 : ¬4∣648) (hc : (∀ u v : ℕ, 0<u → 648≠u^2+v^2 ∧ 648≠2*u^2+v^2 ∧ 648≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 648 w x y z :=
  absurd (by decide) h4
private theorem exists_649 (hpos : 0<649) (h4 : ¬4∣649) (hc : (∀ u v : ℕ, 0<u → 649≠u^2+v^2 ∧ 649≠2*u^2+v^2 ∧ 649≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 649 w x y z :=
  have h := hc 12 19 (by decide)
  absurd rfl (h.2.1 : 649≠2*12^2+19^2)
private theorem exists_650 (hpos : 0<650) (h4 : ¬4∣650) (hc : (∀ u v : ℕ, 0<u → 650≠u^2+v^2 ∧ 650≠2*u^2+v^2 ∧ 650≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 650 w x y z :=
  have h := hc 5 25 (by decide)
  absurd rfl (h.1 : 650≠1*5^2+25^2)
private theorem exists_651 (hpos : 0<651) (h4 : ¬4∣651) (hc : (∀ u v : ℕ, 0<u → 651≠u^2+v^2 ∧ 651≠2*u^2+v^2 ∧ 651≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 651 w x y z :=
  ⟨1, 0, 19, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2890, by norm_num⟩⟩⟩
private theorem exists_652 (hpos : 0<652) (h4 : ¬4∣652) (hc : (∀ u v : ℕ, 0<u → 652≠u^2+v^2 ∧ 652≠2*u^2+v^2 ∧ 652≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 652 w x y z :=
  absurd (by decide) h4
private theorem exists_653 (hpos : 0<653) (h4 : ¬4∣653) (hc : (∀ u v : ℕ, 0<u → 653≠u^2+v^2 ∧ 653≠2*u^2+v^2 ∧ 653≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 653 w x y z :=
  have h := hc 13 22 (by decide)
  absurd rfl (h.1 : 653≠1*13^2+22^2)
private theorem exists_654 (hpos : 0<654) (h4 : ¬4∣654) (hc : (∀ u v : ℕ, 0<u → 654≠u^2+v^2 ∧ 654≠2*u^2+v^2 ∧ 654≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 654 w x y z :=
  have h := hc 5 23 (by decide)
  absurd rfl (h.2.2 : 654≠5*5^2+23^2)
private theorem exists_655 (hpos : 0<655) (h4 : ¬4∣655) (hc : (∀ u v : ℕ, 0<u → 655≠u^2+v^2 ∧ 655≠2*u^2+v^2 ∧ 655≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 655 w x y z :=
  ⟨5, 23, 10, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨535, by norm_num⟩⟩⟩
private theorem exists_656 (hpos : 0<656) (h4 : ¬4∣656) (hc : (∀ u v : ℕ, 0<u → 656≠u^2+v^2 ∧ 656≠2*u^2+v^2 ∧ 656≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 656 w x y z :=
  absurd (by decide) h4
private theorem exists_657 (hpos : 0<657) (h4 : ¬4∣657) (hc : (∀ u v : ℕ, 0<u → 657≠u^2+v^2 ∧ 657≠2*u^2+v^2 ∧ 657≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 657 w x y z :=
  have h := hc 4 25 (by decide)
  absurd rfl (h.2.1 : 657≠2*4^2+25^2)
private theorem exists_658 (hpos : 0<658) (h4 : ¬4∣658) (hc : (∀ u v : ℕ, 0<u → 658≠u^2+v^2 ∧ 658≠2*u^2+v^2 ∧ 658≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 658 w x y z :=
  ⟨1, 20, 16, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨730, by norm_num⟩⟩⟩
private theorem exists_659 (hpos : 0<659) (h4 : ¬4∣659) (hc : (∀ u v : ℕ, 0<u → 659≠u^2+v^2 ∧ 659≠2*u^2+v^2 ∧ 659≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 659 w x y z :=
  have h := hc 17 9 (by decide)
  absurd rfl (h.2.1 : 659≠2*17^2+9^2)
private theorem exists_660 (hpos : 0<660) (h4 : ¬4∣660) (hc : (∀ u v : ℕ, 0<u → 660≠u^2+v^2 ∧ 660≠2*u^2+v^2 ∧ 660≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 660 w x y z :=
  absurd (by decide) h4
private theorem exists_661 (hpos : 0<661) (h4 : ¬4∣661) (hc : (∀ u v : ℕ, 0<u → 661≠u^2+v^2 ∧ 661≠2*u^2+v^2 ∧ 661≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 661 w x y z :=
  have h := hc 6 25 (by decide)
  absurd rfl (h.1 : 661≠1*6^2+25^2)
private theorem exists_662 (hpos : 0<662) (h4 : ¬4∣662) (hc : (∀ u v : ℕ, 0<u → 662≠u^2+v^2 ∧ 662≠2*u^2+v^2 ∧ 662≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 662 w x y z :=
  have h := hc 13 18 (by decide)
  absurd rfl (h.2.1 : 662≠2*13^2+18^2)
private theorem exists_663 (hpos : 0<663) (h4 : ¬4∣663) (hc : (∀ u v : ℕ, 0<u → 663≠u^2+v^2 ∧ 663≠2*u^2+v^2 ∧ 663≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 663 w x y z :=
  ⟨2, 25, 3, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨225, by norm_num⟩⟩⟩
private theorem exists_664 (hpos : 0<664) (h4 : ¬4∣664) (hc : (∀ u v : ℕ, 0<u → 664≠u^2+v^2 ∧ 664≠2*u^2+v^2 ∧ 664≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 664 w x y z :=
  absurd (by decide) h4
private theorem exists_665 (hpos : 0<665) (h4 : ¬4∣665) (hc : (∀ u v : ℕ, 0<u → 665≠u^2+v^2 ∧ 665≠2*u^2+v^2 ∧ 665≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 665 w x y z :=
  ⟨2, 16, 18, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1588, by norm_num⟩⟩⟩
private theorem exists_666 (hpos : 0<666) (h4 : ¬4∣666) (hc : (∀ u v : ℕ, 0<u → 666≠u^2+v^2 ∧ 666≠2*u^2+v^2 ∧ 666≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 666 w x y z :=
  have h := hc 15 21 (by decide)
  absurd rfl (h.1 : 666≠1*15^2+21^2)
private theorem exists_667 (hpos : 0<667) (h4 : ¬4∣667) (hc : (∀ u v : ℕ, 0<u → 667≠u^2+v^2 ∧ 667≠2*u^2+v^2 ∧ 667≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 667 w x y z :=
  ⟨1, 24, 3, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨294, by norm_num⟩⟩⟩
private theorem exists_668 (hpos : 0<668) (h4 : ¬4∣668) (hc : (∀ u v : ℕ, 0<u → 668≠u^2+v^2 ∧ 668≠2*u^2+v^2 ∧ 668≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 668 w x y z :=
  absurd (by decide) h4
private theorem exists_669 (hpos : 0<669) (h4 : ¬4∣669) (hc : (∀ u v : ℕ, 0<u → 669≠u^2+v^2 ∧ 669≠2*u^2+v^2 ∧ 669≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 669 w x y z :=
  have h := hc 10 13 (by decide)
  absurd rfl (h.2.2 : 669≠5*10^2+13^2)
private theorem exists_670 (hpos : 0<670) (h4 : ¬4∣670) (hc : (∀ u v : ℕ, 0<u → 670≠u^2+v^2 ∧ 670≠2*u^2+v^2 ∧ 670≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 670 w x y z :=
  have h := hc 3 25 (by decide)
  absurd rfl (h.2.2 : 670≠5*3^2+25^2)
private theorem exists_671 (hpos : 0<671) (h4 : ¬4∣671) (hc : (∀ u v : ℕ, 0<u → 671≠u^2+v^2 ∧ 671≠2*u^2+v^2 ∧ 671≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 671 w x y z :=
  ⟨3, 1, 6, 25, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1383, by norm_num⟩⟩⟩
private theorem exists_672 (hpos : 0<672) (h4 : ¬4∣672) (hc : (∀ u v : ℕ, 0<u → 672≠u^2+v^2 ∧ 672≠2*u^2+v^2 ∧ 672≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 672 w x y z :=
  absurd (by decide) h4
private theorem exists_673 (hpos : 0<673) (h4 : ¬4∣673) (hc : (∀ u v : ℕ, 0<u → 673≠u^2+v^2 ∧ 673≠2*u^2+v^2 ∧ 673≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 673 w x y z :=
  have h := hc 12 23 (by decide)
  absurd rfl (h.1 : 673≠1*12^2+23^2)
private theorem exists_674 (hpos : 0<674) (h4 : ¬4∣674) (hc : (∀ u v : ℕ, 0<u → 674≠u^2+v^2 ∧ 674≠2*u^2+v^2 ∧ 674≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 674 w x y z :=
  have h := hc 7 25 (by decide)
  absurd rfl (h.1 : 674≠1*7^2+25^2)
private theorem exists_675 (hpos : 0<675) (h4 : ¬4∣675) (hc : (∀ u v : ℕ, 0<u → 675≠u^2+v^2 ∧ 675≠2*u^2+v^2 ∧ 675≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 675 w x y z :=
  have h := hc 5 25 (by decide)
  absurd rfl (h.2.1 : 675≠2*5^2+25^2)
private theorem exists_676 (hpos : 0<676) (h4 : ¬4∣676) (hc : (∀ u v : ℕ, 0<u → 676≠u^2+v^2 ∧ 676≠2*u^2+v^2 ∧ 676≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 676 w x y z :=
  absurd (by decide) h4
private theorem exists_677 (hpos : 0<677) (h4 : ¬4∣677) (hc : (∀ u v : ℕ, 0<u → 677≠u^2+v^2 ∧ 677≠2*u^2+v^2 ∧ 677≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 677 w x y z :=
  have h := hc 1 26 (by decide)
  absurd rfl (h.1 : 677≠1*1^2+26^2)
private theorem exists_678 (hpos : 0<678) (h4 : ¬4∣678) (hc : (∀ u v : ℕ, 0<u → 678≠u^2+v^2 ∧ 678≠2*u^2+v^2 ∧ 678≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 678 w x y z :=
  have h := hc 1 26 (by decide)
  absurd rfl (h.2.1 : 678≠2*1^2+26^2)
private theorem exists_679 (hpos : 0<679) (h4 : ¬4∣679) (hc : (∀ u v : ℕ, 0<u → 679≠u^2+v^2 ∧ 679≠2*u^2+v^2 ∧ 679≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 679 w x y z :=
  ⟨2, 7, 25, 1, by unfold P; exact ⟨by norm_num, by norm_num, ⟨451, by norm_num⟩⟩⟩
private theorem exists_680 (hpos : 0<680) (h4 : ¬4∣680) (hc : (∀ u v : ℕ, 0<u → 680≠u^2+v^2 ∧ 680≠2*u^2+v^2 ∧ 680≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 680 w x y z :=
  absurd (by decide) h4
private theorem exists_681 (hpos : 0<681) (h4 : ¬4∣681) (hc : (∀ u v : ℕ, 0<u → 681≠u^2+v^2 ∧ 681≠2*u^2+v^2 ∧ 681≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 681 w x y z :=
  have h := hc 1 26 (by decide)
  absurd rfl (h.2.2 : 681≠5*1^2+26^2)
private theorem exists_682 (hpos : 0<682) (h4 : ¬4∣682) (hc : (∀ u v : ℕ, 0<u → 682≠u^2+v^2 ∧ 682≠2*u^2+v^2 ∧ 682≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 682 w x y z :=
  ⟨3, 9, 24, 4, by unfold P; exact ⟨by norm_num, by norm_num, ⟨987, by norm_num⟩⟩⟩
private theorem exists_683 (hpos : 0<683) (h4 : ¬4∣683) (hc : (∀ u v : ℕ, 0<u → 683≠u^2+v^2 ∧ 683≠2*u^2+v^2 ∧ 683≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 683 w x y z :=
  have h := hc 11 21 (by decide)
  absurd rfl (h.2.1 : 683≠2*11^2+21^2)
private theorem exists_684 (hpos : 0<684) (h4 : ¬4∣684) (hc : (∀ u v : ℕ, 0<u → 684≠u^2+v^2 ∧ 684≠2*u^2+v^2 ∧ 684≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 684 w x y z :=
  absurd (by decide) h4
private theorem exists_685 (hpos : 0<685) (h4 : ¬4∣685) (hc : (∀ u v : ℕ, 0<u → 685≠u^2+v^2 ∧ 685≠2*u^2+v^2 ∧ 685≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 685 w x y z :=
  have h := hc 3 26 (by decide)
  absurd rfl (h.1 : 685≠1*3^2+26^2)
private theorem exists_686 (hpos : 0<686) (h4 : ¬4∣686) (hc : (∀ u v : ℕ, 0<u → 686≠u^2+v^2 ∧ 686≠2*u^2+v^2 ∧ 686≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 686 w x y z :=
  have h := hc 7 21 (by decide)
  absurd rfl (h.2.2 : 686≠5*7^2+21^2)
private theorem exists_687 (hpos : 0<687) (h4 : ¬4∣687) (hc : (∀ u v : ℕ, 0<u → 687≠u^2+v^2 ∧ 687≠2*u^2+v^2 ∧ 687≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 687 w x y z :=
  ⟨6, 13, 19, 11, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1973, by norm_num⟩⟩⟩
private theorem exists_688 (hpos : 0<688) (h4 : ¬4∣688) (hc : (∀ u v : ℕ, 0<u → 688≠u^2+v^2 ∧ 688≠2*u^2+v^2 ∧ 688≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 688 w x y z :=
  absurd (by decide) h4
private theorem exists_689 (hpos : 0<689) (h4 : ¬4∣689) (hc : (∀ u v : ℕ, 0<u → 689≠u^2+v^2 ∧ 689≠2*u^2+v^2 ∧ 689≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 689 w x y z :=
  have h := hc 8 25 (by decide)
  absurd rfl (h.1 : 689≠1*8^2+25^2)
private theorem exists_690 (hpos : 0<690) (h4 : ¬4∣690) (hc : (∀ u v : ℕ, 0<u → 690≠u^2+v^2 ∧ 690≠2*u^2+v^2 ∧ 690≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 690 w x y z :=
  ⟨2, 3, 1, 26, by unfold P; exact ⟨by norm_num, by norm_num, ⟨329, by norm_num⟩⟩⟩
private theorem exists_691 (hpos : 0<691) (h4 : ¬4∣691) (hc : (∀ u v : ℕ, 0<u → 691≠u^2+v^2 ∧ 691≠2*u^2+v^2 ∧ 691≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 691 w x y z :=
  have h := hc 9 23 (by decide)
  absurd rfl (h.2.1 : 691≠2*9^2+23^2)
private theorem exists_692 (hpos : 0<692) (h4 : ¬4∣692) (hc : (∀ u v : ℕ, 0<u → 692≠u^2+v^2 ∧ 692≠2*u^2+v^2 ∧ 692≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 692 w x y z :=
  absurd (by decide) h4
private theorem exists_693 (hpos : 0<693) (h4 : ¬4∣693) (hc : (∀ u v : ℕ, 0<u → 693≠u^2+v^2 ∧ 693≠2*u^2+v^2 ∧ 693≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 693 w x y z :=
  ⟨1, 10, 4, 24, by unfold P; exact ⟨by norm_num, by norm_num, ⟨870, by norm_num⟩⟩⟩
private theorem exists_694 (hpos : 0<694) (h4 : ¬4∣694) (hc : (∀ u v : ℕ, 0<u → 694≠u^2+v^2 ∧ 694≠2*u^2+v^2 ∧ 694≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 694 w x y z :=
  have h := hc 3 26 (by decide)
  absurd rfl (h.2.1 : 694≠2*3^2+26^2)
private theorem exists_695 (hpos : 0<695) (h4 : ¬4∣695) (hc : (∀ u v : ℕ, 0<u → 695≠u^2+v^2 ∧ 695≠2*u^2+v^2 ∧ 695≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 695 w x y z :=
  ⟨1, 17, 18, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1603, by norm_num⟩⟩⟩
private theorem exists_696 (hpos : 0<696) (h4 : ¬4∣696) (hc : (∀ u v : ℕ, 0<u → 696≠u^2+v^2 ∧ 696≠2*u^2+v^2 ∧ 696≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 696 w x y z :=
  absurd (by decide) h4
private theorem exists_697 (hpos : 0<697) (h4 : ¬4∣697) (hc : (∀ u v : ℕ, 0<u → 697≠u^2+v^2 ∧ 697≠2*u^2+v^2 ∧ 697≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 697 w x y z :=
  have h := hc 6 25 (by decide)
  absurd rfl (h.2.1 : 697≠2*6^2+25^2)
private theorem exists_698 (hpos : 0<698) (h4 : ¬4∣698) (hc : (∀ u v : ℕ, 0<u → 698≠u^2+v^2 ∧ 698≠2*u^2+v^2 ∧ 698≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 698 w x y z :=
  have h := hc 13 23 (by decide)
  absurd rfl (h.1 : 698≠1*13^2+23^2)
private theorem exists_699 (hpos : 0<699) (h4 : ¬4∣699) (hc : (∀ u v : ℕ, 0<u → 699≠u^2+v^2 ∧ 699≠2*u^2+v^2 ∧ 699≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 699 w x y z :=
  have h := hc 13 19 (by decide)
  absurd rfl (h.2.1 : 699≠2*13^2+19^2)
private theorem exists_700 (hpos : 0<700) (h4 : ¬4∣700) (hc : (∀ u v : ℕ, 0<u → 700≠u^2+v^2 ∧ 700≠2*u^2+v^2 ∧ 700≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 700 w x y z :=
  absurd (by decide) h4
private theorem exists_701 (hpos : 0<701) (h4 : ¬4∣701) (hc : (∀ u v : ℕ, 0<u → 701≠u^2+v^2 ∧ 701≠2*u^2+v^2 ∧ 701≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 701 w x y z :=
  have h := hc 5 26 (by decide)
  absurd rfl (h.1 : 701≠1*5^2+26^2)
private theorem exists_702 (hpos : 0<702) (h4 : ¬4∣702) (hc : (∀ u v : ℕ, 0<u → 702≠u^2+v^2 ∧ 702≠2*u^2+v^2 ∧ 702≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 702 w x y z :=
  ⟨1, 24, 5, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨524, by norm_num⟩⟩⟩
private theorem exists_703 (hpos : 0<703) (h4 : ¬4∣703) (hc : (∀ u v : ℕ, 0<u → 703≠u^2+v^2 ∧ 703≠2*u^2+v^2 ∧ 703≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 703 w x y z :=
  ⟨2, 11, 17, 17, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2623, by norm_num⟩⟩⟩
private theorem exists_704 (hpos : 0<704) (h4 : ¬4∣704) (hc : (∀ u v : ℕ, 0<u → 704≠u^2+v^2 ∧ 704≠2*u^2+v^2 ∧ 704≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 704 w x y z :=
  absurd (by decide) h4
private theorem exists_705 (hpos : 0<705) (h4 : ¬4∣705) (hc : (∀ u v : ℕ, 0<u → 705≠u^2+v^2 ∧ 705≠2*u^2+v^2 ∧ 705≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 705 w x y z :=
  have h := hc 4 25 (by decide)
  absurd rfl (h.2.2 : 705≠5*4^2+25^2)
private theorem exists_706 (hpos : 0<706) (h4 : ¬4∣706) (hc : (∀ u v : ℕ, 0<u → 706≠u^2+v^2 ∧ 706≠2*u^2+v^2 ∧ 706≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 706 w x y z :=
  have h := hc 9 25 (by decide)
  absurd rfl (h.1 : 706≠1*9^2+25^2)
private theorem exists_707 (hpos : 0<707) (h4 : ¬4∣707) (hc : (∀ u v : ℕ, 0<u → 707≠u^2+v^2 ∧ 707≠2*u^2+v^2 ∧ 707≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 707 w x y z :=
  ⟨7, 24, 1, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨342, by norm_num⟩⟩⟩
private theorem exists_708 (hpos : 0<708) (h4 : ¬4∣708) (hc : (∀ u v : ℕ, 0<u → 708≠u^2+v^2 ∧ 708≠2*u^2+v^2 ∧ 708≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 708 w x y z :=
  absurd (by decide) h4
private theorem exists_709 (hpos : 0<709) (h4 : ¬4∣709) (hc : (∀ u v : ℕ, 0<u → 709≠u^2+v^2 ∧ 709≠2*u^2+v^2 ∧ 709≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 709 w x y z :=
  have h := hc 6 23 (by decide)
  absurd rfl (h.2.2 : 709≠5*6^2+23^2)
private theorem exists_710 (hpos : 0<710) (h4 : ¬4∣710) (hc : (∀ u v : ℕ, 0<u → 710≠u^2+v^2 ∧ 710≠2*u^2+v^2 ∧ 710≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 710 w x y z :=
  ⟨2, 7, 9, 24, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1949, by norm_num⟩⟩⟩
private theorem exists_711 (hpos : 0<711) (h4 : ¬4∣711) (hc : (∀ u v : ℕ, 0<u → 711≠u^2+v^2 ∧ 711≠2*u^2+v^2 ∧ 711≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 711 w x y z :=
  ⟨6, 15, 15, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2115, by norm_num⟩⟩⟩
private theorem exists_712 (hpos : 0<712) (h4 : ¬4∣712) (hc : (∀ u v : ℕ, 0<u → 712≠u^2+v^2 ∧ 712≠2*u^2+v^2 ∧ 712≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 712 w x y z :=
  absurd (by decide) h4
private theorem exists_713 (hpos : 0<713) (h4 : ¬4∣713) (hc : (∀ u v : ℕ, 0<u → 713≠u^2+v^2 ∧ 713≠2*u^2+v^2 ∧ 713≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 713 w x y z :=
  ⟨4, 0, 11, 24, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2400, by norm_num⟩⟩⟩
private theorem exists_714 (hpos : 0<714) (h4 : ¬4∣714) (hc : (∀ u v : ℕ, 0<u → 714≠u^2+v^2 ∧ 714≠2*u^2+v^2 ∧ 714≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 714 w x y z :=
  ⟨5, 15, 8, 20, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1525, by norm_num⟩⟩⟩
private theorem exists_715 (hpos : 0<715) (h4 : ¬4∣715) (hc : (∀ u v : ℕ, 0<u → 715≠u^2+v^2 ∧ 715≠2*u^2+v^2 ∧ 715≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 715 w x y z :=
  ⟨3, 20, 9, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1290, by norm_num⟩⟩⟩
private theorem exists_716 (hpos : 0<716) (h4 : ¬4∣716) (hc : (∀ u v : ℕ, 0<u → 716≠u^2+v^2 ∧ 716≠2*u^2+v^2 ∧ 716≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 716 w x y z :=
  absurd (by decide) h4
private theorem exists_717 (hpos : 0<717) (h4 : ¬4∣717) (hc : (∀ u v : ℕ, 0<u → 717≠u^2+v^2 ∧ 717≠2*u^2+v^2 ∧ 717≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 717 w x y z :=
  ⟨1, 26, 6, 2, by unfold P; exact ⟨by norm_num, by norm_num, ⟨366, by norm_num⟩⟩⟩
private theorem exists_718 (hpos : 0<718) (h4 : ¬4∣718) (hc : (∀ u v : ℕ, 0<u → 718≠u^2+v^2 ∧ 718≠2*u^2+v^2 ∧ 718≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 718 w x y z :=
  ⟨1, 4, 26, 5, by unfold P; exact ⟨by norm_num, by norm_num, ⟨1186, by norm_num⟩⟩⟩
private theorem exists_719 (hpos : 0<719) (h4 : ¬4∣719) (hc : (∀ u v : ℕ, 0<u → 719≠u^2+v^2 ∧ 719≠2*u^2+v^2 ∧ 719≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 719 w x y z :=
  ⟨10, 23, 3, 9, by unfold P; exact ⟨by norm_num, by norm_num, ⟨545, by norm_num⟩⟩⟩
private theorem exists_720 (hpos : 0<720) (h4 : ¬4∣720) (hc : (∀ u v : ℕ, 0<u → 720≠u^2+v^2 ∧ 720≠2*u^2+v^2 ∧ 720≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 720 w x y z :=
  absurd (by decide) h4
private theorem exists_721 (hpos : 0<721) (h4 : ¬4∣721) (hc : (∀ u v : ℕ, 0<u → 721≠u^2+v^2 ∧ 721≠2*u^2+v^2 ∧ 721≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 721 w x y z :=
  have h := hc 3 26 (by decide)
  absurd rfl (h.2.2 : 721≠5*3^2+26^2)
private theorem exists_722 (hpos : 0<722) (h4 : ¬4∣722) (hc : (∀ u v : ℕ, 0<u → 722≠u^2+v^2 ∧ 722≠2*u^2+v^2 ∧ 722≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 722 w x y z :=
  have h := hc 17 12 (by decide)
  absurd rfl (h.2.1 : 722≠2*17^2+12^2)
private theorem exists_723 (hpos : 0<723) (h4 : ¬4∣723) (hc : (∀ u v : ℕ, 0<u → 723≠u^2+v^2 ∧ 723≠2*u^2+v^2 ∧ 723≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 723 w x y z :=
  have h := hc 7 25 (by decide)
  absurd rfl (h.2.1 : 723≠2*7^2+25^2)
private theorem exists_724 (hpos : 0<724) (h4 : ¬4∣724) (hc : (∀ u v : ℕ, 0<u → 724≠u^2+v^2 ∧ 724≠2*u^2+v^2 ∧ 724≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 724 w x y z :=
  absurd (by decide) h4
private theorem exists_725 (hpos : 0<725) (h4 : ¬4∣725) (hc : (∀ u v : ℕ, 0<u → 725≠u^2+v^2 ∧ 725≠2*u^2+v^2 ∧ 725≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 725 w x y z :=
  have h := hc 7 26 (by decide)
  absurd rfl (h.1 : 725≠1*7^2+26^2)
private theorem exists_726 (hpos : 0<726) (h4 : ¬4∣726) (hc : (∀ u v : ℕ, 0<u → 726≠u^2+v^2 ∧ 726≠2*u^2+v^2 ∧ 726≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 726 w x y z :=
  have h := hc 5 26 (by decide)
  absurd rfl (h.2.1 : 726≠2*5^2+26^2)
private theorem exists_727 (hpos : 0<727) (h4 : ¬4∣727) (hc : (∀ u v : ℕ, 0<u → 727≠u^2+v^2 ∧ 727≠2*u^2+v^2 ∧ 727≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 727 w x y z :=
  ⟨1, 19, 2, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨361, by norm_num⟩⟩⟩
private theorem exists_728 (hpos : 0<728) (h4 : ¬4∣728) (hc : (∀ u v : ℕ, 0<u → 728≠u^2+v^2 ∧ 728≠2*u^2+v^2 ∧ 728≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 728 w x y z :=
  absurd (by decide) h4
private theorem exists_729 (hpos : 0<729) (h4 : ¬4∣729) (hc : (∀ u v : ℕ, 0<u → 729≠u^2+v^2 ∧ 729≠2*u^2+v^2 ∧ 729≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 729 w x y z :=
  have h := hc 7 22 (by decide)
  absurd rfl (h.2.2 : 729≠5*7^2+22^2)
private theorem exists_730 (hpos : 0<730) (h4 : ¬4∣730) (hc : (∀ u v : ℕ, 0<u → 730≠u^2+v^2 ∧ 730≠2*u^2+v^2 ∧ 730≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 730 w x y z :=
  have h := hc 1 27 (by decide)
  absurd rfl (h.1 : 730≠1*1^2+27^2)
private theorem exists_731 (hpos : 0<731) (h4 : ¬4∣731) (hc : (∀ u v : ℕ, 0<u → 731≠u^2+v^2 ∧ 731≠2*u^2+v^2 ∧ 731≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 731 w x y z :=
  have h := hc 1 27 (by decide)
  absurd rfl (h.2.1 : 731≠2*1^2+27^2)
private theorem exists_732 (hpos : 0<732) (h4 : ¬4∣732) (hc : (∀ u v : ℕ, 0<u → 732≠u^2+v^2 ∧ 732≠2*u^2+v^2 ∧ 732≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 732 w x y z :=
  absurd (by decide) h4
private theorem exists_733 (hpos : 0<733) (h4 : ¬4∣733) (hc : (∀ u v : ℕ, 0<u → 733≠u^2+v^2 ∧ 733≠2*u^2+v^2 ∧ 733≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 733 w x y z :=
  have h := hc 2 27 (by decide)
  absurd rfl (h.1 : 733≠1*2^2+27^2)
private theorem exists_734 (hpos : 0<734) (h4 : ¬4∣734) (hc : (∀ u v : ℕ, 0<u → 734≠u^2+v^2 ∧ 734≠2*u^2+v^2 ∧ 734≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 734 w x y z :=
  have h := hc 1 27 (by decide)
  absurd rfl (h.2.2 : 734≠5*1^2+27^2)
private theorem exists_735 (hpos : 0<735) (h4 : ¬4∣735) (hc : (∀ u v : ℕ, 0<u → 735≠u^2+v^2 ∧ 735≠2*u^2+v^2 ∧ 735≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 735 w x y z :=
  ⟨3, 19, 2, 19, by unfold P; exact ⟨by norm_num, by norm_num, ⟨437, by norm_num⟩⟩⟩
private theorem exists_736 (hpos : 0<736) (h4 : ¬4∣736) (hc : (∀ u v : ℕ, 0<u → 736≠u^2+v^2 ∧ 736≠2*u^2+v^2 ∧ 736≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 736 w x y z :=
  absurd (by decide) h4
private theorem exists_737 (hpos : 0<737) (h4 : ¬4∣737) (hc : (∀ u v : ℕ, 0<u → 737≠u^2+v^2 ∧ 737≠2*u^2+v^2 ∧ 737≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 737 w x y z :=
  have h := hc 2 27 (by decide)
  absurd rfl (h.2.1 : 737≠2*2^2+27^2)
private theorem exists_738 (hpos : 0<738) (h4 : ¬4∣738) (hc : (∀ u v : ℕ, 0<u → 738≠u^2+v^2 ∧ 738≠2*u^2+v^2 ∧ 738≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 738 w x y z :=
  have h := hc 3 27 (by decide)
  absurd rfl (h.1 : 738≠1*3^2+27^2)
private theorem exists_739 (hpos : 0<739) (h4 : ¬4∣739) (hc : (∀ u v : ℕ, 0<u → 739≠u^2+v^2 ∧ 739≠2*u^2+v^2 ∧ 739≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 739 w x y z :=
  have h := hc 15 17 (by decide)
  absurd rfl (h.2.1 : 739≠2*15^2+17^2)
private theorem exists_740 (hpos : 0<740) (h4 : ¬4∣740) (hc : (∀ u v : ℕ, 0<u → 740≠u^2+v^2 ∧ 740≠2*u^2+v^2 ∧ 740≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 740 w x y z :=
  absurd (by decide) h4
private theorem exists_741 (hpos : 0<741) (h4 : ¬4∣741) (hc : (∀ u v : ℕ, 0<u → 741≠u^2+v^2 ∧ 741≠2*u^2+v^2 ∧ 741≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 741 w x y z :=
  ⟨1, 24, 8, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨836, by norm_num⟩⟩⟩
private theorem exists_742 (hpos : 0<742) (h4 : ¬4∣742) (hc : (∀ u v : ℕ, 0<u → 742≠u^2+v^2 ∧ 742≠2*u^2+v^2 ∧ 742≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 742 w x y z :=
  ⟨1, 25, 4, 10, by unfold P; exact ⟨by norm_num, by norm_num, ⟨425, by norm_num⟩⟩⟩
private theorem exists_743 (hpos : 0<743) (h4 : ¬4∣743) (hc : (∀ u v : ℕ, 0<u → 743≠u^2+v^2 ∧ 743≠2*u^2+v^2 ∧ 743≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 743 w x y z :=
  ⟨2, 15, 17, 15, by unfold P; exact ⟨by norm_num, by norm_num, ⟨2355, by norm_num⟩⟩⟩
private theorem exists_744 (hpos : 0<744) (h4 : ¬4∣744) (hc : (∀ u v : ℕ, 0<u → 744≠u^2+v^2 ∧ 744≠2*u^2+v^2 ∧ 744≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 744 w x y z :=
  absurd (by decide) h4
private theorem exists_745 (hpos : 0<745) (h4 : ¬4∣745) (hc : (∀ u v : ℕ, 0<u → 745≠u^2+v^2 ∧ 745≠2*u^2+v^2 ∧ 745≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 745 w x y z :=
  have h := hc 4 27 (by decide)
  absurd rfl (h.1 : 745≠1*4^2+27^2)
private theorem exists_746 (hpos : 0<746) (h4 : ¬4∣746) (hc : (∀ u v : ℕ, 0<u → 746≠u^2+v^2 ∧ 746≠2*u^2+v^2 ∧ 746≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 746 w x y z :=
  have h := hc 11 25 (by decide)
  absurd rfl (h.1 : 746≠1*11^2+25^2)
private theorem exists_747 (hpos : 0<747) (h4 : ¬4∣747) (hc : (∀ u v : ℕ, 0<u → 747≠u^2+v^2 ∧ 747≠2*u^2+v^2 ∧ 747≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 747 w x y z :=
  have h := hc 3 27 (by decide)
  absurd rfl (h.2.1 : 747≠2*3^2+27^2)
private theorem exists_748 (hpos : 0<748) (h4 : ¬4∣748) (hc : (∀ u v : ℕ, 0<u → 748≠u^2+v^2 ∧ 748≠2*u^2+v^2 ∧ 748≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 748 w x y z :=
  absurd (by decide) h4
private theorem exists_749 (hpos : 0<749) (h4 : ¬4∣749) (hc : (∀ u v : ℕ, 0<u → 749≠u^2+v^2 ∧ 749≠2*u^2+v^2 ∧ 749≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 749 w x y z :=
  have h := hc 2 27 (by decide)
  absurd rfl (h.2.2 : 749≠5*2^2+27^2)
private theorem exists_750 (hpos : 0<750) (h4 : ¬4∣750) (hc : (∀ u v : ℕ, 0<u → 750≠u^2+v^2 ∧ 750≠2*u^2+v^2 ∧ 750≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P 750 w x y z :=
  have h := hc 5 25 (by decide)
  absurd rfl (h.2.2 : 750≠5*5^2+25^2)

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 0<n) (h1 : ¬4∣n) (h2 : (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2)) :
    ∃ w x y z : ℕ, P n w x y z := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 750 < n → 0<n → ¬4∣n → (∀ u v : ℕ, 0<u → n≠u^2+v^2 ∧ n≠2*u^2+v^2 ∧ n≠5*u^2+v^2) → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a262357_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
