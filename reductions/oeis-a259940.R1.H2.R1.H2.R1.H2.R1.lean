import OMAReductions.R_oeis_a259940_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a259940.R1.H2.R1.H2.R1 at a = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a259940

private theorem exists_601 (ha : InA 601) (_h1a : 1 < 601) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 601 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=180601) (n:=361202) (by norm_num) (by norm_num) (by norm_num) : ¬InA 601)
private theorem exists_602 (ha : InA 602) (_h1a : 1 < 602) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 602 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=72481) (n:=362405) (by norm_num) (by norm_num) (by norm_num) : ¬InA 602)
private theorem exists_603 (ha : InA 603) (_h1a : 1 < 603) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 603 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=181805) (n:=363610) (by norm_num) (by norm_num) (by norm_num) : ¬InA 603)
private theorem exists_604 (ha : InA 604) (_h1a : 1 < 604) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 604 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=97) (b:=3761) (n:=364817) (by norm_num) (by norm_num) (by norm_num) : ¬InA 604)
private theorem exists_605 (ha : InA 605) (_h1a : 1 < 605) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 605 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=183013) (n:=366026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 605)
private theorem exists_606 (ha : InA 606) (_h1a : 1 < 606) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 606 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=28249) (n:=367237) (by norm_num) (by norm_num) (by norm_num) : ¬InA 606)
private theorem exists_607 (ha : InA 607) (_h1a : 1 < 607) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 607 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=184225) (n:=368450) (by norm_num) (by norm_num) (by norm_num) : ¬InA 607)
private theorem exists_608 (ha : InA 608) (_h1a : 1 < 608) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 608 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=73933) (n:=369665) (by norm_num) (by norm_num) (by norm_num) : ¬InA 608)
private theorem exists_609 (ha : InA 609) (_h1a : 1 < 609) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 609 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=185441) (n:=370882) (by norm_num) (by norm_num) (by norm_num) : ¬InA 609)
private theorem exists_610 (ha : InA 610) (_h1a : 1 < 610) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 610 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=233) (b:=1597) (n:=372101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 610)
private theorem exists_611 (ha : InA 611) (_h1a : 1 < 611) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 611 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=186661) (n:=373322) (by norm_num) (by norm_num) (by norm_num) : ¬InA 611)
private theorem exists_612 (ha : InA 612) (_h1a : 1 < 612) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 612 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=74909) (n:=374545) (by norm_num) (by norm_num) (by norm_num) : ¬InA 612)
private theorem exists_613 (ha : InA 613) (_h1a : 1 < 613) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 613 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=187885) (n:=375770) (by norm_num) (by norm_num) (by norm_num) : ¬InA 613)
private theorem exists_614 (ha : InA 614) (_h1a : 1 < 614) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 614 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=277) (b:=1361) (n:=376997) (by norm_num) (by norm_num) (by norm_num) : ¬InA 614)
private theorem exists_615 (ha : InA 615) (_h1a : 1 < 615) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 615 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=189113) (n:=378226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 615)
private theorem exists_616 (ha : InA 616) (_h1a : 1 < 616) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 616 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=29189) (n:=379457) (by norm_num) (by norm_num) (by norm_num) : ¬InA 616)
private theorem exists_617 (ha : InA 617) (_h1a : 1 < 617) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 617 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=190345) (n:=380690) (by norm_num) (by norm_num) (by norm_num) : ¬InA 617)
private theorem exists_618 (ha : InA 618) (_h1a : 1 < 618) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 618 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=76385) (n:=381925) (by norm_num) (by norm_num) (by norm_num) : ¬InA 618)
private theorem exists_619 (ha : InA 619) (_h1a : 1 < 619) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 619 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=191581) (n:=383162) (by norm_num) (by norm_num) (by norm_num) : ¬InA 619)
private theorem exists_620 (ha : InA 620) (_h1a : 1 < 620) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 620 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=269) (b:=1429) (n:=384401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 620)
private theorem exists_621 (ha : InA 621) (_h1a : 1 < 621) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 621 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=192821) (n:=385642) (by norm_num) (by norm_num) (by norm_num) : ¬InA 621)
private theorem exists_622 (ha : InA 622) (_h1a : 1 < 622) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 622 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=77377) (n:=386885) (by norm_num) (by norm_num) (by norm_num) : ¬InA 622)
private theorem exists_623 (ha : InA 623) (_h1a : 1 < 623) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 623 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=194065) (n:=388130) (by norm_num) (by norm_num) (by norm_num) : ¬InA 623)
private theorem exists_624 (ha : InA 624) (_h1a : 1 < 624) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 624 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=41) (b:=9497) (n:=389377) (by norm_num) (by norm_num) (by norm_num) : ¬InA 624)
private theorem exists_625 (ha : InA 625) (_h1a : 1 < 625) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 625 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=195313) (n:=390626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 625)
private theorem exists_626 (ha : InA 626) (_h1a : 1 < 626) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 626 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=13513) (n:=391877) (by norm_num) (by norm_num) (by norm_num) : ¬InA 626)
private theorem exists_627 (ha : InA 627) (_h1a : 1 < 627) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 627 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=196565) (n:=393130) (by norm_num) (by norm_num) (by norm_num) : ¬InA 627)
private theorem exists_628 (ha : InA 628) (_h1a : 1 < 628) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 628 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=78877) (n:=394385) (by norm_num) (by norm_num) (by norm_num) : ¬InA 628)
private theorem exists_629 (ha : InA 629) (_h1a : 1 < 629) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 629 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=197821) (n:=395642) (by norm_num) (by norm_num) (by norm_num) : ¬InA 629)
private theorem exists_630 (ha : InA 630) (_h1a : 1 < 630) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 630 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=73) (b:=5437) (n:=396901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 630)
private theorem exists_631 (ha : InA 631) (_h1a : 1 < 631) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 631 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=199081) (n:=398162) (by norm_num) (by norm_num) (by norm_num) : ¬InA 631)
private theorem exists_632 (ha : InA 632) (_h1a : 1 < 632) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 632 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=79885) (n:=399425) (by norm_num) (by norm_num) (by norm_num) : ¬InA 632)
private theorem exists_633 (ha : InA 633) (_h1a : 1 < 633) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 633 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=200345) (n:=400690) (by norm_num) (by norm_num) (by norm_num) : ¬InA 633)
private theorem exists_634 (ha : InA 634) (_h1a : 1 < 634) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 634 = b + c :=
  ⟨40, 594, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_635 (ha : InA 635) (_h1a : 1 < 635) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 635 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=201613) (n:=403226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 635)
private theorem exists_636 (ha : InA 636) (_h1a : 1 < 636) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 636 = b + c :=
  ⟨2, 634, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_637 (ha : InA 637) (_h1a : 1 < 637) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 637 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=202885) (n:=405770) (by norm_num) (by norm_num) (by norm_num) : ¬InA 637)
private theorem exists_638 (ha : InA 638) (_h1a : 1 < 638) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 638 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=81409) (n:=407045) (by norm_num) (by norm_num) (by norm_num) : ¬InA 638)
private theorem exists_639 (ha : InA 639) (_h1a : 1 < 639) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 639 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=204161) (n:=408322) (by norm_num) (by norm_num) (by norm_num) : ¬InA 639)
private theorem exists_640 (ha : InA 640) (_h1a : 1 < 640) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 640 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=149) (b:=2749) (n:=409601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 640)
private theorem exists_641 (ha : InA 641) (_h1a : 1 < 641) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 641 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=205441) (n:=410882) (by norm_num) (by norm_num) (by norm_num) : ¬InA 641)
private theorem exists_642 (ha : InA 642) (_h1a : 1 < 642) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 642 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=82433) (n:=412165) (by norm_num) (by norm_num) (by norm_num) : ¬InA 642)
private theorem exists_643 (ha : InA 643) (_h1a : 1 < 643) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 643 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=206725) (n:=413450) (by norm_num) (by norm_num) (by norm_num) : ¬InA 643)
private theorem exists_644 (ha : InA 644) (_h1a : 1 < 644) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 644 = b + c :=
  ⟨10, 634, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_645 (ha : InA 645) (_h1a : 1 < 645) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 645 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=208013) (n:=416026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 645)
private theorem exists_646 (ha : InA 646) (_h1a : 1 < 646) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 646 = b + c :=
  ⟨2, 644, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_647 (ha : InA 647) (_h1a : 1 < 647) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 647 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=209305) (n:=418610) (by norm_num) (by norm_num) (by norm_num) : ¬InA 647)
private theorem exists_648 (ha : InA 648) (_h1a : 1 < 648) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 648 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=83981) (n:=419905) (by norm_num) (by norm_num) (by norm_num) : ¬InA 648)
private theorem exists_649 (ha : InA 649) (_h1a : 1 < 649) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 649 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=210601) (n:=421202) (by norm_num) (by norm_num) (by norm_num) : ¬InA 649)
private theorem exists_650 (ha : InA 650) (_h1a : 1 < 650) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 650 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=24853) (n:=422501) (by norm_num) (by norm_num) (by norm_num) : ¬InA 650)
private theorem exists_651 (ha : InA 651) (_h1a : 1 < 651) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 651 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=211901) (n:=423802) (by norm_num) (by norm_num) (by norm_num) : ¬InA 651)
private theorem exists_652 (ha : InA 652) (_h1a : 1 < 652) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 652 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=85021) (n:=425105) (by norm_num) (by norm_num) (by norm_num) : ¬InA 652)
private theorem exists_653 (ha : InA 653) (_h1a : 1 < 653) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 653 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=213205) (n:=426410) (by norm_num) (by norm_num) (by norm_num) : ¬InA 653)
private theorem exists_654 (ha : InA 654) (_h1a : 1 < 654) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 654 = b + c :=
  ⟨10, 644, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_655 (ha : InA 655) (_h1a : 1 < 655) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 655 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=214513) (n:=429026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 655)
private theorem exists_656 (ha : InA 656) (_h1a : 1 < 656) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 656 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=157) (b:=2741) (n:=430337) (by norm_num) (by norm_num) (by norm_num) : ¬InA 656)
private theorem exists_657 (ha : InA 657) (_h1a : 1 < 657) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 657 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=215825) (n:=431650) (by norm_num) (by norm_num) (by norm_num) : ¬InA 657)
private theorem exists_658 (ha : InA 658) (_h1a : 1 < 658) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 658 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=86593) (n:=432965) (by norm_num) (by norm_num) (by norm_num) : ¬InA 658)
private theorem exists_659 (ha : InA 659) (_h1a : 1 < 659) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 659 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=217141) (n:=434282) (by norm_num) (by norm_num) (by norm_num) : ¬InA 659)
private theorem exists_660 (ha : InA 660) (_h1a : 1 < 660) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 660 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=11773) (n:=435601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 660)
private theorem exists_661 (ha : InA 661) (_h1a : 1 < 661) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 661 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=218461) (n:=436922) (by norm_num) (by norm_num) (by norm_num) : ¬InA 661)
private theorem exists_662 (ha : InA 662) (_h1a : 1 < 662) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 662 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=87649) (n:=438245) (by norm_num) (by norm_num) (by norm_num) : ¬InA 662)
private theorem exists_663 (ha : InA 663) (_h1a : 1 < 663) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 663 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=219785) (n:=439570) (by norm_num) (by norm_num) (by norm_num) : ¬InA 663)
private theorem exists_664 (ha : InA 664) (_h1a : 1 < 664) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 664 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=353) (b:=1249) (n:=440897) (by norm_num) (by norm_num) (by norm_num) : ¬InA 664)
private theorem exists_665 (ha : InA 665) (_h1a : 1 < 665) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 665 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=221113) (n:=442226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 665)
private theorem exists_666 (ha : InA 666) (_h1a : 1 < 666) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 666 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=53) (b:=8369) (n:=443557) (by norm_num) (by norm_num) (by norm_num) : ¬InA 666)
private theorem exists_667 (ha : InA 667) (_h1a : 1 < 667) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 667 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=222445) (n:=444890) (by norm_num) (by norm_num) (by norm_num) : ¬InA 667)
private theorem exists_668 (ha : InA 668) (_h1a : 1 < 668) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 668 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=89245) (n:=446225) (by norm_num) (by norm_num) (by norm_num) : ¬InA 668)
private theorem exists_669 (ha : InA 669) (_h1a : 1 < 669) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 669 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=223781) (n:=447562) (by norm_num) (by norm_num) (by norm_num) : ¬InA 669)
private theorem exists_670 (ha : InA 670) (_h1a : 1 < 670) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 670 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=593) (b:=757) (n:=448901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 670)
private theorem exists_671 (ha : InA 671) (_h1a : 1 < 671) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 671 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=225121) (n:=450242) (by norm_num) (by norm_num) (by norm_num) : ¬InA 671)
private theorem exists_672 (ha : InA 672) (_h1a : 1 < 672) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 672 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=90317) (n:=451585) (by norm_num) (by norm_num) (by norm_num) : ¬InA 672)
private theorem exists_673 (ha : InA 673) (_h1a : 1 < 673) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 673 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=226465) (n:=452930) (by norm_num) (by norm_num) (by norm_num) : ¬InA 673)
private theorem exists_674 (ha : InA 674) (_h1a : 1 < 674) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 674 = b + c :=
  ⟨20, 654, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_675 (ha : InA 675) (_h1a : 1 < 675) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 675 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=227813) (n:=455626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 675)
private theorem exists_676 (ha : InA 676) (_h1a : 1 < 676) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 676 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=26881) (n:=456977) (by norm_num) (by norm_num) (by norm_num) : ¬InA 676)
private theorem exists_677 (ha : InA 677) (_h1a : 1 < 677) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 677 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=229165) (n:=458330) (by norm_num) (by norm_num) (by norm_num) : ¬InA 677)
private theorem exists_678 (ha : InA 678) (_h1a : 1 < 678) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 678 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=91937) (n:=459685) (by norm_num) (by norm_num) (by norm_num) : ¬InA 678)
private theorem exists_679 (ha : InA 679) (_h1a : 1 < 679) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 679 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=230521) (n:=461042) (by norm_num) (by norm_num) (by norm_num) : ¬InA 679)
private theorem exists_680 (ha : InA 680) (_h1a : 1 < 680) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 680 = b + c :=
  ⟨6, 674, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_681 (ha : InA 681) (_h1a : 1 < 681) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 681 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=231881) (n:=463762) (by norm_num) (by norm_num) (by norm_num) : ¬InA 681)
private theorem exists_682 (ha : InA 682) (_h1a : 1 < 682) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 682 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=93025) (n:=465125) (by norm_num) (by norm_num) (by norm_num) : ¬InA 682)
private theorem exists_683 (ha : InA 683) (_h1a : 1 < 683) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 683 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=233245) (n:=466490) (by norm_num) (by norm_num) (by norm_num) : ¬InA 683)
private theorem exists_684 (ha : InA 684) (_h1a : 1 < 684) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 684 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=35989) (n:=467857) (by norm_num) (by norm_num) (by norm_num) : ¬InA 684)
private theorem exists_685 (ha : InA 685) (_h1a : 1 < 685) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 685 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=234613) (n:=469226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 685)
private theorem exists_686 (ha : InA 686) (_h1a : 1 < 686) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 686 = b + c :=
  ⟨6, 680, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_687 (ha : InA 687) (_h1a : 1 < 687) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 687 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=235985) (n:=471970) (by norm_num) (by norm_num) (by norm_num) : ¬InA 687)
private theorem exists_688 (ha : InA 688) (_h1a : 1 < 688) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 688 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=94669) (n:=473345) (by norm_num) (by norm_num) (by norm_num) : ¬InA 688)
private theorem exists_689 (ha : InA 689) (_h1a : 1 < 689) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 689 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=237361) (n:=474722) (by norm_num) (by norm_num) (by norm_num) : ¬InA 689)
private theorem exists_690 (ha : InA 690) (_h1a : 1 < 690) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 690 = b + c :=
  ⟨4, 686, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_691 (ha : InA 691) (_h1a : 1 < 691) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 691 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=238741) (n:=477482) (by norm_num) (by norm_num) (by norm_num) : ¬InA 691)
private theorem exists_692 (ha : InA 692) (_h1a : 1 < 692) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 692 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=95773) (n:=478865) (by norm_num) (by norm_num) (by norm_num) : ¬InA 692)
private theorem exists_693 (ha : InA 693) (_h1a : 1 < 693) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 693 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=240125) (n:=480250) (by norm_num) (by norm_num) (by norm_num) : ¬InA 693)
private theorem exists_694 (ha : InA 694) (_h1a : 1 < 694) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 694 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=37049) (n:=481637) (by norm_num) (by norm_num) (by norm_num) : ¬InA 694)
private theorem exists_695 (ha : InA 695) (_h1a : 1 < 695) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 695 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=241513) (n:=483026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 695)
private theorem exists_696 (ha : InA 696) (_h1a : 1 < 696) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 696 = b + c :=
  ⟨6, 690, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_697 (ha : InA 697) (_h1a : 1 < 697) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 697 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=242905) (n:=485810) (by norm_num) (by norm_num) (by norm_num) : ¬InA 697)
private theorem exists_698 (ha : InA 698) (_h1a : 1 < 698) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 698 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=97441) (n:=487205) (by norm_num) (by norm_num) (by norm_num) : ¬InA 698)
private theorem exists_699 (ha : InA 699) (_h1a : 1 < 699) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 699 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=244301) (n:=488602) (by norm_num) (by norm_num) (by norm_num) : ¬InA 699)
private theorem exists_700 (ha : InA 700) (_h1a : 1 < 700) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 700 = b + c :=
  ⟨4, 696, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_701 (ha : InA 701) (_h1a : 1 < 701) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 701 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=245701) (n:=491402) (by norm_num) (by norm_num) (by norm_num) : ¬InA 701)
private theorem exists_702 (ha : InA 702) (_h1a : 1 < 702) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 702 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=98561) (n:=492805) (by norm_num) (by norm_num) (by norm_num) : ¬InA 702)
private theorem exists_703 (ha : InA 703) (_h1a : 1 < 703) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 703 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=247105) (n:=494210) (by norm_num) (by norm_num) (by norm_num) : ¬InA 703)
private theorem exists_704 (ha : InA 704) (_h1a : 1 < 704) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 704 = b + c :=
  ⟨4, 700, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_705 (ha : InA 705) (_h1a : 1 < 705) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 705 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=248513) (n:=497026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 705)
private theorem exists_706 (ha : InA 706) (_h1a : 1 < 706) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 706 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=41) (b:=12157) (n:=498437) (by norm_num) (by norm_num) (by norm_num) : ¬InA 706)
private theorem exists_707 (ha : InA 707) (_h1a : 1 < 707) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 707 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=249925) (n:=499850) (by norm_num) (by norm_num) (by norm_num) : ¬InA 707)
private theorem exists_708 (ha : InA 708) (_h1a : 1 < 708) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 708 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=100253) (n:=501265) (by norm_num) (by norm_num) (by norm_num) : ¬InA 708)
private theorem exists_709 (ha : InA 709) (_h1a : 1 < 709) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 709 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=251341) (n:=502682) (by norm_num) (by norm_num) (by norm_num) : ¬InA 709)
private theorem exists_710 (ha : InA 710) (_h1a : 1 < 710) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 710 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=38777) (n:=504101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 710)
private theorem exists_711 (ha : InA 711) (_h1a : 1 < 711) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 711 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=252761) (n:=505522) (by norm_num) (by norm_num) (by norm_num) : ¬InA 711)
private theorem exists_712 (ha : InA 712) (_h1a : 1 < 712) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 712 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=101389) (n:=506945) (by norm_num) (by norm_num) (by norm_num) : ¬InA 712)
private theorem exists_713 (ha : InA 713) (_h1a : 1 < 713) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 713 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=254185) (n:=508370) (by norm_num) (by norm_num) (by norm_num) : ¬InA 713)
private theorem exists_714 (ha : InA 714) (_h1a : 1 < 714) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 714 = b + c :=
  ⟨10, 704, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_715 (ha : InA 715) (_h1a : 1 < 715) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 715 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=255613) (n:=511226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 715)
private theorem exists_716 (ha : InA 716) (_h1a : 1 < 716) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 716 = b + c :=
  ⟨2, 714, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_717 (ha : InA 717) (_h1a : 1 < 717) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 717 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=257045) (n:=514090) (by norm_num) (by norm_num) (by norm_num) : ¬InA 717)
private theorem exists_718 (ha : InA 718) (_h1a : 1 < 718) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 718 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=103105) (n:=515525) (by norm_num) (by norm_num) (by norm_num) : ¬InA 718)
private theorem exists_719 (ha : InA 719) (_h1a : 1 < 719) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 719 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=258481) (n:=516962) (by norm_num) (by norm_num) (by norm_num) : ¬InA 719)
private theorem exists_720 (ha : InA 720) (_h1a : 1 < 720) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 720 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=39877) (n:=518401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 720)
private theorem exists_721 (ha : InA 721) (_h1a : 1 < 721) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 721 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=259921) (n:=519842) (by norm_num) (by norm_num) (by norm_num) : ¬InA 721)
private theorem exists_722 (ha : InA 722) (_h1a : 1 < 722) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 722 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=104257) (n:=521285) (by norm_num) (by norm_num) (by norm_num) : ¬InA 722)
private theorem exists_723 (ha : InA 723) (_h1a : 1 < 723) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 723 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=261365) (n:=522730) (by norm_num) (by norm_num) (by norm_num) : ¬InA 723)
private theorem exists_724 (ha : InA 724) (_h1a : 1 < 724) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 724 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=293) (b:=1789) (n:=524177) (by norm_num) (by norm_num) (by norm_num) : ¬InA 724)
private theorem exists_725 (ha : InA 725) (_h1a : 1 < 725) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 725 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=262813) (n:=525626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 725)
private theorem exists_726 (ha : InA 726) (_h1a : 1 < 726) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 726 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=601) (b:=877) (n:=527077) (by norm_num) (by norm_num) (by norm_num) : ¬InA 726)
private theorem exists_727 (ha : InA 727) (_h1a : 1 < 727) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 727 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=264265) (n:=528530) (by norm_num) (by norm_num) (by norm_num) : ¬InA 727)
private theorem exists_728 (ha : InA 728) (_h1a : 1 < 728) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 728 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=105997) (n:=529985) (by norm_num) (by norm_num) (by norm_num) : ¬InA 728)
private theorem exists_729 (ha : InA 729) (_h1a : 1 < 729) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 729 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=265721) (n:=531442) (by norm_num) (by norm_num) (by norm_num) : ¬InA 729)
private theorem exists_730 (ha : InA 730) (_h1a : 1 < 730) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 730 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=109) (b:=4889) (n:=532901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 730)
private theorem exists_731 (ha : InA 731) (_h1a : 1 < 731) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 731 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=267181) (n:=534362) (by norm_num) (by norm_num) (by norm_num) : ¬InA 731)
private theorem exists_732 (ha : InA 732) (_h1a : 1 < 732) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 732 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=107165) (n:=535825) (by norm_num) (by norm_num) (by norm_num) : ¬InA 732)
private theorem exists_733 (ha : InA 733) (_h1a : 1 < 733) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 733 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=268645) (n:=537290) (by norm_num) (by norm_num) (by norm_num) : ¬InA 733)
private theorem exists_734 (ha : InA 734) (_h1a : 1 < 734) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 734 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=14561) (n:=538757) (by norm_num) (by norm_num) (by norm_num) : ¬InA 734)
private theorem exists_735 (ha : InA 735) (_h1a : 1 < 735) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 735 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=270113) (n:=540226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 735)
private theorem exists_736 (ha : InA 736) (_h1a : 1 < 736) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 736 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=41669) (n:=541697) (by norm_num) (by norm_num) (by norm_num) : ¬InA 736)
private theorem exists_737 (ha : InA 737) (_h1a : 1 < 737) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 737 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=271585) (n:=543170) (by norm_num) (by norm_num) (by norm_num) : ¬InA 737)
private theorem exists_738 (ha : InA 738) (_h1a : 1 < 738) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 738 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=108929) (n:=544645) (by norm_num) (by norm_num) (by norm_num) : ¬InA 738)
private theorem exists_739 (ha : InA 739) (_h1a : 1 < 739) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 739 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=273061) (n:=546122) (by norm_num) (by norm_num) (by norm_num) : ¬InA 739)
private theorem exists_740 (ha : InA 740) (_h1a : 1 < 740) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 740 = b + c :=
  ⟨24, 716, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_741 (ha : InA 741) (_h1a : 1 < 741) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 741 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=274541) (n:=549082) (by norm_num) (by norm_num) (by norm_num) : ¬InA 741)
private theorem exists_742 (ha : InA 742) (_h1a : 1 < 742) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 742 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=110113) (n:=550565) (by norm_num) (by norm_num) (by norm_num) : ¬InA 742)
private theorem exists_743 (ha : InA 743) (_h1a : 1 < 743) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 743 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=276025) (n:=552050) (by norm_num) (by norm_num) (by norm_num) : ¬InA 743)
private theorem exists_744 (ha : InA 744) (_h1a : 1 < 744) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 744 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=32561) (n:=553537) (by norm_num) (by norm_num) (by norm_num) : ¬InA 744)
private theorem exists_745 (ha : InA 745) (_h1a : 1 < 745) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 745 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=277513) (n:=555026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 745)
private theorem exists_746 (ha : InA 746) (_h1a : 1 < 746) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 746 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=42809) (n:=556517) (by norm_num) (by norm_num) (by norm_num) : ¬InA 746)
private theorem exists_747 (ha : InA 747) (_h1a : 1 < 747) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 747 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=279005) (n:=558010) (by norm_num) (by norm_num) (by norm_num) : ¬InA 747)
private theorem exists_748 (ha : InA 748) (_h1a : 1 < 748) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 748 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=111901) (n:=559505) (by norm_num) (by norm_num) (by norm_num) : ¬InA 748)
private theorem exists_749 (ha : InA 749) (_h1a : 1 < 749) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 749 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=280501) (n:=561002) (by norm_num) (by norm_num) (by norm_num) : ¬InA 749)
private theorem exists_750 (ha : InA 750) (_h1a : 1 < 750) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 750 = b + c :=
  ⟨10, 740, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩

private theorem block_601_625 (a : ℕ) (hlo : 601 ≤ a) (hhi : a ≤ 625) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_626_650 (a : ℕ) (hlo : 626 ≤ a) (hhi : a ≤ 650) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_651_675 (a : ℕ) (hlo : 651 ≤ a) (hhi : a ≤ 675) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_676_700 (a : ℕ) (hlo : 676 ≤ a) (hhi : a ≤ 700) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_701_725 (a : ℕ) (hlo : 701 ≤ a) (hhi : a ≤ 725) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_726_750 (a : ℕ) (hlo : 726 ≤ a) (hhi : a ≤ 750) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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

private theorem of_range (a : ℕ) (hlo : 601 ≤ a) (hN : a ≤ 750) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  rcases Nat.lt_or_ge a 626 with h626 | h626
  · exact block_601_625 a hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge a 651 with h651 | h651
  · exact block_626_650 a h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge a 676 with h676 | h676
  · exact block_651_675 a h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge a 701 with h701 | h701
  · exact block_676_700 a h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge a 726 with h726 | h726
  · exact block_701_725 a h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 a h726 hN h0 h1

def H1 : Prop := ∀ a : ℕ, 600 < a → a ≤ 750 → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

def H2 : Prop := ∀ a : ℕ, 750 < a → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem H1_holds : H1 := by
  intro a hlo hhi h0 h1
  have hl : 601 ≤ a := by omega
  exact of_range a hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a259940_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hlo a0 a1
  by_cases hle : a ≤ 750
  · exact h1 a hlo hle a0 a1
  · exact h2 a (by omega) a0 a1

end OMA.R_oeis_a259940_R1_H2_R1_H2_R1_H2_R1
